#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Druckarchiv - deine 3D-Druck-Sammlung im Browser.

Start:      python druckarchiv.py            (oder Doppelklick)
Optionen:   --port 8777     anderer Port
            --lan           auch fuer Handy/Tablet im Heimnetz (nur lesend, ohne Passwort!)
            --kein-browser  Browser nicht automatisch oeffnen
            --daten ORDNER  Ablage fuer Einstellungen und Vorschaubilder

Braucht nur Python ab 3.8, keine Zusatzpakete und kein Internet.
Deine Druckdateien werden ausschliesslich gelesen, nie veraendert. "Archiv
aufbauen" legt sortierte Kopien in einem neuen Ordner an. Nur der Ordner
"_Import" im Archiv wird geleert: Was dort liegt, sortiert "Import" ein.
Alles einmal Eingelesene wird im Benutzerprofil gemerkt (Windows:
%LOCALAPPDATA%\\Druckarchiv), dazu Favoriten, Notizen und Vorschaubilder.
Der naechste Start kommt ohne erneutes Durchsuchen aus.
"""
import argparse
import base64
import hashlib
import ipaddress
import json
import os
import re
import secrets
import shutil
import socket
import subprocess
import sys
import threading
import time
import urllib.parse
import urllib.request
import webbrowser
import xml.etree.ElementTree as ET
import zipfile
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

VERSION = "1.5"
INDEX_FORMAT = "1.0"
WINDOWS = os.name == "nt"
TOKEN = secrets.token_urlsafe(24)

# ------------------------------------------------------------- Dateitypen
KINDS = {
    "stl": {".stl"},
    "3mf": {".3mf"},
    "obj": {".obj"},
    "gcode": {".gcode", ".gco", ".bgcode"},
    "bild": {".png", ".jpg", ".jpeg", ".webp", ".gif", ".bmp", ".svg"},
    "pdf": {".pdf"},
    "text": {".md", ".txt"},
    "cad": {".step", ".stp", ".fcstd", ".f3d", ".f3z", ".scad", ".dxf", ".dwg", ".skp",
            ".blend", ".iges", ".igs", ".sldprt", ".sldasm", ".ipt", ".iam", ".3dm", ".shapr"},
}
EXT_KIND = {e: k for k, exts in KINDS.items() for e in exts}
MODEL_KINDS = {"stl", "3mf", "obj", "gcode", "cad"}      # machen einen Ordner zum Projekt
MIME = {".png": "image/png", ".jpg": "image/jpeg", ".jpeg": "image/jpeg", ".webp": "image/webp",
        ".gif": "image/gif", ".bmp": "image/bmp", ".svg": "image/svg+xml", ".pdf": "application/pdf"}
# Unterordner, die zum Projekt darueber gehoeren statt ein eigenes zu sein
SUBPARTS = {"files", "file", "images", "image", "bilder", "fotos", "photos", "pictures", "stl", "stls",
            "3mf", "gcode", "g-code", "cad", "step", "obj", "dxf", "docs", "doku", "dateien", "source",
            "quellen", "druck", "pdf", "freecad", "fusion"}
SKIP_DIRS = {"@eadir", "#recycle", "$recycle.bin", "system volume information", "node_modules",
             "__macosx", "druckarchiv_daten", "#snapshot", "lost+found"}
LINK_RE = re.compile(
    r"https?://(?:www\.)?(?:makerworld\.com(?:\.cn)?/(?:[a-z]{2}/)?models/\d+[\w\-]*"
    r"|printables\.com/(?:[a-z]{2}/)?model/\d+[\w\-]*|thingiverse\.com/thing:\d+"
    r"|cults3d\.com/[\w\-/%]+|thangs\.com/[\w\-/%]+)", re.I)


def kind_of(name):
    low = name.lower()
    if low.endswith(".gcode.3mf"):
        return "gcode"
    return EXT_KIND.get(os.path.splitext(low)[1])


def sha(text):
    return hashlib.sha1(text.encode("utf-8", "surrogatepass")).hexdigest()[:16]


def norm(path):
    return os.path.normcase(os.path.normpath(path))


# ------------------------------------------------------------- Ablage
def default_data_dir():
    if WINDOWS:
        base = os.environ.get("LOCALAPPDATA") or str(Path.home() / "AppData" / "Local")
    elif sys.platform == "darwin":
        base = str(Path.home() / "Library" / "Application Support")
    else:
        base = os.environ.get("XDG_DATA_HOME") or str(Path.home() / ".local" / "share")
    return Path(base) / "Druckarchiv"


def take_over_old(old, new):
    """Daten der Version 1.0 (neben dem Skript) einmalig uebernehmen; das Original bleibt liegen."""
    if not (old / "einstellungen.json").is_file() or (new / "einstellungen.json").exists():
        return False
    if (old / "vorschau").is_dir():
        shutil.copytree(str(old / "vorschau"), str(new / "vorschau"), dirs_exist_ok=True)
    new.mkdir(parents=True, exist_ok=True)
    for name in ("index.json", "druckdaten.json", "projekte.json", "einstellungen.json"):
        if (old / name).is_file():                   # einstellungen.json zuletzt = Uebernahme vollstaendig
            shutil.copy2(str(old / name), str(new / name))
    return True


class Store:
    """Kleine JSON-Ablage; schreibt erst in eine Nebendatei, dann Austausch."""

    def __init__(self, folder):
        self.dir = Path(folder)
        self.thumbs = self.dir / "vorschau"
        self.thumbs.mkdir(parents=True, exist_ok=True)
        self.lock = threading.RLock()
        self.config = self.load("einstellungen.json", {})
        self.config.setdefault("bibliotheken", [])
        self.config.setdefault("slicer", {})
        self.config.setdefault("startsuche", False)
        self.meta = self.load("projekte.json", {})
        self.info = self.load("druckdaten.json", {})

    def load(self, name, default):
        path = self.dir / name
        try:
            return json.loads(path.read_text("utf-8"))
        except FileNotFoundError:
            return default
        except (OSError, ValueError):
            try:                                    # Defekte Datei aufheben statt ueberschreiben
                os.replace(path, str(path) + ".defekt")
            except OSError:
                pass
            return default

    def save(self, name, data):
        with self.lock:
            tmp = self.dir / (name + ".tmp")
            tmp.write_text(json.dumps(data, ensure_ascii=False), "utf-8")
            for attempt in range(5):                # Virenscanner sperren kurz
                try:
                    os.replace(tmp, self.dir / name)
                    return
                except PermissionError:
                    if attempt == 4:
                        raise
                    time.sleep(0.1)


# ------------------------------------------------------------- Druckdaten auslesen
def seconds(text):
    total = 0
    for num, unit in re.findall(r"(\d+)\s*([dhms])", text or ""):
        total += int(num) * {"d": 86400, "h": 3600, "m": 60, "s": 1}[unit]
    return total


def number(text):
    try:
        return float(str(text).strip().rstrip("%"))
    except ValueError:
        return 0.0


def first(value):
    if isinstance(value, list):
        return first(value[0]) if value else ""
    return "" if value is None else str(value)


def settings_from(cfg):
    """Slicer-Einstellungen (Bambu/Orca/Prusa) in lesbare Paare."""
    def get(*names):
        for n in names:
            v = first(cfg.get(n)).strip()
            if v and v != "nil":
                return v
        return ""
    out = []
    for label, val, unit in (
            ("Schichthöhe", get("layer_height"), " mm"),
            ("Wände", get("wall_loops", "perimeters"), ""),
            ("Füllung", get("sparse_infill_density", "fill_density"), ""),
            ("Füllmuster", get("sparse_infill_pattern", "fill_pattern"), ""),
            ("Stützen", {"1": "ja", "0": "nein"}.get(get("enable_support", "support_material"), ""), ""),
            ("Düse", get("nozzle_diameter").split(",")[0], " mm"),
            ("Drucker", get("printer_model", "printer_settings_id"), "")):
        if val:
            out.append([label, val.replace(".", ",") + unit if unit else val])
    return out


def gcode_info(head, tail):
    """Kopf und Ende einer G-Code-Datei (Text) auswerten."""
    text = head + "\n" + tail
    cfg = dict((m.group(1), m.group(2)) for m in re.finditer(r"^; ?([a-z_0-9]+) = (.*?)\r?$", text, re.M))

    def find(pattern):
        m = re.search(pattern, text, re.M | re.I)
        return m.group(1).strip() if m else ""

    secs = seconds(find(r"total estimated time: *([^;\r\n]+)")
                   or find(r"estimated printing time \(normal mode\) *= *([^\r\n]+)"))
    secs = secs or int(number(find(r"^;TIME:(\d+)")))
    grams = [number(x) for x in (find(r"total filament weight \[g\] *: *([^\r\n]+)")
             or find(r"^; filament used \[g\] *= *([^\r\n]+)")).split(",") if x.strip()]
    metres = [number(x) / 1000 for x in (find(r"total filament length \[mm\] *: *([^\r\n]+)")
              or find(r"^; filament used \[mm\] *= *([^\r\n]+)")).split(",") if x.strip()]
    if not metres:
        cura = re.search(r"^;Filament used: *([^\r\n]+)", text, re.M)
        metres = [number(x.strip().rstrip("m")) for x in cura.group(1).split(",")] if cura else []
    layers = int(number(find(r"total layer number: *(\d+)") or find(r"^;LAYER_COUNT:(\d+)")
                        or find(r"total layers count *= *(\d+)")))
    types = re.split(r"[;,]", cfg.get("filament_type", ""))
    colours = re.split(r"[;,]", cfg.get("filament_colour") or cfg.get("extruder_colour") or "")
    names = [n.strip('" ') for n in cfg.get("filament_settings_id", "").split(";")]
    filaments = []
    for i in range(max(len(grams), len(metres))):
        g = grams[i] if i < len(grams) else 0
        m = metres[i] if i < len(metres) else 0
        if g or m:
            filaments.append({"typ": types[i].strip() if i < len(types) else "",
                              "name": names[i] if i < len(names) else "",
                              "farbe": colours[i].strip() if i < len(colours) else "", "g": g, "m": m})
    sets = settings_from(cfg)
    if not sets:
        lh = find(r"^;Layer height: *([\d.]+)")
        if lh:
            sets = [["Schichthöhe", lh.replace(".", ",") + " mm"]]
    return {"zeit": secs, "g": sum(grams), "m": sum(metres), "schichten": layers,
            "filamente": filaments, "einstellungen": sets}


def read_ends(path, size=300000):
    with open(path, "rb") as fh:
        head = fh.read(size)
        fh.seek(0, 2)
        total = fh.tell()
        tail = b""
        if total > size:
            fh.seek(max(size, total - size))
            tail = fh.read()
    return head.decode("utf-8", "replace"), tail.decode("utf-8", "replace")


def clean_html(text):
    import html
    text = html.unescape(html.unescape(text or ""))
    text = re.sub(r"<(br|/p|/li|/h\d)[^>]*>", "\n", text, flags=re.I)
    text = re.sub(r"<[^>]+>", "", text)
    return re.sub(r"\n{3,}", "\n\n", text).strip()[:6000]


def zip_info(path):
    out = {"platten": [], "einstellungen": [], "modelle": [], "farben": []}
    with zipfile.ZipFile(path) as z:
        names = z.namelist()
        nameset = set(names)
        out["modelle"] = [n for n in names if n.lower().endswith(".model")]
        root = next((n for n in out["modelle"] if n.lower().lstrip("/") == "3d/3dmodel.model"), None)
        if root:
            with z.open(root) as fh:
                head = fh.read(200000).decode("utf-8", "replace")
            meta = dict(re.findall(r'<metadata\s+name="([^"]+)"[^>]*>(.*?)</metadata>', head, re.S))
            for key, src in (("titel", "Title"), ("designer", "Designer"), ("lizenz", "License")):
                val = clean_html(meta.get(src, ""))
                if val:
                    out[key] = val[:300]
            desc = clean_html(meta.get("Description", ""))
            if desc:
                out["beschreibung"] = desc
            link = LINK_RE.search(head)
            if link:
                out["link"] = link.group(0)
        cfg = {}
        if "Metadata/project_settings.config" in nameset:
            try:
                cfg = json.loads(z.read("Metadata/project_settings.config").decode("utf-8", "replace"))
            except ValueError:
                cfg = {}
        elif "Metadata/Slic3r_PE.config" in nameset:
            raw = z.read("Metadata/Slic3r_PE.config").decode("utf-8", "replace")
            cfg = dict(re.findall(r"^; ?([a-z_0-9]+) = (.*?)\r?$", raw, re.M))
        out["einstellungen"] = settings_from(cfg)
        col = cfg.get("filament_colour") or []
        out["farben"] = col if isinstance(col, list) else re.split(r"[;,]", col)
        fnames = cfg.get("filament_settings_id") or []
        if isinstance(fnames, str):
            fnames = [n.strip('" ') for n in fnames.split(";")]
        plates = {}
        if "Metadata/slice_info.config" in nameset:
            try:
                tree = ET.fromstring(z.read("Metadata/slice_info.config"))
                for pl in tree.iter("plate"):
                    m = {e.get("key"): e.get("value") for e in pl.findall("metadata")}
                    idx = int(number(m.get("index", 1))) or 1
                    fil = []
                    for f in pl.findall("filament"):
                        nr = int(number(f.get("id", 1)))
                        fil.append({"typ": f.get("type", ""), "farbe": f.get("color", ""),
                                    "name": fnames[nr - 1] if 0 < nr <= len(fnames) else "",
                                    "nr": nr, "g": number(f.get("used_g", 0)), "m": number(f.get("used_m", 0))})
                    plates[idx] = {"nr": idx, "zeit": int(number(m.get("prediction", 0))),
                                   "g": number(m.get("weight", 0)), "m": sum(f["m"] for f in fil),
                                   "schichten": 0, "filamente": fil,
                                   "objekte": [o.get("name", "") for o in pl.findall("object")][:30]}
            except ET.ParseError:
                pass
        for n in names:
            m = re.match(r"Metadata/plate_(\d+)\.gcode$", n)
            if not m:
                continue
            idx = int(m.group(1))
            with z.open(n) as fh:
                gi = gcode_info(fh.read(200000).decode("utf-8", "replace"), "")
            pl = plates.setdefault(idx, dict(gi, nr=idx, objekte=[]))
            pl["schichten"] = pl.get("schichten") or gi["schichten"]
            pl["zeit"] = pl.get("zeit") or gi["zeit"]
            pl["gcode"] = n
            if not out["einstellungen"]:
                out["einstellungen"] = gi["einstellungen"]
        for idx, pl in plates.items():
            if "Metadata/plate_%d.png" % idx in nameset:
                pl["bild"] = "Metadata/plate_%d.png" % idx
        out["platten"] = [plates[i] for i in sorted(plates)]
    return out


def fehlertext(exc):
    if isinstance(exc, zipfile.BadZipFile):
        return "Die Datei ist beschädigt oder unvollständig."
    if isinstance(exc, FileNotFoundError):
        return "Datei nicht gefunden. Ist das Laufwerk verbunden?"
    if isinstance(exc, PermissionError):
        return "Kein Zugriff auf die Datei. Ist sie noch in einem Programm geöffnet?"
    if isinstance(exc, FileExistsError):
        return "Im Archiv gibt es schon eine Datei mit diesem Namen."
    if isinstance(exc, OSError) and exc.errno is None:           # eigene Meldungen
        return str(exc)
    return "Datei nicht lesbar: %s" % exc


def file_info(path):
    low = path.lower()
    try:
        if low.endswith(".3mf"):
            return zip_info(path)
        if low.endswith((".gcode", ".gco")):
            gi = gcode_info(*read_ends(path))
            sets = gi.pop("einstellungen")
            return {"platten": [dict(gi, nr=1, objekte=[])], "einstellungen": sets, "modelle": [], "farben": []}
    except (OSError, zipfile.BadZipFile, KeyError, RuntimeError, ValueError, NotImplementedError, EOFError) as exc:
        return {"platten": [], "einstellungen": [], "modelle": [], "farben": [], "fehler": fehlertext(exc),
                "defekt": isinstance(exc, zipfile.BadZipFile)}
    return {"platten": [], "einstellungen": [], "modelle": [], "farben": []}


def image_type(data):
    if data[:8] == b"\x89PNG\r\n\x1a\n":
        return "image/png"
    if data[:3] == b"\xff\xd8\xff":
        return "image/jpeg"
    return None


def embedded_thumb(path):
    """Vorschaubild, das der Slicer oder das CAD-Programm schon mitgespeichert hat."""
    low = path.lower()
    try:
        if low.endswith((".3mf", ".fcstd", ".f3d", ".f3z")):
            with zipfile.ZipFile(path) as z:
                imgs = [i for i in z.infolist()
                        if i.filename.lower().endswith((".png", ".jpg", ".jpeg")) and 300 < i.file_size < 2e7]
                def rank(i):
                    n = i.filename.lower()
                    if n == "metadata/plate_1.png":
                        return 0
                    if re.match(r"metadata/plate_\d+\.png$", n):
                        return 1
                    if "thumbnail" in n:
                        return 2
                    return 3 if "preview" in n else 9
                imgs = sorted((i for i in imgs if rank(i) < 9), key=lambda i: (rank(i), -i.file_size))
                for i in imgs[:3]:
                    data = z.read(i)
                    if image_type(data):
                        return data
        elif low.endswith((".gcode", ".gco")):
            head, _ = read_ends(path)
            best = b""
            for block in re.findall(r"; thumbnail(?:_JPG)? begin [^\n]*\n(.*?); thumbnail(?:_JPG)? end", head, re.S):
                try:
                    data = base64.b64decode(re.sub(r"[;\s]", "", block))
                except ValueError:
                    continue
                if len(data) > len(best) and image_type(data):
                    best = data
            return best or None
    except (OSError, zipfile.BadZipFile, KeyError, RuntimeError, NotImplementedError, EOFError):
        pass
    return None


# ------------------------------------------------------------- Bibliothek
class Library:
    def __init__(self, store):
        self.store = store
        self.lock = threading.RLock()
        self.scan_lock = threading.Lock()
        self.scanning = False
        self.queue = []
        self.version = 1
        self.projects = []
        self.files = {}
        self.offline = []
        self.read_roots, self.stand = [], 0
        cached = store.load("index.json", {})
        if cached.get("v") == INDEX_FORMAT:
            projects = cached.get("projekte", [])
            self.read_roots = cached.get("gelesen") or sorted({p["bib"] for p in projects})
            self.stand = cached.get("stand", 0)
            self._install(projects, save=False)

    def _install(self, projects, save=True):
        roots = [norm(b) for b in self.store.config["bibliotheken"]]
        projects = [p for p in projects if norm(p["bib"]) in roots]
        files = {}
        for p in projects:
            for f in p["dateien"]:
                files[f["id"]] = f
        with self.lock:
            self.projects, self.files = projects, files
            self.version += 1
        if save:
            self.store.save("index.json", {"v": INDEX_FORMAT, "stand": self.stand, "gelesen": self.read_roots,
                                           "projekte": projects})

    def start(self):
        """Programmstart: aus dem Cache weiterarbeiten, nur nie gelesene Ordner einlesen."""
        roots = self.store.config["bibliotheken"]
        known = {norm(r) for r in self.read_roots}
        new = [r for r in roots if norm(r) not in known]
        if self.store.config["startsuche"]:
            self.start_scan(roots)
        elif new:
            self.start_scan(new)
        else:
            threading.Thread(target=self._resume, daemon=True).start()

    def _resume(self):
        self.offline = [r for r in list(self.store.config["bibliotheken"]) if not os.path.isdir(r)]
        with self.lock:
            self.version += 1
        self._read_print_data()                      # nur, was beim letzten Mal nicht fertig wurde

    def start_scan(self, roots):
        with self.lock:
            self.queue += [r for r in roots if r not in self.queue]
            if self.scanning or not self.queue:
                return
            self.scanning = True
        threading.Thread(target=self._scan_loop, daemon=True).start()

    def _scan_loop(self):
        while True:
            with self.lock:
                roots, self.queue = self.queue, []
            try:
                self.scan(roots)
            except Exception as exc:                 # Scan-Fehler duerfen den Server nicht beenden
                log("Fehler beim Einlesen:", exc)
            with self.lock:
                if not self.queue:
                    self.scanning = False
                    self.version += 1
                    return

    def scan(self, wanted):
        projects, offline, done = [], [], []
        wanted = {norm(r) for r in wanted}
        for root in list(self.store.config["bibliotheken"]):
            if not os.path.isdir(root):
                offline.append(root)                 # Netzlaufwerk weg: letzten Stand behalten
                with self.lock:
                    projects += [p for p in self.projects if norm(p["bib"]) == norm(root)]
                continue
            if norm(root) not in wanted:
                with self.lock:
                    projects += [p for p in self.projects if norm(p["bib"]) == norm(root)]
                continue
            projects += self._scan_root(root)
            done.append(root)
        # Ueberlappende Bibliotheken nicht doppelt zaehlen
        seen, unique = set(), []
        for p in projects:
            if p["id"] not in seen:
                seen.add(p["id"])
                unique.append(p)
        self.offline = offline
        with self.lock:
            self.read_roots = sorted(set(self.read_roots) | set(done))
            if done:
                self.stand = int(time.time())
        self._install(unique)
        self._read_print_data()

    def _scan_root(self, root):
        found = []
        data_dir = norm(str(self.store.dir))
        with self.lock:
            self.known = {p["id"]: p for p in self.projects}

        def list_dir(folder):
            files, dirs = [], []
            try:
                with os.scandir(folder) as it:
                    for e in it:
                        try:
                            if e.name.startswith((".", "~$", "._")):
                                continue
                            if e.is_dir(follow_symlinks=False):
                                if e.name.lower() not in SKIP_DIRS and norm(e.path) != data_dir and not is_junction(e):
                                    dirs.append(e)
                                continue
                            kind = kind_of(e.name)
                            is_url = e.name.lower().endswith(".url")
                            if kind or is_url:
                                st = e.stat()
                                files.append({"id": sha(norm(e.path)), "name": e.name, "pfad": e.path,
                                              "art": kind or "url", "groesse": st.st_size, "zeit": int(st.st_mtime)})
                        except OSError:
                            continue
            except OSError:
                pass
            files.sort(key=lambda f: f["name"].lower())
            dirs.sort(key=lambda d: d.name.lower())
            return files, [d.path for d in dirs]

        def collect(folder, depth=0):
            """Dateien aus files/, images/ usw. zum Projekt darueber holen."""
            files, dirs = list_dir(folder)
            rest = []
            for d in dirs:
                if os.path.basename(d).lower() in SUBPARTS and depth < 3:
                    f2, r2 = collect(d, depth + 1)
                    files += f2
                    rest += r2
                else:
                    rest.append(d)
            return files, rest

        def visit(folder, top):
            if top:
                files, dirs = list_dir(folder)
                groups = {}
                for f in files:                      # lose Dateien: gleicher Name = ein Projekt
                    stem = re.sub(r"(\.gcode)?\.[^.]+$", "", f["name"], flags=re.I)
                    groups.setdefault(stem.lower(), (stem, []))[1].append(f)
                for stem, fs in groups.values():
                    if any(f["art"] in MODEL_KINDS for f in fs):
                        found.append(self._project(root, os.path.join(folder, stem), stem, fs, folder, True))
            else:
                files, dirs = collect(folder)
                if any(f["art"] in MODEL_KINDS for f in files):
                    found.append(self._project(root, folder, os.path.basename(folder), files, folder))
            for d in dirs:                           # Sammelordner wie "STL" direkt in der Bibliothek
                visit(d, top and os.path.basename(d).lower() in SUBPARTS)

        def everything(folder):
            files, dirs = list_dir(folder)
            for d in dirs:
                files += everything(d)
            return files

        if os.path.isfile(os.path.join(root, MARKER)):   # selbst angelegtes Archiv: Thema/Projekt/...
            for theme in list_dir(root)[1]:
                if os.path.basename(theme).lower() == IMPORT.lower():
                    continue
                loose, folders = list_dir(theme)
                for f in loose:
                    if f["art"] in MODEL_KINDS:
                        stem = stem_of(f["name"])
                        found.append(self._project(root, os.path.join(theme, stem), stem, [f], theme, True))
                for d in folders:
                    files = everything(d)
                    if any(f["art"] != "url" for f in files):
                        found.append(self._project(root, d, os.path.basename(d), files, d))
            return found
        visit(root, True)
        return found

    def _project(self, root, key, name, files, folder, loose=False):
        desc, link = "", ""
        pid = sha(norm(key) + ("|lose" if loose else ""))
        sig = sha("|".join("%s%s%s" % (f["id"], f["zeit"], f["groesse"]) for f in files if f["art"] in ("text", "url")))
        old = self.known.get(pid)
        if old and old.get("sig") == sig:            # Texte unveraendert: nicht erneut oeffnen
            return self._entry(root, key, name, files, folder, pid, sig, old["text"], old["link"])
        texts = [f for f in files if f["art"] == "text" and f["groesse"] < 300000
                 and not re.search(r"licen[sc]e|lizenz|^_Weitere Teile", f["name"], re.I)]
        texts.sort(key=lambda f: (not re.search(r"readme|beschreibung|description|info", f["name"], re.I),
                                  not f["name"].lower().endswith(".md")))
        for f in texts[:3] + [f for f in files if f["art"] == "url"][:3]:
            try:
                raw = Path(f["pfad"]).read_bytes()
            except OSError:
                continue
            try:
                txt = raw.decode("utf-8-sig")
            except UnicodeDecodeError:
                txt = raw.decode("cp1252", "replace")
            if not desc and f["art"] == "text":
                desc = txt.strip()[:8000]
            m = LINK_RE.search(txt)
            if m and not link:
                link = m.group(0)
        return self._entry(root, key, name, files, folder, pid, sig, desc, link)

    @staticmethod
    def _entry(root, key, name, files, folder, pid, sig, desc, link):
        files = [f for f in files if f["art"] != "url"]
        rel = os.path.relpath(key, root)
        parent = os.path.dirname(rel)
        return {"id": pid, "sig": sig, "name": name, "bib": root, "ordner": folder,
                "gruppe": parent.replace("\\", "/"), "text": desc, "link": link,
                "zeit": max(f["zeit"] for f in files), "dateien": files}

    def info(self, f):
        key = "%s|%s|%s" % (f["id"], f["zeit"], f["groesse"])
        with self.lock:
            hit = self.store.info.get(key)
        if hit is None:
            hit = file_info(f["pfad"])
            if "fehler" not in hit or hit.get("defekt"):
                with self.lock:
                    self.store.info[key] = hit
        return hit

    def _read_print_data(self):
        """Druckzeit und Gewicht im Hintergrund nachladen."""
        with self.lock:
            offline = [norm(o) for o in self.offline]
            todo = [f for p in self.projects for f in p["dateien"] if f["art"] in ("3mf", "gcode")]
            away = {f["id"] for p in self.projects if norm(p["bib"]) in offline for f in p["dateien"]}
            valid = {"%s|%s|%s" % (f["id"], f["zeit"], f["groesse"]) for f in todo}
            before = set(self.store.info)
            for k in before - valid:
                del self.store.info[k]
        last = saved = time.time()
        for f in todo:
            if f["id"] in away:
                continue
            self.info(f)
            if time.time() - last > 3:
                last = time.time()
                with self.lock:
                    self.version += 1
                    part = dict(self.store.info) if last - saved > 20 else None
                if part:                             # Zwischenstand, falls das Fenster geschlossen wird
                    saved = last
                    self.store.save("druckdaten.json", part)
        with self.lock:
            snapshot = dict(self.store.info)
            self.version += 1
        if set(snapshot) != before:
            self.store.save("druckdaten.json", snapshot)

    def snapshot(self):
        with self.lock:
            out = []
            for p in self.projects:
                q = dict(p)
                q.pop("sig", None)
                q["dateien"] = []
                for f in p["dateien"]:
                    g = {k: f[k] for k in ("id", "name", "art", "groesse", "zeit")}
                    inf = self.store.info.get("%s|%s|%s" % (f["id"], f["zeit"], f["groesse"]))
                    if inf and inf.get("platten"):
                        g["druckzeit"] = sum(pl.get("zeit", 0) for pl in inf["platten"])
                        g["g"] = round(sum(pl.get("g", 0) for pl in inf["platten"]), 1)
                    if inf:
                        q["link"] = q["link"] or inf.get("link", "")
                        q["text"] = q["text"] or inf.get("beschreibung", "")
                    q["dateien"].append(g)
                q["meta"] = self.store.meta.get(p["id"], {})
                out.append(q)
            return {"version": self.version, "scan": self.scanning, "projekte": out, "offline": self.offline,
                    "stand": self.stand,
                    "bibliotheken": self.store.config["bibliotheken"]}

    def thumb_path(self, f):
        return self.store.thumbs / ("%s-%s-%s.img" % (f["id"], f["zeit"], f["groesse"]))


# ------------------------------------------------------------- Archiv aufbauen
MARKER = ".druckarchiv.json"
IMPORT = "_Import"
MODEL_EXT = {e for k in MODEL_KINDS for e in KINDS[k]} | {
    ".amf", ".ply", ".x_t", ".sat", ".123dx", ".123d", ".tcw", ".tcp", ".ctb", ".cbddlp", ".lys", ".photon",
    ".chitubox", ".factory", ".gx", ".x3g", ".makerbot", ".catpart", ".prt"}
# Was neben den 3D-Dateien ins Projekt gehoert. Alles andere (Programme, Videos ...) bleibt draussen.
COMPANION = KINDS["bild"] | KINDS["pdf"] | KINDS["text"] | {
    ".heic", ".tif", ".tiff", ".rtf", ".doc", ".docx", ".odt", ".url", ".mtl", ".ini", ".cfg", ".config", ".ino",
    ".curaprofile", ".fff", ".bbscfg", ".bbsflmt", ".orca_printer", ".orca_filament", ".fcstd1", ".blend1", ".eps", ".ai"}
SOFTWARE_EXT = (".dll", ".sys", ".pak", ".asar", ".sln", ".vcxproj", ".csproj", ".uproject", ".unitypackage", ".cab", ".pyd")
SOFTWARE_FILES = {"package.json", "cmakelists.txt", "pom.xml", "build.gradle", "autorun.inf"}
JUNK = {"thumbs.db", "desktop.ini", ".ds_store", "ehthumbs.db"}
UNSORTED, REST = "Unsortiert", "Sonstiges"
# Themen: erst eigene Ordnernamen (Alias), dann Stichwoerter in Projekt-, Ordner- und Dateinamen
THEMES = [
    ("3D-Drucker", "3ddrucker drucker printer druckerteile",
     "drucker printer spool spule filament extruder nozzle duese hotend ender3 ender prusa bambu ams anycubic creality "
     "benchy calibration kalibrier kalibration retraction towertest temptower printbed druckbett heatbed fanduct "
     "cablechain kabelkette zaxis xaxis yaxis bltouch bowden octoprint octopi poop purge scraper cr10 mk3 mk3s mk4 p1s x1c"),
    ("Elektronik", "elektronik electronics smarthome elektro arduino",
     "elektronik electronic esp8266 esp32 esp8285 esp wemos nodemcu arduino raspberry raspi raspy rpi pi3 pi4 pi5 zero2 sonoff "
     "shelly tasmota sensor platine pcb relais relay steckdose socket antenne antenna 18650 battery batterie akku "
     "netzteil powersupply led oled lcd display multimeter loetkolben loet solder stecker connector dupont hutschiene dinrail "
     "smarthome homeassistant thermostat rfid flipper router poe webcam kamera camera"),
    ("Modellbau", "modellbau rc flugmodell drohnen eisenbahn",
     "modellbau rc drone drohne quadcopter quad fpv flugzeug plane airplane aircraft propeller servo cockpit joystick "
     "throttle flightsim rudder glider segelflug wing helikopter helicopter boot boat schiff eisenbahn railway locomotive "
     "lokomotive h0 spur diorama rocket rakete"),
    ("Fahrzeuge", "auto kfz fahrzeuge fahrrad motorrad bike car",
     "auto car kfz mercedes bmw audi vw volkswagen skoda opel ford toyota tesla fahrrad bicycle bike ebike motorrad "
     "motorcycle scooter roller lenker handlebar reifen tire felge kofferraum dashboard armaturen anhaenger trailer "
     "kennzeichen cupholder"),
    ("Werkstatt", "werkstatt werkzeug tools workshop garage",
     "werkstatt werkzeug tool workshop schraub screw screwdriver bohr drill wrench schluesselhalter clamp zwinge klemme jig "
     "lehre saege saw werkbank workbench gridfinity bithalter bits milwaukee bosch makita parkside dewalt festool "
     "schleif sanding zange plier hammer mutter gewinde thread zahnrad gear bearing lager scharnier hinge pegboard "
     "lochwand french cleat vise schraubstock caliper messschieber dremel fraese drehknopf knob adapter"),
    ("Garten", "garten outdoor garden camping",
     "garten garden plant pflanz planter blumentopf blumen topf bewaesser watering irrigation schlauch hose vogel bird "
     "gardena rasen camping zelt tent grill bbq gewaechshaus greenhouse outdoor sonnenschirm pool"),
    ("Haushalt", "haushalt kueche bad wohnung household kitchen",
     "haushalt kueche kitchen bad bathroom dusche shower haken hook seife soap zahnbuerste toothbrush kaffee coffee tasse "
     "cup flasche bottle dose beutel bag muell trash vorhang curtain tuer door fenster window schrank cabinet regal shelf "
     "schublade drawer buegel hanger toilet klopapier schwamm sponge spuel gewuerz spice waesche laundry clip box "
     "organizer behaelter container wandhalter wallmount key schluessel moebel furniture tischbein"),
    ("Büro", "buero office computer pc schreibtisch",
     "buero office handy phone iphone smartphone tablet ipad laptop notebook monitor desk schreibtisch kabel cable "
     "headphone kopfhoerer headset stift pencil pen usb keyboard tastatur maus mouse visitenkarte businesscard hdd ssd "
     "festplatte raspberrypicase buch book buchstuetze staender stand sdcard"),
    ("Spielzeug", "spielzeug spiele figuren toys games kinder",
     "spielzeug toy figur figure figurine dragon drache articulated flexi puzzle game spiel wuerfel dice lego duplo puppe "
     "miniature miniatur cosplay maske mask helmet helm schwert sword fidget spinner octopus dino dinosaur robot roboter "
     "marble murmel brio schach chess kinder kids katze cat hund dog einhorn unicorn"),
    ("Deko", "deko dekoration geschenke decoration weihnachten",
     "deko decor vase lampe lamp lampenschirm lampshade windlicht teelicht tealight weihnacht christmas xmas advent ostern "
     "easter osterhase halloween kuerbis pumpkin ornament stern star kerze candle lithophan lithophane skulptur sculpture "
     "statue schild sign keychain schluesselanhaenger anhaenger bilderrahmen frame herz heart geschenk gift hochzeit "
     "wedding name logo wappen buste bust blume flower"),
]
GENERIC = {re.sub(r"[^a-z0-9]", "", g) for g in SUBPARTS} | set(
    "3ddruck 3d 3dprint 3dprints 3dprinting 3ddrucke 3ddrucken 3ddateien 3dfiles 3dmodelle 3dmodels downloads download neu "
    "new neuerordner diverse diverses misc sonstiges temp tmp alt old archiv archive backup sicherung drucke prints "
    "modelle models thingiverse printables makerworld cults stldateien stlfiles meinedrucke fertig gedruckt todo desktop "
    "druckdateien dateien eigene unsortiert zip zips entpackt ungedruckt gcodes projekte projects slicer export".split())
PARTS = set("links rechts oben unten vorne hinten left right top bottom front back upper lower deckel lid cover base basis "
            "boden body koerper unterteil oberteil teil teile part parts seite side inner outer innen aussen haelfte half "
            "halter mount gehaeuse case griff handle plate platte".split())
NOISE = re.compile(r"^(v\d+\w?|\d{1,2}|\d+d|\d+h(\d+m)?|\d+m|pla|petg|abs|asa|tpu|pc|final|fix|fixed|repaired|repariert|neu|new|alt|"
                   r"old|kopie|copy|export|exported|merged|mk[234]s?|mini|ender\d*|cr10s?|p1[sp]|x1c?|a1|nozzle|remix|rev\w?|"
                   r"version|test|supports?|support|nosupport)$")


def fold(text):
    text = text.lower()
    for a, b in (("ä", "ae"), ("ö", "oe"), ("ü", "ue"), ("ß", "ss"), ("a\u0308", "ae"), ("o\u0308", "oe"), ("u\u0308", "ue")):
        text = text.replace(a, b)
    return text


def tokens(text):
    text = re.sub(r"([a-zäöüß0-9])([A-ZÄÖÜ][a-zäöüß])", r"\1 \2", text)
    return re.findall(r"[a-z0-9]+", fold(text))


def is_generic(name):
    return re.sub(r"[^a-z0-9]", "", fold(name)) in GENERIC


def stem_of(name):
    return re.sub(r"(\.gcode|\.curaproject)?\.[^.]+$", "", name, flags=re.I)


def group_key(stem):
    """Varianten und Teile desselben Modells auf einen Nenner bringen (halter_v2, halter_oben ...)."""
    toks = tokens(re.sub(r"\d+[.,]\d+ ?mm", " ", stem))
    core = toks[:1] + [t for t in toks[1:] if not NOISE.match(t)]
    while len(core) > 1 and core[-1] in PARTS:
        core.pop()
    return " ".join(core) or fold(stem)


def clean_name(name):
    name = urllib.parse.unquote(name)
    name = re.sub(r"[_ ]-[_ ]\d{4,9}$", "", name)                    # Thingiverse-Nummer
    name = re.sub(r"[-_ ]?model[-_ ]files$", "", name, flags=re.I)   # Printables
    name = re.sub(r"\s*(\(\d+\)|- ?(Kopie|Copy)( \(\d+\))?)$", "", name, flags=re.I)
    name = re.sub(r"[_ ]\d+[.,]\d+ ?mm.*$", "", name) or name        # Slicer-Anhang: _0.2mm_PLA_MK3S_1h20m
    name = re.sub(r"[_+]+", " ", name)
    if " " not in name.strip() and name.count("-") > 1:
        name = name.replace("-", " ")
    name = re.sub(r"\s+", " ", name).strip(" -.")
    return name[:1].upper() + name[1:]


def safe_name(name, limit=70):
    name = re.sub(r'[<>:"/\\|?*\x00-\x1f]', " ", name)
    name = re.sub(r"\s+", " ", name).strip(" .")
    if re.match(r"^(con|prn|aux|nul|com\d|lpt\d)(\.|$)", name, re.I):
        name = "_" + name
    return name[:limit].rstrip(" .") or "Ohne Namen"


def safe_file(name, limit=120):
    stem, ext = os.path.splitext(name)
    if stem.lower().endswith(".gcode"):
        stem, ext = stem[:-6], stem[-6:] + ext
    stem = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "_", stem).strip(" ") or "Datei"
    if re.match(r"^(con|prn|aux|nul|com\d|lpt\d)$", stem, re.I):
        stem = "_" + stem
    ext = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "_", ext).rstrip(" .")
    return stem[:max(8, limit - len(ext))] + ext


def longpath(path):
    """Windows: Pfade ueber 260 Zeichen erreichbar machen."""
    if not WINDOWS or len(path) < 240 or path.startswith("\\\\?\\"):
        return path
    path = os.path.abspath(path)
    return "\\\\?\\UNC\\" + path[2:] if path.startswith("\\\\") else "\\\\?\\" + path


def is_junction(entry):
    """Verknuepfte Ordner (Windows-Junctions) nicht betreten, sonst drohen Schleifen."""
    if not WINDOWS:
        return False
    try:
        return getattr(entry.stat(follow_symlinks=False), "st_reparse_tag", 0) == 0xA0000003
    except OSError:
        return False


def is_model(name):
    return os.path.splitext(name.lower())[1] in MODEL_EXT


KEYWORDS = [(n, set(a.split()), [w for w in k.split()]) for n, a, k in THEMES]


WEAK = set("clip box hook haken adapter stand staender tool frame name knob key organizer container mount zange led".split())
NO_PREFIX = set("auto star sign ford boot name hund door hose bits".split())


def guess_theme(name, folders, files, text):
    score = {}
    for n, alias, _ in KEYWORDS:
        for f in folders:
            if re.sub(r"[^a-z0-9]", "", fold(f)) in alias:
                score[n] = score.get(n, 0) + 8
    areas = [(4, set(tokens(name))), (2, {t for f in folders for t in tokens(f)}),
             (1.5, {t for f in files[:40] for t in tokens(stem_of(f))}), (.6, set(tokens(text[:700])))]
    for weight, toks in areas:
        joined = " ".join(toks)
        for n, _, words in KEYWORDS:
            for w in words:
                if w in toks:
                    score[n] = score.get(n, 0) + weight * (.6 if w in WEAK else 1)
                elif weight >= 1.5 and (len(w) >= 5 and w in joined       # Lampenhalter, Handyhalterung
                                        or len(w) == 4 and w not in NO_PREFIX and " " + w in " " + joined):
                    score[n] = score.get(n, 0) + weight * .8
    if not score:
        return UNSORTED
    best = max(score.values())
    return next(n for n, _, _ in KEYWORDS if score.get(n) == best) if best >= 1.5 else UNSORTED


def is_software(names):
    low = [n.lower() for n in names]
    return any(n.endswith(SOFTWARE_EXT) or n in SOFTWARE_FILES for n in low)


def looks_like_obj(head):
    """.obj ist auch die Endung von Compiler-Zwischendateien; echte 3D-Modelle sind Text mit v-Zeilen."""
    return b"\0" not in head and re.search(rb"(^|\n)\s*(v|vn|vt|o|g|mtllib|#)\s", head) is not None


def model_file(f):
    return not f.get("n3") and is_model(f["n"])


def companion(name):
    return os.path.splitext(name.lower())[1] in COMPANION


class Stop(Exception):
    pass


class Archivist:
    """Baut aus allen verbundenen Ordnern ein neues, sortiertes Archiv. Quellen werden nur gelesen."""

    everything = False
    choice_file, plan_file, hash_file = "archiv.json", "archivplan.json", "hashes.json"
    other = None

    def __init__(self, store, lib):
        self.store, self.lib = store, lib
        self.lock = threading.RLock()
        self.choice = store.load(self.choice_file, {})
        for k, v in (("ziel", ""), ("rest", False), ("projekt", {}), ("ordner", {})):
            self.choice.setdefault(k, v)
        if self.choice.get("v") != 2:                            # bis 1.2 war "alles mitnehmen" voreingestellt
            self.choice.update(v=2, rest=False)
        self.hashes = None
        self.tree = None
        self.projects, self.dups, self.junk, self.zips, self.left, self.stock = [], [], [], [], [], []
        self.state = {"phase": "leer", "text": "", "fertig": 0, "gesamt": 0}
        self.result = None
        self.cancel = self.finishing = False
        self.version = 0
        self.open_zips = {}
        self.guesses = {}

    # --- Zustand
    def set_state(self, **kw):
        with self.lock:
            self.state = dict(self.state, **kw)

    def ensure_loaded(self):
        with self.lock:
            if self.hashes is None:
                self.hashes = self.store.load(self.hash_file, {})
            if self.tree is None:
                saved = self.store.load(self.plan_file, {}) if self.plan_file else {}
                self.tree = saved if saved.get("wurzeln") and saved.get("v") == 2 else {}
                if self.tree:
                    try:
                        self.build()
                        self.state["phase"] = "bereit"
                    except Exception as exc:
                        log("Gespeicherter Plan nicht lesbar:", exc)
                        self.tree = {}

    def save_choice(self):
        self.store.save(self.choice_file, self.choice)

    def run(self, fn, phase):
        with self.lock:
            if any(x and x.state["phase"] in ("analyse", "kopieren") for x in (self, self.other)):
                raise ApiError("Es läuft bereits ein Vorgang.")
            self.cancel = self.finishing = False
            self.state = {"phase": phase, "text": "Wird vorbereitet", "fertig": 0, "gesamt": 0, "fehler": ""}

        def work():
            try:
                fn()
            except Stop:
                self.set_state(phase="bereit" if self.projects else "leer", text="Abgebrochen", fehler="")
            except Exception as exc:
                log("Fehler im Archiv:", repr(exc))
                self.set_state(phase="bereit" if self.projects else "leer",
                               fehler=str(exc) if isinstance(exc, ApiError) else "Fehler: %s" % exc)
        threading.Thread(target=work, daemon=True).start()

    def stop(self):
        if not self.finishing:                                   # der kurze Abgleich am Ende laeuft immer durch
            self.cancel = True

    # --- Ziel
    def set_target(self, path):
        path = os.path.normpath(os.path.abspath(os.path.expanduser(path)))
        if not os.path.isdir(path):
            parent = os.path.dirname(path)
            if not os.path.isdir(parent):
                raise ApiError("Ordner nicht gefunden: " + parent)
        elif not os.path.isfile(os.path.join(path, MARKER)) and os.listdir(path):
            path = os.path.join(path, "3D-Druckarchiv")
            if os.path.isdir(path) and os.listdir(path) and not os.path.isfile(os.path.join(path, MARKER)):
                raise ApiError("%s enthält schon andere Dateien. Bitte einen leeren Ordner wählen." % path)
        self.check_target(path)
        with self.lock:
            if self.state["phase"] in ("analyse", "kopieren"):
                raise ApiError("Es läuft bereits ein Vorgang.")
            changed = norm(path) != norm(self.choice["ziel"] or ".")
            self.choice["ziel"] = path
            self.save_choice()
            if changed:
                self.projects, self.tree = [], {}
                self.set_state(phase="leer", text="", fehler="")
        return path

    def sources(self):
        t = norm(self.choice["ziel"]) if self.choice["ziel"] else None
        return [b for b in self.store.config["bibliotheken"] if norm(b) != t]

    def check_target(self, path):
        t = norm(path)
        for b in self.store.config["bibliotheken"]:
            s = norm(b)
            if s == t and os.path.isfile(os.path.join(path, MARKER)):
                continue
            if s == t or (t + os.sep).startswith(s.rstrip(os.sep) + os.sep):
                raise ApiError("Das Ziel liegt in deinem Quellordner %s. Bitte einen Ordner außerhalb wählen." % b)
            if (s + os.sep).startswith(t.rstrip(os.sep) + os.sep):
                raise ApiError("Im Ziel liegt dein Quellordner %s. Bitte einen anderen Ordner wählen." % b)

    # --- Analyse
    def analyse(self):
        if not self.choice["ziel"]:
            raise ApiError("Bitte zuerst einen Zielordner wählen.")
        self.check_target(self.choice["ziel"])
        sources = self.sources()
        if not sources:
            raise ApiError("Es sind keine Quellordner verbunden.")
        self.ensure_loaded()
        self.set_state(phase="analyse", text="Ordner werden gelesen", fertig=0, gesamt=0, fehler="")
        self.count, self.seen = 0, set()
        roots, offline = [], []
        for b in sources:
            if os.path.isdir(b):
                node = self.walk(b, b)
                if node:
                    roots.append(node)
            else:
                offline.append(b)
        if not roots:
            raise ApiError("Keiner der Quellordner ist erreichbar.")
        stock = None
        if os.path.isfile(os.path.join(self.choice["ziel"], MARKER)):
            stock = self.walk_stock()
        tree = {"v": 2, "wurzeln": roots, "bestand": stock, "offline": offline, "quellen": sources, "zeit": int(time.time())}
        self.hash_same_size(tree)
        with self.lock:
            self.tree = tree
            self.build()
            if self.plan_file or not self.finishing:             # Import: erst fertig, wenn alles aufgeraeumt ist
                self.set_state(phase="bereit", text="")
        if self.plan_file:
            self.store.save(self.plan_file, tree)

    def walk_stock(self):
        node = self.walk(self.choice["ziel"], self.choice["ziel"], zips=False)
        if node:                                                 # der Import ist kein Archivbestand
            node["d"] = [d for d in node["d"] if d["n"].lower() != IMPORT.lower()]
        return node

    def walk(self, folder, name, zips=True):
        if self.cancel:
            raise Stop()
        key = norm(folder)
        if key in self.seen or key == norm(str(self.store.dir)):
            return None
        self.seen.add(key)
        node = {"p": folder, "n": os.path.basename(folder) or folder, "f": [], "d": []}
        try:
            entries = sorted(os.scandir(longpath(folder)), key=lambda e: e.name.lower())
        except OSError as exc:
            node["fehler"] = str(exc)
            return node
        for e in entries:
            path = os.path.join(folder, e.name)
            try:
                if e.is_dir(follow_symlinks=False):
                    if e.name.lower() in SKIP_DIRS or e.name.startswith(".") or is_junction(e):
                        continue
                    child = self.walk(path, e.name, zips)
                    if child and (child["f"] or child["d"] or child.get("fehler")):
                        node["d"].append(child)
                    continue
                if not e.is_file(follow_symlinks=False) or e.name == MARKER:
                    continue
                st = e.stat()
            except OSError:
                continue
            f = {"p": path, "n": e.name, "s": st.st_size, "t": int(st.st_mtime)}
            low = e.name.lower()
            if low in JUNK or low.startswith(("~$", "._")) or low.endswith((".tmp", ".teil", ".crdownload", ".part")):
                f["x"] = 1
            elif low.endswith(".zip") and zips:
                self.read_zip(f)
            elif low.endswith(".obj"):
                try:
                    with open(longpath(path), "rb") as fh:
                        if not looks_like_obj(fh.read(4096)):
                            f["n3"] = 1
                except OSError:
                    pass
            node["f"].append(f)
            self.count += 1
            if self.count % 50 == 0:
                self.set_state(fertig=self.count)
        return node

    @staticmethod
    def read_zip(f):
        """Inhalt einer ZIP-Datei auflisten; f["z"] nur, wenn sie 3D-Dateien enthaelt und entpackt werden kann."""
        try:
            with zipfile.ZipFile(longpath(f["p"])) as z:
                members, total, models, locked = [], 0, 0, False
                for i in z.infolist():
                    name = i.filename
                    if not i.flag_bits & 0x800:
                        try:                         # ZIP vom Mac: UTF-8 ohne Kennzeichnung
                            name = name.encode("cp437").decode("utf-8")
                        except (UnicodeEncodeError, UnicodeDecodeError):
                            pass
                    parts = [p for p in re.split(r"[\\/]+", name) if p not in ("", ".", "..")]
                    if i.is_dir() or not parts or "__MACOSX" in parts or parts[-1].startswith(".") \
                            or parts[-1].lower() in JUNK:
                        continue
                    models += is_model(parts[-1])
                    if i.flag_bits & 1:
                        locked = True
                        continue
                    total += i.file_size
                    try:
                        t = int(time.mktime(i.date_time + (0, 0, -1)))
                    except (ValueError, OverflowError):
                        t = f["t"]
                    members.append({"i": i.filename, "r": "/".join(parts), "s": i.file_size, "t": t})
                if not models or is_software(m["r"].split("/")[-1] for m in members):
                    return
                if locked:
                    f["zf"], f["z3"] = "ist mit Passwort geschützt", "passwort"
                    return
                objs = [m for m in members if is_model(m["r"])]
                if all(m["r"].lower().endswith(".obj") for m in objs):
                    heads = []
                    for m in objs[:3]:
                        with z.open(m["i"]) as fh:
                            heads.append(looks_like_obj(fh.read(4096)))
                    if not any(heads):
                        return
                if len(members) > 1500 or total > 20e9 or total > max(f["s"], 1) * 300 + 2e8:
                    f["zf"], f["z3"] = "ist sehr umfangreich", "gross"
                    return
                tops = {m["r"].split("/")[0] for m in members}
                if len(tops) == 1 and all("/" in m["r"] for m in members):    # eine Huelle drumherum weglassen
                    for m in members:
                        m["r"] = m["r"].split("/", 1)[1]
                f["z"] = members
                readme = next((m for m in members if re.match(r"readme.*\.(txt|md)$", m["r"].split("/")[-1], re.I)), None)
                if readme:
                    with z.open(readme["i"]) as fh:
                        f["zt"] = fh.read(1500).decode("utf-8", "replace")
        except (OSError, zipfile.BadZipFile, RuntimeError, NotImplementedError, EOFError, ValueError):
            f["zf"] = "ist beschädigt"

    def every_file(self, node):
        for f in node["f"]:
            if f.get("x"):
                continue
            if "z" in f:
                for m in f["z"]:
                    yield f, m
            else:
                yield f, None
        for d in node["d"]:
            yield from self.every_file(d)

    @staticmethod
    def hkey(f, m=None):
        return "%s|%s|%s%s" % (sha(norm(f["p"])), f["t"], f["s"], "|" + m["i"] if m else "")

    def hash_same_size(self, tree):
        """Nur Dateien gleicher Groesse lesen: erst den Anfang, bei Gleichstand ganz."""
        sizes, mine = {}, set()
        nodes = tree["wurzeln"] + ([tree["bestand"]] if tree["bestand"] else [])
        for n in nodes:
            for f, m in self.every_file(n):
                s, name = (m or f)["s"], m["r"] if m else f["n"]
                if s and (self.everything or self.choice["rest"] or n is tree["bestand"] or "z3" in f or is_model(name) or companion(name)):
                    sizes.setdefault(s, []).append((f, m))
                    if n is not tree["bestand"]:
                        mine.add(s)
        groups = [g for s, g in sizes.items() if len(g) > 1 and s in mine]
        total = sum(len(g) for g in groups)
        self.set_state(text="Doppelte werden gesucht", fertig=0, gesamt=total)
        used, done, saved = {}, 0, time.time()
        try:
            self._hash_groups(groups, used, done, saved)
        finally:
            self.close_zips()
        self.hashes = used
        self.store.save(self.hash_file, used)

    def _hash_groups(self, groups, used, done, saved):
        for g in groups:
            heads = {}
            for f, m in g:
                if self.cancel:
                    raise Stop()
                k = self.hkey(f, m)
                h = self.hashes.get(k) or [self.digest(f, m, 65536), None]
                used[k] = h
                if h[0]:
                    heads.setdefault(h[0], []).append((k, f, m))
                done += 1
                self.set_state(fertig=done)
            for same in heads.values():
                if len(same) < 2:
                    continue
                for k, f, m in same:
                    if self.cancel:
                        raise Stop()
                    if not used[k][1]:
                        used[k][1] = used[k][0] if (m or f)["s"] <= 65536 else self.digest(f, m)
            if time.time() - saved > 30:
                saved = time.time()
                self.store.save(self.hash_file, dict(self.hashes, **used))

    def zip_of(self, path):
        z = self.open_zips.pop(path, None) or zipfile.ZipFile(longpath(path))
        self.open_zips[path] = z
        while len(self.open_zips) > 12:
            self.open_zips.pop(next(iter(self.open_zips))).close()
        return z

    def close_zips(self):
        while self.open_zips:
            self.open_zips.popitem()[1].close()

    def digest(self, f, m, limit=None):
        h = hashlib.sha256()
        try:
            if m:
                with self.zip_of(f["p"]).open(m["i"]) as fh:
                    return self._feed(h, fh, limit)
            with open(longpath(f["p"]), "rb") as fh:
                return self._feed(h, fh, limit)
        except (OSError, zipfile.BadZipFile, RuntimeError, NotImplementedError, EOFError, KeyError, ValueError):
            return None

    @staticmethod
    def _feed(h, fh, limit):
        if limit:
            h.update(fh.read(limit))
        else:
            for chunk in iter(lambda: fh.read(1 << 20), b""):
                h.update(chunk)
        return h.hexdigest()

    # --- Projekte erkennen
    def build(self):
        self.out, self.junk, self.zips, self.left = [], [], [], []
        texts = {}
        with self.lib.lock:
            for p in self.lib.projects:
                texts[norm(p["ordner"])] = (texts.get(norm(p["ordner"]), "") + " " + p["text"][:700])[:1400]
        for root in self.tree["wurzeln"]:
            self.visit(root, [], True)
        projects = self.out
        for p in projects:
            own = self.choice["projekt"].get(p["key"], {})
            p["name"] = own.get("name") or p["name"]
            p["auto"] = "thema" not in own
            if p["art"] == "rest":
                p["thema"] = own.get("thema") or REST
            else:
                text = p.get("text") or ("" if p["art"] == "lose" else texts.get(norm(p["quelle"]), ""))
                memo = (p["key"], p["name"], len(p["dateien"]), text)
                if memo not in self.guesses:
                    self.guesses[memo] = guess_theme(p["name"], p["pfad"],
                                                     [f["rel"].split("/")[-1] for f in p["dateien"][:40]], text)
                p["thema"] = own.get("thema") or self.guesses[memo]
            p["aus"] = bool(own.get("aus", p["art"] in ("programm", "zipgross")))
            if not self.choice["rest"]:                          # nur 3D-Dateien und was dazugehoert
                bad = p["dateien"] if p["art"] == "rest" else [f for f in p["dateien"] if not f["k"]]
                self.left += bad
                skip = {id(f) for f in bad}
                p["dateien"] = [f for f in p["dateien"] if id(f) not in skip]
        projects = [p for p in projects if p["dateien"]]
        self.dedupe(projects)
        self.place(projects)
        projects.sort(key=lambda p: (p["thema"].lower(), p["name"].lower()))
        self.projects = projects
        self.version += 1

    def has_model(self, node):
        if "m" not in node:
            node["m"] = any(model_file(f) or "z" in f or "z3" in f for f in node["f"] if not f.get("x")) \
                or any([self.has_model(d) for d in node["d"]])
        return node["m"]

    def files_of(self, node, rel="", foreign=False):
        """Kompletter Unterbaum eines Projekts, ZIPs entpackt."""
        for f in node["f"]:
            if f.get("x"):
                self.junk.append(f["p"])
            elif "z" in f:
                self.zips.append(f["p"])
                for m in f["z"]:
                    yield self.item(f, rel + clean_name(stem_of(f["n"])) + "/" + m["r"], m, foreign)
            else:
                yield self.item(f, rel + f["n"], None, foreign)
        for d in node["d"]:
            # Programme und grosse Ordner ohne ein einziges Modell gehoeren nicht zum Projekt
            other = foreign or self.software(d) or (not self.has_model(d) and d["n"].lower() not in SUBPARTS
                                                    and sum(1 for _ in self.every_file(d)) > 40)
            yield from self.files_of(d, rel + d["n"] + "/", other)

    @staticmethod
    def software(node):
        return not is_generic(node["n"]) and is_software(f["n"] for f in node["f"])

    def item(self, f, rel, m=None, foreign=False):
        h = self.hashes.get(self.hkey(f, m))
        src = m or f
        return {"q": f["p"], "z": m["i"] if m else None, "rel": rel, "s": src["s"], "t": src["t"],
                "h": h[1] if h else None, "m": is_model(rel) and not f.get("n3"),
                "qs": f["s"], "qt": f["t"],
                "k": self.everything or not foreign and (is_model(rel) and not f.get("n3") or companion(rel) or "z3" in f),
                "zf": f.get("zf", "")}

    def add(self, key, name, art, folder, path, files, text="", split=False, merge=""):
        files = list(files)
        if files:
            if art != "rest" and (is_generic(name) or re.match(r"^[\d\W]*$", name)) and path and not is_generic(path[-1]):
                name = path[-1] + " " + name
            self.out.append({"key": sha(key), "name": safe_name(clean_name(name) or name), "roh": name, "art": art,
                             "quelle": folder, "pfad": path, "dateien": files, "text": text,
                             "teilbar": split, "ordner": merge})

    def visit(self, node, path, root=False):
        folder, nkey = node["p"], norm(node["p"])
        mode = self.choice["ordner"].get(nkey)
        files = [f for f in node["f"] if not f.get("x")]
        if not self.has_model(node):
            return self.add(nkey + "|rest", node["n"], "rest", folder, path, self.files_of(node))
        if not root and self.software(node) and mode is None:
            return self.add(nkey, node["n"], "programm", folder, path, self.files_of(node), split=True)
        sub = [d for d in node["d"] if d["n"].lower() in SUBPARTS]
        kids = [d for d in node["d"] if d["n"].lower() not in SUBPARTS and self.has_model(d)]
        direct = [f for f in files if model_file(f)]
        zips = [f for f in files if "z" in f]
        in_sub = [f for d in sub for f, m in self.every_file(d) if (is_model(m["r"]) if m else model_file(f))]
        groups = {group_key(stem_of(f["n"])) for f in direct + in_sub + zips}
        docs = any(re.match(r"(readme|licen[sc]e|lizenz|liesmich|beschreibung)", f["n"], re.I) for f in files)

        if mode is None:
            if root or is_generic(node["n"]) or len(kids) >= 3 and not docs:
                mode = "einzeln"
            elif direct or in_sub:
                names = [set(g.split()) for g in groups]
                words = {t for g in names for t in g if len(t) > 2 and not t.isdigit()}
                share = max([sum(w in g for g in names) / len(names) for w in words] or [0])
                loose = len(groups) >= 5 and not docs and not in_sub and share < .5
                mode = "einzeln" if loose else "projekt"
            elif len(zips) == 1 and not kids:
                mode = "projekt"
            elif not zips and (docs and len(kids) <= 6 or all(set(tokens(k["n"])) <= PARTS or NOISE.match(fold(k["n"]))
                                                              for k in kids)):
                mode = "projekt"
            else:
                mode = "einzeln"
        if mode == "projekt":
            return self.add(nkey, node["n"], "ordner", folder, path, self.files_of(node),
                            split=len(groups) > 1 or bool(kids), merge=os.path.dirname(folder) if path else "")

        here = path if root else path + [node["n"]]
        merge = "" if root else folder
        loose = {}
        for f in direct:
            loose.setdefault(group_key(stem_of(f["n"])), []).append(f)
        rest = []
        for f in files:
            if model_file(f):
                continue
            if "z3" in f:
                self.add(norm(f["p"]), stem_of(f["n"]), "zipgross" if f["z3"] == "gross" else "zipzu", folder, here,
                         [self.item(f, f["n"])])
                continue
            if "z" in f:
                self.zips.append(f["p"])
                self.add(norm(f["p"]), stem_of(f["n"]), "zip", folder, here,
                         [self.item(f, m["r"], m) for m in f["z"]], f.get("zt", ""), merge=merge)
                continue
            g = group_key(stem_of(f["n"]))
            (loose[g] if g in loose else rest).append(f)     # Foto/Anleitung mit gleichem Namen
        for g, fs in loose.items():
            stems = [stem_of(f["n"]) for f in fs if model_file(f)]
            name = min(stems, key=lambda s: (len(s), s))
            common = re.sub(r"[^\w]*$", "", os.path.commonprefix(stems).rstrip("_"))
            common = re.sub(r"[\W_]+(v|ver|rev)\.?$", "", common, flags=re.I)
            if len(stems) > 1 and len(common) > 2 and all(re.match(r"[\W_\d]|$", re.sub(r"^[\W_]*(v|ver|rev)(?=\W?\d)", "", s[len(common):], flags=re.I))
                                                          for s in stems):
                name = common
            self.add(nkey + "|" + g, name, "lose", folder, here,
                     [self.item(f, f["n"]) for f in fs], merge=merge)
        self.junk += [f["p"] for f in node["f"] if f.get("x")]
        self.add(nkey + "|rest", node["n"], "rest", folder, path, [self.item(f, f["n"]) for f in rest])
        for d in node["d"]:
            self.visit(d, here)

    def assign(self, projects):
        """Bei frueheren Laeufen angelegte Projektordner wiederfinden."""
        self.known = {}
        try:
            self.known = json.loads(Path(self.choice["ziel"], MARKER).read_text("utf-8")).get("projekte", {})
        except (OSError, ValueError, AttributeError):
            pass
        for p in projects:
            p["zu"] = p["zu_da"] = ""

    # --- Doppelte
    def dedupe(self, projects):
        self.dups = []
        owner, stock = {}, []
        target = self.choice["ziel"]
        if self.tree.get("bestand") and os.path.isfile(os.path.join(target, MARKER)):
            for theme in self.tree["bestand"]["d"]:
                loose = {"p": theme["p"], "n": "", "f": theme["f"], "d": []}      # von Hand abgelegte Einzeldateien
                for pn in theme["d"] + ([loose] if theme["f"] else []):
                    q = {"key": "", "name": pn["n"], "thema": theme["n"], "art": "bestand", "aus": False,
                         "ordner_ziel": (theme["n"] + "/" + pn["n"]).rstrip("/"), "dateien": []}
                    for f, m in self.every_file(pn):
                        it = self.item(f, os.path.relpath(f["p"], pn["p"]).replace("\\", "/"))
                        it["da"] = True
                        q["dateien"].append(it)
                        if it["h"] and it["m"]:
                            owner.setdefault(it["h"], (q, it))
                    stock.append(q)
        self.stock = stock
        self.assign(projects)
        folders = {q["ordner_ziel"].lower(): q for q in stock}
        old = re.compile(r"kopie|copy|backup|sicherung|\balt\b|\bold\b", re.I)
        rank = {"ordner": 0, "zip": 1, "zipzu": 1, "zipgross": 1, "lose": 2, "programm": 3, "rest": 3}
        best = {}                                                # wer behaelt eine mehrfach vorhandene 3D-Datei?
        for p in projects:
            if p["aus"]:
                continue
            words = set(tokens(p["name"]))
            is_old = bool(old.search(p["quelle"] + "/" + p["name"]))
            for f in p["dateien"]:
                if f["h"] and f["m"] and f["h"] not in owner:
                    fits = bool(words & set(tokens(stem_of(f["rel"].split("/")[-1]))))
                    order = (is_old, rank[p["art"]] > 1, not fits, rank[p["art"]], -len(p["dateien"]), p["quelle"], p["name"])
                    if f["h"] not in best or order < best[f["h"]][0]:
                        best[f["h"]] = (order, p)
        merge = []
        for p in projects:
            p["doppelt"], p["ziel_in"], p["bleibt"] = [], None, []
            if p["aus"]:
                continue
            keep, mine, where, empty = p["bleibt"], {}, {}, set()
            before = folders.get(self.known.get(p["key"], "").lower())       # bei frueherem Lauf hier abgelegt
            if before:
                mine = {f["h"]: before for f in before["dateien"] if f["h"]}
                empty = {f["rel"].split("/")[-1].lower() for f in before["dateien"] if not f["s"]}
            for f in sorted(p["dateien"], key=lambda f: (bool(old.search(f["rel"])), len(f["rel"]), f["rel"])):
                h, hit = f["h"], None
                if h and h in mine:
                    hit = mine[h]
                elif not f["s"] and safe_file(f["rel"].split("/")[-1]).lower() in empty:
                    hit = before
                elif h and f["m"]:
                    hit = owner[h][0] if h in owner else best[h][1]
                    hit = None if hit is p else hit
                if hit:
                    f["bei"] = hit
                    f["schon"] = hit is before
                    p["doppelt"].append(f)
                    if hit is not p:
                        where[id(hit)] = (where.get(id(hit), (0,))[0] + 1, hit)
                    continue
                if h:
                    mine[h] = p
                keep.append(f)
            if where and keep and not any(f["m"] for f in keep):
                merge.append((p, max(where.values(), key=lambda w: w[0])[1]))
            elif where and not keep:
                p["ziel_in"] = max(where.values(), key=lambda w: w[0])[1]
        for p, home in merge:                                    # alles schon woanders: Beiwerk dorthin geben
            p["ziel_in"] = home
            base = home.setdefault("bleibt", list(home["dateien"]))
            have = {f["h"] for f in base if f["h"]}
            for f in p["bleibt"]:
                if f["h"] and f["h"] in have:
                    f["bei"] = home
                    f["schon"] = home["art"] == "bestand"
                    p["doppelt"].append(f)
                else:
                    base.append(f)
                    have.add(f["h"])
            p["bleibt"] = []

    # --- Zielpfade
    def place(self, projects):
        target = self.choice["ziel"]
        taken = {q["ordner_ziel"].lower() for q in self.stock}
        existing = {q["ordner_ziel"].lower(): q for q in self.stock}
        self.jobs, numbers, joined = [], {}, {}
        order = sorted(projects, key=lambda p: (p["thema"].lower(), p["name"].lower(), p["quelle"]))
        for p in order:
            p["ordner_ziel"] = ""
            if p["aus"] or not p.get("bleibt"):
                continue
            known = p["zu"] or self.known.get(p["key"], "")
            if known and known.lower() in existing:
                p["ordner_ziel"] = known
                used = joined.setdefault(known.lower(), {f["rel"].lower() for f in existing[known.lower()]["dateien"]})
                self.jobs.append((p, used))
                continue
            base = safe_name(p["thema"], 40) + "/" + safe_name(p["name"])
            dest, n = base, numbers.get(base.lower(), 2)
            while dest.lower() in taken:
                dest, n = "%s (%d)" % (base, n), n + 1
            numbers[base.lower()] = n
            taken.add(dest.lower())
            p["ordner_ziel"] = dest
            self.jobs.append((p, set()))
        for q in self.stock:
            if any(not f.get("da") for f in q.get("bleibt", [])):
                self.jobs.append((q, joined.setdefault(q["ordner_ziel"].lower(), {f["rel"].lower() for f in q["dateien"]})))
        room = 235 - len(target)
        for p, used in self.jobs:                                # used: belegte Namen, geteilt bei gleichem Zielordner
            count = {}
            for f in p["bleibt"]:
                if f.get("da"):
                    continue
                parts = [safe_name(x, 50) for x in f["rel"].split("/")[:-1]]
                name = safe_file(f["rel"].split("/")[-1])
                left = room - len(p["ordner_ziel"])
                if len("/".join(parts + [name])) > left:          # sonst zu lang fuer Windows-Programme
                    parts, name = [], safe_file(name, max(24, left - 6))
                rel = plain = "/".join(parts + [name])
                n, stem = count.get(plain.lower(), 2), stem_of(name)
                while rel.lower() in used:
                    rel, n = "/".join(parts + ["%s (%d)%s" % (stem, n, name[len(stem):])]), n + 1
                count[plain.lower()] = n
                used.add(rel.lower())
                f["ziel"] = p["ordner_ziel"] + "/" + rel

    # --- Ansicht
    def space(self):
        path = self.choice["ziel"]
        while path and not os.path.isdir(path) and os.path.dirname(path) != path:
            path = os.path.dirname(path)
        try:
            return shutil.disk_usage(path).free
        except OSError:
            return None

    def todo(self):
        return [(p, f) for p, _ in self.jobs for f in p["bleibt"] if not f.get("da")] if self.projects else []

    def breakdown(self, todo):
        """Woraus sich die Kopiermenge zusammensetzt: nach Dateityp und nach Quellordner."""
        types, places = {}, {}
        roots = sorted(self.tree["quellen"], key=len, reverse=True)
        for _, f in todo:
            kind = kind_of(f["rel"]) or os.path.splitext(f["rel"].lower())[1] or "ohne Endung"
            low = norm(f["q"])
            root = next((r for r in roots if low.startswith(norm(r).rstrip(os.sep) + os.sep)), "")
            for d, k in ((types, kind), (places, root)):
                e = d.setdefault(k, [0, 0])
                e[0] += 1
                e[1] += f["s"]
        return {"typen": sorted(([k] + v for k, v in types.items()), key=lambda x: -x[2]),
                "orte": sorted(([k] + v for k, v in places.items()), key=lambda x: -x[2])}

    def view(self):
        self.ensure_loaded()
        with self.lock:
            out = {"ziel": self.choice["ziel"], "rest": self.choice["rest"], "quellen": self.sources(),
                   "themen": sorted({n for n, _, _ in KEYWORDS} | {p["thema"] for p in self.projects}
                                    | {q["thema"] for q in self.stock}
                                    | {UNSORTED, REST}, key=lambda t: (t in (UNSORTED, REST), t.lower())),
                   "status": self.state, "version": self.version, "ergebnis": self.result, "projekte": []}
            if not self.projects:
                return out
            todo = self.todo()
            every = [f for p in self.projects for f in p["doppelt"]]
            dup = [f for f in every if f["bei"]["art"] != "bestand"]
            out.update(zeit=self.tree["zeit"], offline=self.tree["offline"],
                       veraltet=sorted(map(norm, self.tree["quellen"])) != sorted(map(norm, self.sources())),
                       dateien=len(todo), bytes=sum(f["s"] for _, f in todo), doppelt=len(dup), schon=len(every) - len(dup),
                       doppelt_bytes=sum(f["s"] for f in dup), zips=len(set(self.zips)), frei=self.space(),
                       weg=len(self.left), weg_bytes=sum(f["s"] for f in self.left),
                       packer=sum(f["q"].lower().endswith((".rar", ".7z")) for f in self.left), **self.breakdown(todo))
            for p in self.projects:
                out["projekte"].append({
                    "key": p["key"], "name": p["name"], "roh": p["roh"], "thema": p["thema"], "auto": p["auto"], "art": p["art"],
                    "quelle": p["quelle"], "aus": p["aus"], "n": len(p.get("bleibt", [])), "alle": len(p["dateien"]),
                    "s": sum(f["s"] for f in p.get("bleibt", [])), "dop": sum(f["bei"]["art"] != "bestand" for f in p["doppelt"]),
                    "zu": p["zu"], "zu_da": p["zu_da"],
                    "in": p["ziel_in"]["name"] if p["ziel_in"] else "",
                    "da": bool(p["doppelt"]) and all(f["bei"]["art"] == "bestand" for f in p["doppelt"])})
            return out

    def detail(self, key):
        with self.lock:
            p = next((p for p in self.projects if p["key"] == key), None)
            if not p:
                raise ApiError("Projekt nicht gefunden")
            keep = {id(f) for f in p.get("bleibt", [])}
            rows = []
            for f in p["dateien"][:400]:
                if id(f) in keep or (f.get("ziel") and not f.get("bei")):
                    note = f.get("ziel", "")
                elif f.get("bei"):
                    note = "+Schon im Archiv" if f.get("schon") else "=" + ("schon in diesem Projekt" if f["bei"] is p else
                                  "liegt in " + f["bei"]["thema"] + "/" + f["bei"]["name"])
                else:
                    note = ""
                rows.append([f["rel"], f["s"], note])
            return {"key": key, "name": p["name"], "quelle": p["quelle"], "dateien": rows, "mehr": max(0, len(p["dateien"]) - 400),
                    "teilbar": p["teilbar"], "ordner": p["ordner"]}

    def change(self, d):
        with self.lock:
            if self.state["phase"] != "bereit" or not self.projects:
                raise ApiError("Gerade nicht möglich.")
            if "rest" in d:
                self.choice["rest"] = bool(d["rest"])
                self.save_choice()
                return self.run(self.recompare, "analyse")
            keys = {p["key"] for p in self.projects}
            for k in d.get("keys", []):
                if k not in keys:
                    continue
                own = self.choice["projekt"].setdefault(k, {})
                if "thema" in d:
                    own["thema"] = safe_name(str(d["thema"]), 40)
                if str(d.get("name", "")).strip():
                    own["name"] = safe_name(str(d["name"]))
                if "aus" in d:
                    own["aus"] = bool(d["aus"])
                if "neu" in d:
                    own["neu"] = bool(d["neu"])
                    if not d["neu"]:
                        own.pop("thema", None)
            if d.get("ordner") and d.get("modus") in ("projekt", "einzeln"):
                self.choice["ordner"][norm(str(d["ordner"]))] = d["modus"]
            self.save_choice()
            self.build()                                         # Zuordnung neu, ohne die Platte anzufassen

    def recompare(self):
        self.hash_same_size(self.tree)
        with self.lock:
            self.build()
            self.set_state(phase="bereit", text="")

    # --- Kopieren
    def start_copy(self):
        self.ensure_loaded()
        with self.lock:
            if self.state["phase"] != "bereit" or not self.projects:
                raise ApiError("Bitte zuerst analysieren.")
            self.check_target(self.choice["ziel"])
            todo = self.todo()
            if not todo:
                raise ApiError("Es gibt nichts Neues zu kopieren.")
            need, free = sum(f["s"] for _, f in todo), self.space()
            if free is not None and need > free - 2e8:
                raise ApiError("Auf dem Ziellaufwerk ist zu wenig Platz.")
        self.run(lambda: self.copy(todo, need), "kopieren")

    def copy(self, todo, need):
        target = self.choice["ziel"]
        os.makedirs(target, exist_ok=True)
        self.result = None
        self.set_state(phase="kopieren", text="", fertig=0, gesamt=need, datei=0, dateien=len(todo), fehler="")
        mfile = os.path.join(target, MARKER)
        try:
            marker = json.loads(Path(mfile).read_text("utf-8"))
        except (OSError, ValueError):
            marker = {"app": "druckarchiv", "projekte": {}}

        def save_marker():
            Path(mfile + ".neu").write_text(json.dumps(marker, ensure_ascii=False), "utf-8")
            os.replace(mfile + ".neu", mfile)
        save_marker()
        rows, errors, copied, size, stopped = [], [], 0, 0, ""
        zpath, zobj, last = None, None, time.time()
        try:
            for i, (p, f) in enumerate(todo):
                if self.cancel:
                    stopped = "Abgebrochen. Beim nächsten Mal geht es an dieser Stelle weiter."
                    break
                self.set_state(datei=i + 1, text=f["ziel"])
                dest = os.path.join(target, *f["ziel"].split("/"))
                base = size
                try:
                    if f["z"]:
                        if zpath != f["q"]:
                            if zobj:
                                zobj.close()
                            zpath, zobj = None, None
                            zobj = zipfile.ZipFile(longpath(f["q"]))
                            zpath = f["q"]
                        src = zobj.open(f["z"])
                    else:
                        src = open(longpath(f["q"]), "rb")
                    with src:
                        self.copy_file(src, dest, f["t"], lambda n: self.set_state(fertig=base + n))
                    copied += 1
                    f["ok"] = True
                    rows.append(["kopiert", self.where(f), dest, f["s"],
                                 "ZIP nicht entpackt, %s" % f["zf"] if f.get("zf") else ""])
                    if p["key"] and p["key"] not in marker["projekte"]:
                        marker["projekte"][p["key"]] = p["ordner_ziel"]
                except Stop:
                    stopped = "Abgebrochen. Beim nächsten Mal geht es an dieser Stelle weiter."
                    break
                except (OSError, zipfile.BadZipFile, RuntimeError, NotImplementedError, EOFError, KeyError, ValueError) as exc:
                    full = getattr(exc, "errno", 0) == 28 or getattr(exc, "winerror", 0) in (39, 112)
                    msg = "Das Ziellaufwerk ist voll." if full else fehlertext(exc)
                    errors.append([self.where(f), msg])
                    rows.append(["FEHLER", self.where(f), dest, f["s"], msg])
                    if full or not os.path.isdir(target):
                        stopped = msg if full else "Das Ziel ist nicht mehr erreichbar."
                        break
                size = base + f["s"]
                self.set_state(fertig=size)
                if time.time() - last > 20:
                    last = time.time()
                    save_marker()
        finally:
            if zobj:
                zobj.close()
        self.finishing, self.cancel = True, False
        try:
            save_marker()
            reports = self.reports(target, rows, bool(stopped))
        except OSError as exc:
            reports = []
            errors.append([target, "Protokoll konnte nicht geschrieben werden: %s" % exc])
        self.hand_over(target)
        self.result = {"kopiert": copied, "gesamt": len(todo), "bytes": size, "fehler": errors[:200], "fehlerzahl": len(errors),
                       "gestoppt": stopped, "ziel": target, "berichte": reports, "zeit": int(time.time())}
        self.refresh(target)
        self.set_state(phase="bereit", text="")

    @staticmethod
    def where(f):
        return f["q"] + (" > " + f["z"] if f["z"] else "")

    def copy_file(self, src, dest, mtime, progress):
        """Kopieren, zuruecklesen und vergleichen; erst dann bekommt die Datei ihren Namen."""
        os.makedirs(longpath(os.path.dirname(dest)), exist_ok=True)
        if os.path.exists(longpath(dest)):
            raise FileExistsError(17, "Zieldatei existiert schon", dest)
        tmp = dest + ".teil"
        h, n = hashlib.sha256(), 0
        try:
            with open(longpath(tmp), "wb") as out:
                for chunk in iter(lambda: src.read(1 << 20), b""):
                    if self.cancel:
                        raise Stop()
                    out.write(chunk)
                    h.update(chunk)
                    n += len(chunk)
                    progress(n)
            with open(longpath(tmp), "rb") as back:
                if self._feed(hashlib.sha256(), back, None) != h.hexdigest():
                    raise OSError("Kopie stimmt nicht mit dem Original überein")
            try:
                os.utime(longpath(tmp), (mtime, mtime))
            except (OSError, OverflowError):
                pass
            os.rename(longpath(tmp), longpath(dest))
        except BaseException:
            try:
                os.remove(longpath(tmp))
            except OSError:
                pass
            raise

    def reports(self, target, rows, partial):
        import csv
        stamp = time.strftime("%Y-%m-%d %H-%M-%S")
        names = []

        def write(name, head, lines):
            with open(os.path.join(target, name), "w", encoding="utf-8-sig", newline="") as fh:
                w = csv.writer(fh, delimiter=";")
                w.writerow(head)
                w.writerows(lines)
            names.append(name)
        if not partial:
            for p in self.projects:
                if p["aus"]:
                    rows += [["nicht übernommen", self.where(f), "", f["s"], "abgewählt"] for f in p["dateien"]]
            rows += [["nicht übernommen", self.where(f), "", f["s"],
                      "ZIP %s" % f["zf"] if f.get("zf") else "kein 3D-Bezug erkannt"] for f in self.left]
            rows += [["nicht übernommen", j, "", "", "Systemdatei"] for j in self.junk]
        write("Protokoll %s.csv" % stamp, ["Aktion", "Quelle", "Ziel", "Bytes", "Hinweis"], rows)
        lines, missing = [], {}
        for p in self.projects:
            for f in p["doppelt"]:
                if f.get("schon"):
                    continue
                q = f["bei"]
                twin = next((x for x in q.get("bleibt") or q["dateien"] if x["h"] == f["h"]), None)
                loc = twin.get("ziel") or (q["ordner_ziel"] + "/" + twin["rel"]) if twin else q["ordner_ziel"]
                lines.append([self.where(f), loc.replace("/", os.sep), f["s"]])
                if p["ordner_ziel"] and q is not p and f["m"]:
                    missing.setdefault(p["ordner_ziel"], []).append((f["rel"], loc))
        if lines and not partial:
            write("Duplikate %s.csv" % stamp, ["Weiteres Exemplar", "Liegt im Archiv unter", "Bytes"], lines)
        if not partial:
            self.note_missing(target, missing)
        return names

    @staticmethod
    def note_missing(target, missing):
        """Projekt verweist auf Teile, die im Archiv nur einmal und woanders liegen."""
        for folder, parts in missing.items():
            note = longpath(os.path.join(target, *folder.split("/"), "_Weitere Teile.txt"))
            if not os.path.isdir(os.path.dirname(note)):
                continue
            new = not os.path.exists(note)
            have = "" if new else Path(note).read_text("utf-8", "replace")
            lines = ["%s\n    -> %s\n" % (r, l.replace("/", os.sep)) for r, l in parts]
            with open(note, "a", encoding="utf-8") as fh:
                if new:
                    fh.write("Diese Dateien gehören auch zu diesem Projekt, liegen im Archiv aber nur einmal:\n\n")
                fh.writelines(x for x in lines if x not in have)

    def hand_over(self, target):
        """Favoriten, Schlagworte, Notizen und Links zum neuen Ablageort mitnehmen."""
        with self.lib.lock:
            home = {f["id"]: p for p in self.lib.projects for f in p["dateien"]}
            meta = self.store.meta
            for p, _ in self.jobs:
                new_id = sha(norm(os.path.join(target, *p["ordner_ziel"].split("/"))))
                done = [f for f in p["bleibt"] if f.get("ok")]
                if not done or meta.get(new_id):
                    continue
                m = {}
                for f in done:
                    old = home.get(sha(norm(f["q"]))) if not f["z"] else None
                    o = meta.get(old["id"], {}) if old else {}
                    for k in ("favorit", "status", "link", "notiz"):
                        if o.get(k) and not m.get(k):
                            m[k] = o[k]
                    m["tags"] = m.get("tags", []) + [t for t in o.get("tags", []) if t not in m.get("tags", [])]
                    if o.get("titelbild") == sha(norm(f["q"])):
                        m["titelbild"] = sha(norm(os.path.join(target, *f["ziel"].split("/"))))
                thing = re.search(r"[_ ]-[_ ](\d{4,9})$", p.get("roh", ""))
                if thing and not m.get("link"):
                    m["link"] = "https://www.thingiverse.com/thing:" + thing.group(1)
                m = {k: v for k, v in m.items() if v}
                if m:
                    meta[new_id] = m
            self.store.save("projekte.json", meta)

    def add_library(self, target):
        cfg = self.store.config
        if norm(target) not in map(norm, cfg["bibliotheken"]):
            cfg["bibliotheken"].append(target)
            self.store.save("einstellungen.json", cfg)

    def refresh(self, target):
        self.add_library(target)
        self.lib.start_scan([target])
        self.seen, self.count = set(), 0                         # Bestand neu lesen, damit der Plan stimmt
        self.set_state(text="Bestand wird abgeglichen")
        tree = dict(self.tree, bestand=self.walk_stock())
        self.hash_same_size(tree)
        with self.lock:
            self.tree = tree
            self.build()
        self.store.save(self.plan_file, tree)
        try:
            os.makedirs(os.path.join(target, IMPORT), exist_ok=True)
        except OSError:
            pass

    def only_archive(self):
        target = self.choice["ziel"]
        if not os.path.isfile(os.path.join(target, MARKER)):
            raise ApiError("Das Archiv ist nicht erreichbar.")
        cfg = self.store.config
        cfg["bibliotheken"] = [b for b in cfg["bibliotheken"] if norm(b) == norm(target)] or [target]
        self.lib.read_roots = [b for b in self.lib.read_roots if norm(b) == norm(target)]
        self.store.save("einstellungen.json", cfg)
        self.lib._install(self.lib.projects)


class Importer(Archivist):
    """Sortiert den Ordner _Import ins fertige Archiv ein und raeumt ihn danach auf."""
    everything = True                                            # im Import liegt nur, was ins Archiv soll
    choice_file, plan_file, hash_file = "import.json", "", "importhashes.json"

    def __init__(self, store, lib, main):
        super().__init__(store, lib)
        self.main, self.other, main.other = main, main, self

    def folder(self):
        target = self.main.choice["ziel"]
        if target and os.path.isfile(os.path.join(target, MARKER)):
            return os.path.join(target, IMPORT)
        return ""

    def prepare(self):
        try:
            if self.folder():
                os.makedirs(self.folder(), exist_ok=True)
        except OSError:
            pass

    def waiting(self):
        """Anzahl Eintraege im Import; None, wenn es noch kein Archiv gibt."""
        folder = self.folder()
        if not folder:
            return None
        try:
            return sum(1 for n in os.listdir(folder) if n.lower() not in JUNK and not n.startswith("."))
        except OSError:
            return 0

    def sources(self):
        return [self.folder()] if self.folder() else []

    def analyse(self):
        if not self.folder():
            raise ApiError("Es gibt noch kein Archiv, oder es ist gerade nicht erreichbar.")
        os.makedirs(self.folder(), exist_ok=True)
        self.choice["ziel"] = self.main.choice["ziel"]
        super().analyse()

    def assign(self, projects):
        """Gleichnamiges Projekt schon im Archiv? Dann dorthin legen statt ein zweites anzufangen."""
        self.known = {}                                          # Pfade im Import wiederholen sich, also nie zuordnen
        there = {}
        for q in self.stock:
            if q["name"]:
                there.setdefault(group_key(re.sub(r" \(\d+\)$", "", q["name"])), []).append(q)
        for p in projects:
            hits = there.get(group_key(p["name"]), [])
            own = self.choice["projekt"].get(p["key"], {})
            p["zu"], p["zu_da"] = "", ""
            if len(hits) == 1 and len(hits[0]["name"]) > 3 and not is_generic(hits[0]["name"]):
                p["zu_da"] = hits[0]["ordner_ziel"]
                if not own.get("neu") and "thema" not in own:
                    p["zu"], p["thema"] = p["zu_da"], hits[0]["thema"]

    def view(self):
        out = super().view()
        out["import"], out["ziel"] = self.folder(), self.main.choice["ziel"]
        out["liegen"] = [os.path.relpath(f["q"], self.folder()) for f in self.left[:12]] if self.projects or self.left else []
        out["liegen_n"] = len(self.left)
        return out

    def doubles(self):
        return [f for p in self.projects if not p["aus"] for f in p["doppelt"]]

    def start_copy(self):
        with self.lock:
            if self.state["phase"] != "bereit" or not self.projects:
                raise ApiError("Im Importordner liegt nichts zum Einsortieren.")
            if not self.folder():
                raise ApiError("Das Archiv ist gerade nicht erreichbar.")
            todo, doubles = self.todo(), self.doubles()
            if not todo and not doubles:
                raise ApiError("Im Importordner liegt nichts zum Einsortieren.")
            need, free = sum(f["s"] for _, f in todo if f["z"]), self.space()
            if free is not None and need > free - 2e8:
                raise ApiError("Auf dem Archivlaufwerk ist zu wenig Platz.")
        self.run(lambda: self.sort_in(todo, doubles), "kopieren")

    @staticmethod
    def unchanged(f):
        try:
            st = os.stat(longpath(f["q"]))
        except OSError:
            raise OSError("Datei ist nicht mehr da")
        if (st.st_size, int(st.st_mtime)) != (f["qs"], f["qt"]):
            raise OSError("Datei wurde gerade geändert, bitte noch einmal einlesen")

    def twin_exists(self, f):
        """Liegt der gleiche Inhalt wirklich auf der Platte? Wird vor jedem Entfernen frisch gelesen."""
        q = f["bei"]
        twin = next((x for x in q.get("bleibt") or q["dateien"] if x["h"] == f["h"]), None) if f["h"] else None
        if not twin:
            return ""
        path = twin["q"] if twin.get("da") else os.path.join(self.choice["ziel"], *twin.get("ziel", "").split("/"))
        if norm(path) == norm(f["q"]) or not (twin.get("da") or twin.get("ok")):
            return ""
        there = self.digest({"p": path}, None)
        mine = self.digest({"p": f["q"]}, {"i": f["z"]} if f["z"] else None)
        return path if there and there == mine else ""

    @staticmethod
    def twin_exists_rel(f):
        q = f["bei"]
        twin = next((x for x in q.get("bleibt") or q["dateien"] if x["h"] == f["h"]), None)
        return (twin.get("ziel") or q["ordner_ziel"] + "/" + twin["rel"]) if twin else q["ordner_ziel"]

    def sort_in(self, todo, doubles):
        target, folder = self.choice["ziel"], self.folder()
        self.result = None
        size = sum(f["s"] for _, f in todo)
        self.set_state(phase="kopieren", text="", fertig=0, gesamt=size, datei=0, dateien=len(todo), fehler="")
        stamp = time.strftime("%Y-%m-%d %H:%M")
        rows, errors, done, moved, dropped, dirs, stopped = [], [], 0, 0, 0, set(), ""
        problems = (OSError, zipfile.BadZipFile, RuntimeError, NotImplementedError, EOFError, KeyError, ValueError)
        try:
            for i, (p, f) in enumerate(todo):
                if self.cancel:
                    raise Stop()
                self.set_state(datei=i + 1, text=f["ziel"])
                dest = os.path.join(target, *f["ziel"].split("/"))
                try:
                    self.unchanged(f)
                    if f["z"]:
                        with self.zip_of(f["q"]).open(f["z"]) as src:
                            self.copy_file(src, dest, f["t"], lambda n: self.set_state(fertig=done + n))
                    else:
                        self.move(f, dest, lambda n: self.set_state(fertig=done + n))
                        dirs.add(os.path.dirname(f["q"]))
                    f["ok"] = True
                    moved += 1
                    rows.append([stamp, "entpackt" if f["z"] else "verschoben", self.where(f), dest, f["s"], ""])
                except problems as exc:
                    errors.append([self.where(f), fehlertext(exc)])
                    rows.append([stamp, "FEHLER", self.where(f), dest, f["s"], fehlertext(exc)])
                done += f["s"]
                self.set_state(fertig=done)
            self.set_state(text="Doppelte werden geprüft")
            for f in doubles:
                if self.cancel:
                    raise Stop()
                try:
                    self.unchanged(f)
                    twin = self.twin_exists(f)
                    if not twin:
                        raise OSError("Doppelt, aber das andere Exemplar ließ sich nicht bestätigen")
                    f["ok"] = True
                    if not f["z"]:
                        os.remove(longpath(f["q"]))
                        dirs.add(os.path.dirname(f["q"]))
                        dropped += 1
                    rows.append([stamp, "doppelt, nicht noch einmal abgelegt" if f["z"] else "doppelt, aus Import entfernt",
                                 self.where(f), twin, f["s"], ""])
                except problems as exc:
                    errors.append([self.where(f), fehlertext(exc)])
        except Stop:
            stopped = "Abgebrochen. Was noch im Importordner liegt, kannst du später einsortieren."
        finally:
            self.close_zips()
        self.finishing, self.cancel = True, False
        archives = {}
        for p in self.projects:                                  # ZIP erst weg, wenn jede Datei daraus angekommen ist
            if not p["aus"]:
                for f in p["dateien"]:
                    if f["z"]:
                        archives.setdefault(f["q"], []).append(f)
        for path, content in archives.items():
            if all(f.get("ok") for f in content):
                try:
                    self.unchanged(content[0])
                    os.remove(longpath(path))
                    dirs.add(os.path.dirname(path))
                    rows.append([stamp, "ZIP entpackt und entfernt", path, "", content[0]["qs"], ""])
                except OSError as exc:
                    errors.append([path, fehlertext(exc)])
        self.tidy(dirs, folder)
        missing = {}
        for p in self.projects:
            for f in p["doppelt"]:
                if f.get("ok") and f["m"] and p["ordner_ziel"] and f["bei"]["ordner_ziel"] != p["ordner_ziel"]:
                    twin = self.twin_exists_rel(f)
                    missing.setdefault(p["ordner_ziel"], []).append((f["rel"], twin))
        try:
            self.note_missing(target, missing)
            self.log_rows(target, rows)
        except OSError as exc:
            errors.append([target, "Protokoll konnte nicht geschrieben werden: %s" % exc])
        self.hand_over(target)
        result = {"kopiert": moved, "gesamt": len(todo), "doppelt": dropped, "fehler": errors[:200], "fehlerzahl": len(errors),
                  "gestoppt": stopped, "orte": sorted({f["ziel"].rsplit("/", 1)[0] if f["ziel"].count("/") < 2 else
                                                       "/".join(f["ziel"].split("/")[:2]) for _, f in todo if f.get("ok")})[:30]}
        self.choice["projekt"], self.choice["ordner"] = {}, {}   # gelten nur fuer diesen Import
        self.save_choice()
        self.main.add_library(target)
        self.lib.start_scan([target])
        self.result = result
        self.analyse()
        self.set_state(phase="bereit", text="")

    def move(self, f, dest, progress):
        os.makedirs(longpath(os.path.dirname(dest)), exist_ok=True)
        if os.path.exists(longpath(dest)):
            raise FileExistsError(17, "Zieldatei existiert schon", dest)
        try:
            os.rename(longpath(f["q"]), longpath(dest))          # gleiches Laufwerk: reines Umhaengen
        except OSError as exc:
            if exc.errno != 18 and getattr(exc, "winerror", 0) != 17:
                raise
            with open(longpath(f["q"]), "rb") as src:            # anderes Laufwerk: kopieren, vergleichen, dann entfernen
                self.copy_file(src, dest, f["t"], progress)
            os.remove(longpath(f["q"]))

    @staticmethod
    def tidy(dirs, folder):
        """Leer gewordene Ordner entfernen, nie den Import selbst."""
        tops = {os.path.relpath(d, folder).split(os.sep)[0] for d in dirs} - {".", ".."}
        for top in tops:
            for d, _, _ in os.walk(longpath(os.path.join(folder, top)), topdown=False):
                try:
                    names = os.listdir(d)
                    if all(n.lower() in JUNK for n in names):    # hoechstens Thumbs.db, desktop.ini
                        for n in names:
                            os.remove(os.path.join(d, n))
                        os.rmdir(d)
                except OSError:
                    continue

    @staticmethod
    def log_rows(target, rows):
        import csv
        if not rows:
            return
        path = os.path.join(target, "Importprotokoll.csv")
        try:
            new = not os.path.exists(path)
            fh = open(path, "a", encoding="utf-8-sig" if new else "utf-8", newline="")
        except PermissionError:                                  # gerade in Excel offen
            path, new = os.path.join(target, "Importprotokoll %s.csv" % time.strftime("%Y-%m-%d %H-%M-%S")), True
            fh = open(path, "w", encoding="utf-8-sig", newline="")
        with fh:
            w = csv.writer(fh, delimiter=";")
            if new:
                w.writerow(["Zeit", "Aktion", "Quelle", "Ziel", "Bytes", "Hinweis"])
            w.writerows(rows)


# ------------------------------------------------------------- Programme am PC
SLICERS = [
    ("bambu", "Bambu Studio", ["Bambu Studio/bambu-studio.exe"], "BambuStudio", ["bambu-studio"]),
    ("orca", "OrcaSlicer", ["OrcaSlicer/orca-slicer.exe"], "OrcaSlicer", ["orca-slicer", "OrcaSlicer"]),
    ("prusa", "PrusaSlicer", ["Prusa3D/PrusaSlicer/prusa-slicer.exe"], "PrusaSlicer", ["prusa-slicer", "PrusaSlicer"]),
    ("cura", "Cura", ["UltiMaker Cura*/UltiMaker-Cura.exe", "Ultimaker Cura*/Ultimaker-Cura.exe"],
     "UltiMaker Cura", ["cura"]),
    ("freecad", "FreeCAD", ["FreeCAD*/bin/FreeCAD.exe", "FreeCAD*/bin/freecad.exe"], "FreeCAD", ["freecad", "FreeCAD"]),
]


def find_programs(config):
    found = []
    bases = []
    if WINDOWS:
        for var in ("ProgramFiles", "ProgramW6432", "ProgramFiles(x86)"):
            if os.environ.get(var):
                bases.append(Path(os.environ[var]))
        if os.environ.get("LOCALAPPDATA"):
            bases.append(Path(os.environ["LOCALAPPDATA"]) / "Programs")
    for key, name, patterns, mac, cmds in SLICERS:
        path = config.get(key, "")
        if path and not os.path.exists(path):
            path = ""
        if not path and WINDOWS:
            hits = [h for b in bases for p in patterns if b.is_dir() for h in sorted(b.glob(p))]
            path = str(hits[-1]) if hits else ""
        elif not path and sys.platform == "darwin":
            app = "/Applications/%s.app" % mac
            path = app if os.path.isdir(app) else ""
        elif not path:
            path = next((w for w in map(shutil.which, cmds) if w), "")
        found.append({"id": key, "name": name, "pfad": path})
    return found


def launch(program, path):
    if sys.platform == "darwin" and program.endswith(".app"):
        subprocess.Popen(["open", "-a", program, path])
    else:
        subprocess.Popen([program, path], cwd=os.path.dirname(program) or None,
                         stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


def open_default(path):
    if WINDOWS:
        os.startfile(path)
    else:
        subprocess.Popen(["open" if sys.platform == "darwin" else "xdg-open", path])


def show_in_folder(path):
    if WINDOWS:
        subprocess.Popen('explorer /select,"%s"' % os.path.normpath(path))
    elif sys.platform == "darwin":
        subprocess.Popen(["open", "-R", path])
    else:
        subprocess.Popen(["xdg-open", os.path.dirname(path)])


# ------------------------------------------------------------- Desktop-Symbol
SHORTCUT = r"""
$ErrorActionPreference = 'Stop'
trap { [Console]::Error.WriteLine($_.Exception.Message); exit 1 }
$lnk = Join-Path ([Environment]::GetFolderPath('Desktop')) 'Druckarchiv.lnk'
$s = (New-Object -ComObject WScript.Shell).CreateShortcut($lnk)
$s.TargetPath = $env:DA_PYTHON
$s.Arguments = [char]34 + $env:DA_SKRIPT + [char]34
$s.WorkingDirectory = $env:DA_ORDNER
$s.IconLocation = $env:DA_SYMBOL + ',0'
$s.WindowStyle = 7
$s.Description = 'Druckarchiv starten'
$s.Save()
Write-Output $lnk
"""


def shortcut_env(data_dir):
    """Angaben fuer die Verknuepfung: genau dieses Python startet genau dieses Skript."""
    icon = Path(data_dir) / "druckarchiv.ico"
    icon.write_bytes(base64.b64decode(ICON))
    python = sys.executable
    if os.path.basename(python).lower() == "pythonw.exe":        # mit Fenster, damit man es schliessen kann
        python = os.path.join(os.path.dirname(python), "python.exe")
    return {"DA_PYTHON": python, "DA_SKRIPT": os.path.abspath(__file__),
            "DA_ORDNER": os.path.realpath(str(data_dir)), "DA_SYMBOL": os.path.realpath(str(icon))}


def make_shortcut(data_dir):
    if not WINDOWS:
        raise ApiError("Das Desktop-Symbol gibt es nur unter Windows.")
    shell = os.path.join(os.environ.get("SystemRoot", r"C:\Windows"), "System32", "WindowsPowerShell", "v1.0", "powershell.exe")
    try:
        res = subprocess.run([shell, "-NoProfile", "-NonInteractive", "-Command", SHORTCUT], stdin=subprocess.DEVNULL,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60, creationflags=0x08000000,
                             env=dict(os.environ, **shortcut_env(data_dir)))
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise ApiError("Das Symbol konnte nicht angelegt werden: %s" % exc)
    if res.returncode:
        try:
            text = res.stderr.decode("utf-8")
        except UnicodeDecodeError:                               # Windows PowerShell meldet sich in der DOS-Codepage
            text = res.stderr.decode("cp850", "replace")
        text = text.strip()
        raise ApiError("Das Symbol konnte nicht angelegt werden: " + (text.splitlines() or ["unbekannter Fehler"])[0][:300])
    return "Druckarchiv.lnk"


PICKER = r"""
import sys, tkinter as tk
from tkinter import filedialog
r = tk.Tk(); r.withdraw(); r.attributes('-topmost', True)
if sys.argv[1] == 'ordner':
    p = filedialog.askdirectory(parent=r, title='Ordner mit 3D-Druck-Dateien waehlen', mustexist=True)
else:
    p = filedialog.askopenfilename(parent=r, title='Programm waehlen', filetypes=[('Programme', '*.exe'), ('Alle', '*.*')])
sys.stdout.buffer.write((p or '').encode('utf-8'))
"""


def pick(what):
    """Normaler Auswahldialog; in eigenem Prozess, weil tkinter keine Threads mag."""
    flags = {"creationflags": 0x08000000} if WINDOWS else {}
    res = subprocess.run([sys.executable, "-c", PICKER, what], stdin=subprocess.DEVNULL,
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, **flags)
    if res.returncode:
        raise ApiError("Auswahlfenster nicht verfügbar. Bitte den Pfad eintippen.")
    path = res.stdout.decode("utf-8").strip()
    return os.path.normpath(path) if path else ""


# ------------------------------------------------------------- Webserver
class ApiError(Exception):
    pass


class Server(ThreadingHTTPServer):
    daemon_threads = True
    allow_reuse_address = not WINDOWS                # unter Windows sonst doppelte Belegung moeglich

    def handle_error(self, request, client_address):
        if not isinstance(sys.exc_info()[1], (ConnectionError, TimeoutError)):
            super().handle_error(request, client_address)


class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    server_version = "Druckarchiv"
    lib = store = arch = imp = None
    lan = False

    def log_message(self, *args):
        pass

    # --- Absicherung
    def local(self):
        try:
            ip = ipaddress.ip_address(self.client_address[0])
        except ValueError:
            return False
        return ip.is_loopback

    def host_ok(self):
        host = urllib.parse.urlsplit("//" + (self.headers.get("Host") or "")).hostname or ""
        if host in ("localhost", "127.0.0.1", "::1"):
            return True
        if not self.lan:
            return False
        try:
            ipaddress.ip_address(host)               # nur IP-Adressen: schuetzt vor DNS-Rebinding
            return True
        except ValueError:
            return False

    # --- Antworten
    def send(self, data, ctype="application/json; charset=utf-8", code=200, cache=False, extra=None):
        if not isinstance(data, bytes):
            data = json.dumps(data, ensure_ascii=False).encode("utf-8", "replace")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Cache-Control", "private, max-age=31536000" if cache else "no-store")
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(data)

    def stream(self, fh, size, ctype, extra=None):
        self.send_response(200)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(size))
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Cache-Control", "private, max-age=3600")
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.end_headers()
        left = size
        while left > 0:
            chunk = fh.read(min(262144, left))
            if not chunk:
                self.close_connection = True
                break
            self.wfile.write(chunk)
            left -= len(chunk)

    def file(self, fid):
        with self.lib.lock:
            f = self.lib.files.get(fid)
        if not f:
            raise ApiError("Datei ist nicht (mehr) in der Bibliothek.")
        return f

    def do_GET(self):
        self.guard(self.route_get)

    def do_POST(self):
        self.guard(self.route_post)

    def guard(self, fn):
        if not self.host_ok():
            self.close_connection = True
            return self.send({"fehler": "Zugriff verweigert"}, code=403)
        try:
            fn()
        except ApiError as exc:
            self.send({"fehler": str(exc)}, code=400)
        except (ConnectionError, TimeoutError):
            self.close_connection = True
        except (OSError, zipfile.BadZipFile) as exc:
            self.send({"fehler": fehlertext(exc)}, code=404)

    def route_get(self):
        url = urllib.parse.urlsplit(self.path)
        q = dict(urllib.parse.parse_qsl(url.query))
        parts = url.path.strip("/").split("/")
        if url.path == "/":
            page = PAGE.replace("%%TOKEN%%", TOKEN).replace("%%LOKAL%%", "true" if self.local() else "false") \
                       .replace("%%VERSION%%", VERSION)
            return self.send(page.encode("utf-8"), "text/html; charset=utf-8", extra={
                "Content-Security-Policy": "default-src 'self' 'unsafe-inline' data: blob:; connect-src 'self'; "
                                           "frame-ancestors 'none'"})
        if parts[0] != "api" or len(parts) < 2:
            return self.send({"fehler": "Nicht gefunden"}, code=404)
        what, arg = parts[1], parts[2] if len(parts) > 2 else ""
        if what == "ping":
            return self.send({"app": "druckarchiv", "version": VERSION})
        if what == "index":
            return self.send(dict(self.lib.snapshot(), wartet=self.imp.waiting() if self.local() else None))
        if what == "status":
            return self.send({"version": self.lib.version, "scan": self.lib.scanning})
        if what == "programme":
            progs = find_programs(self.store.config["slicer"]) if self.local() else []
            return self.send({"programme": progs, "windows": WINDOWS and self.local(),
                              "skript": os.path.abspath(__file__) if self.local() else "", "startsuche": self.store.config["startsuche"],
                              "daten": os.path.realpath(str(self.store.dir)) if self.local() else ""})
        if what in ("archiv", "import"):
            if not self.local():
                return self.send({"fehler": "Das geht nur direkt am PC."}, code=403)
            box = self.arch if what == "archiv" else self.imp
            if arg == "status":
                return self.send(dict(box.state, version=box.version))
            if arg == "projekt":
                return self.send(box.detail(q.get("key", "")))
            return self.send(box.view())
        if what == "info":
            return self.send(self.lib.info(self.file(arg)))
        if what == "thumb":
            f = self.file(arg)
            cached = self.lib.thumb_path(f)
            if cached.exists():
                data = cached.read_bytes()
                return self.send(data, image_type(data) or "image/png", cache=True)
            data = embedded_thumb(f["pfad"])
            if data:
                cached.write_bytes(data)
                return self.send(data, image_type(data), cache=True)
            return self.send(b"", "image/png", code=204)
        if what == "datei":
            f = self.file(arg)
            ext = os.path.splitext(f["name"])[1].lower()
            ctype = MIME.get(ext, "application/octet-stream")
            extra = {} if ext == ".pdf" else {"Content-Security-Policy": "sandbox; default-src 'none'; style-src 'unsafe-inline'"}
            if q.get("laden"):
                extra["Content-Disposition"] = "attachment; filename*=UTF-8''" + urllib.parse.quote(f["name"])
            if f["art"] in ("text",):
                ctype = "text/plain; charset=utf-8"
            with open(f["pfad"], "rb") as fh:
                return self.stream(fh, os.fstat(fh.fileno()).st_size, ctype, extra)
        if what == "teil":                           # einzelne Datei aus einer 3MF
            f, name = self.file(arg), q.get("name", "")
            if not name.lower().endswith((".model", ".gcode", ".png", ".config")):
                raise ApiError("Nicht erlaubt")
            with zipfile.ZipFile(f["pfad"]) as z:
                try:
                    zi = z.getinfo(name)
                except KeyError:
                    return self.send(b"", "text/plain", code=204)
                with z.open(zi) as fh:
                    return self.stream(fh, zi.file_size, "image/png" if name.lower().endswith(".png")
                                       else "text/plain; charset=utf-8")
        self.send({"fehler": "Nicht gefunden"}, code=404)

    def route_post(self):
        size = int(self.headers.get("Content-Length") or 0)
        if size > 4000000 or not secrets.compare_digest((self.headers.get("X-Token") or "").encode(), TOKEN.encode()):
            self.close_connection = True
            return self.send({"fehler": "Seite bitte neu laden (F5)."}, code=403)
        body = self.rfile.read(size)
        parts = urllib.parse.urlsplit(self.path).path.strip("/").split("/")
        what, arg = (parts + ["", ""])[1:3]
        if what == "thumb":
            if not image_type(body):
                raise ApiError("Kein Bild")
            self.lib.thumb_path(self.file(arg)).write_bytes(body)
            return self.send({"ok": 1})
        if not self.local():
            return self.send({"fehler": "Das geht nur direkt am PC."}, code=403)
        try:
            d = json.loads(body or b"{}")
        except ValueError:
            raise ApiError("Ungültige Anfrage")
        cfg = self.store.config
        if what == "meta":
            with self.lib.lock:
                if not any(p["id"] == arg for p in self.lib.projects):
                    raise ApiError("Projekt nicht gefunden")
                m = self.store.meta.setdefault(arg, {})
                for key in ("favorit", "status", "link", "notiz", "tags", "titelbild"):
                    if key in d:
                        m[key] = d[key]
                if m.get("link") and not re.match(r"https?://", str(m["link"]), re.I):
                    m["link"] = "https://" + str(m["link"])
                self.store.save("projekte.json", self.store.meta)
                return self.send({"meta": m})
        if what in ("archiv", "import"):
            box = self.arch if what == "archiv" else self.imp
            if what == "import" and arg in ("ziel", "nurarchiv"):
                raise ApiError("Unbekannt")
            if arg == "ziel":
                path = str(d.get("pfad", "")).strip().strip('"') or pick("ordner")
                return self.send({"ok": 1, "pfad": self.arch.set_target(path)} if path else {"abbruch": 1})
            if arg == "analyse":
                box.run(box.analyse, "analyse")
            elif arg == "aendern":
                box.change(d)
            elif arg == "start":
                box.start_copy()
            elif arg == "stop":
                box.stop()
            elif arg == "nurarchiv":
                self.arch.only_archive()
            elif arg == "zeigen":
                path = self.arch.choice["ziel"] if what == "archiv" else self.imp.folder()
                if not path or not os.path.isdir(path):
                    raise ApiError("Der Ordner ist gerade nicht erreichbar.")
                open_default(path)
            else:
                raise ApiError("Unbekannt")
            return self.send({"ok": 1})
        if what == "bibliothek":
            path = str(d.get("pfad", "")).strip().strip('"')
            if d.get("weg"):
                cfg["bibliotheken"] = [b for b in cfg["bibliotheken"] if b != path]
                self.lib.read_roots = [b for b in self.lib.read_roots if norm(b) != norm(path)]
            else:
                if not path:
                    path = pick("ordner")
                if not path:
                    return self.send({"abbruch": 1})
                path = os.path.normpath(os.path.abspath(os.path.expanduser(path)))
                if not os.path.isdir(path):
                    raise ApiError("Ordner nicht gefunden: " + path)
                if norm(path) not in map(norm, cfg["bibliotheken"]):
                    cfg["bibliotheken"].append(path)
            self.store.save("einstellungen.json", cfg)
            self.lib._install(self.lib.projects)
            if not d.get("weg"):
                self.lib.start_scan([path])
            return self.send({"ok": 1, "pfad": path})
        if what == "scan":
            self.lib.start_scan(cfg["bibliotheken"])
            return self.send({"ok": 1})
        if what == "startsuche":
            cfg["startsuche"] = bool(d.get("an"))
            self.store.save("einstellungen.json", cfg)
            return self.send({"ok": 1})
        if what == "desktop":
            return self.send({"ok": 1, "pfad": make_shortcut(self.store.dir)})
        if what == "ablage":
            try:
                open_default(os.path.realpath(str(self.store.dir)))
            except OSError as exc:
                raise ApiError("Öffnen fehlgeschlagen: %s" % exc)
            return self.send({"ok": 1})
        if what == "programm":
            if d.get("id") not in [s[0] for s in SLICERS]:
                raise ApiError("Unbekanntes Programm")
            path = pick("programm")
            if path:
                if WINDOWS and not path.lower().endswith(".exe"):
                    raise ApiError("Bitte die .exe-Datei des Programms wählen.")
                cfg["slicer"][d["id"]] = path
                self.store.save("einstellungen.json", cfg)
            return self.send({"ok": 1})
        if what == "oeffnen":
            f = self.file(arg)
            if not os.path.exists(f["pfad"]):
                raise ApiError("Datei nicht gefunden. Ist das Laufwerk verbunden?")
            how = d.get("mit", "")
            try:
                if how == "ordner":
                    show_in_folder(f["pfad"])
                elif how == "standard":
                    open_default(f["pfad"])
                else:
                    prog = next((p["pfad"] for p in find_programs(cfg["slicer"]) if p["id"] == how), "")
                    if not prog:
                        raise ApiError("Programm nicht gefunden. Bitte in den Einstellungen festlegen.")
                    launch(prog, f["pfad"])
            except OSError as exc:
                raise ApiError("Öffnen fehlgeschlagen: %s" % exc)
            return self.send({"ok": 1})
        if what == "beenden":
            if "kopieren" in (self.arch.state["phase"], self.imp.state["phase"]):
                raise ApiError("Es wird gerade kopiert. Bitte zuerst abbrechen oder warten.")
            self.send({"ok": 1})
            threading.Thread(target=self.server.shutdown, daemon=True).start()
            return
        self.send({"fehler": "Nicht gefunden"}, code=404)


# ------------------------------------------------------------- Start
def log(*args):
    if sys.stdout:                                   # fehlt bei pythonw
        print(*args, flush=True)


def already_running(port):
    try:
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        with opener.open("http://127.0.0.1:%d/api/ping" % port, timeout=1) as r:
            d = json.loads(r.read().decode())
            return d.get("version", "1.0") if d.get("app") == "druckarchiv" else ""
    except Exception:
        return ""


def lan_address():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(("192.0.2.1", 9))                  # sendet nichts, ermittelt nur die eigene IP
        return s.getsockname()[0]
    except OSError:
        return "IP-dieses-PCs"
    finally:
        s.close()


def main():
    for stream in (sys.stdout, sys.stderr):
        if stream and hasattr(stream, "reconfigure"):
            stream.reconfigure(errors="replace")
    ap = argparse.ArgumentParser(description="Druckarchiv - deine 3D-Druck-Sammlung im Browser")
    ap.add_argument("--port", type=int, default=8777)
    ap.add_argument("--lan", action="store_true", help="auch im Heimnetz erreichbar (lesend, ohne Passwort)")
    ap.add_argument("--kein-browser", action="store_true")
    ap.add_argument("--daten", default="", help="Ordner fuer Cache und Einstellungen")
    a = ap.parse_args()

    url = "http://127.0.0.1:%d/"
    running = already_running(a.port)
    if running and running != VERSION:
        raise RuntimeError("Es läuft noch Version %s. Bitte deren Fenster schliessen und neu starten." % running)
    if running:
        log("Druckarchiv läuft bereits:", url % a.port)
        if not a.kein_browser:
            webbrowser.open(url % a.port)
        return
    server = None
    for port in range(a.port, a.port + 20):
        try:
            server = Server(("0.0.0.0" if a.lan else "127.0.0.1", port), Handler)
            break
        except OSError:
            continue
    if not server:
        raise SystemExit("Kein freier Port gefunden. Bitte mit --port einen anderen angeben.")
    try:
        folder = Path(a.daten) if a.daten else default_data_dir()
        if not a.daten and take_over_old(Path(__file__).resolve().parent / "druckarchiv_daten", folder):
            log("Daten der Version 1.0 übernommen.")
        store = Store(folder)
    except OSError as exc:
        store = Store(Path.home() / "druckarchiv_daten")
        log("Ablage im Benutzerprofil nicht möglich (%s), nutze %s" % (exc, store.dir))
    Handler.store, Handler.lib, Handler.lan = store, Library(store), a.lan
    Handler.arch = Archivist(store, Handler.lib)
    Handler.imp = Importer(store, Handler.lib, Handler.arch)
    threading.Thread(target=Handler.imp.prepare, daemon=True).start()
    Handler.lib.start()

    log("Druckarchiv %s" % VERSION)
    log("  Adresse:  " + url % port)
    if a.lan:
        log("  Handy:    http://%s:%d/" % (lan_address(), port))
        log("  Achtung:  Jeder im Heimnetz kann die Sammlung ohne Passwort ansehen.")
    log("  Cache:    %s" % os.path.realpath(str(store.dir)))
    log("  Beenden:  Strg+C oder dieses Fenster schliessen")
    if not a.kein_browser:
        threading.Timer(0.4, webbrowser.open, [url % port]).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    server.server_close()


# Programmsymbol (.ico, 16 bis 256 Pixel)
ICON = """
AAABAAYAAAAAAAEAIABSKgAAZgAAAEBAAAABACAA5AkAALgqAAAwMAAAAQAgAJ8HAACcNAAAICAAAAEAIADvAwAAOzwAABgYAAABACAACAMAACpAAAAQEA
AAAQAgALcBAAAyQwAAiVBORw0KGgoAAAANSUhEUgAAAQAAAAEACAYAAABccqhmAAAqGUlEQVR4Xu1dCZhcVZX+b1Xv3SH7TvZAQkBJ0HEDFGRLCGgQEhaV
TQX9xnEEZBsHJi4Mqyjo4MIAirIlYFhCiILswwQFEnBCIunORgLZl07v3fXufO/de9+779WrerV31Xvn/z6+x83tqu469Z9z1/MfgEAgEAgEAoFAIBAIBE
IUwMLwIfmyLx+EWN9UcEwB+FQgNgXARAADATRZ/3E0gmEwOAeY9rGpTfZI5sNeAG1gaIdhPfcD2AiwZsBoATef8RZ26gOtle4/FRkA+KL59RjAPgvOZoOx
2eB8Ojk1BTUbpQvqawE8A4M9g/a+l9iCxT2VFhAqJgDw5fPNkX0uOJ8NHvscB69nJunVl+15cs5B/WSfEvKjHQzPg+MZxIxn2ezFzZUQDMo6APDl84fAiJ
0NYAHAPgvwWCUYlRB59AF4HuCPIMYfZ7MX7ylXi5RdALCcHrEvweALwNjxnPMqpv5Ma0DjoLb82sgelcCHPgYmgkE1f4ydtNjcTygblE0AsPz6mXPOBPjV
AP84XH8aB7X1r4rsUZl84K8iFruJzX746XKJAP0eAPgbl1RjZ+v5nBtXMrBpau1OT7GHQXYIpR3eATduRjseYQsWJ/ozGPRrAOBLz/kMYsbd4Jhh/SVqYK
OnGODIDmG3w9/BY//MTnv4lf4KAv0SAPhzZwxFd9XNYOxizjkTI504jnZGPGqTPSLBB87A7kEN/15/7A+UPADwZ+Yfww32IAPGqajHoW3sWQMfte2NTrJH
NPjA2Ptg/Dw2Z/GrpZwNlCwA8EXz42jC9dzA9xljcXukl85ObbnWJXtYwS+ifEiA8x+iAzeUam+gJAGA/+mccehNPMgZjqGlLS3taWsj/dYGOF5Fdfw8ds
rD7xd7NlD0izV86ZlfQZ/xNod0fnNtbzqB/TQjvt6mfrJPtPkBhmN4b+JtvmzBvGIHgKLOAPjT86/hHDeaIc2a1umRT95SFaB+sg/xw88/GOPXsbmP/rhY
gaBoM4DEU/NvhMv55UhvPu0bbLrzU79YHpF9iB/qhqM1E/oRf3rBj4oVAIoyA+BL59/Fwb9l/tFqza9AbbEHQPYQID5kxgcG9gt22uJ/KXQgKOgMwFzOJ5
468y6Yzu9Zy1PbvbdB9iB76Hs9QXzgnH+bL53/c7llVjAUdAbAl551E+e42orsao0vQ7x7zU/9ZB+x0Uf8EFOATP2DAT9gpz+6sFARoGAzgMTSs74LmM6v
rWFliHNutMk1v33DSyxyqF/deCP7EH/S+w8H/w/+1Jn/XKgAUJAZAH/yzHM5Y3+gfH0CoRRgBmPsDHba4ifz/W15zwD4U2cdxxnuN51fDmDaBpc5tLk3vN
xt6if7ED/0DeHM/IPHODce4U/O/3y+ASCvGQBfMm8ij8dXAhhE6eraV0Hp+pWZrq9QMd8f38ti8Rls7uJtuQaCnGcAfOHCGKpijwBcOL+1o+Os6fU29ZN9
iB/F8A82mBuJ31u+mCNyfiE+9s71nOMTyun1p5nI4ffvigTUT/YhfrgHhZz9h+NEY9Y71+fo/7kFAP7UWSdwA9e5pLhN6NLU1CZ7EB/cflkkezDGruOPn/
nJXIJA1nsAfNmcWt5b9zYYm5bLLyQQCEXBWlbVOZOd+kx3Nu+e9RLA6K2/1nL+gGks9aef5pN9yD7plkE58GM6+houy8b5rUl6Ni/gj39xHI/F1oGj1tGs
U8UnUiW6U7+T++yXCE72Ifuoe9F58+MA48bhbN4TGesIZDcDiMXMu8gu57c29GznF9p+7jb1k33U4ED8KLJ/DDDAbs1mUM94BsCfOGM2N+ugEQiEsgYz+I
nsjMf/kskfmdEMwLyuz8FvMN/QzFe3nnINl/SkfrIP8aNf/YPHYmZSXkaDe0Y/xJfMm8djWCJuSKXJ4KZ+sg/xI3WGfwn9g4HNYV9csjxoFpDZDCAGU9rL
Ircz4os9RFeb+sk+9syQ+NGv/gF+TZDzZ3QKwJfMO85geIGuujuomKviEvT3RjM1gXEcz854/MV0gSBwBsCBhUqrTu0BUFvbC9G0DMk+qogH2cfeC+tHfn
CGwFlA2j0Avmj+cF7Ts10IlpiqrUq9Vwl4mpHV+++qrfTvqd9tN7KP4xTEnyL7D48xPpp98cntqWYB6WcA1b1floI9dh12q2KLrdsuK7jIXV+7ogv1y7st
ZB+HL1rFH+JHqfjBDCN2bs5LAA7jQnGkoxXq9LSpn+xD/Chf/2DSh7OeAfAl82aCsSO9Gm0u3XofDTvqT69xSPYh+6TTwCw0PzhwpOXLKZByCWDAuFBM39
TRlprO+j/VkYezDHD/HPWT/XQ+eXlC/CgePwzOz0kVAKpSzg04jmPyXN+KWK6qtdQutj3Wb2/Htn3dskqutqGqVJTVBloFtMcMrsPEkQ1a1V/iT7H543n/
2YD/iYDvKQBfdMoQXlW3kzMuZghqjaMdLIug4Bw0Uzt/e/zl77tw2+MtaP6wA129Rib3OCoGddUxTB3dgOsWHIJPHzqE+FIAvmThf0YM8RHsS0t2ewnjvw
Sorv8shyFVfj216qjtrl1XAHuYoeOWJc248M5V+L/NbaFzfhNmQDM/27k/WYlf/mkTDMMQo08B7OeqJUjv52ePWIL1Hes3WvgGAIMbxznXGN17APTvhbXH
vvY+nH/HKvx82aZs5RkqEgYHbnysGRfc+Q72tvUQnwrMp1Tvxzg7LuMAwMCPE7v/emKD2BBUpbypvzD2WfHeHry4ek9FOnM+eHH1bqza0KolzhC/iuxfvg
EgaQ+AL5ofN6q6TF2xeD5fMCEY+9p7ceLC17FjvzkSRg8jBtbguYWfxKDG6uh9+NIjEeurq2ULFif0X528BIh1HcJM59d1zOVazYJKNKb+vO2x9I3tkXV+
E2bgW/q37fZeAPGrqP4VN33bG3eSAkACmC5kvpRWnbPmVVe+qL8w9lm9+UDpx4Eyw+r322QKtYdvxD+3vxXAPqZvBwYABj5d/TJrD0CRXa15laiZtdtK/f
nY590tbWXmjqVHy/YOW0TF5pMkO/Gr0P6FiYEBADE2XZ1oeyv42G2P7FdSxR/ql7NZt/S1135jh9aX3uPKDMMOqiH+eOT1iuU/gBE8A+CGMUqtxeiZunxT
DrrtSfY8/OCmMnPH0uPwgxuJZ0XmmbO3wjKYATAMcq7+ybWufRWQ2rbmnWd6lkt7hiJ/hDFj3ADtqinxq5D80pen5vsaQF3gEoBx84cCNiCoP/0GTYb2Of
qwIThsrBwBI4hpYxrxmWmDxAUo6fximUTtYtgjBh4cAABWR0d8+R/xOdMuT2lwrV0TZ/jpRYehOp6ROHOoYH7mn3/tMNRWxdylw9PYi46gpdZ3jvzknJnR
1oXkewCcWz+ka5pRu3j2OOzgRlx+etLSLPS47PSJmD62iXimNsxL8WTCt3UkDT2JR+d2AaiVQ5hfsTLt9dSv1f3SiiMqZG6fd7e047L71mDN1vZQO7+55L
nrG4djyqiGVMUkiV858MfNw5T8646ftcy1DEgKAH2LT+WODoAUKaCnzMsv/vPPq3biHx92YN0H7di2v1sJAVT0c9SgWisV2BzxT/roUOt8X+gY0LPUdoif
9bTL55NnAItPVTVA7AR3b0ETarsLAJE9yB563lw58yE+f5nL55P2AHRNMmszVn65qgow9Tv51mQf4kel+UfgJqDQapN67fauo96mfrIP8UOXwLeuybg0/c
rXPoEBwNZx1zQAxcmMR9ed+jXBVLIP8aMy/CMwALjklTwSzi7JYnk4qEscU79HjonsR/yw7jRJO5QBPwIDgF7kQYz85Vv0gP4++n6In9n5Z2AAcJdtkqeL
njWN06Z+/zJXag1I9iH7+JUB6z9+eJFUF8C/kGWqAp/078W215vr92Pxiu1o3taB9z7ssEREyxmDGqtw6OgGHDKqAfM/NQqzJg9IUwCT+FNs/njf34vki0
CLZlsX4XU5UGqX3h7dPQnc/vQm/Oa5rZaSbiXC1JW/9MSxuOL0iaipijk69v1gT+KzOLKtWrA8/T0AcaShdrVlpqY9jdHbKjFBn+ZSfyHst2ZLG2b/50r8
6tnKdX4TZuD65bNbcfrNqyzpL1lKkvjVn/7lQXIykMzEFPriTmam2nCjfpW8Vjz7PPG3HVi/o7MSB31fmPkNT76xw8On4tlPJMvR+/v6b2AAUCO7PLKwUw
+1tn4ESP1qfi6OevK135st+/Gr57aGxvkVzM+0Zmtb3vbJ176Rf31gANBTXzVyixmA1Lrzav552tTv0QTMwj6PrdjuxNQQwaTO71/6QPAoD/vQ6/O3nw4f
PQCxRlNrWf0prU/9RbSPmRYcVrSYyxriV//6T+AMQFUtVWtd7anS29UxgWuNoaXDU7+2d5Kl/Zq3h2ft70Xztk47gYr4JVfPWfIjb/8MDAC63JC+/S+vM1
K/JhdWBPvUVvsXbA4Nimw/ev8AfgYGALHYd635qV06e8w42FTKCSfsz1ZCexKfffxZQ8iHm8rD4SFWCQ7zZ6tUUAAoM5z9mVGhVAluqInhnKNFzRlC+SBZ
EShVOSuatpVkWTRxeB0umzu+fBhSIFwxdxwmDq9PXW6O+FUSfnmRFABsXXb9UotI/3PrslO7aPb45gljnJJZIcCMsQ246PgxRbMX8TNz/wwMABb0Iwq9rU
D9zhFoEewTjzM8dtkR+NaJY6yEmkqFlQx0whgsueIjiFlHJhLEn6LyJ9C+GpKzAR86qUJzz8KJtza04tEVO7Fuewfe29ZZGenAo+oxdVQ95n9yBI6adFA4
v5gKRdW5z7p8PlkPgPTay0qvftbEAZYT0fdSXt9LpX4fgUsAXcPMlQAkhc+p39F4I/toCVDED5sPSgOwHPkRGAAcjTXxo851X7VL6VTCpn6yD/FD7ZlVhn
8EBgC3aIM7cUFtNjqiF9RP9konGkP8KDd+BAYAvUqpUi4R37FQAKJ+JyWa7ONOESd+lL9/BAYA9SWalU5sXXtVBEQLAtRP9iF+aHr/tsCpGizLkx+BAUCX
AFdrfF3DjPqdsk9kH/0Ojpwhkn08FaPcGoj9bR8vko4B9cpA2gUjdfGP+tUpgIv82dtnzZZ2vLXxANZt68T6nZ3o6ROLK01WIdTt2iqGySMacMjIOhw1aQ
BmjG3UNqD1YOK66Ef8y5N/gQHArvFmTW9k/XY1vaF23vbp7O7Dz57Zit+88GHFyn0XCi+vbbXeyrwxeMnnR+GyOeMsPQTim6yXUAR/8yLpJmDvA5+Xt1vF
H6GgvhRqC+RiD3PEv+KBFqzf0VUoHwoVJo+ow0++PAWzJjblZF/ia7C/Vn/5eZfPp9AEVCOdOuKhtn+p9Ozs89NntpDzp4EZGH+2fEua0tvZ2ds5giP+2v
z1IEVdALGodV3yoHZe9njgf7bj5bX7QzViFwMvrdmPP7y6jfhXLH8LDACa9p+tc69Sf+kpUlpzsMM9L24rhr+EEpatcrQzvS6An4EBwL7cIaZN1FaXXXK3
x87WHmzYRev+TGHaqrPHIP4Vyf90+EqC2Zd85B6h03Y2wKxLINRvbwgKe/jbZ/X7HaEs9lEsmLxftfkA8atI/hUYAPTrvmLfRV1/FaB+T4WkAPus/iC8xT
6KhZUb2314RvwrhP+lDwC6rriY/0urq2rA1JbrIkc+Tdoplb1O/sigYvlJaHHyEYMytm+Q/alfk6/zwF8VWOYEuwRC5aUEZUxqO3sCQfaaPKwOdWEv+FFA
1FabtwQ9AqJZ2Dvo+4h8vwb/ACDuG8qLqeaD2vnYIxaP4cJjRxTQRcKNi44dKbUQ5a4K8S8v/iXZLzAAqGm+ullEbWkyXSXFmlc5M6KA9uVzxmLCsNpwe2
4BMH5orWWrIHtSf3b8c9krbQAIqAtA/W6n99ZRSGWfmjjDbedOqmiV32LDHOhvP28SaqpiKcvREf9y41+qYyjfm4B2Wpam+WZPI+w0OCffWUvjcqfF0evt
S0Pm//zTpCY8e80RmDm+sdi+VHEwbfLc1Ufg45ObiH9Kl68Y/uNBUjqwyEGVd6d9nvoGCvUn2ynIPlOG1+Hxy2bg7uc/wPNrWvHWxjZ090VTid1MCT5qQh
NO+eggXHDsSItPQfajfiHKmUqVONA+HiRnA97/uWiysR+xcmMbuvqMfvwLSo/66hhmTmgq/S+OOKrPfynDugBKBkzqsSt5CjvyUL+TtSaXQ+b6Jxf7mOmv
UbSvtY1F/BIzHyn/kgt/snm9F8m1AWUOpaP559aooX6x+0r2UXtAxA9du6nc/SMwAIhNRnXJxe9J/WQf4oc4/ak8/wjeA/jdZ2kPgEAIKaoveDm9IpAr0c
fclNUTX6hN9iA+iL0LWR2n0uwRuARw9M0tb/e05caXWgNTP9nH1sMXR3jEHynoWab+4wVVB86z6uz+jl40b+/Ce9u6sK2117UhFB2R79KKmY8aWINDRtTh
0NH1GFAXL6tqzvnyqdivDwwAevVfVeWUnrICjPbs7EngxqVb8fvXdjpJU4QSg+P8o4fj2tMORn1NjHjqw1OvPwcuAVK/iVaUQSuR7fx8dPpXbW7HSbeuwe
9f20XO369guP9/dmHu7WssAZH0g1d0+JnOPwMDgH2ZxTricI78VApA1Pv3dyRwyX0t2Lq3p1+pT3Cwfmc3Lv3deuxt74s8P4P90w0fPQB9I0fsd+qFD6Pe
/v4fN2PnAZNohHLCjtZeXPfHzZHnZ7B/BgYAnxLHKTXwkkuGi5DhKaEdktdv3tOFp1ftKyfeEzQsXbXPCgRh5Z+fH3lLsmfifzp8KgMprTt3VVN57CmPel
SFFnmXW2uLo6Bw9q/aROKe5Y6Vm9pCyz+lOZmXfwXPAFRCi9IQkNcdPW1bpSlC/Ss3dZQ7/yOP11vaXRvTUeKna88upf8GLgH0qsBiKBeXGpTufXT7X285
EHkHK3esaDmgVbUm/ib7b2AAUJVw0uj/q4olqdb2Ie2fOb6h3Pkfecwa3+BUFIoYP+3PG+B/gXsAMnB6dNmpffhYCgDljhlj6om/nj05VztwBmDLMiklYi
XTRO3DRktyEcoWM8wg7apuTfx12SMwAChBQmlEattXyHDk+AYce+iAsiV/1HHMIU048uB6fwFb4rOcwmewB+CVXqa2uNcQY8B/fWUCDhtdF3VfKztMH1WH
u746ETHzS/JIZ1PbW7/Cge89AB227r2CXSRELi087bD3D6iN4eFvTsWcjwwsOyeIKszv4pFvTbUyA8POv7w/nwdJqsA9936GOxpntpeLaZUTBdxJMLaOuf
2CSPQ//c5e3PnsDry3vSuqvtevOHRkHb5z0gjMNYuvEj8z8s+ai19LrwrsXvMn67RTv7MnMPejgy3y7W7vw4rmNqzb2U32ce0hFYE/4DhkeB2OntqIQU01
STr4Rf/9xf58xX7/wBnAPZ8mTUACIaSo+dr/ZqYJaEHTAKQ22YP44FyOq1R/8CK5LoAt76QSepTcE7WVBqJTFVhoAlJb7TKTPcqdD4EBwK13rq4FK/1zap
N9dD184kOl8SEwAIhCL05VW2qTPYgP4fGHwABgRTT72q+M8NQWx69kD+JHhfuHF0my4EoL0BEdkPoAus65nRgkdfGlHrxdJyCE/Vv29GLd9i607OxCW49K
jRaw6yTYbfetS+pXtRSVvYpjn8YaZpVfnzqyDuOHmEeE0eFnpv4ZGADsqr8uLUCfqrcR6d+yrxvf/sP7eHtLZ0gPhsKJjx5cj7u+Mh5jBlW7qjhHnd+BSw
ClMZb0lEcgUep/4R+tOO2OFnL+CsQ7Wzox945mvPSPA8LpI8hfEezkDNV7hCmRdAwopvN2BqE7iUrTAHQlV7l+Phyvf2NjB772203Y35moQPoTTJjf3cW/
3YQ3N5oyYW6Ny7DzN9XnC5wBCA01ZSy5ZnNuv0aiv73bwBWLtnjzLggVCJO7Vyzait6EIb/PqPPbjRR1AdTGltji0kd+uy3/PYz9/7n0Q2zeQ4U/wgLzu7
z9z9tl5ps2LY4kvwMCgFdnPIrtp97ZHxbuEyQefH2va00shrbkuhZh53vgEiD5CE9pATrLAvcRYbj693X04UC3QY4TMpjfaWtnX+T5HRgA1KUfVWDQipT2
JRh1GcYptBi2/q17zRLfhDDCvMsRdX4HBwBPiWFrje9zHVZVBQ5b/6RhNW5tCUIoYHJ4yoha+1pzWPkb6L8e+GwCanUBlL54hJ5mnfmJQ2tCQXqCg+kja1
BbJbf9IsRnMUOXtTq98n2mzmUSSTQ5EHW9UCEq7Rkk+hk6zBrXEBn+pvXXwBmAK71d7fyJV1mVRyLQ//Wjh6I6HjofiCzqqhkuOHpoZPjryDP4+GtgAPC5
BaT2AOR8IumWUNj6jxxfj6tPGRFZhwkbfvSF0ThkuFzWRZ3fgQFALBocZ9fWEKn01e21RQo99krsv/jooTh5RlPYfCFy+NKsg3DmUVLCPUT81P00a//S4L
sJaK8hXFLL5hGgW0U87P2//sp4PP3tSdbJAKGyMH1ULZb9y2TcdtZY5w+PGH+D/NNyae/X2v3rj5MqsA/e39OD5h3daNnVjbZuMlE5oqmWYcqwWkwdUYtx
ph4AIQm1l76RW12AVHrlUfn3cYOrLVIdz5u02nOO7n1U7ECfU8uMq8Tv34PkJYBWTdU/p9Cptkr9nvvRLnKkyqkm+6XJxfUp7Om1I9kvL/sFBQCleWYdJT
CROmkf/Vlt7WiB+sk+xI+K8o/AAKASfdQuI7Ud2X/rmiW17XNmskfl8SEwACRdk5S3ClJen6R+GStTPMk+ZJ901+tLzI/AACCODrQEIDn/Fyco5r9TP9mH
+GEnyFWYf3iRJAuusqTEfpZSA1abv9T22mdvey827O5Bd593A0vem/DsmVDbvYeUqz1qYqYEeC0G1se1zXjiZ5D/BgYAfdNVrfEckRC34GdU+/e29+H7T2
zHG5s7sauNREP7E8Oa4vjEhHr8+AsjMaihivirHZr4+WfgEiCKMknZyECt2tKB0+/ahOXvtpHzlwHMALxsdRvm3rXJkm8n/qaXOQsMAFZlIG/RD5eQYnT7
71+xB2f/9/v4YH9fGVCfoOPD/X1Y8N+b8dhbrcTfNP4bGACcugCinJO7ToDejla/KRV+72v70Esz/rKF+d384sXd6OwxJcCjxU+xTA/2z8AAYK8hZCFMao
t9qhuX78Bm0gsse5jf0Q3LdtialsRf/fZ2cg5LcmUgVUZJaQNSG129Bh56s7XsyU8QeOStVrR1JZxyYGowU+XBItzOYAYgr/tqVYHd06no9a/f2WOnkhPK
HwYHNu3u9eWtmiZHld+BAcAu9a02EtTRn6stLwPpa44Q96/f1V3+rCe4YKZtR4WfdgFQbdBO5b+BAUDopmtHCXryldQYi1r/gDoSCKw0DB9QZWsAOnePxC
WkqPHX9fk98FEFlqWU7UQHas8YVVtp/I80zDX+zLG1MnGL+Ktv6AcHAM8an9oMwwfEMayRZgGVgolDqlFXHZcJbO49K+KzG77VgVWCs0p0sNsyESiK/Rd+
WgpLEsoeF396kL0GlsIWrkS2KPLXSeQLDAAmZAqnXSXEW1kkev2XHj0YR42rK3vyRx3HTKnHef8kgjXxV537Z1UZSIkcONLgIhM42u0YA2770kjUVyfpqB
LKBAfVxXDrvBHE13T+GjgDsGW/HMFLIQNG7QmDq/DG1ZPw1U8cpMniEPobMcZxydED8b9XTMCIg6qJr+n81YMkPQBd2FLpAXhqKtvBIIr9dVXAwrkjMH/m
QVi5tQvrdvRgw+5e9Jm3TwglQ00cmDSsFocMq7aWZmYdAK9KbxT5Gei/gQFAmz441UTdlYLUciDK/YePqbX+I5QRUlW0Iv6KLymTXACvEantH/zILmQXl1
NVij0y2QOwIma6ogfUT/YhfqQuklLO/hEUAMS0PmDDj/rtL993w4XsQ/aRG3Hlxo/AAEBHfnTkGfUj3zB//sAAYOuUey77UNt9+YnsQfawxooKs0NgALB1
zrWUX5VaSE8hM0V2IDtUKg8CjwGFEpDSV6dnIezx57XteHZtO1p29aJ5Vy86eujOgB8aahimDq3G1BHVOOHQRsye0VQQ+xOfHT/2Iulea9edR4htQDHQyW
kOtXOxx+62BK5ftgvL13SU0WF55WD2YQ344anDMKRRFP8gPubvj3Xf+T+Xz/toAqoTLimeoGkCWpvb1G/nVwt7OPnmun1MrfrZv9xCzp8HzMBp2vCl5g67
KjXxLzP+qSreXn5msAcgrwGk1ASkfiEsoySYvU9hn0VvtWFPh5EH/QkmTBv+7vVWl7xXJvYP+n6i2h8YAOwqwB6NP72tdj9dRtR+Pur9D77RilfWd5IHFw
gvt3TigTf2a4KecualB1/iX0b2CQwArnoAuiS4MrpHU43abo050x4PkoR4wfHQmwdc01nio3v5mak9AgOAk0moFQKlIiHuCklp7JEwODbuodJhhcb7e/tg
GJz4ad9Cz80/AwOAU100XVkwbxkiaqvp6If7+tDZS8d8hUZbD8cH+3qJn3b139z8MzAA+BcC1dZcvoVCqV+tQaurSDGoWKitihE/8/S/wADgbOC5rzlmU0
I7yiWaR1gKwj5aq4S8YNrUVGcmfqrBNnf/1OFTF0BqpsqnrKVgr4Gdtvg56lf2UlqKwGEjq/MiOyEZpk3dfCP+5eR/HiQHAJnJmfRU+urUL5LFvHbQ7HPu
xwaQDxcYpk3tyy0B9qf+NPwMDACcd6uUYHH9Uo5s1pGgYD31S7uksM8p0xpx4qEkIV4ozJ3RgJOnNRD/8ve/pCKXSTMABnTZKY5S5ojabl31TOyxcPYQDK
qnvYB8MbAuhh/MGSzW/sRHew8kR3vsC5wBcI4utbaQv8211lBrfr3mgL4WoX5hr1EDqvCnb47G7On1+fpAZGHa7s/fHI3B9XEXr4ifmiq9Zy8knf+BoctL
pmRZcIZ9nGOk3PZPXutqa1+RmZFiTayytyLcP7Qhjl+cNRzLVrfjhZZOtOzsRfPuPkoHTgGRDlyFKcOqceK0BpwyrYH4VUD/gcGDAwDnfJ+91vAUCaG2LD
Sp1mIZtk89vBGnzhBrWF0jjtpB9pDT/iztTT8v9+qSi/wELwHMPYAk3X+19kqlu079rjUZ2YPsoa/Ry4UP4BnsAQDYmGqKRiAQKhrbMtkEXFvRH5FAIPiC
82TfTlYEYoYIADSNK8tpHC3D3BWJyB6Z2yPOWNLgnhQAqhJYK3IutUtA1CZ7EB9cl+Aq0h6JRHAAqBn/3jowJOzrlOY4qB9FUJvsQXxwrhtXiD+Ac6Om7b
33vGsD39zVjtunrWLAkbSUKh3WbOvByg96LNlws9x4d6J0v7sUqI0Dk4dWW2f8Rx1cg+kjakrxawkSHHi74fJ/zPQaJPkiEGCuC140wI+0Ndf86gPomoHU
n6xfn6F9OnsSuPPVA7jn9QMweLi1BF7Z0GPxL8Y4vv7JJnzn2IGorWL+uv0Z2i9l3QZ6vaPZaSWt4EW/aOh7WT1h8BftyidK/krev3QSYGSFHOqXJLR2Tr
Oyz6qt3fjCvTtx94q20Du/DjPQ/WZFO06/Zwfe/qAnZ/spe4sgkL39o/R6bvDMA0BfrOplzg1L09rRIBNfoZNqqXbJnUrZ1J+dfe54uRUbIqwfaH72O19p
tSuNE3+y408W/tndE+/JPAAMvPzdPQD7uzfRwCsSQv1eUYrUiVOOlptI5HjorTa8siEpOzNyeHl9Nx58sy3JPn4JZsS/zPnlth9fMfiyjUnXgOVy3x8MeF
xw1UlBFCROXRWW+jO3z31/a4ucs6eCaQtbRo74JUZ2n6rDufsX8x390wcAlviDSWdbb1xf87uqwzqCoPaaivq16rHJ9tnV3oeNe0K2zZ8HTFt0WUrKsswa
8Sctf7K0D2eM35/q60mpWFF3eUszGP7q3AHS1vz6SKdp4tlrEup3Zko+9lm9rdeWUyCIrPJVH4jlEPHJ0ZgskD3+Wnf5uvVZBwDxy/nDMrPQWaPJSyD2mp
ba+kVJe0MrnX3e3d5Lfu/B21t7XRvOxC/3Bnyu9gDjD6cjW1rNKiOeeIhzbRlAZcGcCkF5lE07mfQCk3DiobVUZq7w/tWbMPiDOQeApu9u2M44Xk5XeFFt
WKhLQ9R2F670s8fEIXHUUQERG7VVwOQh1b6FaYlPwXxK5Z/g/PkBV7bsyDkAmEhwfpNa0ztHC05ZIv+6ANRvXU4R7LV3b1U7zmI4/2OkFahwwccaLNsQvx
RfCuM/4LgpaK0ZePfU5HHnbVP+CsY+rjQA6SnZmsezx+CYc/dObN4X7dOAcYPiWP714agxZ0R52FPXoKT3sfj5esP3mj8VFAACdauta/4MN1iRQKWE0lOk
huZhh5oYcMvcQYgFhuDwwvzot84V+QD52pNe7+YjBw8c/U1kRD/zvbt+MmUt5zjUoaO4IUBthdzssX53H656ej/e/jBaJwNHjq7GLXMHYvJQlY+Wm/2If7
78W1f/vZZp5uAdNHwEzgCsKMHAjQSuVtHCvhQk353agry52MN0gMfOH4Zrj2/Cp8bVWGmzYYX52czPeN0JA/Do+UMxRTo/8Sd3/ohR3P16znBVJs6f8QxA
ofPWKcs5cEpYCVouWLW1B12JwOBdUaivYjhyDGkAFBsM+FP9lS2zM/09vnoAqRBj7PKEYbwDxuJizRWk6079udQBmDm2Rq5pQ2Y/dUOUdP6L9f0mYizx3U
ydP+sZgImOWyb/DMC/unI45TpBCYlSW6ybyB7aLIbsUQo+3NFw1fqsAkBGewA66nn1dQDbad/bTEd2odKQ2hmon+xD/CiIf3DOdwnfzA4ZnQJ40XHrlDPA
+R+z+1UEAqFY4Cw2r/HK5ieyff+sZwAmGq5sWQLgDvP/SZc9c112shfxpUj+ckcuzm8ipwBgor6j7irOsVpdhpG3YuzLMc5Gj5bWpGnmUb/78gvZTx5led
LeiF9B/sP+Vj9w8JXZjvwKOQcAtvDdnioeOxscHeK6oKoVLi8O2GKCWttccVC/uFhB9pGDAPEjV/9hQAdLGAvYpW/mfIsspz0AHZ23TLyQc3ZfrhGIQCDk
BoPxi5qu2vjb3F4tkPMMQKHe+gPYzbaGmX30466tR/2eWoNkH9eeCPEjO35w8B/k6/wm8p4BKHTcMulWcP695LQsmTIg13jUr+68a3ff5TTYP42N7Ef2kU
eFTprjzQ1Xb7wmn5E/7z0ALxqu2nAlA7tb7QU4T/caj/rFXgnZR9mB+KHvAQT5Bzj/WaGcv6AzAGugWohYR92EXzGwbyRFCO9A5gNXoKP+JJB97MMSX0TA
Pvc2XrPxa/6fPjfkvQeggy2E0XjNpksY2HXWms7a9Hd0zpXmmQgG1E/2IX5k7h/4j0I7f8FnADrab5r0DQbj12bM1nXMremvpvtObbIH8cGpA5DsD6YqHy
5pvHbTvbmN8elR0BmAjsZrNtwNsPM4eLcjGKq0zvQ1sFPFVK2N6efJPvpaOMJ86ObA6cVy/qLOABQ6bp70CXBjMYDxeqFRu56AqitAT7cuPtkj6vZo4Zyf
3Xjt5jeLMfIrFG0GoNBw9Ya/9tYkZnHwR/VS4k4wkOWgkp7qtjD1u+2m7EH28bdLKOzzeH1Xx8xiO39JZgA6Om4a/6/g7BYOXmNN6+xOuQzQ5Fypn+wTNX
4A6AXY1Q3XbvxpMUd9HUWfAehouGbzHQnOZzHGXlPVYIWWnrM3YLdtjT3qJ/tEgB/gryU4n1lK5y/5DEDBnKV13DThIoDfAmCoHiS82rBeUL9bi5ns40YF
8mM3uDnqb7o3UyHPQqKkMwAF84OaO5sJnpgG8HvVcbDSjLPuJ8uKOla00NreijvUT/apSH4IUc37TB9o/LdN9/SH8/fbDMCL9hsnzGIwruPAPLOaufB+mT
psgdpkj5DwgXFzdfsEWOyHjdduWlnI0TwXFCwZqBAwAwEM4wYWY3PESC8vycj8eWqTPURVZu0+SQW1ASwHi/1bOTi+PRsvhOMWGh0/HvspHo9dD445hX5v
AqEfsJwZxg8a/n3rin743WlRlgFAYf/Cg4dUVbEFLMYWcG58jjEW05V07NwCfdWgKe1Qv9TgI/s4q8gS8IMx1sc5XkAstqivO/HHgQu37Ck3xy/rGYAfDt
w6ckS8r3oB5zgFHJ8HYw3OtQFdXkrTULOrzVK/vYdA9tGuGCp5ivz5wcA6OPgLLIblvd14sJydXkdZzwBSgS+cUdNe3fa5GPgcA3wOY2x61O+N0ue3r0Y6
OvtFvk/NGNYaYMvBsbyxd8ALpk5mStKWKSoyAHixe+HUg+pqO6awBJtqxNgUZmAqY5jIgYEMaOJAI4AmAIPL9HsglBf2AmjjQDsD2hiwn3Ns5Iy3xDiaOa
tq6eqtbh66sLm1vP5sAoFAIBAIBAKBQCAQCAR//D8oGWkQuCP9ygAAAABJRU5ErkJggolQTkcNChoKAAAADUlIRFIAAABAAAAAQAgGAAAAqmlx3gAACatJ
REFUeF7tW3tsHsUR/+33jF9xwK/ECcZJnbaxIXGq0FQN0LgQFeIUqkaEkpZQIdqqqipRpQn5ow+Xqmqrhn9a9Y8i1BeUQkgfIQ4RpRGUkIoUIT8CSUAhSY
2bYMctOOazsf35ptrd272983323fedUex2JGs9N/fdzczOzszO7AH/48CCyk8HP3cDQBsB9lEQasFQA6BE/J4IYPxRBPBHatyGGacjA6APDOdAdBQWHWCb
9jwbRLYpFUDPrk9guPoexNi3yaJaxhiICLNiBJ1jYN9DUd8vWctz2VzK8FUAtbXFsObEFjDrfoAtJxAYGNSoJ9Zz/RKlvw6yvoXWvXv5/HkV4a+Ap267nS
z6FWOsSMy4El5ZwOzDh8FoK2vdu29aBdCTmzcTY3vAEHP0pczemXux5g1cKucSpoNZANvKPv3E46YSXBZA+zavJEYvqpmXQjprfg7gI8zCOnbrHzqUErQC
aM9tcUpnu8FYYxDvOYvhFfZevJlteWKCyxBTgljp7JcANBJZMozZI1kSV9fnAP0qSFkFCAugfbeUEWJvgFAlcEVQYXyO4QD6WWp0Odt48KK0ACu2mSyrio
vOZ1gEPG4BcxQHqHpiNP1ZLnpCyE/WepHAWTyji3Y8cvLf+P0L59H/zmgot1G9II07rl2EdSsqZoQvButjAH4tFMBA9XzChdMXSmBABHh2wsI9Pz+GzKjw
N6HhUNcAuh64FqlUPBJ+TPkI+LB2gkRWvTR3O5CLsXD88In/5C08B664I6+9LZ1yBPyY8jHQQjMKLBRE4e2NlxWItzRdjpuaK0PPvIKbmyuxvulyR/gC+T
F/D8sSChBLABalVUIgw4IMD9r727gTNoLTH/xKE870DeP8YDgfsKg8jfqaYjAxMXa40mEr+PtNeczfAyh3FCDMSyd6KuGLbFxaU4T66qLwz5thvrQCuOOz
s14B2iEql6AcYp74/pf68UB7D073jwRaDsuqi/DNTXVoXVM9I/woebQPEJrm3t/2A1LzZJsf3w0WRg8jPAeuqN3tPZG9Pxf/jgXoqbUtwJ4n76guhKUb28
YQ4EQhc5NpuyjfMSx/2gLEL20lqCgQJb699Qosq54XWHh+7/aNV0gh7agUJT+mvMJJjj96I+mSnvL+fiU+w0LmAj1xx1+ZnQnKDNBV61O4d1T1gQD07ASh
8+wQssLAwtcSk/EYVtWVIJWMzwh/hg/gGx+bSW12heHHezO4/WcnMPRefmmwgrJ5cTz+9RVoXFIilRgRfwrkblAkf9zr20IrXL0sD/qTLw8ULDwHrkD+rK
j5Uz5FZoLKAuxFLkde45OWodxrGHpjbXFgpzcdiGfxNDhC/lRuKRWgzF1lQ3Lb5EoF1Rp2Usap6RuayrFr0xIcfm0QWaFHlVgHHxOxGK77UBk2XLUg9PsD
8a/UMP7b66V/F7wp95+rNDR36Mltz8soINIA1eSwLBkNNG577wD0wUwWB7rfRv9F3ogJPtPurU3u31XPT2Hj1eW4rDSVF3+in2HIx0EoQJbBuNBmNAiHc7
4/89OTODswNt2SLggeei6FQ/c1IsZ42yJ/frm8HEQUkN6eK8GOBnngHf98d8aF53BmYAxdPZmC+VUOXihAlL69o6iM+1xX93nozXXFWFqZKmh2g0B9RQqr
lhTJZRuCPz/59BIQwB/G1769RpQX1fg0dF64+OPXGnDg2CAuDGV1tPBGj0Lw6vIkbm6aL3xUWP58+dcVIRHv5UPF2tC4zLyC0hcUx/H5tRW5woePY1SQy/
HloOfJ3yT5HAVwi3IcoXKIZkt8Kjo3jhdOXURHz4jjnXO0zgu9zjn9SF0JPt5QIvIE53nh+dcKMKOAI/R0SnHov/hbP37ydH+QJRwRXMCOT9Xgq+srPZOl
lGDvGaZUioRJUcDsDJnRQEUJP/ozr16MSLDg8Myrg4H5myyH6nzZCtDeVBVFlHcNiG9oLAvOeUSwoXG+rvOH5Vfd7xsFdK5ve/0g+Jevq0DTonno6B2xmf
JzeNFkhjw9W11XjHXL5AYpCH+y0+XeuwjccYJmR0gmQwICjnEGXL+8RPy9rxCQv5z3mQoQ3tR1BkhtBnOdEXLTh8cm8PDRd3D41DAmeIWZg7FvigJPxBjW
NRTjrrWXYV4qZpfyg/HnJ58RBey+AN/4CO+ucNsQNJ6bfujku/jxXwZm3ACOnB5G7fwEblk1X5UxDH7D8W9EAV73V+cCVB9A4jJ5mJ6+v/v9iwTtx4Y0v0
H585NPK0B7e08X1n3dKVH7Xb+3pQJlusM4c8DfcW8Lb5gqfryj0U9wlfon8z/ZCSrHJ4oeNuQ89uqmr1iYwks7l6Krd0RUgcP+Psj9CcawanEayUTM7djy
4FeBXRAxOTa8vymkCTnuT8aANXVFMzf9IfkJcr9dE4y2O/zK+VG0HRxAZ280xZHVS1L4zk2VWLk4HWkXm4NdD3AaoKqRWMj4m6ODkQnPoaN3DA//Y1A2R+
xGbRSj9gHyYeqMkDny+oATEl3FYnFfDrrTzowM5K7Py2ee/Kkdv7YAolHnDI55TEYdlTPP6ExPv/OaMjQvjq46xJ+17Zoy9/EdvaHxHOsJwJ/sMNGgtgAQ
3gLoSj1d5mkJP5iGfvWiNPZ+kX9PkQPyfb5yvvn+XoHMeN8yFMARQwFeL++FEPTxCUL3uTGMq/Q4ICRjDCtrU0jyjUYB7/cFwT9zKaCTQGud7rDaZKkvRP
LDT/aNY+sjFzA05gmzAaEsxfC7L1ShcWHS9v6F8eOSD1an9gGMZf/sTntth6PTYIk7aWcw+v7jmbyF58AV1348o71/2PdPxT+IHtMKSH/jjaeJqEMeFLE3
FFxIDx6W3liVDDjXuWFFVUJu0MQZpmj4A9BVvP3Ui9oHcMvK7Kb7QfQnflF3YVUurbqyIfFPNqSw4xOlOHJ2DNmQPkBsfetTuKGBJz9OBygS/hi1aX+o/u
ETP7L7Ay+DaPWkL0PUxt7VPTa+JJlFdLKoq+S+081Kbv3BhMwpJu4GaESVi9THEnrjbX88MWvpZI1QjLaZC04rgEPpzrOdmMBdwsxCFkZnwf08d72zdMeZ
blMBvp/NZX5UfysDPUpAsbtPwI3daJ27mh+qIX7p0blVU4y2lOzsafe6W18FcMj88MrVDHiMQB/MLXQuYS+d6xas18ESW0p3nenyCs8hpwLEMmhDYjhddz
eIvguwWveJz4grnlE/j7FzAH2/ePTNh1gbwn066wdDP1jcEkeslYC1jKGWiGrAGD+7Ft2xck+UCYozxjJE1McY+xeI/s7i7KmiXW8+7yvI/8EN/wV3zYlQ
I7mEQQAAAABJRU5ErkJggolQTkcNChoKAAAADUlIRFIAAAAwAAAAMAgGAAAAVwL5hwAAB2ZJREFUeF7NWmuIVVUU/tY5Z64zzjjm+BgdG0sTtJdpGioFlT
8UK1Ira4LIAqEHghjRgwgkKKof9qPQKKEMTMvUFMJeVFBIZaaRiolOMZOWmZOOd7zO7Zy9Yu199r3nXu/j3Dujuf7sWbPP2eux117r2+tcQkziT9paEdA4
EFPMV6ojJobL7TRnfWecBYoqw5+2tcBXywCaBuAaAEPiLNiP9DeAn0D0PVy8RrPXHym0dkED+KN7HmRWK4joIgaDiMDMIBD+Fx50AuBldOuGt/ONyDGAt7
S1wPNXM2NuRtlQaehHI0ZYY87nPPM2Ut5impfdDSfHItdfyQHPBTOYFYihR+FheWX4/2UemKuc9Iqozpkd4C0L2phoXT/G8DkjYr6X5m1eLwK0AbzxjlHK
U3sJNETHuo35C3V0qIs4uJrmbT2iQ0i5wSJiHqLDQo7phT4q1aSY7hfdPb0NzDMkzIlMuFczdh5L4cMdR5H2xQly3O2xzx1rXAcLpjdj9NC6quRY/cCYkT
GAmTUjk3pURmqWN1YVm0+nA9z2wg50Jf+NFferP+/AjpevR41ncgiXWb/QPFFoAL9/y0jF3GxjP2NiuKjlJfvImSg0L4adSvmxlBeSZzlQgJtdr9T62nl5
8llxs+juBQ7PID0ph0E8XXgsNZ9wgTVLrsLOQ90ItEuLxA8DrgNMHdeIRA0BkpJDedXI94HJHjOf0DEra4lDVJiFKuSvnzAE08cPxs72k5AILGSE6xCmXD
oIiRo3lFO9PBPmfMYTM9gx2up/6rNQOf9vwLhx+Q843NVbMpRGNw3A589MwcC6mj7J0972EanEsp3iNmtFhfwXPx8vq7yQGPjRruMmfPogz7yv06gPqLAg
Z9KMTUfxxzmTmrB41ijs6ewx4VOICLiqtR4Lpw8P4Un89cPQyB3hmzqgsU0/oM5nF1waC7X2lzwJo8wZ0KgyDB9tTAX80+8dwnvfHoNkxjgkmahtxgg8f8
9Y478K5WWeD/QZ8KUSmzyrUSdnUGiWLz6/tzOJd7fHV15IDF27/S/s60yG8qqTL7rrUihFTPshNMBC6CxffP6KljpcN65BY6i4JM9OG9uAy1vqQmhenXxz
iKWAukb5atCn7NiGJROre1/XH1Phq5LvOCYLsSJTCfW10RYXszNRPjqf7PWx6YcudPXEhxCFaGi9h/lTm9BY51UkX+vrh1lIQ2hbeS0aLcM/tvY3fLavO2
7UlKSvD3TjjQcuy0WncfSxcNqgvQgqtGjUosQCfPcZjXr6hbpTspY4MUS9MeSbq5hOo75BWJmXQ9RZhn9uXgu++CWJVDrIQan5qLYcX+sRZl3eGAK7COqM
o4/jmkJmDpJBoeYoyIEuziulkOwNcM3FtWEeDx0SkgWjcXkNr3XTQKpPefkZ/XLPQF4WKsEvXNWOHztS/RI+lq4dU4eNj16WzUZx9IFjCplplZidKDfuO5
zqd+WFxCF7fz9dVn5UP42F5Ag4jikkJh9bPBBJR2GgyPwVowbgidnD8c3BHgTxa1dJkovZDePrcWVLbVn5ufoBlFo17SaH+Mt+jYfzRIrpZgOn2ckCpBLt
w2g7cdPuE9i86xR8yRZ9ILml3TmlEfMnN+asH0cPwGahHBRq0KHOTtqYs/mOrl48vvHPvNxTPW1v78HU1gFobUoUlFdMH5BUYkEC+gyE/ZtIDjSQOrzoR+
abB7kYNMDBqd6+ed9SQ8LRa2pUHEN+piEaSCHTISR+juBJe/HJ/GFWteomXMJXS8fgl7/Smb3KrQT5lF8ZsiSSJ4yo0WsaVBw2BCI7b63KuCvzR2BvZOYi
XxoV5s4PrnUw/ZI6/P5PGlv39CAd2HAr3JHL77TUOITbJzVg9GDPyC2LSs/WT6w3lVj3QgugUItGi6BUaSMuWH0EXadjXsXy6K3vTmL7slZ4bliBdfGKoO
Ay8sVlGgsJrs6iUFsPbI80j4/MC/SQdkq1lPYZKlDVy2eCFySc/W460gfSqDQeX+MAKxcOw86O3rIdufyOrxQvyTwJz4RPpi9VgfwgofZrUJp6ZeKfzNwc
7X2WQ5H5891nfOw7KgnBNoLNzhXirxyV0JmnL/KY1dGBjx0YadoqKthNoDnRvpD58pHtw5TiDx7rxV1r/kYyHS+cGhKEDxYNw/hhiTDrmAQQV565GfJueU
Vf6gnYbYqZ+bhR6bh+1+nYyguJoet29VQsJ0ev0ACzAwG/SYQlzKreOCLM+7ZCl+EfmTkQJ1MBDndHb2n2M4elLD+60cGjMxtM7Fchjxk9jktvhM431PPS
uIeJsEozNnYLCL8Q5h0Hj9Q+3v56jgHGiLEfEzCn2rR4XoixYeBTv95tZeV+J/bVg6zUP/Y7sB4j34UvAP6PNAcPRR1V8KcGyRfH3EegV8F80dkRHEZRFr
KYqDqXPOOE42Bp3VMd7+TvckEDTDi1tlCAtcy4qdhXS6v1uZ3nbfBocf2TnfF/7BElXj684YznDVWUGKpU0ChpSxD4uRyVE3Q7jOO1vn+clh9L5ns9Sv8B
pm/BOiOszqoAAAAASUVORK5CYIKJUE5HDQoaCgAAAA1JSERSAAAAIAAAACAIBgAAAHN6evQAAAO2SURBVHhetVfNS1VREJ8572ol1R8QWGqSIqZi0cciWr
SIFq3CTZs2bVoFKUWUZhaI0AcRRNCqbS1CCFq0apfYh0KJWX6G0B8QJfnuTMw599xz7vXe53u912wO8+ad+fid+boIGcQvz7ZAgbpBYQcQ12X9p2xiXgfE
GVDhFJ58vpi+h/4P/KqvDUg9ZeDDKBI2Ujlqw/MEKDiHp55/sXa1Azw8rODApwFAvMnMWxERmFkbZRbjNeQB1hDgOrzrvI/Dw2QcGD/TxciTAFBfNrTV0R
9EPoSnX0wjP+ur5y3FSWbucpHaiP/fCcDT+LGnN4DCWi8TdiGIMTJvLrBn8I3nX5cV98qTE5n3U/q7Yf/7Q0EI0I7MRugePZsvl8rUR4DtAVLYZFJRMk4Q
yD9XHh83clMX+SeFZelDpqaAiEDJW4s/+s3JwJfD777wpiQOy4+Olbyf1K8gUEBR4AhM+vFj+DWv4zTPY/mS5MGfed/TD1wEjYCOWE6b9T4PnJAvPTwaJZ
j0CUEqkluewqS+1H39v1i/gkCC03Dr7Beh8NHp8U0X35abgpqWHxwpqU/skCAAVDTw6o5nnDB8FKEVVEgaiUhPnn6ACAFAV/9xI4gQsfzSvYOVuaBzwQ6T
KJciVkerDVCEgPIRcEhIBE39HyoznKLFO71+e0kgjToHtCNJBJzj1uUqiMnTlwAYSBAgKuqs1GSnn7WHCAtjXW5mZ8htoubd19UV67Nt3pAC9KrAE9q8a7
7yqYrQHS2MdrpnsLMGBQHtgNS/X4J2ENUA/ojMrLEl7unXDuhOaDueewahhdvtGxHwNqVMypBLSepcS+k3DhRJHsPVPbn6lypoGYy3p3+i+ZF93kZl2rm/
d3gIJPcBAcrO76ooroKN+iXZzCzQsG3cB8TT+RstiT3BZqjtlF5hp/YJE6nkmEmyDP2mCggY7UCJBlPG2TqyVBEQ80PNbvTm6CVBQFeBzgFvH7B7gXdWSm
4W5OsVZAJmnoUwmve2Z0ew+fy3a43Oh/SAyuK9WZClT4wj0dugQOGULOduU0k9R4pvHV0tCcbXq7vihdRsVvn6wrBuSm0ZmJtlonHtsUS+2bkZbXbfyonH
t1+e+aHb9K+7exsh5M8AsCPObkspeGshVwp/ciFob7g0t6rETkP//HdgGtIJGXtIpoRSfI3kg2I8aoyO1saa28Kw+BQRD7sNKbMN5JX/Jr/jRFGpczuvLC
Y/TtP0+9aeZsawh5E7ALC6z3PAdWSeQS5MbRtc3vB5/hdh6bNCzpKB8QAAAABJRU5ErkJggolQTkcNChoKAAAADUlIRFIAAAAYAAAAGAgGAAAA4Hc9+AAA
As9JREFUeF6tls9rFTEQx7+TRlrb/gVK1VKhoB6KCEIFoVd/ICj14sWLoOhFRaiiKAqtinpSqmdvKioI3gQP9lBQ6EVE7LM8FMGrPPTQTUYmk+zue2/fay
sOC9nsZDKTmU+SJZSEn0z2oL9nNwzGQRgMKg/AlEe1SNIzGgC/w/qf72nibZZGkbwwg/D66CTAdwAMMQMUNCqpz0AwWEH/Dczn6cCzp2KrDl4dOcnMs2FW
8UYEzmeN3krtavQe/lTPwRcPiV8eGmLCJzANpAhbJTiTQFJEJRFn+Uqb9Q0y2XbrvdtPMAMMX0SmiQj9oRNvuhQAqD+agCEDjuM1mGA/yN7ss2AeY3Z5hE
1F7xh3IcSMTvZgjFl2rpegOU+5Lbf1B3tjodv1xhiwc5V2Oh96LbwsTliT+uryYsrz/uYzc5Vpqt8frxyf23uGhVsOTFZDI9/VeaVIcCy1K6Fchs4AFuzl
USc+riCULK0AWLq3SzdGUcDQ99lyUSVJV8k+jHcM6zMHMjq55l51w+c+dKWnVZbu7myy1/lMXIFCFKIut2sS79vsPTwsewehKG2jRFPt5o7wPfVb9YH7Mn
0uCxHnNAa9gVWOfe5CZHjq45qCT1Kb3lakKdbQcpZFikrlrzwUVhYJVlKlVGrCZSeDfURNdahdHw0p6XLetaFpBJSw6RCo1CNKKMo/RooENSKMXF1cOeSS
1K6NaHqifaLSwmexXP+XIlmAcGURKIqnoVAR3S1e3qSUSD3CE6lpaWWmMC7SWNaLxpLneYY7rhlLO7nYD1unv3dN1ZeLG/Prr9WegHnr2S2QRBhSr2dPcb
YU+6OjBGqq7dlgQciiP7eHH4PoWI5nfunGy+Mf+kQ023fh6+n8vvs9s+UsCLeYeZ2uoPlsake2o36ZCJf6p+ryA6GXfpJfNzaMGmMPE/weAgbTH8lqWgIa
DJ6znp/3XfnxOc35F2ab7i8po6gxAAAAAElFTkSuQmCCiVBORw0KGgoAAAANSUhEUgAAABAAAAAQCAYAAAAf8/9hAAABfklEQVR4XpVTPUsDURCcuTtIES
wlhRiMaBFBRUSwtPMXpLW1sVGsVLCKIgiClZV/wUKwtRe104AQDbHSVgKSu/dW3sclniRy2WbZj7c7M7dHAJCb2jgYbgOyCJEiEADQAANANP7EHZBPCLqn
XL/6pFzXJgTqAWDJDMtv/CC4HGnV3SJYEhGQxAi+JAF3Iyq1ZB6BgHEgMbl5OxBI+2LN1l0/IUqqkY7jAoPs5qGmVQYhyEIkJqkFBGEAGGudr9o4NYGvJ4
lN6TQGEEG5pIE1tXOfS8PW2UqPhh2Qbs5r4peah5GF5QV8O1nwHJ2g/a+Sje1SUw8MBe0CY5X9Ri4Qr/Wq69NApJPECzgCEaWssEIvontKNA8r1lty/3hR
sa2bIV4DRzLlPFN/H0ileVDuqe9FQiA6eZQkhoFl6IhSw+/I19N+SZI7fh+Xp3UYvohI6I4pPar+cTlS2TwgioHM2nP7OirPhYINoZ4nWEwhpD/y75hghy
INRV6O7bWffwDdWfr0mTbd1wAAAABJRU5ErkJggg==
"""

PAGE = r'''<!doctype html>
<html lang="de"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Druckarchiv</title>
<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 32 32' width='64' height='64'%3E%3Cdefs%3E%3ClinearGradient id='g' x1='0' y1='0' x2='0' y2='1'%3E%3Cstop offset='0' stop-color='%23ffb758'/%3E%3Cstop offset='1' stop-color='%23f5851c'/%3E%3C/linearGradient%3E%3C/defs%3E%3Crect x='.5' y='.5' width='31' height='31' rx='7' fill='url(%23g)'/%3E%3Crect x='11.90' y='5.60' width='8.2' height='2.0' rx='1.0' fill='%231b140b'/%3E%3Crect x='12.50' y='8.50' width='7' height='2.0' rx='1.0' fill='%231b140b'/%3E%3Crect x='11.20' y='11.40' width='9.6' height='2.0' rx='1.0' fill='%231b140b'/%3E%3Crect x='9.40' y='14.30' width='13.2' height='2.0' rx='1.0' fill='%231b140b'/%3E%3Crect x='8.60' y='17.20' width='14.8' height='2.0' rx='1.0' fill='%231b140b'/%3E%3Crect x='9.20' y='20.10' width='13.6' height='2.0' rx='1.0' fill='%231b140b'/%3E%3Crect x='10.60' y='23.00' width='10.8' height='2.0' rx='1.0' fill='%231b140b'/%3E%3Crect x='11.70' y='25.90' width='8.6' height='2.0' rx='1.0' fill='%231b140b'/%3E%3C/svg%3E">
<style>
:root{--bg:#0f141a;--side:#121820;--card:#19212b;--card2:#212b37;--line:#2b3643;--tx:#e8edf3;--dim:#9aa7b6;--acc:#ff9b2f;--acctx:#1a1206;--ok:#4cc38a;--view:#1c2530}
*{box-sizing:border-box}html,body{margin:0;height:100%}
body{background:var(--bg);color:var(--tx);font:15px/1.5 "Segoe UI",system-ui,sans-serif}
button,input,select,textarea{font:inherit;color:inherit}
button{cursor:pointer;background:var(--card2);border:1px solid var(--line);border-radius:8px;padding:7px 12px}
button:hover{border-color:#4a5a6d}button.pri{background:var(--acc);border-color:var(--acc);color:var(--acctx);font-weight:600}
button:disabled{opacity:.45;cursor:default}
:focus-visible{outline:2px solid var(--acc);outline-offset:2px}
input,select,textarea{background:var(--bg);border:1px solid var(--line);border-radius:8px;padding:7px 11px;width:100%}
select{width:auto}a{color:var(--acc)}h1{font-size:24px;margin:0}h2{font-size:17px;margin:26px 0 12px}
.dim{color:var(--dim)}.sm{font-size:13px}
header{position:sticky;top:0;z-index:5;display:flex;gap:12px;align-items:center;padding:10px 18px;background:var(--side);border-bottom:1px solid var(--line)}
.logo{display:flex;gap:10px;align-items:center;font-weight:700;font-size:17px;width:212px;flex:none;color:var(--tx);text-decoration:none}
.logo svg{width:28px;height:28px}header .such{flex:1;max-width:620px}header .r{margin-left:auto;display:flex;gap:8px}
#burger{display:none}
.wrap{display:flex;align-items:flex-start}
nav{width:240px;flex:none;position:sticky;top:57px;height:calc(100vh - 57px);overflow:auto;background:var(--side);border-right:1px solid var(--line);padding:14px 10px}
nav a{display:flex;justify-content:space-between;gap:8px;padding:6px 10px;border-radius:7px;color:var(--tx);text-decoration:none;overflow-wrap:anywhere}
nav a:hover{background:var(--card)}nav a.on{background:var(--card2);color:var(--acc)}
nav a span{color:var(--dim);font-size:13px}nav .t{margin:18px 10px 6px;color:var(--dim);font-size:13px}
nav details>div{padding-left:14px}nav summary{list-style:none;display:flex;align-items:center}nav summary::-webkit-details-marker{display:none}
nav summary i{font-style:normal;width:16px;text-align:center;color:var(--dim);cursor:pointer;flex:none;transition:transform .15s}nav details[open]>summary>i{transform:rotate(90deg)}
nav summary a,nav .leaf a{flex:1;min-width:0}nav .leaf{padding-left:16px;display:flex}
main{flex:1;min-width:0;padding:18px 24px 80px}
.chips{display:flex;gap:6px;flex-wrap:wrap;margin-bottom:18px}
.chips a{padding:5px 11px;border-radius:7px;color:var(--dim);text-decoration:none;white-space:nowrap}
.chips a b{color:var(--tx)}.chips a:hover{background:var(--card)}.chips a.on{background:var(--card2);color:var(--tx)}
.bar{display:flex;gap:10px;align-items:center;flex-wrap:wrap;margin-bottom:16px}.bar .r{margin-left:auto;display:flex;gap:8px;flex-wrap:wrap}
.seg{display:inline-flex;border:1px solid var(--line);border-radius:8px;overflow:hidden}
.seg button{border:0;border-radius:0;background:none;color:var(--dim);padding:7px 12px}.seg button.on{background:var(--card2);color:var(--tx)}
.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(220px,1fr));gap:16px}
.card{position:relative;background:var(--card);border:1px solid var(--line);border-radius:12px;overflow:hidden;display:flex;flex-direction:column;cursor:pointer}
.card:hover{border-color:#52637a}
.pic{aspect-ratio:4/3;background:var(--view);display:flex;align-items:center;justify-content:center;overflow:hidden;flex:none}
.pic img{width:100%;height:100%;object-fit:contain}.pic.foto img{object-fit:cover}
.ext{font-weight:700;color:var(--dim);border:2px solid var(--line);border-radius:9px;padding:9px 13px}
.card .b{padding:11px 13px 12px;display:flex;flex-direction:column;gap:3px;flex:1}
.card .n{font-weight:600;overflow-wrap:anywhere;padding-right:20px}.nb{all:unset;cursor:pointer}.nb:focus-visible{outline:2px solid var(--acc)}
.clip{display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden;overflow-wrap:anywhere}
.tags{display:flex;gap:6px;flex-wrap:wrap;margin-top:auto;padding-top:7px}
.tag{font-size:12px;border:1px solid var(--line);border-radius:6px;padding:1px 7px;color:var(--dim)}.tag.ok{color:var(--ok);border-color:#2c5f49}
.star{all:unset;cursor:pointer;font-size:20px;line-height:1;color:var(--dim);padding:4px}.star.on{color:var(--acc)}.star:focus-visible{outline:2px solid var(--acc)}
.card .star{position:absolute;right:8px;bottom:9px}
.list{border:1px solid var(--line);border-radius:12px;overflow:hidden}
.row{display:flex;gap:14px;align-items:center;padding:9px 14px;border-bottom:1px solid var(--line);cursor:pointer;background:var(--card)}
.row:last-child{border:0}.row:hover{background:var(--card2)}.row .pic{width:112px;border-radius:8px}.row .m{flex:1;min-width:0}.row .m b{overflow-wrap:anywhere}
.row .z{color:var(--dim);font-size:13px;white-space:nowrap;text-align:right}
.empty{max-width:560px;margin:9vh auto;text-align:center}.empty p{color:var(--dim)}
.path{display:flex;gap:8px;margin-top:14px}
.stat{display:grid;grid-template-columns:repeat(auto-fill,minmax(150px,1fr));gap:12px}
.stat div{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:12px 15px}.stat b{display:block;font-size:23px}
.pro{display:grid;grid-template-columns:minmax(0,1fr) 300px;gap:28px;align-items:start}
.side2{display:flex;flex-direction:column;gap:14px;background:var(--card);border:1px solid var(--line);border-radius:12px;padding:16px}
.side2 label{font-size:13px;color:var(--dim);display:block;margin-bottom:4px}
.md{overflow-wrap:anywhere;max-width:75ch}.md pre{background:var(--card);padding:10px;border-radius:8px;overflow:auto}.md h3{margin:14px 0 4px;font-size:16px}.md p{margin:8px 0}.md ul{margin:6px 0;padding-left:22px}
.warn{background:#3a2a12;border:1px solid #7a5520;border-radius:9px;padding:9px 13px;margin-bottom:14px}
dialog{border:1px solid var(--line);border-radius:14px;background:var(--side);color:var(--tx);padding:0}
dialog::backdrop{background:rgba(4,7,10,.72)}
#v{width:min(1500px,96vw);height:92vh;max-width:none;max-height:none;overflow:hidden}
.vw{display:grid;grid-template-columns:minmax(0,1fr) 320px;height:100%}
.stage{position:relative;background:var(--view);min-width:0;min-height:0;overflow:hidden}
.stage canvas{width:100%;height:100%;display:block;touch-action:none;cursor:grab}
.stage>img,.stage>iframe{width:100%;height:100%;object-fit:contain;border:0;display:block}
.stage>.txt{height:100%;overflow:auto;padding:24px 70px}
.stage .msg{position:absolute;inset:0;display:flex;align-items:center;justify-content:center;text-align:center;padding:30px 70px;color:var(--dim);pointer-events:none}
.nav{position:absolute;top:50%;transform:translateY(-50%);z-index:2;font-size:22px;padding:10px 14px;background:rgba(20,27,35,.8)}
.ctl{position:absolute;left:0;right:0;bottom:12px;display:flex;flex-direction:column;gap:9px;align-items:center;padding:0 16px;pointer-events:none}
.ctl>*{pointer-events:auto}.ctl .k{display:flex;gap:7px;flex-wrap:wrap;justify-content:center}.ctl button{padding:5px 11px;font-size:13px;background:rgba(25,33,43,.92)}.ctl button.on{color:var(--acc);border-color:var(--acc)}
.sl{display:flex;gap:12px;align-items:center;width:min(640px,100%);font-size:13px;background:rgba(25,33,43,.92);padding:6px 12px;border-radius:8px}.sl input{padding:0;accent-color:var(--acc)}.sl span{white-space:nowrap;min-width:150px}
.panel{overflow:auto;padding:16px;border-left:1px solid var(--line);display:flex;flex-direction:column;gap:9px}
.panel h3{font-size:14px;margin:12px 0 0;color:var(--dim);font-weight:600}.panel>button{width:100%}.panel .n{font-weight:700;overflow-wrap:anywhere;flex:1}
.kv{display:grid;grid-template-columns:1fr 1fr;gap:9px}.kv b{display:block;font-size:16px;overflow-wrap:anywhere}.kv span{color:var(--dim);font-size:13px}
.fil{display:flex;gap:10px;align-items:center}.fil i{width:18px;height:18px;border-radius:50%;border:1px solid #fff4;flex:none}.fil div{flex:1;min-width:0;overflow-wrap:anywhere;line-height:1.3}
#set{width:min(680px,94vw);padding:20px 22px}#set .li{display:flex;gap:10px;align-items:center;padding:8px 0;border-bottom:1px solid var(--line)}#set .li>div{flex:1;min-width:0;overflow-wrap:anywhere}
.step{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:16px 18px;margin-top:16px}.step h2{margin:0 0 8px}.step p{margin:6px 0 12px;max-width:75ch}
.prog{height:10px;border-radius:6px;background:var(--bg);overflow:hidden;margin:10px 0}.prog i{display:block;height:100%;background:var(--acc);transition:width .4s}.prog.un i{width:35%;animation:un 1.4s ease-in-out infinite alternate}@keyframes un{to{margin-left:65%}}
.ar{display:grid;grid-template-columns:22px minmax(0,1fr) 170px 120px;gap:12px;align-items:center;padding:9px 14px;border-bottom:1px solid var(--line);background:var(--card)}.ar:last-child{border:0}.ar.aus{opacity:.55}.ar input[type=checkbox]{width:17px;height:17px;padding:0;accent-color:var(--acc)}.ar select{width:100%;padding:5px 8px}.ar .n2{font-weight:600;overflow-wrap:anywhere}.ar .q{overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.det{padding:12px 16px 16px 48px;border-bottom:1px solid var(--line);background:var(--side)}.det .fl{max-height:300px;overflow:auto;margin-top:10px}.det .fl div{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1.3fr) 70px;gap:12px;padding:3px 0;font-size:13px;overflow-wrap:anywhere}
.tab2{display:grid;grid-template-columns:repeat(auto-fit,minmax(260px,1fr));gap:10px 34px;margin:14px 0 18px}.tz{display:grid;grid-template-columns:minmax(0,1fr) 70px 80px;gap:10px;padding:3px 0;border-bottom:1px solid var(--line);font-size:14px;overflow-wrap:anywhere}.tz span+span{text-align:right}
.bulk{position:sticky;top:57px;z-index:3;display:flex;gap:10px;align-items:center;flex-wrap:wrap;padding:10px 14px;margin:10px 0;background:var(--card2);border:1px solid var(--line);border-radius:10px}.bulk select{padding:5px 8px}
@media(max-width:900px){.ar{grid-template-columns:22px minmax(0,1fr)}.ar select,.ar .z{grid-column:2}.det{padding-left:14px}}
#toast{position:fixed;inset:auto auto 26px 50%;transform:translateX(-50%);background:var(--card2);border:1px solid var(--line);border-radius:10px;padding:10px 18px;display:none;z-index:9;max-width:90vw;margin:0;color:var(--tx)}
@media(max-width:900px){
 #burger{display:block}.logo{width:auto}.logo b{display:none}header{padding:8px 10px;gap:8px}#scan{display:none}
 nav{display:none;position:fixed;z-index:6;top:55px;bottom:0;height:auto;width:min(290px,85vw)}nav.auf{display:block}
 main{padding:14px 12px 60px}.chips{flex-wrap:nowrap;overflow-x:auto}.grid{grid-template-columns:repeat(2,minmax(0,1fr));gap:10px}
 .pro{grid-template-columns:1fr}.row .pic{width:76px}.bar .r{margin-left:0}
 #v{width:100vw;height:100dvh;border-radius:0;border:0;margin:0}.vw{grid-template-columns:1fr;grid-template-rows:56dvh 1fr}.panel{border-left:0;border-top:1px solid var(--line)}
 .stage>.txt{padding:16px}.lw{display:none}
}
</style></head><body>
<header>
 <button id="burger" data-a="burger" aria-label="Menü">☰</button>
 <a class="logo" href="#/"><svg viewBox="0 0 32 32"><defs><linearGradient id="g" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="#ffb758"/><stop offset="1" stop-color="#f5851c"/></linearGradient></defs><rect x=".5" y=".5" width="31" height="31" rx="7" fill="url(#g)"/><rect x="11.90" y="5.60" width="8.2" height="2.0" rx="1.0" fill="#1b140b"/><rect x="12.50" y="8.50" width="7" height="2.0" rx="1.0" fill="#1b140b"/><rect x="11.20" y="11.40" width="9.6" height="2.0" rx="1.0" fill="#1b140b"/><rect x="9.40" y="14.30" width="13.2" height="2.0" rx="1.0" fill="#1b140b"/><rect x="8.60" y="17.20" width="14.8" height="2.0" rx="1.0" fill="#1b140b"/><rect x="9.20" y="20.10" width="13.6" height="2.0" rx="1.0" fill="#1b140b"/><rect x="10.60" y="23.00" width="10.8" height="2.0" rx="1.0" fill="#1b140b"/><rect x="11.70" y="25.90" width="8.6" height="2.0" rx="1.0" fill="#1b140b"/></svg><b>Druckarchiv</b></a>
 <div class="such"><input id="q" type="search" placeholder="Namen, Beschreibungen, Dateien, Schlagworte" aria-label="Suchen"></div>
 <div class="r"><button data-a="scan" id="scan" class="lok">Neu einlesen</button><button data-a="set" class="lok">Einstellungen</button></div>
</header>
<div class="wrap"><nav id="nav"></nav><main id="main"></main></div>
<dialog id="v"></dialog><dialog id="set"></dialog><div id="toast" popover="manual" role="status"></div>
<script>
'use strict';
const TOKEN='%%TOKEN%%',LOKAL=%%LOKAL%%;
const $=s=>document.querySelector(s),esc=s=>String(s??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
let DB={projekte:[],bibliotheken:[],offline:[]},P={},F={},PROG=[],DATEN='',STARTS=false,WIN=false,SKRIPT='';
const mem={get(k,d){try{return localStorage.getItem('da_'+k)||d}catch{return d}},set(k,v){try{localStorage.setItem('da_'+k,v)}catch{}}};
const S={sort:mem.get('sort','name'),view:mem.get('view','kacheln'),pub:'alle',limit:90};
const ART={stl:'STL','3mf':'3MF',obj:'OBJ',gcode:'G-Code',bild:'Bilder',pdf:'PDF',text:'Beschreibungen',cad:'CAD'};
const collator=new Intl.Collator('de',{numeric:true,sensitivity:'base'});
if(!LOKAL)document.querySelectorAll('.lok').forEach(e=>e.remove());

/* ---------- Helfer */
const nf=(n,d=1)=>Number(n).toLocaleString('de-DE',{maximumFractionDigits:d});
const size=b=>b>1e9?nf(b/1e9)+' GB':b>1e6?nf(b/1e6)+' MB':b>1e3?nf(b/1e3,0)+' KB':b+' B';
const dauer=s=>{if(!s)return'–';let m=Math.round(s/60),d=Math.floor(m/1440),h=Math.floor(m%1440/60);m%=60;return(d?d+' d ':'')+(h||d?h+' h ':'')+m+' min'};
const datum=t=>new Date(t*1000).toLocaleDateString('de-DE',{day:'2-digit',month:'2-digit',year:'numeric'});
const ext=n=>/\.gcode\.3mf$/i.test(n)?'G-CODE':n.split('.').pop().toUpperCase();
const web=u=>/^https?:\/\//i.test(u||'')?u:'';
let tt;function toast(t){const e=$('#toast');e.textContent=t;try{e.hidePopover();e.showPopover()}catch{}e.style.display='block';clearTimeout(tt);tt=setTimeout(()=>{e.style.display='none';try{e.hidePopover()}catch{}},4200)}
async function post(u,d){
 let r,j;try{r=await fetch('/api/'+u,{method:'POST',headers:{'X-Token':TOKEN},body:JSON.stringify(d||{})});j=await r.json()}
 catch{toast('Keine Verbindung. Läuft das Skript noch?');return null}
 if(j.fehler){toast(j.fehler);return null}return j}
const get=async u=>{const r=await fetch('/api/'+u);if(!r.ok)throw Error((await r.json().catch(()=>({}))).fehler||'Fehler '+r.status);return r};
function md(t){
 const inl=s=>esc(s).replace(/`([^`]+)`/g,'<code>$1</code>').replace(/!?\[([^\]]*)\]\((https?:[^)\s]+)\)/g,'<a href="$2" target="_blank" rel="noopener noreferrer">$1</a>')
  .replace(/(^|[\s(])(https?:\/\/[^\s<)]+)/g,'$1<a href="$2" target="_blank" rel="noopener noreferrer">$2</a>').replace(/\*\*([^*]+)\*\*/g,'<b>$1</b>');
 let o='',ul=0,pre=0,p=[];const fl=()=>{if(p.length){o+='<p>'+p.join('<br>')+'</p>';p=[]}if(ul){o+='</ul>';ul=0}};
 for(const l of t.replace(/\r/g,'').split('\n')){
  if(/^```/.test(l)){fl();o+=pre?'</pre>':'<pre>';pre=!pre;continue}if(pre){o+=esc(l)+'\n';continue}
  let m;if(m=l.match(/^#{1,6}\s+(.*)/)){fl();o+='<h3>'+inl(m[1])+'</h3>'}
  else if(m=l.match(/^\s*[-*•]\s+(.*)/)){if(!ul){fl();o+='<ul>';ul=1}o+='<li>'+inl(m[1])+'</li>'}
  else if(!l.trim())fl();else{if(ul)fl();p.push(inl(l))}}
 fl();return o+(pre?'</pre>':'')}
const index=p=>[p.name,p.gruppe,p.text,(p.meta.tags||[]).join(' '),p.meta.notiz,...p.dateien.map(f=>f.name)].join(' ').toLowerCase();
const plain=t=>t.replace(/^#+\s*/gm,'').replace(/[*`_]|!?\[([^\]]*)\]\([^)]*\)/g,'$1').replace(/\s+/g,' ').trim().slice(0,220);

/* ---------- Daten */
async function load(){
 DB=await(await get('index')).json();P={};F={};
 for(const p of DB.projekte){P[p.id]=p;p.g=p.dateien.reduce((a,f)=>a+f.groesse,0);
  for(const f of p.dateien){F[f.id]=f;f.p=p}
  p.link2=web(p.meta.link)||web(p.link);
  p.s=index(p)}
 if($('#scan')){$('#scan').textContent=DB.scan?'Liest ein …':'Neu einlesen';$('#scan').disabled=DB.scan}
 render()}
setInterval(async()=>{if(document.hidden)return;try{const s=await(await get('status')).json();
 if((s.version!==DB.version||s.scan!==DB.scan)&&!/^(INPUT|TEXTAREA)$/.test(document.activeElement?.closest?.('main')?document.activeElement.tagName:''))load()}catch{}},2500);
function cover(p){
 const c=p.dateien.find(f=>f.id===p.meta.titelbild);if(c)return c;
 for(const a of['bild','3mf','gcode','stl','obj','cad'])for(const f of p.dateien)if(f.art===a&&(a!=='cad'||/\.(dxf|fcstd|f3d|f3z)$/i.test(f.name)))return f;
 return p.dateien[0]}
const words=()=>$('#q').value.toLowerCase().split(/\s+/).filter(Boolean);
function sorter(){return{name:(a,b)=>collator.compare(a.name,b.name),neu:(a,b)=>b.zeit-a.zeit,gross:(a,b)=>(b.g??b.groesse)-(a.g??a.groesse)}[S.sort]}

/* ---------- Seiten */
const pic=f=>`<div class="pic ${f.art==='bild'?'foto':''}" data-t="${f.id}"><span class="ext">${esc(ext(f.name))}</span></div>`;
const druck=f=>f.druckzeit?`${dauer(f.druckzeit)}${f.g?' · '+nf(f.g)+' g':''}`:'';
const star=p=>LOKAL?`<button class="star ${p.meta.favorit?'on':''}" data-a="fav" data-id="${p.id}" aria-label="Favorit" aria-pressed="${!!p.meta.favorit}">${p.meta.favorit?'★':'☆'}</button>`:'';
function ptags(p){const n=p.dateien.filter(f=>/stl|3mf|obj|gcode/.test(f.art)).length,z=p.dateien.find(f=>f.druckzeit),c=p.dateien.length&&!n?p.dateien.filter(f=>f.art==='cad').length:0;
 if(!n&&!c)return`<div class="tags"><span class="tag">${p.dateien.length} Datei${p.dateien.length===1?'':'en'}</span></div>`;return`<div class="tags">${p.meta.status==='ja'?'<span class="tag ok">Veröffentlicht</span>':''}<span class="tag">${c||n} ${c?'CAD-':'Druck'}${c?'Datei':'datei'}${(c||n)===1?'':'en'}</span>${z?`<span class="tag">${dauer(z.druckzeit)}</span>`:''}${(p.meta.tags||[]).map(t=>`<span class="tag">${esc(t)}</span>`).join('')}</div>`}
const pcard=p=>`<div class="card" data-a="proj" data-id="${p.id}">${pic(cover(p))}<div class="b"><button class="nb n" data-a="proj" data-id="${p.id}">${esc(p.name)}</button><div class="dim sm">${esc(p.gruppe||bib(p.bib))}</div><div class="dim sm clip">${esc(plain(p.text))}</div>${ptags(p)}</div>${star(p)}</div>`;
const prow=(p,d)=>`<div class="row" data-a="proj" data-id="${p.id}">${d?pic(cover(p)):''}<div class="m"><button class="nb" data-a="proj" data-id="${p.id}"><b>${esc(p.name)}</b></button> <span class="dim sm">${esc(p.gruppe)}</span>${d?`<div class="dim sm clip">${esc(plain(p.text))}</div>${ptags(p)}`:''}</div><div class="z"><span class="lw">${p.dateien.length} Dateien · ${size(p.g)}<br></span>${datum(p.zeit)}</div>${star(p)}</div>`;
const fcard=(f,o)=>`<div class="card" data-a="file" data-id="${f.id}">${pic(f)}<div class="b"><button class="nb n" data-a="file" data-id="${f.id}">${esc(f.name)}</button><div class="dim sm">${o?esc(f.p.name)+' · ':''}${size(f.groesse)}</div>${druck(f)?`<div class="tags"><span class="tag">${druck(f)}</span></div>`:''}</div></div>`;
const frow=(f,d)=>`<div class="row" data-a="file" data-id="${f.id}">${d?pic(f):''}<div class="m"><button class="nb" data-a="file" data-id="${f.id}"><b>${esc(f.name)}</b></button> <span class="dim sm">${esc(f.p.name)}</span></div><div class="z">${druck(f)?druck(f)+'<br>':''}${size(f.groesse)} · ${datum(f.zeit)}</div></div>`;
const bib=b=>b.split(/[\\/]/).filter(Boolean).pop()||b;
let shown=[],isFiles=false;
function items(l){const d=S.view==='details',c=l.slice(0,S.limit);
 return(S.view==='kacheln'?`<div class="grid">${c.map(x=>isFiles?fcard(x,1):pcard(x)).join('')}</div>`:`<div class="list">${c.map(x=>isFiles?frow(x,d):prow(x,d)).join('')}</div>`)+(l.length>S.limit?'<div id="more" style="height:60px"></div>':'')}
const route=()=>decodeURIComponent(location.hash.slice(2)).split('/');
function render(){
 const r=route();navi(r);const m=$('#main');
 if(!DB.bibliotheken.length){m.innerHTML=`<div class="empty"><h1>Wo liegen deine 3D-Dateien?</h1><p>Wähle den Ordner mit deinen STL-, 3MF- und G-Code-Dateien, auf dem PC oder auf einem Netzlaufwerk. Die Dateien werden nur gelesen, nie verändert.</p>${LOKAL?'<button class="pri" data-a="addlib">Ordner wählen</button><div class="path"><input id="lp" placeholder="oder Pfad eintippen, z. B. \\\\NAS\\3D-Druck" aria-label="Pfad"><button data-a="addpath">Hinzufügen</button></div>':'<p>Bitte zuerst am PC einrichten.</p>'}</div>`;return}
 if(/^(archiv|import)$/.test(r[0])&&LOKAL)return archiv(m,r[0]);
 if(r[0]==='p'&&P[r[1]])return project(m,P[r[1]]);
 const w=words(),cnt={};for(const id in F)cnt[F[id].art]=(cnt[F[id].art]||0)+1;
 const fav=DB.projekte.filter(p=>p.meta.favorit).length;
 const chip=(h,n,t)=>`<a href="#/${h}" class="${r[0]+(r[0]==='typ'?'/'+r[1]:'')===h?'on':''}"><b>${n}</b> ${t}</a>`;
 const chips=`${DB.offline.map(o=>`<div class="warn">${esc(o)} ist gerade nicht erreichbar. Du siehst den letzten bekannten Stand.</div>`).join('')}<div class="chips">${chip('projekte',DB.projekte.length,'Projekte')}${chip('favoriten',fav,'Favoriten')}${Object.keys(ART).filter(a=>cnt[a]).map(a=>chip('typ/'+a,cnt[a],ART[a])).join('')}</div>`;
 if(!r[0]&&!w.length){
  const neu=[...DB.projekte].sort((a,b)=>b.zeit-a.zeit).slice(0,8),fv=DB.projekte.filter(p=>p.meta.favorit).slice(0,8);
  m.innerHTML=chips+`<div class="bar" style="margin:0"><h1>Übersicht</h1>${DB.stand?`<span class="dim">Stand ${datum(DB.stand)}, ${new Date(DB.stand*1000).toLocaleTimeString('de-DE',{hour:'2-digit',minute:'2-digit'})} Uhr</span>`:''}</div><div class="stat" style="margin-top:16px"><div><b>${DB.projekte.length}</b><span class="dim">Projekte</span></div><div><b>${Object.keys(F).length}</b><span class="dim">Dateien</span></div><div><b>${size(DB.projekte.reduce((a,p)=>a+p.g,0))}</b><span class="dim">Speicherplatz</span></div></div>`+(fv.length?`<h2>Favoriten</h2><div class="grid">${fv.map(pcard).join('')}</div>`:'')+`<h2>Zuletzt geändert</h2>`+(neu.length?`<div class="grid">${neu.map(pcard).join('')}</div>`:`<p class="dim">${DB.scan?'Die Ordner werden gerade eingelesen …':'In den gewählten Ordnern wurden keine 3D-Druck-Dateien gefunden.'}</p>`);
  return thumbs()}
 isFiles=r[0]==='typ';let l,t='Projekte';
 if(isFiles){t=ART[r[1]]||'Dateien';l=Object.values(F).filter(f=>f.art===r[1]&&w.every(x=>(f.name+' '+f.p.name+' '+f.p.gruppe).toLowerCase().includes(x)))}
 else{l=DB.projekte.filter(p=>w.every(x=>p.s.includes(x)));
  if(r[0]==='favoriten'){t='Favoriten';l=l.filter(p=>p.meta.favorit)}
  if(r[0]==='ordner'){const b=DB.bibliotheken[+r[1]],g=r.slice(2).join('/');t=g.split('/').pop()||bib(b||'');l=l.filter(p=>p.bib===b&&(!g||p.gruppe===g||p.gruppe.startsWith(g+'/')))}
  if(S.pub!=='alle')l=l.filter(p=>(p.meta.status==='ja')===(S.pub==='ja'))}
 l.sort(sorter());shown=l;
 const seg=(k,o)=>`<span class="seg">${Object.entries(o).map(([v,n])=>`<button data-a="opt" data-k="${k}" data-v="${v}" class="${S[k]===v?'on':''}" aria-pressed="${S[k]===v}">${n}</button>`).join('')}</span>`;
 m.innerHTML=chips+`<div class="bar"><h1>${esc(t)}</h1><span class="dim">${l.length} Treffer</span><div class="r"><select id="sort" aria-label="Sortierung"><option value="name">Name</option><option value="neu">Neueste zuerst</option><option value="gross">Größte zuerst</option></select>${seg('view',{kacheln:'Kacheln',details:'Details',liste:'Liste'})}</div></div>${isFiles?'':`<div class="bar">${seg('pub',{alle:'Alle',ja:'Veröffentlicht',nein:'Nicht veröffentlicht'})}</div>`}<div id="items">${l.length?items(l):`<p class="dim">${DB.scan?'Die Ordner werden gerade eingelesen …':'Nichts gefunden.'}</p>`}</div>`;
 $('#sort').value=S.sort;thumbs();watchMore()}
const moreIO=new IntersectionObserver(e=>{if(e.some(x=>x.isIntersecting)){S.limit+=90;$('#items').innerHTML=items(shown);thumbs();watchMore()}},{rootMargin:'900px'});
function watchMore(){moreIO.disconnect();if($('#more'))moreIO.observe($('#more'))}
const openDirs=new Set();
function navi(r){
 const cur=r.join('/'),a=(h,t,n)=>`<a href="#/${esc(h.split('/').map(encodeURIComponent).join('/'))}" class="${cur===h?'on':''}">${esc(t)}${n!=null?`<span>${n}</span>`:''}</a>`;
 let o=a('','Übersicht')+a('projekte','Projekte')+a('favoriten','Favoriten')+(LOKAL&&DB.wartet!=null?a('import','Import',DB.wartet||null):'')+(LOKAL&&DB.bibliotheken.length?a('archiv','Archiv aufbauen'):'')+'<div class="t">Bibliotheken</div>';
 DB.bibliotheken.forEach((b,i)=>{
  const root={n:0,k:{}};for(const p of DB.projekte)if(p.bib===b){let x=root;x.n++;for(const s of p.gruppe.split('/').filter(Boolean)){x=x.k[s]??={n:0,k:{}};x.n++}}
  const tree=(x,t,h)=>{const ks=Object.keys(x.k).sort(collator.compare);return ks.length?`<details data-d="${esc(h)}" ${openDirs.has(h)||cur.startsWith(h)?'open':''}><summary><i>›</i>${a(h,t,x.n)}</summary><div>${ks.map(k=>tree(x.k[k],k,h+'/'+k)).join('')}</div></details>`:`<div class="leaf">${a(h,t,x.n)}</div>`};
  o+=tree(root,bib(b),'ordner/'+i)});
 if(LOKAL)o+='<div style="padding:12px 10px"><button data-a="addlib" style="width:100%">Ordner hinzufügen</button></div>';
 $('#nav').innerHTML=o;$('#nav').querySelectorAll('details').forEach(d=>d.ontoggle=()=>openDirs[d.open?'add':'delete'](d.dataset.d))}
function project(m,p){
 const M=p.meta,dis=LOKAL?'':'disabled',gr=Object.keys(ART).map(a=>[a,p.dateien.filter(f=>f.art===a)]).filter(x=>x[1].length);
 m.innerHTML=`<div class="bar"><button data-a="back">Zurück</button><h1>${esc(p.name)}</h1>${star(p)}</div><div class="pro"><div>${p.text?`<div class="md">${md(p.text)}</div>`:''}${gr.map(([a,l])=>`<h2>${ART[a]} <span class="dim">${l.length}</span></h2><div class="grid">${l.map(f=>fcard(f)).join('')}</div>`).join('')}</div>
 <div class="side2"><div><label>Ordner</label><div class="sm" style="overflow-wrap:anywhere">${esc(p.ordner)}</div></div>${LOKAL?`<button data-a="open" data-m="ordner" data-id="${p.dateien[0].id}">Im Ordner zeigen</button>`:''}
 <div><label for="st">Status</label><select id="st" data-m="status" style="width:100%" ${dis}><option value="">Nicht veröffentlicht</option><option value="ja" ${M.status==='ja'?'selected':''}>Veröffentlicht</option></select></div>
 <div><label for="li">Link (MakerWorld, Printables …)</label><input id="li" data-m="link" value="${esc(M.link||p.link)}" ${dis}>${p.link2?`<a class="sm" href="${esc(p.link2)}" target="_blank" rel="noopener noreferrer">Seite öffnen</a>`:`<a class="sm" href="https://makerworld.com/de/search/models?keyword=${encodeURIComponent(p.name)}" target="_blank" rel="noopener noreferrer">Auf MakerWorld suchen</a>`}</div>
 <div><label for="ta">Schlagworte, mit Komma getrennt</label><input id="ta" data-m="tags" value="${esc((M.tags||[]).join(', '))}" ${dis}></div>
 <div><label for="no">Notizen</label><textarea id="no" data-m="notiz" rows="6" ${dis}>${esc(M.notiz)}</textarea></div></div></div>`;
 m.querySelectorAll('[data-m]:not(button)').forEach(e=>e.onchange=async()=>{const k=e.dataset.m,v=k==='tags'?e.value.split(',').map(s=>s.trim()).filter(Boolean):e.value.trim();if(await setMeta(p,{[k]:v}))toast('Gespeichert')});
 thumbs()}
async function setMeta(p,d){const j=await post('meta/'+p.id,d);if(!j)return 0;p.meta=j.meta;p.link2=web(p.meta.link)||web(p.link);p.s=index(p);return 1}

/* ---------- 3D: Dateien lesen */
const COL=[1,.6,.18];
const hex=c=>{const m=/^#?([0-9a-f]{6})/i.exec(c||'');if(!m)return null;const n=parseInt(m[1],16);return[(n>>16)/255,(n>>8&255)/255,(n&255)/255]};
function parseSTL(buf){
 const dv=new DataView(buf),n=buf.byteLength>=84?dv.getUint32(80,true):0;
 if(n&&84+n*50<=buf.byteLength){const o=new Float32Array(n*9);for(let i=0,p=96,k=0;i<n;i++,p+=50)for(let j=0;j<36;j+=4)o[k++]=dv.getFloat32(p+j,true);return o}
 const t=new TextDecoder().decode(buf),o=[],re=/vertex\s+(\S+)\s+(\S+)\s+(\S+)/g;let m;while(m=re.exec(t))o.push(+m[1],+m[2],+m[3]);
 return new Float32Array(o.slice(0,o.length-o.length%9))}
function parseOBJ(t){
 const v=[],o=[];for(const l of t.split('\n')){if(l[0]==='v'&&l[1]===' '){const a=l.trim().split(/\s+/);v.push([+a[1],+a[2],+a[3]])}
  else if(l[0]==='f'&&l[1]===' '){const a=l.trim().split(/\s+/).slice(1).map(s=>{const i=parseInt(s);return v[i<0?v.length+i:i-1]});for(let i=2;i<a.length;i++)if(a[0]&&a[i-1]&&a[i])o.push(...a[0],...a[i-1],...a[i])}}
 return new Float32Array(o)}
const attr=(s,n)=>(new RegExp('(?:^|\\s)(?:\\w+:)?'+n+'="([^"]*)"').exec(s)||[])[1];
const mat=s=>{const a=(s||'').trim().split(/\s+/).map(Number);return a.length===12&&a.every(isFinite)?a:[1,0,0,0,1,0,0,0,1,0,0,0]};
const mmul=(a,b)=>{const r=[];for(let i=0;i<4;i++)for(let j=0;j<3;j++)r.push(a[i*3]*b[j]+a[i*3+1]*b[3+j]+a[i*3+2]*b[6+j]+(i===3?b[9+j]:0));return r};
async function load3MF(f,info){
 const cache={},np=s=>s.replace(/^\//,''),find=n=>info.modelle.find(x=>np(x).toLowerCase()===np(n).toLowerCase());
 const entry=n=>get('teil/'+f.id+'?name='+encodeURIComponent(n)).then(r=>r.text());
 const model=async n=>{n=find(n);if(!n)return null;if(cache[n])return cache[n];const t=await entry(n),obj={};
  const re=/<(?:\w+:)?object\s([^>]*)>([\s\S]*?)<\/(?:\w+:)?object>/g;let m;
  while(m=re.exec(t)){const id=attr(m[1],'id'),b=m[2],V=[],T=[],C=[];let q;
   const rv=/<(?:\w+:)?vertex\s([^>]*)>/g,num=/\b([xyz])\s*=\s*"([^"]*)"/g;
   const fast=/<(?:\w+:)?vertex\s+x="([^"]*)"\s+y="([^"]*)"\s+z="([^"]*)"/g;while(q=fast.exec(b))V.push(+q[1],+q[2],+q[3]);
   if(!V.length)while(q=rv.exec(b)){const a={};let z;num.lastIndex=0;while(z=num.exec(q[1]))a[z[1]]=+z[2];V.push(a.x,a.y,a.z)}
   const rt=/<(?:\w+:)?triangle\s+v1="(\d+)"\s+v2="(\d+)"\s+v3="(\d+)"/g;while(q=rt.exec(b))T.push(+q[1],+q[2],+q[3]);
   const rc=/<(?:\w+:)?component\s([^>]*)>/g;while(q=rc.exec(b))C.push({id:attr(q[1],'objectid'),path:attr(q[1],'path'),m:mat(attr(q[1],'transform'))});
   obj[id]={V,T,C}}
  const items=[],bd=t.slice(t.lastIndexOf('<build'));const ri=/<(?:\w+:)?item\s([^>]*)>/g;while(m=ri.exec(bd))items.push({id:attr(m[1],'objectid'),path:attr(m[1],'path'),m:mat(attr(m[1],'transform'))});
  const u={micron:.001,centimeter:10,inch:25.4,foot:304.8,meter:1000}[attr((/<(?:\w+:)?model\s[^>]*>/.exec(t)||[''])[0],'unit')]||1;
  return cache[n]={obj,items,u}};
 const main=info.modelle.find(x=>/^\/?3d\/3dmodel\.model$/i.test(x))||info.modelle[0];if(!main)return[];
 /* Bambu/Orca: Filamentnummer je Teil, Hilfskoerper weglassen */
 const part={},oext={};try{const c=new DOMParser().parseFromString(await entry('Metadata/model_settings.config'),'text/xml');
  const ex=e=>[...e.children].find(k=>k.tagName==='metadata'&&k.getAttribute('key')==='extruder')?.getAttribute('value');
  for(const o of c.querySelectorAll('config>object')){const oi=o.getAttribute('id');oext[oi]=+ex(o)||1;for(const pt of o.querySelectorAll('part'))part[oi+'/'+pt.getAttribute('id')]={e:+ex(pt)||oext[oi],x:!/^(normal_part)?$/.test(pt.getAttribute('subtype')||'')}}}catch{}
 const by={};let total=0;
 const walk=async(path,id,m,top,e,depth)=>{const md=await model(path),o=md?.obj[id];if(!o||depth>12)return;
  if(o.T.length){(by[e]??=[]).push([o,m]);total+=o.T.length/3;if(total>12e6)throw Error('Das Modell ist zu groß für die Vorschau.')}
  for(const c of o.C){const pt=part[top+'/'+c.id];if(pt?.x)continue;await walk(c.path||path,c.id,mmul(c.m,m),top,pt?.e||e,depth+1)}};
 const M=await model(main);if(!M)return[];
 for(const it of M.items)await walk(it.path||main,it.id,it.m,it.id,oext[it.id]||1,0);
 if(!Object.keys(by).length)for(const id in M.obj)if(M.obj[id].T.length)(by[1]??=[]).push([M.obj[id],mat()]);
 return Object.entries(by).map(([e,l])=>{let n=0;for(const[o]of l)n+=o.T.length;const O=new Float32Array(n*3);let k=0;
  for(const[{V,T},m]of l)for(let i=0;i<T.length;i++){const j=T[i]*3,x=V[j],y=V[j+1],z=V[j+2];O[k++]=(x*m[0]+y*m[3]+z*m[6]+m[9])*M.u;O[k++]=(x*m[1]+y*m[4]+z*m[7]+m[10])*M.u;O[k++]=(x*m[2]+y*m[5]+z*m[8]+m[11])*M.u}
  return{tri:O,col:hex(info.farben[e-1])||COL}})}
const FEAT=[[/outer|external|WALL-OUTER/i,[1,.55,.2]],[/overhang/i,[.25,.4,.95]],[/inner wall|^perimeter|WALL-INNER/i,[.98,.82,.3]],[/bridge/i,[.35,.65,.9]],[/top/i,[.92,.35,.33]],[/bottom/i,[.45,.55,.95]],[/internal solid|solid infill|^SKIN/i,[.65,.4,.85]],[/sparse|infill|FILL/i,[.72,.3,.27]],[/support/i,[.3,.8,.45]],[/skirt|brim/i,[.35,.7,.65]],[/prime|wipe/i,[.65,.75,.6]]];
function parseGcode(t,cols){
 let cap=1<<16,seg=new Float32Array(cap*6),cf=new Uint8Array(cap*3),ct=new Uint8Array(cap*3),n=0;
 const ends=[],zs=[];let x=0,y=0,z=0,e=0,absE=true,absX=true,tool=0,feat=[.7,.7,.75],custom=false,lz=-1,marks=false,layerNew=false,h=.2;
 const box=[1e9,1e9,1e9,-1e9,-1e9,-1e9];
 const add=(X,Y,Z)=>{if(n===cap){cap*=2;const g=(a,T,k)=>{const b=new T(cap*k);b.set(a);return b};seg=g(seg,Float32Array,6);cf=g(cf,Uint8Array,3);ct=g(ct,Uint8Array,3)}
  if(marks?layerNew||!zs.length:Math.abs(Z-lz)>.001){if(zs.length)ends.push(n);zs.push(Z);if(lz>0&&Z>lz)h=Z-lz;lz=Z;layerNew=false}
  seg.set([x,y,z,X,Y,Z],n*6);const c=cols[tool]||COL;for(let i=0;i<3;i++){cf[n*3+i]=feat[i]*255;ct[n*3+i]=c[i]*255}
  box[0]=Math.min(box[0],X,x);box[1]=Math.min(box[1],Y,y);box[2]=Math.min(box[2],Z);box[3]=Math.max(box[3],X,x);box[4]=Math.max(box[4],Y,y);box[5]=Math.max(box[5],Z);n++};
 if(/^;\s*(LAYER_CHANGE|CHANGE_LAYER|LAYER:\d)/m.test(t))marks=true;
 for(let i=0,L=t.length;i<L;){let j=t.indexOf('\n',i);if(j<0)j=L;const c=t.charCodeAt(i);
  if(c===59){if(j-i<90){const s=t.slice(i,j);
    if(/^;\s*(LAYER_CHANGE|CHANGE_LAYER|LAYER:\d)/.test(s))layerNew=true;
    else{const m=/^;\s*(?:TYPE|FEATURE):\s*(.*?)\s*$/.exec(s);if(m){custom=/^custom$/i.test(m[1]);feat=(FEAT.find(q=>q[0].test(m[1]))||[0,[.7,.7,.75]])[1]}}}}
  else if(c===71||c===103){const s=t.slice(i,j).split(';')[0],g=parseInt(s.slice(1));
   if(g<=3){let X=x,Y=y,Z=z,E=null,I=0,J=0;const re=/([XYZEIJ])\s*(-?\d*\.?\d+)/gi;let m;
    while(m=re.exec(s)){const v=+m[2];switch(m[1].toUpperCase()){case'X':X=absX?v:x+v;break;case'Y':Y=absX?v:y+v;break;case'Z':Z=absX?v:z+v;break;case'E':E=v;break;case'I':I=v;break;case'J':J=v}}
    let d=0;if(E!==null){d=absE?E-e:E;e=absE?E:e+E}
    if(d>0&&!custom&&(X!==x||Y!==y)){
     if(g>1){const cx=x+I,cy=y+J,r=Math.hypot(I,J);let a=Math.atan2(y-cy,x-cx),b=Math.atan2(Y-cy,X-cx),w=b-a;if(g===2&&w>=-1e-9)w-=2*Math.PI;if(g===3&&w<=1e-9)w+=2*Math.PI;
      const k=Math.min(96,Math.max(1,Math.ceil(Math.abs(w)*Math.max(r,1)/1.2))),z0=z;for(let q=1;q<=k;q++){const nx=q===k?X:cx+r*Math.cos(a+w*q/k),ny=q===k?Y:cy+r*Math.sin(a+w*q/k);add(nx,ny,z0+(Z-z0)*q/k);x=nx;y=ny}}
     else add(X,Y,Z)}
    x=X;y=Y;z=Z}
   else if(g===90){absX=true}else if(g===91){absX=false}
   else if(g===92){const m=/E\s*(-?[\d.]+)/i.exec(s);if(m)e=+m[1]}}
  else if(c===77){const s=t.slice(i,i+3);if(s==='M82')absE=true;else if(s==='M83')absE=false}
  else if(c===84){const q=parseInt(t.slice(i+1,i+6));if(q>=0&&q<64)tool=q}
  i=j+1}
 if(n)ends.push(n);
 return{lines:seg.subarray(0,n*6),cf:cf.subarray(0,n*3),ct:ct.subarray(0,n*3),ends,zs,box,h}}
async function loadModel(f,plate){
 let parts;
 if(f.art==='stl')parts=[{tri:parseSTL(await(await get('datei/'+f.id)).arrayBuffer()),col:COL}];
 else if(f.art==='obj')parts=[{tri:parseOBJ(await(await get('datei/'+f.id)).text()),col:COL}];
 else{const info=await(await get('info/'+f.id)).json();if(info.fehler)throw Error(info.fehler);
  if(f.art==='gcode'||plate){if(/\.bgcode$/i.test(f.name))throw Error('Binärer G-Code hat keine Vorschau.');
   const pl=info.platten.find(p=>p.nr===plate)||info.platten.find(p=>p.gcode)||info.platten[0],zip=/\.3mf$/i.test(f.name);if(zip&&!pl?.gcode)throw Error('Kein G-Code in der Datei gefunden.');
   const t=await(await get(zip?'teil/'+f.id+'?name='+encodeURIComponent(pl.gcode):'datei/'+f.id)).text();
   const cols=zip?info.farben.map(hex):[];for(const q of pl?.filamente||[])if(q.nr)cols[q.nr-1]=hex(q.farbe);if(!zip)(pl?.filamente||[]).forEach((q,i)=>cols[i]=hex(q.farbe));
   const g=parseGcode(t,cols);if(!g.lines.length)throw Error('Keine Druckbahnen gefunden.');return g}
  parts=await load3MF(f,info)}
 const box=[1e9,1e9,1e9,-1e9,-1e9,-1e9];let n=0,vol=0;
 for(const{tri:t}of parts){n+=t.length/9;for(let i=0;i<t.length;i+=3)for(let k=0;k<3;k++){const v=t[i+k];if(v<box[k])box[k]=v;if(v>box[k+3])box[k+3]=v}
  for(let i=0;i<t.length;i+=9)vol+=(t[i]*(t[i+4]*t[i+8]-t[i+5]*t[i+7])-t[i+1]*(t[i+3]*t[i+8]-t[i+5]*t[i+6])+t[i+2]*(t[i+3]*t[i+7]-t[i+4]*t[i+6]))/6}
 if(!n)throw Error('Die Datei enthält kein 3D-Modell.');return{parts,box,n,vol:Math.abs(vol)}}

/* ---------- 3D: zeichnen (WebGL 2, ohne Fremdbibliothek) */
class View{
 constructor(cv,opt={}){this.cv=cv;const g=this.g=cv.getContext('webgl2',{antialias:true,preserveDrawingBuffer:!!opt.shot});if(!g)throw Error('Der Browser unterstützt kein WebGL 2.');
  const prog=(v,f)=>{const p=g.createProgram();for(const[t,s]of[[g.VERTEX_SHADER,v],[g.FRAGMENT_SHADER,f]]){const h=g.createShader(t);g.shaderSource(h,'#version 300 es\nprecision highp float;\n'+s);g.compileShader(h);if(!g.getShaderParameter(h,g.COMPILE_STATUS))throw Error(g.getShaderInfoLog(h));g.attachShader(p,h)}g.linkProgram(p);return p};
  const light='vec3 lit(vec3 c,vec3 p,vec3 e){vec3 n=normalize(cross(dFdx(p),dFdy(p)));vec3 v=normalize(e-p);if(dot(n,v)<0.)n=-n;vec3 up=abs(v.z)>.95?vec3(0,1,0):vec3(0,0,1);vec3 r=normalize(cross(up,v));vec3 u=cross(v,r);float d=max(dot(n,normalize(v*.55+u*.6-r*.45)),0.);return c*(.36+.68*d+.12*max(n.z,0.))+vec3(.10)*pow(max(dot(n,normalize(v+normalize(v+u*.7-r*.4))),0.),30.);}';
  this.pm=prog('in vec3 p;uniform mat4 M;out vec3 w;void main(){w=p;gl_Position=M*vec4(p,1);}','in vec3 w;uniform vec3 c,e;out vec4 o;'+light+'void main(){o=vec4(lit(c,w,e),1);}');
  this.pl=prog('in vec3 a,b,c;uniform mat4 M;uniform float s,h,line;out vec3 w,k;void main(){int i=gl_VertexID;vec3 p;if(line>.5)p=i==0?a:b;else{int f=i/6,q=i%6;int t=(q==1||q==4||q==5)?1:0;bool B=(q==2||q==3||q==5);int A=(f+(q==1||q==4||q==5?1:0))%4;vec3 d=b-a;vec3 n=length(d.xy)>1e-5?normalize(vec3(-d.y,d.x,0)):vec3(1,0,0);vec3 off=A==0?n*s*.5:A==1?vec3(0,0,h*.5):A==2?-n*s*.5:vec3(0,0,-h*.5);p=(B?b:a)+off;}w=p;k=c;gl_Position=M*vec4(p,1);}','in vec3 w,k;uniform vec3 e;uniform float line;out vec4 o;'+light+'void main(){o=vec4(line>.5?k*.9:lit(k,w,e),1);}');
  this.pg=prog('in vec3 p;uniform mat4 M;void main(){gl_Position=M*vec4(p,1);}','uniform vec4 c;out vec4 o;void main(){o=c;}');
  this.bufs=[];this.grid=!opt.shot;this.reset();if(!opt.shot)this.input();this.draw=this.draw.bind(this)}
 buf(d){const g=this.g,b=g.createBuffer();g.bindBuffer(g.ARRAY_BUFFER,b);g.bufferData(g.ARRAY_BUFFER,d,g.STATIC_DRAW);this.bufs.push(b);return b}
 clear(){this.bufs.forEach(b=>this.g.deleteBuffer(b));this.bufs=[];this.m=null}
 set(m){this.clear();this.m=m;
  if(m.lines){m.bl=this.buf(m.lines);m.b1=this.buf(m.ct);m.b2=this.buf(m.cf);m.layer=m.ends.length;m.feat=false}else m.parts.forEach(p=>p.b=this.buf(p.tri));
  const b=m.box;this.c=[(b[0]+b[3])/2,(b[1]+b[4])/2,(b[2]+b[5])/2];this.r=Math.max(Math.hypot(b[3]-b[0],b[4]-b[1],b[5]-b[2])/2,.01);
  const G=[],st=this.r>400?100:this.r<8?1:10,R=Math.ceil(this.r*1.7/st)*st,X=Math.round(this.c[0]/st)*st,Y=Math.round(this.c[1]/st)*st,z=b[2]-this.r*.002;for(let i=-R;i<=R+1e-6;i+=st)G.push(X-R,Y+i,z,X+R,Y+i,z,X+i,Y-R,z,X+i,Y+R,z);m.bg=this.buf(new Float32Array(G));m.ng=G.length/3;this.reset()}
 reset(top){this.th=top?-Math.PI/2:-Math.PI/3.2;this.ph=top?1.5697:.5;this.zo=1;this.pan=[0,0,0];this.ask()}
 ask(){if(!this.q&&this.m&&this.grid!==undefined){this.q=requestAnimationFrame(()=>{this.q=0;this.draw()})}}
 cam(){const{th,ph,r}=this,d=r/Math.sin(.3)*1.08*this.zo,t=this.c.map((v,i)=>v+this.pan[i]),f=[Math.cos(th)*Math.cos(ph),Math.sin(th)*Math.cos(ph),Math.sin(ph)];
  const e=t.map((v,i)=>v+f[i]*d),R=[-Math.sin(th),Math.cos(th),0],U=[f[1]*R[2]-f[2]*R[1],f[2]*R[0]-f[0]*R[2],f[0]*R[1]-f[1]*R[0]];return{e,f,R,U,d}}
 draw(){const g=this.g,m=this.m,cv=this.cv;if(!m)return;const{e,f,R,U,d}=this.cam(),as=cv.width/cv.height,t=1/Math.tan(.3),tx=as<1?t:t/as,ty=as<1?t*as:t,n=Math.max(d-this.r*3.5,d*.02),F=d+this.r*5;
  const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2],z=-(F+n)/(F-n),w=-2*F*n/(F-n);
  const M=new Float32Array([R[0]*tx,U[0]*ty,f[0]*z,-f[0],R[1]*tx,U[1]*ty,f[1]*z,-f[1],R[2]*tx,U[2]*ty,f[2]*z,-f[2],-dot(R,e)*tx,-dot(U,e)*ty,-dot(f,e)*z+w,dot(f,e)]);
  g.viewport(0,0,cv.width,cv.height);g.clearColor(.110,.145,.188,1);g.clear(16640);g.enable(g.DEPTH_TEST);
  const at=(p,n,b,s,ty,nm,st,div,off)=>{const l=g.getAttribLocation(p,n);if(l<0)return;g.bindBuffer(g.ARRAY_BUFFER,b);g.enableVertexAttribArray(l);g.vertexAttribPointer(l,s,ty,nm,st,off||0);g.vertexAttribDivisor(l,div||0)};
  const use=p=>{for(let i=0;i<4;i++){g.disableVertexAttribArray(i);g.vertexAttribDivisor(i,0)}g.useProgram(p);g.uniformMatrix4fv(g.getUniformLocation(p,'M'),false,M);g.uniform3fv(g.getUniformLocation(p,'e'),e)};
  if(this.grid){use(this.pg);g.uniform4f(g.getUniformLocation(this.pg,'c'),.21,.27,.34,1);at(this.pg,'p',m.bg,3,g.FLOAT,false,0);g.drawArrays(g.LINES,0,m.ng)}
  if(m.lines){const p=this.pl,N=m.ends[m.layer-1]||0,line=N>900000;use(p);g.uniform1f(g.getUniformLocation(p,'line'),line?1:0);g.uniform1f(g.getUniformLocation(p,'s'),.45);g.uniform1f(g.getUniformLocation(p,'h'),Math.min(Math.max(m.h,.08),.6)*1.15);
   at(p,'a',m.bl,3,g.FLOAT,false,24,1);at(p,'b',m.bl,3,g.FLOAT,false,24,1,12);at(p,'c',m.feat?m.b2:m.b1,3,g.UNSIGNED_BYTE,true,0,1);g.drawArraysInstanced(line?g.LINES:g.TRIANGLES,0,line?2:24,N)}
  else{use(this.pm);for(const p of m.parts){g.uniform3fv(g.getUniformLocation(this.pm,'c'),p.col.map(v=>Math.max(v,.09)));at(this.pm,'p',p.b,3,g.FLOAT,false,0);g.drawArrays(g.TRIANGLES,0,p.tri.length/3)}}}
 size(){const r=this.cv.getBoundingClientRect(),d=Math.min(devicePixelRatio||1,2),w=Math.max(1,r.width*d|0),h=Math.max(1,r.height*d|0);if(this.cv.width!==w||this.cv.height!==h){this.cv.width=w;this.cv.height=h}this.ask()}
 input(){const c=this.cv,pt=new Map();
  const mv=(dx,dy,pan)=>{if(pan){const{R,U,d}=this.cam(),k=d*.62/Math.min(c.clientHeight,c.clientWidth);for(let i=0;i<3;i++)this.pan[i]+=(-R[i]*dx+U[i]*dy)*k}else{this.th-=dx*.008;this.ph=Math.max(-1.5697,Math.min(1.5697,this.ph+dy*.008))}this.ask()};
  c.onpointerdown=e=>{c.setPointerCapture(e.pointerId);pt.set(e.pointerId,[e.clientX,e.clientY])};c.onpointerup=c.onpointercancel=e=>pt.delete(e.pointerId);c.oncontextmenu=e=>e.preventDefault();
  c.onpointermove=e=>{const o=pt.get(e.pointerId);if(!o)return;const dx=e.clientX-o[0],dy=e.clientY-o[1];
   if(pt.size===2){const k=[...pt.entries()].find(q=>q[0]!==e.pointerId)[1],a=Math.hypot(o[0]-k[0],o[1]-k[1]),b=Math.hypot(e.clientX-k[0],e.clientY-k[1]);if(b>5)this.zoom(a/b);mv(dx/2,dy/2,1)}else mv(dx,dy,e.buttons&6||e.shiftKey);pt.set(e.pointerId,[e.clientX,e.clientY])};
  c.addEventListener('wheel',e=>{e.preventDefault();this.zoom(Math.exp(Math.sign(e.deltaY)*.12))},{passive:false});
  this.ro=new ResizeObserver(()=>this.size());this.ro.observe(c)}
 zoom(k){this.zo=Math.max(.04,Math.min(6,this.zo*k));this.ask()}
 kill(){this.clear();this.ro?.disconnect();cancelAnimationFrame(this.q);this.g.getExtension('WEBGL_lose_context')?.loseContext()}}

/* ---------- DXF als Strichzeichnung */
function drawDXF(t,cv){
 const L=t.replace(/\r/g,'').split('\n'),ent=[];let i=0,cur=null,sec='';
 for(;i+1<L.length;i+=2){const c=+L[i],v=L[i+1].trim();if(c===0){cur={t:v,g:[]};if(sec==='ENTITIES')ent.push(cur);if(v==='SECTION'&&+L[i+2]===2)sec=L[i+3].trim();if(v==='ENDSEC')sec=''}else cur?.g.push([c,v])}
 const pl=[],val=(e,c)=>+(e.g.find(q=>q[0]===c)||[0,0])[1];
 const arc=(x,y,r,a,b)=>{const p=[],n=Math.max(8,Math.ceil(Math.abs(b-a)*16));for(let k=0;k<=n;k++){const w=a+(b-a)*k/n;p.push([x+r*Math.cos(w),y+r*Math.sin(w)])}return p};
 const poly=(v,cl)=>{const p=[];const n=v.length;for(let k=0;k<n;k++){const a=v[k],b=v[(k+1)%n];p.push([a[0],a[1]]);if(k===n-1&&!cl)break;if(a[2]){const th=4*Math.atan(a[2]),dx=b[0]-a[0],dy=b[1]-a[1],s=(1/Math.tan(th/2))/2,cx=(a[0]+b[0])/2-dy*s,cy=(a[1]+b[1])/2+dx*s,w=Math.atan2(a[1]-cy,a[0]-cx);p.push(...arc(cx,cy,Math.hypot(a[0]-cx,a[1]-cy),w,w+th))}}if(cl&&n)p.push([v[0][0],v[0][1]]);pl.push(p)};
 const pts=(e,cx)=>{const v=[];for(const[c,q]of e.g){if(c===cx)v.push([+q,0,0]);else if(c===cx+10&&v.length)v.at(-1)[1]=+q;else if(c===42&&v.length)v.at(-1)[2]=+q}return v};
 let old=null;const D=Math.PI/180;
 for(const e of ent)switch(e.t){case'LINE':pl.push([[val(e,10),val(e,20)],[val(e,11),val(e,21)]]);break;case'CIRCLE':pl.push(arc(val(e,10),val(e,20),val(e,40),0,7*Math.PI/3.5));break;
  case'ARC':{let a=val(e,50)*D,b=val(e,51)*D;if(b<a)b+=2*Math.PI;pl.push(arc(val(e,10),val(e,20),val(e,40),a,b));break}
  case'ELLIPSE':{const mx=val(e,11),my=val(e,21),r=val(e,40);let a=val(e,41),b=val(e,42)||2*Math.PI;if(b<a)b+=2*Math.PI;pl.push(arc(0,0,1,a,b).map(([c,s])=>[val(e,10)+mx*c-my*r*s,val(e,20)+my*c+mx*r*s]));break}
  case'LWPOLYLINE':poly(pts(e,10),val(e,70)&1);break;case'SPLINE':{const f=pts(e,11);pl.push(f.length>1?f:pts(e,10));break}
  case'POLYLINE':old={v:[],c:val(e,70)&1};break;case'VERTEX':old?.v.push([val(e,10),val(e,20),val(e,42)]);break;case'SEQEND':if(old)poly(old.v,old.c);old=null}
 let x0=1e99,y0=1e99,x1=-1e99,y1=-1e99;for(const p of pl)for(const[x,y]of p){x0=Math.min(x0,x);x1=Math.max(x1,x);y0=Math.min(y0,y);y1=Math.max(y1,y)}
 if(x1<x0)throw Error('In der DXF-Datei wurden keine Linien gefunden.');
 const c=cv.getContext('2d'),s=Math.min(cv.width/(x1-x0||1),cv.height/(y1-y0||1))*.86;c.fillStyle='#1c2530';c.fillRect(0,0,cv.width,cv.height);c.strokeStyle='#ff9b2f';c.lineWidth=Math.max(1.5,cv.width/450);c.lineJoin='round';c.beginPath();
 for(const p of pl)p.forEach(([x,y],k)=>c[k?'lineTo':'moveTo'](cv.width/2+(x-(x0+x1)/2)*s,cv.height/2-(y-(y0+y1)/2)*s));c.stroke()}

/* ---------- Vorschaubilder */
const failed=new Set(),jobs=[];let busy=false,shot;
const io=new IntersectionObserver(es=>{for(const e of es)if(e.isIntersecting){io.unobserve(e.target);thumb(e.target)}},{rootMargin:'350px'});
function thumbs(){document.querySelectorAll('[data-t]').forEach(e=>io.observe(e))}
const mach=f=>(/^(stl|3mf|obj)$/.test(f.art)&&f.groesse<2.5e8)||(f.art==='gcode'&&f.groesse<4e7&&!/\.bgcode$/i.test(f.name))||(/\.dxf$/i.test(f.name)&&f.groesse<2e7);
const put=(el,src)=>{const i=new Image();i.alt='';i.onload=()=>el.replaceChildren(i);i.src=src;return i};
function thumb(el){const f=F[el.dataset.t];if(!f||failed.has(f.id)||f.art==='pdf'||f.art==='text')return;if(f.art==='bild')return void put(el,'/api/datei/'+f.id+'?v='+f.zeit);
 if(f.neu)return void put(el,f.neu);put(el,'/api/thumb/'+f.id+'?v='+f.zeit+'-'+f.groesse).onerror=()=>{if(mach(f)){jobs.push([el,f]);work()}}}
async function work(){if(busy)return;busy=true;while(jobs.length){const[el,f]=jobs.pop();if(!el.isConnected||failed.has(f.id))continue;if(f.neu){put(el,f.neu);continue}
  try{let cv;if(/\.dxf$/i.test(f.name)){cv=document.createElement('canvas');cv.width=480;cv.height=360;drawDXF(await(await get('datei/'+f.id)).text(),cv)}
   else{const m=await loadModel(f);if(!shot){cv=document.createElement('canvas');cv.width=480;cv.height=360;shot=new View(cv,{shot:1})}shot.set(m);cancelAnimationFrame(shot.q);shot.q=0;shot.draw();cv=shot.cv}
   const b=await new Promise(r=>cv.toBlob(r,'image/jpeg',.88));shot?.clear();f.neu=URL.createObjectURL(b);put(el,f.neu);fetch('/api/thumb/'+f.id,{method:'POST',headers:{'X-Token':TOKEN},body:b}).catch(()=>{})}
  catch(e){failed.add(f.id)}await new Promise(r=>setTimeout(r,8))}busy=false}

/* ---------- Dateiansicht */
let V=null,cf=null,seq=0;const dlg=$('#v');
function neighbours(f){const o=Object.keys(ART);return[...f.p.dateien].sort((a,b)=>o.indexOf(a.art)-o.indexOf(b.art))}
async function openFile(f,plate){
 const my=++seq;V?.kill();V=null;cf=f;const nb=neighbours(f),one=nb.length<2;
 dlg.innerHTML=`<div class="vw"><div class="stage" id="stage"><div class="msg">Wird geladen …</div></div><div class="panel"><div style="display:flex;gap:8px"><div class="n">${esc(f.name)}</div><button data-a="close" aria-label="Schließen" style="align-self:start">✕</button></div>
 ${LOKAL?acts(f):''}<a href="/api/datei/${f.id}?laden=1" download class="sm">Datei herunterladen</a><div id="inf"></div>
 <h3>Datei</h3><div class="sm">${size(f.groesse)} · geändert ${datum(f.zeit)}<br>Projekt: <a href="#/p/${f.p.id}" data-a="close">${esc(f.p.name)}</a></div></div></div>`;
 if(!dlg.open)dlg.showModal();const st=$('#stage');
 if(!one)st.insertAdjacentHTML('beforeend','<button class="nav" style="left:10px" data-a="step" data-n="-1" aria-label="Vorherige Datei">‹</button><button class="nav" style="right:10px" data-a="step" data-n="1" aria-label="Nächste Datei">›</button>');
 const msg=t=>{const e=st.querySelector('.msg');if(e)e.textContent=t};const done=()=>st.querySelector('.msg')?.remove();
 let info=null;if(/3mf|gcode/.test(f.art))info=await(await get('info/'+f.id)).json().catch(()=>null);if(my!==seq)return;if(info)panel(info,f,plate);
 try{
  if(f.art==='bild'){const i=new Image();i.src='/api/datei/'+f.id;i.alt=f.name;st.prepend(i);done()}
  else if(f.art==='pdf'){const i=document.createElement('iframe');i.src='/api/datei/'+f.id;i.title=f.name;st.prepend(i);done()}
  else if(f.art==='text'||/\.scad$/i.test(f.name)){const b=await(await get('datei/'+f.id)).arrayBuffer();let t;try{t=new TextDecoder('utf-8',{fatal:true}).decode(b)}catch{t=new TextDecoder('windows-1252').decode(b)}if(my!==seq)return;const d=document.createElement('div');d.className='txt';d.innerHTML=f.art==='text'?`<div class="md">${md(t)}</div>`:`<pre>${esc(t)}</pre>`;st.prepend(d);done()}
  else if(/\.dxf$/i.test(f.name)){const t=await(await get('datei/'+f.id)).text();if(my!==seq)return;const c=document.createElement('canvas');c.style.objectFit='contain';c.width=1600;c.height=1200;c.style.cursor='default';drawDXF(t,c);st.prepend(c);done()}
  else if(f.art==='cad'){const i=new Image();i.onload=()=>{st.prepend(i);done()};i.onerror=()=>msg('Für '+ext(f.name)+'-Dateien gibt es keine Vorschau. Du kannst sie im passenden Programm öffnen.');i.src='/api/thumb/'+f.id}
  else{const m=await loadModel(f,plate);if(my!==seq)return;const c=document.createElement('canvas');st.prepend(c);V=new View(c);V.set(m);V.size();done();controls(st,m);
   if(!m.lines){const b=m.box,d=k=>nf(b[k+3]-b[k]);$('#inf').insertAdjacentHTML('afterbegin',`<h3>Modell</h3><div class="kv"><div><b>${d(0)} × ${d(1)} × ${d(2)}</b><span>mm (B × T × H)</span></div><div><b>${nf(m.vol/1000)} cm³</b><span>Volumen</span></div><div><b>${nf(m.n,0)}</b><span>Dreiecke</span></div></div>`)}}
 }catch(e){if(my===seq)msg(e.message)}}
function acts(f){const sl=PROG.filter(p=>p.pfad&&(p.id==='freecad'?/\.(fcstd|step|stp|dxf|iges|igs|stl|obj)$/i.test(f.name):/^(stl|3mf|obj|gcode)$/.test(f.art)||/\.(step|stp)$/i.test(f.name)));
 return sl.map((p,i)=>`<button class="${i?'':'pri'}" data-a="open" data-m="${p.id}" data-id="${f.id}">In ${esc(p.name)} öffnen</button>`).join('')+`<button class="${sl.length?'':'pri'}" data-a="open" data-m="standard" data-id="${f.id}">Mit Standardprogramm öffnen</button><button data-a="open" data-m="ordner" data-id="${f.id}">Im Ordner zeigen</button>${f.art==='pdf'||f.art==='text'?'':`<button data-a="cover" data-id="${f.id}">Als Titelbild verwenden</button>`}`}
function panel(i,f,plate){
 const pl=i.platten,sum=k=>pl.reduce((a,p)=>a+(p[k]||0),0),sel=pl.find(p=>p.nr===plate)||(f.art==='gcode'?pl.find(p=>p.gcode)||pl[0]:null),A=sel||{zeit:sum('zeit'),g:sum('g'),m:sum('m'),schichten:pl.length===1?pl[0].schichten:0};let o='';
 if(A.zeit||A.g||A.m)o+=`<h3>Druckangaben${sel&&pl.length>1?' Platte '+sel.nr:pl.length>1?' (alle Platten)':''}</h3><div class="kv"><div><b>${dauer(A.zeit)}</b><span>Druckzeit</span></div><div><b>${A.g?nf(A.g)+' g':'–'}</b><span>Gewicht</span></div><div><b>${A.m?nf(A.m)+' m':'–'}</b><span>Filament</span></div><div><b>${A.schichten||'–'}</b><span>Schichten</span></div></div>`;
 else if(f.art==='3mf'&&!i.fehler)o+='<p class="dim sm">Noch nicht gesliced, daher keine Druckzeit in der Datei.</p>';
 const fil={};for(const p of sel?[sel]:pl)for(const q of p.filamente||[]){const k=q.name+q.typ+q.farbe;(fil[k]??={...q,g:0,m:0}).g+=q.g;fil[k].m+=q.m}
 if(Object.keys(fil).length)o+='<h3>Filamente</h3>'+Object.values(fil).map(q=>`<div class="fil"><i style="background:${/^#[0-9a-f]{6,8}$/i.test(q.farbe)?q.farbe:'#777'}"></i><div>${esc(q.name||q.typ||'Filament')}<br><span class="dim sm">${esc(q.typ)}</span></div><div class="sm" style="flex:none;text-align:right">${q.g?nf(q.g)+' g<br>':''}${nf(q.m)} m</div></div>`).join('');
 const gp=pl.filter(p=>p.gcode);
 if(f.art==='3mf'&&gp.length||pl.length>1)o+=`<h3>Ansicht</h3>${f.art==='3mf'?`<button data-a="plate" data-n="0" ${plate?'':'disabled'}>3D-Modell</button>`:''}${pl.map(p=>`<button data-a="plate" data-n="${p.nr}" ${p.gcode&&!(sel?.nr===p.nr)?'':'disabled'}>Platte ${p.nr}${p.zeit?' · '+dauer(p.zeit):''}${p.g?' · '+nf(p.g)+' g':''}</button>`).join('')}`;
 if(i.einstellungen.length)o+='<h3>Einstellungen</h3><div class="kv">'+i.einstellungen.map(([k,v])=>`<div><span>${esc(k)}</span><b style="font-size:14px">${esc(v)}</b></div>`).join('')+'</div>';
 if(i.designer||i.lizenz)o+=`<h3>Herkunft</h3><div class="sm">${i.titel?esc(i.titel)+'<br>':''}${i.designer?'Von '+esc(i.designer)+'<br>':''}${i.lizenz?'Lizenz '+esc(i.lizenz):''}</div>`;
 $('#inf').innerHTML=`<div style="display:flex;flex-direction:column;gap:9px">${o}</div>`}
function controls(st,m){
 st.insertAdjacentHTML('beforeend',`<div class="ctl">${m.lines?`<div class="sl"><span id="lt"></span><input type="range" id="ly" min="1" max="${m.ends.length}" value="${m.ends.length}" aria-label="Schicht"></div>`:''}<div class="k"><button data-a="cam" data-n="0">Ansicht zurücksetzen</button><button data-a="cam" data-n="1">Von oben</button><button data-a="cam" data-n="2" class="on">Raster</button>${m.lines?'<button data-a="cam" data-n="3">Linientypen</button>':''}</div></div>`);
 if(m.lines){const u=()=>{m.layer=+$('#ly').value;$('#lt').textContent=`Schicht ${m.layer} / ${m.ends.length} · ${nf(m.zs[m.layer-1],2)} mm`;V.ask()};$('#ly').oninput=u;u()}}
function closeV(){seq++;V?.kill();V=null;cf=null;dlg.innerHTML='';if(dlg.open)dlg.close()}
dlg.addEventListener('close',()=>{if(cf)closeV()});dlg.addEventListener('click',e=>{if(e.target===dlg)closeV()});
const step=n=>{const l=neighbours(cf),i=l.indexOf(cf);openFile(l[(i+n+l.length)%l.length])};
document.addEventListener('keydown',e=>{if(cf&&!/INPUT|IFRAME/.test(e.target.tagName)){if(e.key==='ArrowRight')step(1);if(e.key==='ArrowLeft')step(-1)}else if(e.key==='/'&&!/INPUT|TEXTAREA|SELECT/.test(e.target.tagName)&&!$('#set').open){e.preventDefault();$('#q').focus()}});

/* ---------- Einstellungen */
async function progs(){try{const j=await(await get('programme')).json();PROG=j.programme;DATEN=j.daten;STARTS=j.startsuche;WIN=j.windows;SKRIPT=j.skript}catch{}}
async function settings(){await progs();const d=$('#set');
 d.innerHTML=`<div style="display:flex;align-items:center"><h1 style="flex:1">Einstellungen</h1><button data-a="closeset" aria-label="Schließen">✕</button></div><h2>Ordner mit 3D-Dateien</h2>${DB.bibliotheken.map(b=>`<div class="li"><div>${esc(b)}</div><button data-a="dellib" data-p="${esc(b)}">Entfernen</button></div>`).join('')}
 <p class="dim sm">Entfernen nimmt den Ordner nur aus der Ansicht. Die Dateien bleiben, wo sie sind.</p><button class="pri" data-a="addlib">Ordner wählen</button><div class="path"><input id="lp" placeholder="oder Pfad eintippen, z. B. \\\\NAS\\3D-Druck" aria-label="Pfad"><button data-a="addpath">Hinzufügen</button></div>
 <h2>Einlesen</h2><label style="display:flex;gap:10px;align-items:start"><input type="checkbox" id="ss" style="width:auto;margin-top:5px" ${STARTS?'checked':''}><span>Bei jedem Start nach neuen Dateien suchen<br><span class="dim sm">Ausgeschaltet startet Druckarchiv mit dem gespeicherten Stand. Neue Dateien erscheinen dann erst nach „Neu einlesen“.</span></span></label>
 <h2>Programme</h2>${PROG.map(p=>`<div class="li"><div><b>${esc(p.name)}</b><br><span class="dim sm">${esc(p.pfad||'nicht gefunden')}</span></div><button data-a="prog" data-id="${p.id}">Pfad wählen</button></div>`).join('')}
 ${WIN?`<h2>Desktop-Symbol</h2><p class="sm dim" style="overflow-wrap:anywhere">Legt „Druckarchiv“ mit Symbol auf den Desktop. Ein Doppelklick startet dann ${esc(SKRIPT)}</p><button data-a="desk">Symbol auf dem Desktop anlegen</button>`:''}
 <h2>Cache</h2><p class="sm dim" style="overflow-wrap:anywhere">Eingelesene Daten, Vorschaubilder, Favoriten und Notizen liegen in ${esc(DATEN)}</p><button data-a="cache">Cache-Ordner öffnen</button> <button data-a="quit">Druckarchiv beenden</button> <span class="dim sm">Version %%VERSION%%</span>`;
 if(!d.open)d.showModal()}
async function addLib(p,b){if(b)b.disabled=true;if(!p)toast('Das Auswahlfenster öffnet sich, eventuell hinter dem Browser.');const j=await post('bibliothek',{pfad:p||''});if(b)b.disabled=false;if(j?.ok){toast('Wird eingelesen: '+j.pfad);await load();if($('#set').open)settings()}}

/* ---------- Archiv aufbauen */
const A={d:null,thema:'',q:'',lim:150,sort:'',sel:new Set(),auf:null,det:null,busy:false,filter:''};
const ART2={ordner:'Ordner',zip:'ZIP',lose:'Einzeldatei',rest:'Ohne 3D-Dateien',programm:'Programm mit 3D-Dateien',zipzu:'ZIP mit Passwort',zipgross:'Sehr große ZIP'};
async function archiv(m,api){if($('#arch')&&A.api===api)return;Object.assign(A,{api,d:null,thema:'',q:'',auf:null,det:null,filter:''});A.sel.clear();m.innerHTML=`<div id="arch"><h1>${api==='import'?'Import':'Archiv aufbauen'}</h1><p class="dim">Wird geladen …</p></div>`;if(api==='import')await post('import/analyse');await aload()}
async function aload(){const api=A.api;let d;try{d=await(await get(api)).json()}catch(e){toast(e.message);return}if(api!==A.api)return;A.d=d;
 const k=new Set(A.d.projekte.map(p=>p.key));for(const x of A.sel)if(!k.has(x))A.sel.delete(x);adraw();if(/analyse|kopieren/.test(A.d.status.phase))apoll()}
async function apoll(){if(A.busy)return;A.busy=true;const api=A.api;try{for(;;){await new Promise(r=>setTimeout(r,api==='import'?250:700));if(!$('#arch')||A.api!==api)break;const s=await(await get(api+'/status')).json();if(A.api!==api)break;A.d.status=s;if(!/analyse|kopieren/.test(s.phase))break;const e=$('#aprog');if(e)e.innerHTML=aprog(s)}}catch{toast('Keine Verbindung. Läuft das Skript noch?')}A.busy=false;if($('#arch'))aload()}
function aprog(s){const k=s.phase==='kopieren',pc=s.gesamt?Math.min(100,s.fertig/s.gesamt*100):0;
 return`<div>${k?`Datei ${nf(s.datei||0,0)} von ${nf(s.dateien||0,0)} · ${size(s.fertig)} von ${size(s.gesamt)}`:esc(s.text)+(s.gesamt?`: ${nf(s.fertig,0)} von ${nf(s.gesamt,0)}`:s.fertig?`: ${nf(s.fertig,0)} Dateien`:' …')}</div><div class="prog ${s.gesamt?'':'un'}"><i style="${s.gesamt?`width:${pc}%`:''}"></i></div>${k?`<div class="dim sm" style="overflow-wrap:anywhere">${esc(s.text)}</div>`:''}`}
const alist=()=>{const w=A.q.toLowerCase().split(/\s+/).filter(Boolean);return A.d.projekte.filter(p=>(!A.thema||p.thema===A.thema)&&(!A.filter||(A.filter==='dop'?p.dop:A.filter==='aus'?p.aus:p.n&&!p.aus))&&w.every(x=>(p.name+' '+p.roh+' '+p.quelle).toLowerCase().includes(x))).sort(A.sort==='gross'?(a,b)=>b.s-a.s:()=>0)};
const tabelle=(t,l,f)=>`<div><b>${t}</b>${l.slice(0,8).map(([k,n,s])=>`<div class="tz"><span>${esc(f(k))}</span><span class="dim">${nf(n,0)}</span><span>${size(s)}</span></div>`).join('')}${l.length>8?`<div class="tz"><span class="dim">Weitere</span><span class="dim">${nf(l.slice(8).reduce((a,x)=>a+x[1],0),0)}</span><span>${size(l.slice(8).reduce((a,x)=>a+x[2],0))}</span></div>`:''}</div>`;
const themen=(v,first)=>(first?`<option value="">${first}</option>`:'')+A.d.themen.map(t=>`<option ${t===v?'selected':''}>${esc(t)}</option>`).join('')+'<option value="*">Neues Thema …</option>';
function arow(p){const im=A.api==='import',st=p.aus?im?'Bleibt im Import':'Wird nicht übernommen':p.n?`${p.n} Datei${p.n===1?'':'en'} · ${size(p.s)}`:p.da?im?'Schon im Archiv, wird entfernt':'Schon im Archiv':p.in||im?'Doppelt':'Leer';
 return`<div class="ar ${p.aus||!p.n?'aus':''}"><input type="checkbox" data-s="${p.key}" ${A.sel.has(p.key)?'checked':''} aria-label="${esc(p.name)} auswählen"><div style="min-width:0"><button class="nb n2" data-a="adet" data-id="${p.key}" aria-expanded="${A.auf===p.key}">${esc(p.name)}</button><div class="dim sm q" title="${esc(p.quelle)}">${ART2[p.art]} · ${esc(im?p.quelle.slice(A.d.import.length+1)||'Import':p.quelle)}</div>${p.zu&&p.n?`<div class="sm">Kommt zum vorhandenen Projekt ${esc(p.zu)}</div>`:''}</div><select data-th="${p.key}" aria-label="Thema für ${esc(p.name)}">${themen(p.thema)}</select><div class="z dim sm">${st}${p.dop&&p.n?`<br>${p.dop} doppelt`:''}</div></div>${A.auf===p.key&&A.det?adet(A.det,p):''}`}
function adet(d,p){return`<div class="det"><div style="display:flex;gap:10px;flex-wrap:wrap;align-items:center"><input id="an" value="${esc(d.name)}" aria-label="Projektname" style="width:min(340px,100%)"><button data-a="aname" data-id="${d.key}">Umbenennen</button><button data-a="aaus" data-id="${d.key}" data-v="${p.aus?'':'1'}">${p.aus?'Doch übernehmen':'Nicht übernehmen'}</button>${p.zu_da?`<button data-a="aneu" data-id="${d.key}" data-v="${p.zu?'1':''}">${p.zu?'Als eigenes Projekt anlegen':`Zu „${esc(p.zu_da)}“ dazulegen`}</button>`:''}${d.teilbar?`<button data-a="amod" data-p="${esc(d.quelle)}" data-v="einzeln">In einzelne Projekte aufteilen</button>`:''}${d.ordner?`<button data-a="amod" data-p="${esc(d.ordner)}" data-v="projekt">Ganzen Ordner „${esc(bib(d.ordner))}“ als ein Projekt</button>`:''}</div>
 <div class="fl">${d.dateien.map(([r,s,z])=>`<div><span>${esc(r)}</span><span class="dim">${z[0]==='+'?esc(z.slice(1)):z[0]==='='?'Doppelt, '+esc(z.slice(1)):z?'→ '+esc(z):''}</span><span class="dim" style="text-align:right">${size(s)}</span></div>`).join('')}${d.mehr?`<p class="dim">und ${d.mehr} weitere</p>`:''}</div></div>`}
function alistdraw(){const l=alist(),n=A.sel.size,cnt={};for(const p of A.d.projekte)cnt[p.thema]=(cnt[p.thema]||0)+1;
 $('#achips').innerHTML=`<a href="#" data-a="ath" data-v="" class="${A.thema?'':'on'}"><b>${A.d.projekte.length}</b> Alle Themen</a>`+A.d.themen.filter(t=>cnt[t]).map(t=>`<a href="#" data-a="ath" data-v="${esc(t)}" class="${A.thema===t?'on':''}"><b>${cnt[t]}</b> ${esc(t)}</a>`).join('');
 $('#abulk').innerHTML=`<label style="display:flex;gap:8px;align-items:center"><input type="checkbox" id="aall" style="width:17px;height:17px;accent-color:var(--acc)" ${l.length&&l.every(p=>A.sel.has(p.key))?'checked':''}> Alle ${l.length} angezeigten</label>${n?`<b>${n} ausgewählt</b><select id="abth" aria-label="Thema zuweisen">${themen('','Thema zuweisen …')}</select><button data-a="abaus" data-v="1">Nicht übernehmen</button><button data-a="abaus" data-v="">Übernehmen</button>`:'<span class="dim sm">Projekte anhaken, um mehreren auf einmal ein Thema zu geben</span>'}`;
 $('#alist').innerHTML=l.length?`<div class="list">${l.slice(0,A.lim).map(arow).join('')}</div>${l.length>A.lim?`<p><button data-a="amehr">Weitere anzeigen (${l.length-A.lim})</button></p>`:''}`:'<p class="dim">Nichts gefunden.</p>'}
const listenkopf=()=>`<div class="chips" id="achips" style="margin:0 0 10px"></div><div class="bulk" id="abulk"></div><div id="alist"></div>`;
function idraw(){const d=A.d,s=d.status,run=/analyse|kopieren/.test(s.phase),r=d.ergebnis,e=$('#arch');if(!e)return;const akt=d.projekte.filter(p=>!p.aus),y=scrollY,dop=akt.filter(p=>p.dop||p.da).length;
 e.innerHTML=`<h1>Import</h1><p class="dim" style="max-width:75ch">Lege neue 3D-Dateien, Projektordner oder ZIPs im Explorer in den Importordner. Hier sortierst du sie ins Archiv ein, danach ist der Importordner wieder leer.</p>
 ${s.fehler?`<div class="warn">${esc(s.fehler)}</div>`:''}
 ${r&&!run?`<div class="step"><h2>${r.gestoppt?'Import abgebrochen':'Import erledigt'}</h2><p>${r.gestoppt?esc(r.gestoppt)+' ':''}${nf(r.kopiert,0)} Datei${r.kopiert===1?'':'en'} einsortiert${r.doppelt?`, ${nf(r.doppelt,0)} doppelte aus dem Import entfernt`:''}.</p>${r.orte.length?`<p class="sm dim">${r.orte.map(esc).join('<br>')}</p>`:''}${r.fehlerzahl?`<div class="warn">${nf(r.fehlerzahl,0)} Datei${r.fehlerzahl===1?' ist':'en sind'} im Import geblieben:<br>${r.fehler.slice(0,8).map(([q,t])=>`${esc(q)}: ${esc(t)}`).join('<br>')}</div>`:''}</div>`:''}
 <div class="step"><h2>Importordner</h2><p style="overflow-wrap:anywhere"><b>${esc(d.import)}</b></p><button data-a="azeig">Im Explorer öffnen</button> <button data-a="aana" ${run?'disabled':''}>Aktualisieren</button></div>
 ${run?`<div class="step"><h2>${s.phase==='kopieren'?'Wird einsortiert':'Import wird gelesen'}</h2><div id="aprog">${aprog(s)}</div><button data-a="astop">Abbrechen</button></div>`:d.projekte.length?`<div class="step"><h2>Wird einsortiert</h2><p class="dim">Themen und Namen sind Vorschläge. Du kannst sie vorher ändern.</p>${listenkopf()}<p style="margin-top:16px"><button class="pri" data-a="astart" ${akt.length?'':'disabled'}>Jetzt einsortieren</button></p></div>`:`<div class="step"><h2>Nichts zu tun</h2><p class="dim" style="margin-bottom:0">Im Importordner liegen gerade keine 3D-Dateien.</p></div>`}
 ${!run&&d.liegen_n?`<div class="step"><h2>Bleibt im Importordner</h2><p>Hier ist kein 3D-Bezug erkennbar. Diese Dateien werden nicht angefasst:</p><p class="dim sm" style="overflow-wrap:anywhere;margin-bottom:0">${d.liegen.map(esc).join('<br>')}${d.liegen_n>d.liegen.length?`<br>und ${nf(d.liegen_n-d.liegen.length,0)} weitere`:''}</p></div>`:''}`;
 if(!run&&d.projekte.length)alistdraw();scrollTo(0,y)}
function adraw(){if(A.api==='import')return idraw();const d=A.d,s=d.status,run=/analyse|kopieren/.test(s.phase),e=$('#arch'),r=d.ergebnis;if(!e)return;const ready=d.projekte.length&&!run,y=scrollY;
 e.innerHTML=`<h1>Archiv aufbauen</h1><p class="dim" style="max-width:75ch">Druckarchiv kopiert die 3D-Druck-Dateien aus deinen verbundenen Ordnern in ein neues, nach Themen sortiertes Archiv. Deine Originale bleiben unverändert, und vor dem Kopieren siehst du genau, was wohin kommt.</p>
 ${s.fehler?`<div class="warn">${esc(s.fehler)}</div>`:''}${d.offline?.length?`<div class="warn">Bei der Analyse nicht erreichbar und daher nicht dabei: ${d.offline.map(esc).join(', ')}</div>`:''}
 ${r&&!run?`<div class="step"><h2>${r.gestoppt?'Archiv noch nicht vollständig':'Dein Archiv ist fertig'}</h2><p>${r.gestoppt?esc(r.gestoppt)+' ':''}${nf(r.kopiert,0)} von ${nf(r.gesamt,0)} Dateien kopiert und geprüft (${size(r.bytes)}).${r.berichte.length?` Im Archiv ${r.berichte.length===1?'liegt':'liegen'} dazu: ${r.berichte.map(esc).join(', ')}.`:''}</p>${r.fehlerzahl?`<div class="warn">${nf(r.fehlerzahl,0)} Datei${r.fehlerzahl===1?'':'en'} nicht kopiert:<br>${r.fehler.slice(0,8).map(([q,t])=>`${esc(q)}: ${esc(t)}`).join('<br>')}${r.fehlerzahl>8?'<br>Alle weiteren stehen im Protokoll.':''}</div>`:''}<button class="pri" data-a="azeig">Archivordner öffnen</button> <button data-a="anur">Nur noch das neue Archiv anzeigen</button><p class="dim sm" style="margin-bottom:0">Das blendet die alten Ordner nur in Druckarchiv aus. Gelöscht wird nichts.</p></div>`:''}
 <div class="step"><h2>1. Zielordner</h2>${d.ziel?`<p style="overflow-wrap:anywhere"><b>${esc(d.ziel)}</b>${d.frei!=null?` <span class="dim">(${size(d.frei)} frei)</span>`:''}</p>`:'<p class="dim">Wähle ein Laufwerk oder einen Ordner außerhalb deiner bisherigen Ordner. Ist er nicht leer, wird darin „3D-Druckarchiv“ angelegt.</p>'}<button class="${d.ziel?'':'pri'}" data-a="aziel" ${run?'disabled':''}>${d.ziel?'Anderen Ordner wählen':'Ordner wählen'}</button><div class="path" style="max-width:620px"><input id="az" placeholder="oder Pfad eintippen, z. B. E:\\3D-Druckarchiv" aria-label="Zielpfad"><button data-a="azielp" ${run?'disabled':''}>Übernehmen</button></div></div>
 <div class="step"><h2>2. Ordner analysieren</h2><p class="dim">${d.quellen.length?'Quellen: '+d.quellen.map(esc).join(', '):'Es sind keine Quellordner verbunden.'}</p>${s.phase==='analyse'?`<div id="aprog">${aprog(s)}</div><button data-a="astop">Abbrechen</button>`:`<button class="${d.ziel&&!d.projekte.length?'pri':''}" data-a="aana" ${d.ziel&&d.quellen.length&&!run?'':'disabled'}>${d.projekte.length?'Neu analysieren':'Analysieren'}</button>${d.zeit?` <span class="dim sm">Stand ${datum(d.zeit)}, ${new Date(d.zeit*1000).toLocaleTimeString('de-DE',{hour:'2-digit',minute:'2-digit'})} Uhr</span>`:''}${d.veraltet?'<div class="warn" style="margin:12px 0 0">Seit der Analyse haben sich die verbundenen Ordner geändert. Bitte neu analysieren.</div>':''}`}</div>
 ${s.phase==='kopieren'?`<div class="step"><h2>Archiv wird angelegt</h2><div id="aprog">${aprog(s)}</div><button data-a="astop">Abbrechen</button></div>`:''}
 ${ready?`<div class="step"><h2>3. Vorschau prüfen</h2><div class="stat"><div><b>${nf(d.dateien,0)}</b><span class="dim">Dateien zu kopieren</span></div><div><b>${size(d.bytes)}</b><span class="dim">Speicherplatz</span></div><div><b>${nf(d.doppelt,0)}</b><span class="dim">Doppelte (${size(d.doppelt_bytes)})</span></div>${d.schon?`<div><b>${nf(d.schon,0)}</b><span class="dim">Schon im Archiv</span></div>`:''}<div><b>${nf(d.zips,0)}</b><span class="dim">ZIPs entpackt</span></div></div>
 <label style="display:flex;gap:10px;align-items:start;margin:14px 0"><input type="checkbox" id="arest" style="width:auto;margin-top:5px" ${d.rest?'checked':''}><span>Auch alles ohne 3D-Bezug mitnehmen<br><span class="dim sm">Programme, Videos, Dokumente, einzelne Fotos und so weiter. Normalerweise ausgeschaltet.</span></span></label>
 ${d.weg?`<p>Nicht dabei, weil kein 3D-Bezug erkennbar ist: <b>${nf(d.weg,0)} Dateien (${size(d.weg_bytes)})</b>. Nach dem Kopieren stehen sie einzeln im Protokoll.${d.packer?` Darunter ${d.packer===1?'ist 1 RAR- oder 7z-Archiv':`sind ${nf(d.packer,0)} RAR- und 7z-Archive`}, in die Druckarchiv nicht hineinsehen kann.`:''}</p>`:''}
 ${d.typen.length?`<div class="tab2">${tabelle('Nach Dateityp',d.typen,k=>({stl:'STL','3mf':'3MF',obj:'OBJ',gcode:'G-Code',bild:'Bilder',pdf:'PDF',text:'Texte',cad:'CAD'}[k]||k))}${tabelle('Nach Quellordner',d.orte,k=>k)}</div>`:''}
 <p class="dim">Das Thema ist ein Vorschlag anhand der Namen. Was nicht zuzuordnen war, steht unter „Unsortiert“.</p><div class="chips" id="achips" style="margin:0 0 10px"></div>
 <div style="display:flex;gap:10px;flex-wrap:wrap"><input id="aq" type="search" placeholder="Nach Name oder Quellordner suchen" value="${esc(A.q)}" style="flex:1;min-width:200px" aria-label="Projekte suchen"><select id="af" aria-label="Filter"><option value="">Alle Projekte</option><option value="neu">Wird kopiert</option><option value="dop">Mit Doppelten</option><option value="aus">Nicht übernommen</option></select><select id="aso" aria-label="Sortierung"><option value="">Nach Thema</option><option value="gross">Größte zuerst</option></select></div><div class="bulk" id="abulk"></div><div id="alist"></div></div>
 <div class="step"><h2>4. Archiv anlegen</h2><p>${d.dateien?`${nf(d.dateien,0)} Dateien (${size(d.bytes)}) werden nach <b style="overflow-wrap:anywhere">${esc(d.ziel)}</b> kopiert und danach mit dem Original verglichen.`:'Alles ist schon im Archiv, es gibt nichts Neues zu kopieren.'}</p>${d.frei!=null&&d.bytes>d.frei-2e8?'<div class="warn">Auf dem Ziellaufwerk ist dafür zu wenig Platz.</div>':''}<button class="pri" data-a="astart" ${d.dateien&&!d.veraltet&&!(d.frei!=null&&d.bytes>d.frei-2e8)?'':'disabled'}>Archiv jetzt anlegen</button></div>`:''}`;
 if(ready){$('#af').value=A.filter;$('#aso').value=A.sort;alistdraw();$('#aq').oninput=()=>{A.q=$('#aq').value;A.lim=150;alistdraw()}}scrollTo(0,y)}
async function achange(x){const f=document.activeElement?.id;if(await post(A.api+'/aendern',x)){A.det=null;const k=A.auf;A.auf=null;await aload();if(k&&A.d.projekte.some(p=>p.key===k)&&f==='an')adetail(k)}else adraw()}
async function adetail(k){if(A.auf===k){A.auf=null;return alistdraw()}try{A.det=await(await get(A.api+'/projekt?key='+k)).json();A.auf=k;alistdraw()}catch(e){toast(e.message)}}
const neuesThema=()=>{const t=(prompt('Name des neuen Themas')||'').trim();return t};
async function aset(keys,v){if(v==='*')v=neuesThema();if(!v){adraw();return}await achange({keys,thema:v})}
function achanged(t){
 if(t.dataset.s){A.sel[t.checked?'add':'delete'](t.dataset.s);alistdraw()}
 else if(t.id==='aall'){for(const p of alist())A.sel[t.checked?'add':'delete'](p.key);alistdraw()}
 else if(t.dataset.th)aset([t.dataset.th],t.value);
 else if(t.id==='abth'){const k=[...A.sel];A.sel.clear();aset(k,t.value)}
 else if(t.id==='arest')achange({rest:t.checked});
 else if(t.id==='aso'){A.sort=t.value;A.lim=150;alistdraw()}
 else if(t.id==='af'){A.filter=t.value;A.lim=150;alistdraw()}else return false;return true}
async function aclick(d,b){switch(d.a){
 case'aziel':case'azielp':{const p=d.a==='azielp'?$('#az').value.trim():'';if(d.a==='azielp'&&!p){toast('Bitte einen Pfad eintippen.');break}if(!p)toast('Das Auswahlfenster öffnet sich, eventuell hinter dem Browser.');b.disabled=true;const j=await post('archiv/ziel',{pfad:p});b.disabled=false;if(j?.ok)await aload();break}
 case'aana':if(await post(A.api+'/analyse'))await aload();break;case'astop':b.disabled=true;await post(A.api+'/stop');break;
 case'astart':if(await post(A.api+'/start')){await aload();scrollTo(0,0)}break;
 case'ath':A.thema=d.v;A.lim=150;alistdraw();break;case'amehr':A.lim+=300;alistdraw();break;case'adet':adetail(d.id);break;
 case'aname':achange({keys:[d.id],name:$('#an').value});break;case'aaus':achange({keys:[d.id],aus:!!d.v});break;
 case'abaus':{const k=[...A.sel];A.sel.clear();achange({keys:k,aus:!!d.v});break}
 case'aneu':A.auf=null;achange({keys:[d.id],neu:!!d.v});break;
 case'amod':A.auf=null;achange({ordner:d.p,modus:d.v});break;case'azeig':await post(A.api+'/zeigen');break;
 case'anur':if(await post('archiv/nurarchiv')){await load();location.hash='#/projekte';toast('Es wird nur noch das neue Archiv angezeigt.')}}}

/* ---------- Bedienung */
document.addEventListener('click',async e=>{const b=e.target.closest('[data-a]');if(!b)return;const d=b.dataset,f=F[d.id],p=P[d.id];if(b.closest('#arch')){if(b.tagName==='A')e.preventDefault();return aclick(d,b)}
 switch(d.a){
  case'burger':$('#nav').classList.toggle('auf');break;
  case'fav':e.stopPropagation();if(await setMeta(p,{favorit:!p.meta.favorit}))render();break;
  case'proj':location.hash='#/p/'+d.id;break;case'file':openFile(f);break;case'close':closeV();break;case'step':step(+d.n);break;
  case'back':histN>0?history.back():location.hash='#/projekte';break;
  case'opt':S[d.k]=d.v;mem.set(d.k,d.v);S.limit=90;render();break;
  case'open':if(await post('oeffnen/'+d.id,{mit:d.m}))toast('Wird geöffnet …');break;
  case'cover':if(await setMeta(f.p,{titelbild:f.id})){toast('Titelbild gesetzt');render()}break;
  case'plate':openFile(cf,+d.n||undefined);break;
  case'cam':if(!V)break;if(d.n==='2'){V.grid=!V.grid;b.classList.toggle('on',V.grid);V.ask()}else if(d.n==='3'){V.m.feat=!V.m.feat;b.classList.toggle('on',V.m.feat);V.ask()}else V.reset(d.n==='1');break;
  case'scan':if(await post('scan'))load();break;case'set':settings();break;case'closeset':$('#set').close();break;
  case'addlib':addLib('',b);break;case'addpath':{const v=b.parentElement.querySelector('input').value.trim();if(v)addLib(v,b);else toast('Bitte einen Pfad eintippen.');break}
  case'dellib':if(await post('bibliothek',{pfad:d.p,weg:1})){await load();settings()}break;
  case'prog':toast('Das Auswahlfenster öffnet sich, eventuell hinter dem Browser.');if(await post('programm',{id:d.id}))settings();break;
  case'desk':{b.disabled=true;const j=await post('desktop');b.disabled=false;if(j?.ok)toast('Das Symbol liegt auf dem Desktop.');break}
  case'cache':await post('ablage');break;
  case'quit':if(await post('beenden')){$('#set').close();document.body.innerHTML='<div class="empty"><h1>Druckarchiv ist beendet</h1><p>Du kannst diesen Tab schließen.</p></div>'}}});
document.addEventListener('change',async e=>{if(e.target.closest('#arch')){achanged(e.target);return}if(e.target.id==='ss'){if(await post('startsuche',{an:e.target.checked}))toast('Gespeichert');return}if(e.target.id==='sort'){S.sort=e.target.value;mem.set('sort',S.sort);render()}});
let histN=0,qt;addEventListener('hashchange',()=>{histN++;S.limit=90;S.pub=S.pub;$('#nav').classList.remove('auf');if(route()[0]!=='p')shown=[];render();scrollTo(0,0)});
$('#q').oninput=()=>{clearTimeout(qt);qt=setTimeout(()=>{S.limit=90;if(/^(p|archiv|import)$/.test(route()[0]))location.hash='#/projekte';else render()},140)};
if(LOKAL)progs();load().catch(()=>toast('Die Sammlung konnte nicht geladen werden.'));
</script></body></html>
'''

if __name__ == "__main__":
    try:
        main()
    except Exception as exc:                         # Fenster beim Doppelklick nicht sofort schliessen
        log("Fehler:", exc)
        if sys.stdin and sys.stdin.isatty():
            input("Eingabetaste zum Schliessen ...")
        raise SystemExit(1)
