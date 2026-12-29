# Druckarchiv

Deine 3D-Druck-Sammlung im Browser: ansehen, suchen, sortieren. Ein einziges Python-Skript, ohne Installation, ohne Zusatzpakete und ohne Internet.

![Projektübersicht mit vier Projekten](bilder/projekte.png)

## Was es kann

- **3D-Vorschau** für STL, 3MF und OBJ, drehbar und mit Filamentfarben
- **G-Code** mit Schichtregler, dazu Druckzeit, Gewicht und Filament
- **DXF** als Zeichnung, gespeicherte Vorschaubilder aus FreeCAD und Fusion
- **Öffnen im Slicer:** Bambu Studio, OrcaSlicer, PrusaSlicer, Cura
- **Ordnung:** Suche, Favoriten, Schlagworte, Notizen
- **Archiv aufbauen:** kopiert eine gewachsene Sammlung nach Themen sortiert in einen neuen Ordner, entpackt ZIPs und legt Doppelte nur einmal ab
- **Import:** sortiert neue Dateien aus dem Ordner `_Import` ins Archiv ein

![Druckbahnen eines Windlichts mit Schichtregler](bilder/druckbahnen.png)

## Starten

Voraussetzung ist Python ab Version 3.8.

```
python druckarchiv.py
```

Der Browser öffnet sich von selbst. Beim ersten Start wählst du den Ordner mit deinen Druckdateien.

Unter Windows legt **Einstellungen → „Symbol auf dem Desktop anlegen“** ein Symbol an, mit dem das Programm per Doppelklick startet.

| Option | Wirkung |
|---|---|
| `--port 8777` | anderer Port |
| `--lan` | auch für Handy und Tablet im Heimnetz, nur lesend, **ohne Passwort** |
| `--kein-browser` | Browser nicht automatisch öffnen |
| `--daten ORDNER` | anderer Ort für Cache und Einstellungen |

## Was mit deinen Dateien passiert

- **Ansehen und Archiv aufbauen:** Deine Dateien werden nur gelesen. Das Archiv besteht aus Kopien, die mit dem Original verglichen werden.
- **Import:** Der Ordner `_Import` wird geleert. Entfernt wird nur, was nachweislich im Archiv liegt. Gelöschtes landet nicht im Papierkorb.
- **Eigene Daten:** Favoriten, Notizen und Vorschaubilder liegen unter Windows in `%LOCALAPPDATA%\Druckarchiv`.

## Grenzen

- STEP-Dateien werden gelistet, haben aber keine Vorschau.
- RAR- und 7z-Archive kann das Programm nicht öffnen.
- Die Themen beim Archivaufbau sind Vorschläge anhand der Namen.

## Dank

Die Idee stammt von „STL-Copilot“, einer Docker-Anwendung für das NAS. Druckarchiv ist davon unabhängig neu geschrieben.

## Lizenz

[MIT](LICENSE): Du darfst Druckarchiv frei nutzen, ändern und weitergeben, solange der Lizenztext dabeibleibt. Die Nutzung erfolgt ohne Gewähr. Halte vor dem Archivaufbau und dem ersten Import eine Sicherung deiner Dateien bereit.
