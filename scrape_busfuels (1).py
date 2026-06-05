#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
ÖPNV-Bus-Kraftstoff-Scraper
============================

Systematische Erfassung öffentlich kommunizierter Verwendung alternativer
Kraftstoffe in deutschen Bus-Flotten als qualitative Evidenzbasis für die
Evaluation des Saubere-Fahrzeuge-Beschaffungs-Gesetzes (SaubFahrzeugBeschG).

Architektur
-----------
1. Generiere Suchanfragen aus Kreuzprodukt (Kraftstoff-Terme x Kontext-Terme)
2. Frage Google News RSS ab (frei, ohne API-Key, deckt deutsche Medien gut ab)
3. Lade gefundene Artikel und extrahiere Haupttext (trafilatura)
4. Erkenne via Regex: Kraftstofftyp, Verkehrsbetrieb, Bundesland, Fahrzeuganzahl
5. Schreibe strukturierte CSV inkl. Quelle, Datum, Textauszug

Methodische Limitationen (für Berichts-Annex)
---------------------------------------------
- Selektionsverzerrung: nur öffentlich kommunizierte Umstellungen
- PR-Bias: Kraftstoffe mit höherem PR-Wert (z. B. HVO100) sind überrepräsentiert
- Größenverzerrung: große Verkehrsbetriebe sind überrepräsentiert
- Sprachfilter: nur deutschsprachige Inhalte
- Indexierungsverzerrung: jüngere Inhalte besser auffindbar als ältere

Nutzung
-------
    pip install requests feedparser trafilatura beautifulsoup4 tqdm python-dateutil
    python scrape_busfuels.py --output results.csv --max-per-query 30

Output
------
- results.csv: Treffer (ein Treffer pro Zeile, dedupliziert nach URL)
- scrape_log.csv: Log aller besuchten URLs inkl. Statuscodes

Autor: Sam (BMV-Evaluation SaubFahrzeugBeschG)
"""

from __future__ import annotations

import argparse
import csv
import logging
import re
import sys
import time
import urllib.parse
from dataclasses import asdict, dataclass, field
from datetime import datetime
from pathlib import Path
from typing import Optional

try:
    import feedparser
    import requests
    import trafilatura
    from bs4 import BeautifulSoup
    from tqdm import tqdm
except ImportError as e:
    print(f"Fehlende Abhängigkeit: {e}", file=sys.stderr)
    print("Installiere mit: pip install requests feedparser trafilatura beautifulsoup4 tqdm", file=sys.stderr)
    sys.exit(1)


# =============================================================================
# KONFIGURATION
# =============================================================================

USER_AGENT = (
    "Mozilla/5.0 (compatible; OEPNV-Research-Bot/1.0; "
    "Policy-Evaluation SaubFahrzeugBeschG)"
)
REQUEST_TIMEOUT = 30
RATE_LIMIT_SECONDS = 1.5  # Pause zwischen Artikel-Anfragen
MIN_TEXT_LENGTH = 250  # Minimale Textlänge für Verarbeitung

# Kraftstoff-Suchterme (Achse 1)
FUEL_TERMS = [
    "HVO100",
    "HVO 100",
    "HVO Diesel",
    "Biodiesel",
    "Biokraftstoff",
    "Biomethan",
    "Biogas",
    "CNG",
    "Erdgas",
    "Wasserstoffbus",
    "Brennstoffzellenbus",
    "Elektrobus",
    "E-Bus",
    "synthetischer Kraftstoff",
    "e-Fuel",
]

# Kontext-Suchterme (Achse 2) – stellt sicher, dass Treffer im ÖPNV-Kontext sind
CONTEXT_TERMS = [
    "Linienbus",
    "ÖPNV",
    "Verkehrsbetrieb",
    "Stadtwerke Bus",
    "Verkehrsgesellschaft",
    "Busflotte",
    "Umstellung Bus",
]

# Kraftstoff-Erkennungsmuster (case-insensitive Regex)
# Sortierung wichtig: spezifischere Pattern zuerst (HVO100 vor HVO)
FUEL_PATTERNS: dict[str, str] = {
    "HVO100": r"\bHVO[\s-]?100\b|hydrierte[sn]?\s+Pflanzen(?:öl|öle)|HVO[\s-]?Diesel",
    "HVO_unspez": r"\bHVO\b",  # Fallback, falls nicht HVO100 spezifiziert
    "Biodiesel": r"\bBiodiesel\b|\bFAME\b|\bB[\s-]?100\b",
    "Biomethan_Biogas": r"\bBiomethan\b|\bBiogas\b|\bBio[- ]?(?:CNG|LNG)\b",
    "CNG_Erdgas": r"\b(?:CNG|Erdgas)(?:bus|busse|antrieb|fahrzeug)?\b|Compressed Natural Gas",
    "LNG": r"\bLNG\b|Flüssigerdgas|Liquefied Natural Gas",
    "Wasserstoff_FCEV": r"\bWasserstoff(?:bus|busse|antrieb)?\b|\bH2[\s-]?Bus\b|\bFCEV\b|Brennstoffzelle(?:nbus|nbusse)?",
    "Elektro_BEV": (
        r"\b(?:Elektro|E[\s-]?)[Bb]us(?:se)?\b"
        r"|\beBus(?:se)?\b"
        r"|\bElektroantrieb\b"
        r"|\bBEV\b"
        r"|batteriebetrieb"
        r"|batterieelektrisch"
        r"|\bBatteriebus(?:se)?\b"
    ),
    "Synthetisch_PtL": r"\b[Ee][\s-]?[Ff]uel(?:s)?\b|synthetische[rs]?\s+Kraftstoff(?:e)?|Power-to-Liquid|\bPtL\b|\be-?[Dd]iesel\b",
}

# Verkehrsbetrieb-Erkennung
# -------------------------
# Wird primär aus operators_vdv.py geladen (automatisch generiert aus der
# VDV-Mitgliederliste; siehe build_operators_from_vdv.py).
# Fallback ist eine kleine, manuell kuratierte Notliste — sie wird nur
# verwendet, wenn operators_vdv.py nicht existiert.
#
# Format: { Anzeigename: (Bundesland, Regex-Pattern) }

try:
    from operators_vdv import OPERATORS as _VDV_OPERATORS  # type: ignore
    OPERATORS: dict[str, tuple[str, str]] = dict(_VDV_OPERATORS)
    logging.getLogger(__name__).info(
        "OPERATORS aus operators_vdv.py geladen: %d Einträge", len(OPERATORS)
    )
except ImportError:
    # Fallback: manuelle Notliste (nur größte Betreiber, unvollständig!)
    OPERATORS = {
        "BVG Berlin": ("Berlin", r"\b(?:Berliner\s+Verkehrsbetriebe|BVG)\b"),
        "Hamburger Hochbahn": ("Hamburg", r"\b(?:Hamburger\s+)?Hochbahn\b"),
        "MVG München": ("Bayern", r"\bMVG\b|Münchner\s+Verkehrsgesellschaft"),
        "Stadtwerke Augsburg": ("Bayern", r"Stadtwerke\s+Augsburg|\bswa\b"),
        "REVG Rhein-Erft": ("Nordrhein-Westfalen", r"\bREVG\b|Rhein-Erft-Verkehrsgesellschaft"),
        "Stadtwerke Bamberg": ("Bayern", r"Stadtwerke\s+Bamberg"),
        "KVB Köln": ("Nordrhein-Westfalen", r"\bKVB\b|Kölner\s+Verkehrs[-\s]?Betriebe"),
        "Rheinbahn Düsseldorf": ("Nordrhein-Westfalen", r"\bRheinbahn\b"),
        "ÜSTRA Hannover": ("Niedersachsen", r"\bÜSTRA\b|üstra"),
        "DVB Dresden": ("Sachsen", r"\bDVB\b|Dresdner\s+Verkehrsbetriebe"),
    }

# Mengenangaben (Fahrzeug-Anzahl) – Heuristik
QUANTITY_PATTERNS = [
    r"(\d{1,4})\s+(?:Linien)?[Bb]usse?\b",
    r"(?:Flotte|Bestand)\s+(?:von|mit|aus)\s+(\d{1,4})\s+(?:Linien)?[Bb]usse",
    r"(\d{1,4})\s+(?:Diesel|Gas|HVO)\s*-?\s*[Bb]usse",
    r"(?:insgesamt|gesamt)\s+(\d{1,4})\s+(?:Linien)?[Bb]usse",
]

# Heuristik: deutscher Kontext (filtert Österreich/Schweiz teilweise heraus)
AUSTRIA_SWISS_TERMS = [
    "österreich", " tirol", " wien", " salzburg", " graz", " linz", " innsbruck",
    "schweiz", " zürich", " basel", " bern ", " genf", " luzern",
]
GERMANY_TERMS = [
    "deutschland", "bundesland", "bundesweit", " nrw ", "nordrhein-westfalen",
    "bayern", " berlin", "hamburg", "münchen", " köln", "stuttgart", "frankfurt",
    "düsseldorf", " leipzig", " dresden", "hannover", " bremen",
    "niedersachsen", "rheinland-pfalz", "schleswig-holstein", "saarland",
    "sachsen", "thüringen", "brandenburg", "mecklenburg-vorpommern", "hessen",
]


# =============================================================================
# DATENMODELL
# =============================================================================


@dataclass
class Treffer:
    """Ein deduplizierter Treffer für die Auswertung."""

    query: str
    title: str
    url: str
    source_domain: str
    published_date: str
    operator: Optional[str]
    bundesland: Optional[str]
    fuels_detected: str  # komma-separiert
    quantity_buses: Optional[int]
    excerpt: str
    full_text_length: int
    accessed_at: str
    germany_relevant: bool


@dataclass
class LogEntry:
    """Eintrag im Scrape-Log."""

    url: str
    query: str
    status: str  # "ok" | "too_short" | "no_fuels" | "fetch_error" | "non_germany"
    accessed_at: str
    note: str = ""


# =============================================================================
# KERNFUNKTIONEN
# =============================================================================


def google_news_rss(query: str, hl: str = "de", gl: str = "DE") -> list[dict]:
    """Lade Google News RSS für eine Suchanfrage. Gibt Liste von Entries zurück."""
    url = (
        f"https://news.google.com/rss/search?q={urllib.parse.quote(query)}"
        f"&hl={hl}&gl={gl}&ceid={gl}:{hl}"
    )
    try:
        feed = feedparser.parse(url)
        return list(feed.entries)
    except Exception as exc:  # noqa: BLE001
        logging.error("RSS-Fehler für '%s': %s", query, exc)
        return []


def fetch_article(url: str, session: requests.Session) -> tuple[str, str]:
    """Lade Artikel, extrahiere Haupttext (trafilatura) und Titel. Gibt (text, title)."""
    try:
        response = session.get(url, timeout=REQUEST_TIMEOUT, allow_redirects=True)
        response.raise_for_status()
    except requests.RequestException as exc:
        logging.debug("HTTP-Fehler %s: %s", url, exc)
        return ("", "")

    html = response.text

    # Haupttext via trafilatura
    text = trafilatura.extract(
        html, include_comments=False, include_tables=False, favor_recall=True
    ) or ""

    # Titel via BeautifulSoup
    try:
        soup = BeautifulSoup(html, "html.parser")
        h1 = soup.find("h1")
        title_tag = soup.find("title")
        title = (h1.get_text(strip=True) if h1 else
                 (title_tag.get_text(strip=True) if title_tag else ""))
    except Exception:  # noqa: BLE001
        title = ""

    return (text, title)


def detect_fuels(text: str) -> list[str]:
    """Erkenne erwähnte Kraftstoffe (Liste der Kategorienamen)."""
    detected = []
    matched_hvo100 = False
    for fuel, pattern in FUEL_PATTERNS.items():
        if re.search(pattern, text, re.IGNORECASE):
            if fuel == "HVO100":
                matched_hvo100 = True
            # HVO_unspez nur, wenn HVO100 NICHT bereits getroffen
            if fuel == "HVO_unspez" and matched_hvo100:
                continue
            detected.append(fuel)
    return detected


def detect_operators(text: str) -> list[tuple[str, str]]:
    """Erkenne alle erwähnten Verkehrsbetriebe. Gibt Liste von (Name, Bundesland)."""
    found = []
    for op_name, (bundesland, pattern) in OPERATORS.items():
        if re.search(pattern, text, re.IGNORECASE):
            found.append((op_name, bundesland))
    return found


def detect_quantity(text: str) -> Optional[int]:
    """Versuche, eine Bus-Anzahl zu extrahieren (heuristisch, mit Plausibilität)."""
    candidates = []
    for pattern in QUANTITY_PATTERNS:
        for match in re.finditer(pattern, text):
            try:
                qty = int(match.group(1))
                if 1 <= qty <= 5000:
                    candidates.append(qty)
            except (ValueError, IndexError):
                continue
    # Heuristik: nimm Maximum (i.d.R. Gesamtflotten-Angabe relevanter als Pilotzahl)
    return max(candidates) if candidates else None


def extract_excerpt(text: str, fuels: list[str], max_chars: int = 500) -> str:
    """Extrahiere Textauszug rund um die erste Kraftstoff-Erwähnung."""
    if not text:
        return ""
    if not fuels:
        return text[:max_chars].strip()

    # Finde frühste Kraftstoff-Erwähnung
    earliest = len(text)
    for fuel in fuels:
        pattern = FUEL_PATTERNS.get(fuel)
        if not pattern:
            continue
        match = re.search(pattern, text, re.IGNORECASE)
        if match and match.start() < earliest:
            earliest = match.start()

    start = max(0, earliest - 200)
    end = min(len(text), earliest + 300)
    excerpt = text[start:end].strip()
    if start > 0:
        excerpt = "..." + excerpt
    if end < len(text):
        excerpt = excerpt + "..."
    # Whitespace normalisieren
    excerpt = re.sub(r"\s+", " ", excerpt)
    return excerpt


def is_germany_relevant(text: str, title: str = "") -> bool:
    """Heuristik: Treffer in Deutschland verortet?

    Zählt Vorkommen (nicht nur Unique Matches) für robustere Differenzierung.
    """
    combined = (title + " " + text[:2500]).lower()
    austria_swiss_count = sum(combined.count(w) for w in AUSTRIA_SWISS_TERMS)
    germany_count = sum(combined.count(w) for w in GERMANY_TERMS)
    # Konservativ: wenn deutlich mehr AT/CH-Indikatoren, ausschließen
    if austria_swiss_count >= 2 and austria_swiss_count > germany_count:
        return False
    return True


# =============================================================================
# MAIN
# =============================================================================


def build_queries() -> list[str]:
    """Erzeuge Suchanfragen aus Kreuzprodukt."""
    queries = []
    # Direkte Anfragen pro Kraftstoff
    for fuel in FUEL_TERMS:
        queries.append(f"{fuel} Bus Deutschland")
    # Kombinierte Anfragen
    for fuel in FUEL_TERMS:
        for context in CONTEXT_TERMS:
            queries.append(f'"{fuel}" {context}')
    return queries


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[1])
    parser.add_argument("--output", default="results.csv", help="Output-CSV")
    parser.add_argument("--log", default="scrape_log.csv", help="Log-CSV")
    parser.add_argument("--max-per-query", type=int, default=30,
                        help="Max. Treffer pro Suchanfrage")
    parser.add_argument("--include-non-germany", action="store_true",
                        help="AT/CH nicht herausfiltern")
    parser.add_argument("--limit-queries", type=int, default=None,
                        help="Nur die ersten N Queries verarbeiten (Test)")
    parser.add_argument("--verbose", "-v", action="store_true")
    args = parser.parse_args()

    logging.basicConfig(
        level=logging.DEBUG if args.verbose else logging.INFO,
        format="%(asctime)s [%(levelname)s] %(message)s",
    )

    # HTTP-Session mit User-Agent
    session = requests.Session()
    session.headers.update({"User-Agent": USER_AGENT, "Accept-Language": "de-DE,de;q=0.9"})

    queries = build_queries()
    if args.limit_queries:
        queries = queries[: args.limit_queries]
    logging.info("Geplante Suchanfragen: %d", len(queries))

    treffer_list: list[Treffer] = []
    log_entries: list[LogEntry] = []
    seen_urls: set[str] = set()

    for query in tqdm(queries, desc="Queries"):
        entries = google_news_rss(query)[: args.max_per_query]
        logging.debug("Query '%s' -> %d Entries", query, len(entries))

        for entry in entries:
            url = entry.get("link", "").strip()
            if not url or url in seen_urls:
                continue
            seen_urls.add(url)

            time.sleep(RATE_LIMIT_SECONDS)
            now = datetime.now().isoformat(timespec="seconds")

            text, title = fetch_article(url, session)
            if not text:
                log_entries.append(LogEntry(url, query, "fetch_error", now))
                continue
            if len(text) < MIN_TEXT_LENGTH:
                log_entries.append(LogEntry(url, query, "too_short", now,
                                            f"len={len(text)}"))
                continue

            germany_rel = is_germany_relevant(text, title)
            if not germany_rel and not args.include_non_germany:
                log_entries.append(LogEntry(url, query, "non_germany", now))
                continue

            fuels = detect_fuels(text)
            if not fuels:
                log_entries.append(LogEntry(url, query, "no_fuels", now))
                continue

            ops = detect_operators(text)
            op_name, op_land = (ops[0] if ops else (None, None))
            if len(ops) > 1:
                # Mehrere Betreiber im Text – nimm den, dessen Treffer am weitesten
                # vorn im Text steht (Heuristik: Erstnennung = Hauptthema)
                positions = []
                for name, land in ops:
                    pattern = OPERATORS[name][1]
                    m = re.search(pattern, text, re.IGNORECASE)
                    if m:
                        positions.append((m.start(), name, land))
                if positions:
                    positions.sort()
                    _, op_name, op_land = positions[0]

            quantity = detect_quantity(text)
            domain = urllib.parse.urlparse(url).netloc

            published = entry.get("published", "") or entry.get("pubDate", "")

            treffer = Treffer(
                query=query,
                title=title or entry.get("title", ""),
                url=url,
                source_domain=domain,
                published_date=str(published),
                operator=op_name,
                bundesland=op_land,
                fuels_detected=",".join(fuels),
                quantity_buses=quantity,
                excerpt=extract_excerpt(text, fuels),
                full_text_length=len(text),
                accessed_at=now,
                germany_relevant=germany_rel,
            )
            treffer_list.append(treffer)
            log_entries.append(LogEntry(url, query, "ok", now,
                                        f"fuels={','.join(fuels)}"))

    # Schreiben
    out_path = Path(args.output)
    log_path = Path(args.log)

    if treffer_list:
        with out_path.open("w", newline="", encoding="utf-8") as f:
            writer = csv.DictWriter(f, fieldnames=list(asdict(treffer_list[0]).keys()))
            writer.writeheader()
            for t in treffer_list:
                writer.writerow(asdict(t))
        logging.info("✓ %d Treffer geschrieben: %s", len(treffer_list), out_path)
    else:
        logging.warning("Keine Treffer gefunden.")

    with log_path.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=["url", "query", "status",
                                                "accessed_at", "note"])
        writer.writeheader()
        for entry in log_entries:
            writer.writerow(asdict(entry))
    logging.info("✓ %d Log-Einträge geschrieben: %s", len(log_entries), log_path)

    # Kurze Zusammenfassung
    if treffer_list:
        from collections import Counter
        fuel_counter: Counter[str] = Counter()
        for t in treffer_list:
            for f in t.fuels_detected.split(","):
                fuel_counter[f.strip()] += 1
        logging.info("Kraftstoff-Erwähnungen: %s", dict(fuel_counter.most_common()))
        op_counter = Counter(t.operator for t in treffer_list if t.operator)
        logging.info("Top-Betreiber: %s", dict(op_counter.most_common(10)))

    return 0


if __name__ == "__main__":
    sys.exit(main())
