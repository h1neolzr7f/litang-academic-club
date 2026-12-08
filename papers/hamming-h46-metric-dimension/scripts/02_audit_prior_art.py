#!/usr/bin/env python3
"""Stage 2: Primary-Source Academic & Platform Prior-Art Audit.

Audits 5 authoritative primary sources (never relying on unverified secondary summaries):
1. Left to Solve upstream Git tree (distinguishing statements/*.lean from proofs/*.lean!)
2. Left to Solve live /api/pending earliest-PR check
3. Zenodo REST API (existing preprints / DOIs)
4. arXiv Atom API (math.CO / cs.DM preprints)
5. OpenAlex Scholarly API (peer-reviewed literature)
"""
import json
import os
import subprocess
import sys
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone

PROBLEM_ID = sys.argv[1] if len(sys.argv) > 1 else "mo-514640"
QUERY = sys.argv[2] if len(sys.argv) > 2 else '"metric dimension" "H(4,6)"'
OUT_JSON = sys.argv[3] if len(sys.argv) > 3 else "reports/prior_art_report.json"

BARE_DIR = ""
LAST_BASE = ""


def http_get(url, timeout=20):
    req = urllib.request.Request(url, headers={"User-Agent": "math-paper-pipeline/1.0 (https://github.com/h1neolzr7f)"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read().decode("utf-8", errors="replace")


def audit_lefttosolve(pid):
    base_sha = "2ba472c26fac8c9a75c0360cf8440a77059cee7c"
    if os.path.isfile(LAST_BASE):
        try:
            base_sha = json.load(open(LAST_BASE))["base_sha"]
        except Exception:
            pass
    has_stmt = bool(subprocess.run(
        ["git", "--git-dir", BARE_DIR, "ls-tree", base_sha, f"statements/{pid}.lean"],
        capture_output=True, text=True, timeout=15
    ).stdout.strip())
    has_proof = bool(subprocess.run(
        ["git", "--git-dir", BARE_DIR, "ls-tree", base_sha, f"proofs/{pid}.lean"],
        capture_output=True, text=True, timeout=15
    ).stdout.strip())
    pending = {}
    try:
        u = f"https://lefttosolve.com/api/pending?view=earliest&paths=proofs/{pid}.lean&by=h1neolzr7f"
        pending = json.loads(http_get(u, timeout=15))
    except Exception as e:
        pending = {"error": str(e)}
    return {
        "upstream_commit_checked": base_sha,
        "statement_exists_on_main": has_stmt,
        "proof_merged_on_main": has_proof,
        "competing_pending_prs": pending.get("earliest", {}),
        "pending_as_of": pending.get("asOf"),
    }


def audit_zenodo(queries):
    hits = []
    for q in queries:
        try:
            url = f"https://zenodo.org/api/records?q={urllib.parse.quote(q)}&size=10"
            data = json.loads(http_get(url, timeout=20))
            for rec in data.get("hits", {}).get("hits", []):
                md = rec.get("metadata", {})
                hits.append({
                    "query": q,
                    "doi": rec.get("doi"),
                    "title": md.get("title"),
                    "publication_date": md.get("publication_date"),
                    "creators": [c.get("name") for c in md.get("creators", [])[:4]],
                })
        except Exception as e:
            hits.append({"query": q, "error": str(e)})
    return hits


def audit_arxiv(queries):
    hits = []
    ns = {"a": "http://www.w3.org/2005/Atom"}
    for q in queries:
        try:
            url = f"https://export.arxiv.org/api/query?search_query={urllib.parse.quote(q)}&max_results=8"
            root = ET.fromstring(http_get(url, timeout=20))
            for entry in root.findall("a:entry", ns):
                hits.append({
                    "query": q,
                    "id": (entry.findtext("a:id", "", ns) or "").strip(),
                    "title": " ".join((entry.findtext("a:title", "", ns) or "").split()),
                    "published": (entry.findtext("a:published", "", ns) or "")[:10],
                    "authors": [(au.findtext("a:name", "", ns) or "") for au in entry.findall("a:author", ns)[:5]],
                })
        except Exception as e:
            hits.append({"query": q, "error": str(e)})
    return hits


def audit_openalex(query):
    hits = []
    try:
        url = f"https://api.openalex.org/works?search={urllib.parse.quote(query)}&per-page=8"
        data = json.loads(http_get(url, timeout=20))
        for w in data.get("results", []):
            hits.append({
                "title": w.get("title"),
                "year": w.get("publication_year"),
                "doi": w.get("doi"),
                "authors": [a.get("author", {}).get("display_name") for a in w.get("authorships", [])[:5]],
            })
    except Exception as e:
        hits.append({"error": str(e)})
    return hits


def main():
    report = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "problem_id": PROBLEM_ID,
        "lefttosolve_primary_audit": audit_lefttosolve(PROBLEM_ID),
        "zenodo_records": audit_zenodo([
            '"metric dimension" "H(4,6)"',
            '"Hamming graph" "H(4,6)"',
            'mo-514640',
        ]),
        "arxiv_preprints": audit_arxiv([
            'all:"metric dimension" AND all:"H(4,6)"',
            'all:"metric dimension" AND all:"Hamming graph"',
        ]),
        "openalex_works": audit_openalex("metric dimension Hamming graph H(4,6)"),
    }
    os.makedirs(os.path.dirname(OUT_JSON), exist_ok=True)
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2, ensure_ascii=False)
    print(json.dumps(report, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
