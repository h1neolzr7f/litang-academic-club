#!/usr/bin/env python3
"""Stage 2: Primary-Source Academic & Platform Prior-Art Audit for mo-499696.

Audits 5 authoritative primary sources:
1. Left to Solve upstream Git tree (statements/mo-499696.lean vs proofs/mo-499696.lean)
2. Left to Solve live /api/pending earliest-PR check
3. Zenodo REST API (existing preprints / DOIs)
4. arXiv Atom API (math.AG / math.GN preprints)
5. OpenAlex & Crossref Scholarly APIs (peer-reviewed literature & BibTeX DOI verification)
"""
import argparse
from datetime import datetime, timezone
import gzip
import json
import os
import subprocess
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET


def http_get(url: str, timeout: int = 35, retries: int = 2) -> str:
    last_err = None
    for attempt in range(retries):
        try:
            req = urllib.request.Request(
                url,
                headers={"User-Agent": "litang-academic-publish/1.0 (mailto:dinglitangking@gmail.com)"},
            )
            with urllib.request.urlopen(req, timeout=timeout) as r:
                raw = r.read()
                if r.info().get("Content-Encoding") == "gzip" or raw[:2] == b"\x1f\x8b":
                    raw = gzip.decompress(raw)
                return raw.decode("utf-8", errors="replace")
        except Exception as e:
            last_err = e
            if attempt + 1 < retries:
                time.sleep(1.5)
    raise last_err


def audit_lefttosolve(pid: str, bare_dir: str, base_sha: str) -> dict:
    has_stmt = None
    has_proof = None
    if bare_dir and os.path.isdir(bare_dir):
        has_stmt = bool(subprocess.run(
            ["git", "--git-dir", bare_dir, "ls-tree", base_sha, f"statements/{pid}.lean"],
            capture_output=True, text=True, timeout=15,
        ).stdout.strip())
        has_proof = bool(subprocess.run(
            ["git", "--git-dir", bare_dir, "ls-tree", base_sha, f"proofs/{pid}.lean"],
            capture_output=True, text=True, timeout=15,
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


def audit_mathoverflow(qid: int) -> dict:
    try:
        q = json.loads(http_get(
            f"https://api.stackexchange.com/2.3/questions/{qid}?site=mathoverflow", timeout=20
        ))
        it = (q.get("items") or [{}])[0]
        return {
            "question_id": qid,
            "title": it.get("title"),
            "owner": it.get("owner", {}).get("display_name"),
            "created_utc": datetime.fromtimestamp(
                it.get("creation_date", 0), timezone.utc
            ).strftime("%Y-%m-%d") if it.get("creation_date") else None,
            "is_answered": it.get("is_answered"),
            "answer_count": it.get("answer_count"),
            "link": it.get("link"),
        }
    except Exception as e:
        return {"question_id": qid, "error": str(e)}


def audit_zenodo(queries: list[str]) -> list[dict]:
    hits = []
    for q in queries:
        try:
            url = f"https://zenodo.org/api/records?q={urllib.parse.quote(q)}&size=8"
            data = json.loads(http_get(url, timeout=45))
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


def audit_arxiv(queries: list[str]) -> list[dict]:
    hits = []
    ns = {"a": "http://www.w3.org/2005/Atom"}
    for q in queries:
        try:
            url = f"https://export.arxiv.org/api/query?search_query={urllib.parse.quote(q)}&max_results=6"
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


def audit_openalex(query: str) -> list[dict]:
    hits = []
    try:
        url = (
            f"https://api.openalex.org/works?search={urllib.parse.quote(query)}"
            f"&per-page=6&mailto=dinglitangking@gmail.com"
        )
        data = json.loads(http_get(url, timeout=30))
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


def verify_crossref_dois(dois: list[str]) -> list[dict]:
    verified = []
    for doi in dois:
        time.sleep(0.5)
        try:
            url = f"https://api.crossref.org/works/{urllib.parse.quote(doi)}"
            msg = json.loads(http_get(url, timeout=20))["message"]
            verified.append({
                "doi": doi,
                "status": "VERIFIED",
                "title": (msg.get("title") or [""])[0],
                "container": (msg.get("container-title") or [""])[0],
                "volume": msg.get("volume"),
                "issue": msg.get("issue"),
                "page": msg.get("page"),
                "year": (msg.get("published", {}).get("date-parts") or [[None]])[0][0],
            })
        except Exception as e:
            verified.append({"doi": doi, "status": "ERROR", "error": str(e)})
    return verified


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--problem-id", default="mo-499696")
    ap.add_argument("--out", default="reports/prior_art_report.json")
    ap.add_argument("--bare-dir", default=os.environ.get("OMA_BARE_DIR", ""))
    ap.add_argument("--base-sha", default="29f946d4efcaf4e1e9ed52160fa9005c7bcde8b3")
    args = ap.parse_args()

    dois_to_verify = [
        "10.1007/978-3-8348-9722-0",
        "10.1007/978-3-658-30733-2",
        "10.1007/BF02684747",
        "10.1090/S0002-9947-1969-0251026-X",
        "10.1017/9781316543870",
        "10.1007/978-3-030-79876-5_37",
        "10.1145/3372885.3373824",
    ]

    report = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "problem_id": args.problem_id,
        "lefttosolve_primary_audit": audit_lefttosolve(args.problem_id, args.bare_dir, args.base_sha),
        "mathoverflow_primary_audit": audit_mathoverflow(499696),
        "zenodo_records": audit_zenodo([
            '"globally constructible" "quasi-compact" "Lean"',
            "mo-499696",
        ]),
        "arxiv_preprints": audit_arxiv([
            'all:"globally constructible" AND all:"quasi-compact"',
            'all:"retrocompact" AND all:"constructible" AND all:"Lean"',
        ]),
        "openalex_works": audit_openalex("constructible globally constructible retrocompact quasi-compact spectral spaces"),
        "crossref_bibtex_verification": verify_crossref_dois(dois_to_verify),
    }
    os.makedirs(os.path.dirname(args.out) or ".", exist_ok=True)
    with open(args.out, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2, ensure_ascii=False)
    print(json.dumps(report, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
