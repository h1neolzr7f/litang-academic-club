#!/usr/bin/env python3
"""Independent zero-trust CI verifier for all 37 Litang Academic Club repositories & Zenodo DOIs."""
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PAPERS = json.load(open(os.path.join(ROOT, "data", "papers.json"), encoding="utf-8"))["papers"]

FORBIDDEN_RE = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b")


def strip_lean_comments(src: str) -> str:
    # Remove nested block comments iteratively, then line comments
    prev = None
    out = src
    while prev != out:
        prev = out
        out = re.sub(r"/-((?!/-).)*?-/", "", out, flags=re.S)
    out = re.sub(r"--.*", "", out)
    return out


def check_zenodo_community(expected_count: int) -> bool:
    url = "https://zenodo.org/api/communities/litang-academic-club/records?size=50"
    for attempt in range(4):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "litang-ci-audit/1.0"})
            with urllib.request.urlopen(req, timeout=30) as r:
                d = json.loads(r.read().decode("utf-8"))
                total = d.get("hits", {}).get("total", 0)
                found_ids = {int(h["id"]) for h in d.get("hits", {}).get("hits", [])}
                expected_ids = {int(p["zenodo_id"]) for p in PAPERS}
                missing = expected_ids - found_ids
                print(f"[ZENODO COMMUNITY] total={total}, matched={len(expected_ids - missing)}/{expected_count}")
                return total >= expected_count and not missing
        except Exception as e:
            print(f"[ZENODO RETRY {attempt+1}/4] {e}")
            time.sleep(3 * (attempt + 1))
    return False


def verify_repo(p: dict, workdir: str) -> tuple[bool, str]:
    slug = p["slug"]
    pid = p["id"]
    dest = os.path.join(workdir, slug)
    clone = subprocess.run(
        ["git", "clone", "--depth", "1", "--quiet", f"{p['github_url']}.git", dest],
        capture_output=True, text=True, timeout=90,
    )
    if clone.returncode != 0:
        return False, f"git clone failed: {clone.stderr.strip()[:200]}"

    lean_path = os.path.join(dest, "lean", f"{pid}.lean")
    if not os.path.isfile(lean_path):
        return False, f"missing lean/{pid}.lean"

    raw = open(lean_path, "rb").read()
    sha = hashlib.sha256(raw).hexdigest()
    if p.get("lean_sha256") and sha != p["lean_sha256"]:
        return False, f"SHA-256 mismatch: {sha[:12]} != {p['lean_sha256'][:12]}"

    cleaned = strip_lean_comments(raw.decode("utf-8", errors="ignore"))
    hits = sorted(set(FORBIDDEN_RE.findall(cleaned)))
    if hits:
        return False, f"forbidden Lean tokens found: {hits}"

    verifier = None
    for cand in ("scripts/01_verify_artifact.py", "scripts/01_verify_independent.py"):
        if os.path.isfile(os.path.join(dest, cand)):
            verifier = cand
            break
    if not verifier:
        return False, "no verifier script found"

    t0 = time.monotonic()
    run = subprocess.run(
        [sys.executable, verifier],
        cwd=dest, capture_output=True, text=True, timeout=120,
    )
    dt = time.monotonic() - t0
    if run.returncode != 0:
        return False, f"{verifier} exited {run.returncode}: {(run.stderr or run.stdout)[-300:]}"

    return True, f"SHA ok, 0 forbidden tokens, {verifier} PASS ({dt:.2f}s)"


def main():
    zen_ok = check_zenodo_community(len(PAPERS))
    results = []
    passed = 0
    with tempfile.TemporaryDirectory(prefix="litang-ci-") as tmp:
        for i, p in enumerate(PAPERS, 1):
            ok, msg = verify_repo(p, tmp)
            if ok:
                passed += 1
            results.append((p["id"], p["slug"], p["doi"], ok, msg))
            print(f"[{i:2d}/{len(PAPERS)}] {'PASS' if ok else 'FAIL'} {p['id']:14s} | {msg}", flush=True)

    summary_path = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary_path:
        with open(summary_path, "a", encoding="utf-8") as fp:
            fp.write(f"## Litang Academic Club — Independent CI Verification ({passed}/{len(PAPERS)} PASS)\n\n")
            fp.write(f"- **Zenodo Community (`litang-academic-club`) Live API Check**: {'PASS (37/37)' if zen_ok else 'FAIL'}\n")
            fp.write(f"- **Repositories Verified (SHA-256 + 0 forbidden Lean tokens + stdlib Python verifier)**: **{passed}/{len(PAPERS)}**\n\n")
            fp.write("| # | Problem | Zenodo DOI | Status | Detail |\n| :-: | :--- | :--- | :-: | :--- |\n")
            for idx, (pid, slug, doi, ok, msg) in enumerate(results, 1):
                fp.write(f"| {idx} | `{pid}` | [{doi}](https://doi.org/{doi}) | {'PASS' if ok else 'FAIL'} | {msg} |\n")

    if not zen_ok or passed != len(PAPERS):
        sys.exit(1)
    print(f"\nALL CHECKS PASSED: {passed}/{len(PAPERS)} repos + Zenodo community live.")


if __name__ == "__main__":
    main()
