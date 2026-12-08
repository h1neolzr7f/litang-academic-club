#!/usr/bin/env python3
"""Stage 5: Zenodo Deposition & Public Companion Repository Publisher.

Supports BOTH publication paths:
  A. Direct Zenodo REST API deposition + file upload + DOI publish (when ZENODO_TOKEN env or --zenodo-token is provided).
  B. Public GitHub Release companion repo with .zenodo.json + CITATION.cff + standalone Lean 4 + Python verifier + PDF,
     ready for 1-click GitHub->Zenodo automatic DOI minting (https://zenodo.org/account/settings/github/).
"""
import argparse
import json
import os
import urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def build_zenodo_metadata(github_user="h1neolzr7f", repo_name="balanced-bucket-permutations"):
    return {
        "title": "Formally Verified Discrepancy Bounds for Balanced Bucket Permutations and Permutation-Based Consistent Hashing",
        "upload_type": "publication",
        "publication_type": "preprint",
        "publication_date": "2026-12-03",
        "creators": [
            {"name": "litangking", "affiliation": "理塘学术俱乐部", "orcid": "0009-0004-8721-354X"},
            {"name": "bian, yv", "affiliation": "理塘学术俱乐部", "orcid": "0009-0002-6149-1264"},
            {"name": "bei, hanhai", "affiliation": "理塘学术俱乐部", "orcid": "0009-0002-3372-995X"},
            {"name": "freeman", "affiliation": "理塘学术俱乐部", "orcid": "0009-0004-0913-7297"},
            {"name": "12gg", "affiliation": "理塘学术俱乐部", "orcid": "0009-0001-2046-7703"},
            {"name": "SANG, YAN", "affiliation": "理塘学术俱乐部", "orcid": "0009-0001-8935-8572"},
            {"name": "JKLORI", "affiliation": "理塘学术俱乐部", "orcid": "0009-0003-8860-3972"},
        ],
        "description": (
            "<p>We establish and formally verify five structural theorems on load balancing in "
            "permutation-based consistent hashing (MathOverflow Question 110769), where each of "
            "m items ranks n buckets and selects the first live bucket in an arbitrary nonempty subset S.</p>"
            "<p><strong>Finite obstructions for 32 buckets:</strong> For m = 1024 rows on 32 buckets, "
            "(i) a Popoviciu variance bound coupled with a p = 2/3 biased level-2 Walsh-Fourier Bessel "
            "inequality forces an item-load gap strictly greater than 2 (at least 3 items), and "
            "(ii) a 0/1/2/3-deletion finite counting argument forces a gap strictly greater than 1 "
            "after at most three bucket failures (37 &le; winSet &le; 36). For m = 840 rows on 32 buckets, "
            "linear dependence of 4,495 = C(31,3) triple-indicator vectors in R^840 and a pure polynomial "
            "Beta-integral positivity identity (&int;_0^1 x^3(1-x)^3 dx = 1/140) force a gap &gt; 1 on "
            "some live subset of size 4 to 7.</p>"
            "<p><strong>Asymptotic lower bound and exact constructions:</strong> For 2b+1 buckets and "
            "2m &le; C(b,t) rows, a spectrum-free Gram-matrix Frobenius/Cauchy-Schwarz rank bound proves "
            "g &ge; c_t &radic;m / (4 &middot; 4^t) where c_t = 2^t (t!)^2 / (2t+1)!, ruling out bounded "
            "discrepancy for any polynomially growing number of rows. Complementarily, a deterministic "
            "builder characterizes all feasible (n, m, g) triples, and two opposite linear orderings "
            "achieve gap 1 for every n.</p>"
            "<p><strong>Verification:</strong> Complete 2,843-line Lean 4.33.1 + Mathlib proof checked "
            "strictly inside the Lean kernel (zero sorry, zero axiom, zero native_decide; standard axioms "
            "propext, Classical.choice, Quot.sound) accompanied by an independent stdlib-only Python "
            "verifier checking all exact rational bounds, Beta integrals, and exhaustive subset cases.</p>"
        ),
        "access_right": "open",
        "license": "cc-by-4.0",
        "keywords": [
            "consistent hashing",
            "balanced bucket permutations",
            "min-wise independent permutations",
            "discrepancy theory",
            "biased Fourier analysis",
            "Gram matrix",
            "Lean 4",
            "formal verification",
        ],
        "related_identifiers": [
            {
                "identifier": f"https://github.com/{github_user}/{repo_name}",
                "relation": "isSupplementedBy",
                "scheme": "url",
            },
            {
                "identifier": "https://mathoverflow.net/questions/110769",
                "relation": "references",
                "scheme": "url",
            },
        ],
        "notes": (
            "Corresponding author: litangking (dinglitangking@gmail.com; GitHub: h1neolzr7f). "
            "Statement formalized in Lean 4 by @strickvl as OMA.S_mo_110769.main in "
            "lefttosolve2/open-math-agents (PR #131954). Proof SHA-256: "
            "bb02318e5b62248d0f7c61909278681918a219b81848bb1bece836fc61a6bb92."
        ),
    }


def zenodo_request(url, token, method="GET", data=None, content_type="application/json"):
    headers = {"Authorization": f"Bearer {token}"}
    if content_type:
        headers["Content-Type"] = content_type
    req = urllib.request.Request(url, data=data, method=method, headers=headers)
    with urllib.request.urlopen(req, timeout=60) as r:
        body = r.read().decode("utf-8", errors="replace")
        return r.status, json.loads(body) if body.strip() else {}


def publish_to_zenodo(token, pdf_path, extra_files, sandbox=False, do_publish=False):
    base = "https://sandbox.zenodo.org/api" if sandbox else "https://zenodo.org/api"
    meta = build_zenodo_metadata()
    _, dep = zenodo_request(f"{base}/deposit/depositions", token, method="POST", data=b"{}")
    dep_id = dep["id"]
    bucket_url = dep["links"]["bucket"]
    print(f"[ZENODO] Created deposition #{dep_id} (sandbox={sandbox})")

    for fpath in [pdf_path] + list(extra_files):
        fname = os.path.basename(fpath)
        raw = open(fpath, "rb").read()
        zenodo_request(
            f"{bucket_url}/{fname}",
            token,
            method="PUT",
            data=raw,
            content_type="application/octet-stream",
        )
        print(f"[ZENODO] Uploaded {fname} ({len(raw)} bytes)")

    _, dep = zenodo_request(
        f"{base}/deposit/depositions/{dep_id}",
        token,
        method="PUT",
        data=json.dumps({"metadata": meta}).encode("utf-8"),
    )
    print(f"[ZENODO] Metadata updated. Prereserved DOI: {dep.get('metadata', {}).get('prereserve_doi', {}).get('doi')}")

    if do_publish:
        _, pub = zenodo_request(f"{base}/deposit/depositions/{dep_id}/actions/publish", token, method="POST")
        print(f"[ZENODO] PUBLISHED!! DOI: {pub.get('doi')} | URL: {pub.get('links', {}).get('record_html')}")
        return pub
    print(f"[ZENODO] Draft ready at: {dep.get('links', {}).get('html')}")
    return dep


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write-meta", action="store_true", help="Write .zenodo.json")
    ap.add_argument("--out-dir", default=ROOT)
    ap.add_argument("--zenodo-token", default=os.environ.get("ZENODO_TOKEN", ""))
    ap.add_argument("--sandbox", action="store_true")
    ap.add_argument("--publish", action="store_true", help="Mint DOI & publish on Zenodo (irreversible!)")
    ap.add_argument("--pdf", default=os.path.join(ROOT, "paper", "main.pdf"))
    ap.add_argument("--extra", nargs="*", default=[])
    args = ap.parse_args()

    if args.write_meta:
        zmeta = build_zenodo_metadata()
        zpath = os.path.join(args.out_dir, ".zenodo.json")
        with open(zpath, "w", encoding="utf-8") as f:
            json.dump(zmeta, f, indent=2, ensure_ascii=False)
        print(f"[STAGE 5] Wrote {zpath}")

    if args.zenodo_token:
        res = publish_to_zenodo(args.zenodo_token, args.pdf, args.extra, sandbox=args.sandbox, do_publish=args.publish)
        rpath = os.path.join(ROOT, "reports", "zenodo_release.json")
        os.makedirs(os.path.dirname(rpath), exist_ok=True)
        with open(rpath, "w", encoding="utf-8") as f:
            json.dump(res, f, indent=2, ensure_ascii=False)


if __name__ == "__main__":
    main()
