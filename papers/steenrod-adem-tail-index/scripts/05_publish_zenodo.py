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


def build_zenodo_metadata(github_user="h1neolzr7f", repo_name="steenrod-adem-tail-index"):
    return {
        "title": "Last Index of Length-Preserving Terms in the Mod-Two Adem Expansion: A Formally Verified Proof",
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
            "<p>We prove that in the mod-2 Steenrod algebra A_2, for every integer n >= 0 and every nonempty "
            "admissible sequence I = (i_1, ..., i_k), every length-preserving admissible monomial Sq^J (|J| = k) "
            "appearing with nonzero coefficient in the admissible basis expansion of Sq^n Sq^I satisfies j_k >= i_k, "
            "settling MathOverflow Question 497814.</p>"
            "<p><strong>Constructive Adem reduction (Part A):</strong> Introducing a tail-excess invariant (AllGood "
            "for length-k words and AlmostGood with at most one exceptional index for length-(k+1) words) and a "
            "linear weight termination measure w(I) = sum_{r} (r+1) i_r, we show that every individual Adem rewrite "
            "step preserves the invariant and strictly decreases weight, guaranteeing that every length-k admissible "
            "term produced satisfies j_k >= i_k.</p>"
            "<p><strong>Self-contained Serre-Cartan linear independence (Part B):</strong> To transfer this bound "
            "from our constructed expansion to any admissible expansion modulo the two-sided Adem ideal, we formalize "
            "from scratch the representation of A_2 on F_2[t_1, ..., t_m], prove the Adem relations via the "
            "Bullett-Macdonald generating-function identity, and establish linear independence of admissible "
            "monomials using target-exponent unitriangularity in reverse lexicographic order.</p>"
            "<p><strong>Verification:</strong> Complete 1,807-line Lean 4.33.1 + Mathlib proof (66 theorems/lemmas, "
            "13 definitions) verified strictly inside the Lean kernel (zero sorry, zero native_decide, standard axioms "
            "propext/Classical.choice/Quot.sound), accompanied by an independent stdlib-only Python verifier exhaustively "
            "testing all 314 non-admissible pairs up to degree 16, 45 Bullett-Macdonald identities, and Serre-Cartan "
            "unitriangularity.</p>"
        ),
        "access_right": "open",
        "license": "cc-by-4.0",
        "keywords": [
            "Steenrod algebra",
            "Adem relations",
            "admissible basis",
            "Serre-Cartan basis",
            "Bullett-Macdonald identity",
            "algebraic topology",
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
                "identifier": "https://mathoverflow.net/questions/497814",
                "relation": "references",
                "scheme": "url",
            },
        ],
        "notes": (
            "Corresponding author: litangking (dinglitangking@gmail.com; GitHub: h1neolzr7f). "
            "Statement formalized in Lean 4 as OMA.S_mo_497814.main in lefttosolve2/open-math-agents "
            "(proof submitted as PR #185735). Proof SHA-256: "
            "8b0cd29020efcf88835b0c6c9ff9d17a441377bc411724fc2c160ecd80658bb8."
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
        zenodo_request(f"{bucket_url}/{fname}", token, method="PUT", data=raw, content_type="application/octet-stream")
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
    else:
        print(f"[ZENODO] Draft ready at: {dep.get('links', {}).get('html')}")
        return dep


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write-meta", action="store_true", help="Write .zenodo.json")
    ap.add_argument("--out-dir", default=ROOT)
    ap.add_argument("--zenodo-token", default=os.environ.get("ZENODO_TOKEN", ""))
    ap.add_argument("--sandbox", action="store_true")
    ap.add_argument("--publish", action="store_true", help="Actually mint DOI & publish on Zenodo (irreversible!)")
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
