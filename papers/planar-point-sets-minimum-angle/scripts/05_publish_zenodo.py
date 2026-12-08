#!/usr/bin/env python3
"""Stage 5: Zenodo Deposition & Public Companion Repository Publisher for mo-297137."""
import argparse
import json
import os
import urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def build_zenodo_metadata(github_user="h1neolzr7f", repo_name="planar-point-sets-minimum-angle"):
    return {
        "title": "Extremal Minimum Angles in Planar Point Sets and Regular Polygon Uniqueness: A Formally Verified Lean 4 Proof",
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
            "<p>We present a self-contained, formally verified Lean 4 proof of the extremal minimum-angle "
            "theorem for finite planar point sets (MathOverflow Question 297137, Q1): for every integer "
            "n &gt;= 3, the maximum possible smallest angle formed by three distinct points of an n-point "
            "set S in the Euclidean plane is exactly pi/n, and S attains pi/n if and only if S is the "
            "vertex set of a regular n-gon.</p>"
            "<p><strong>Proof architecture:</strong> Identifying the plane with the complex numbers, we "
            "construct a counterclockwise gift-wrapping convex hull cycle of length m (3 &lt;= m &lt;= n) "
            "and establish a unified Vertex-Wedge Pigeonhole Bound showing that each hull interior angle "
            "is at least (n-2) times the minimum angle. Summing over all m hull vertices yields "
            "m(n-2) * theta_min(S) &lt;= (m-2) * pi, which simultaneously proves theta_min(S) &lt;= pi/n "
            "and forces strict convex position (m = n) with all interior angles equal to (n-2)pi/n at "
            "equality. Equal wedge decomposition at every vertex then forces consecutive edge lengths to "
            "coincide via the cross-product sine law and exterior turns to equal 2pi/n, explicitly "
            "reconstructing the circumcenter, circumradius, and phase of a regular n-gon.</p>"
            "<p><strong>Verification:</strong> The complete 1,621-line Lean 4.33.1 + Mathlib proof "
            "(OMA.solution against OMA.S_mo_297137.main, PR #185752) contains zero sorry, zero admit, "
            "zero axiom, and zero native_decide, supplemented by an independent stdlib-only Python "
            "geometric verification across n = 3..12.</p>"
        ),
        "access_right": "open",
        "license": "cc-by-4.0",
        "keywords": [
            "discrete geometry",
            "planar point sets",
            "minimum angle",
            "regular polygon",
            "convex hull",
            "pigeonhole principle",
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
                "identifier": "https://mathoverflow.net/questions/297137",
                "relation": "references",
                "scheme": "url",
            },
        ],
        "notes": (
            "Corresponding author: litangking (dinglitangking@gmail.com; GitHub: h1neolzr7f). "
            "Problem posed by Joseph O'Rourke (MathOverflow #297137); statement formalized in Lean 4 "
            "by @max-otc as OMA.S_mo_297137.main in lefttosolve2/open-math-agents (proof PR #185752). "
            "Proof SHA-256: 7bb5279aac7636c8e23fa67582d5984581606058878858ce060a8bb09801715a."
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
    print(f"[ZENODO] Draft ready at: {dep.get('links', {}).get('html')}")
    return dep


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write-meta", action="store_true", help="Write .zenodo.json")
    ap.add_argument("--out-dir", default=ROOT)
    ap.add_argument("--zenodo-token", default=os.environ.get("ZENODO_TOKEN", ""))
    ap.add_argument("--sandbox", action="store_true")
    ap.add_argument("--publish", action="store_true")
    ap.add_argument("--pdf", default=os.path.join(ROOT, "paper", "main.pdf"))
    ap.add_argument("--extra", nargs="*", default=[])
    args = ap.parse_args()

    if args.write_meta:
        zmeta = build_zenodo_metadata()
        zpath = os.path.join(args.out_dir, ".zenodo.json")
        with open(zpath, "w", encoding="utf-8") as f:
            json.dump(zmeta, f, indent=2, ensure_ascii=False)
            f.write("\n")
        print(f"[STAGE 5] Wrote {zpath}")

    if args.zenodo_token:
        res = publish_to_zenodo(args.zenodo_token, args.pdf, args.extra, sandbox=args.sandbox, do_publish=args.publish)
        rpath = os.path.join(ROOT, "reports", "zenodo_release.json")
        os.makedirs(os.path.dirname(rpath), exist_ok=True)
        with open(rpath, "w", encoding="utf-8") as f:
            json.dump(res, f, indent=2, ensure_ascii=False)


if __name__ == "__main__":
    main()
