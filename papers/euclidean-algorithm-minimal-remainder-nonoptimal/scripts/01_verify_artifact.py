#!/usr/bin/env python3
"""Stage 1: Independent Exact-Arithmetic Verification of mo-143065 Proof Artifact.

Pure Python 3 standard library only (using exact integer & fractions.Fraction
arithmetic; zero code shared with Lean 4). Independently verifies:
  1. Static Lean 4 hygiene of lean/mo-143065.lean and
     lean/OMAStatements/S_mo_143065.lean (SHA-256 digests, line/byte/declaration
     counts, zero forbidden tokens).
  2. Ring and norm structure of O = Z[omega], omega = (1 + sqrt(-11))/2:
     exact norm multiplicativity, positive-definiteness, units {+1, -1},
     exact hexagonal Voronoi covering radius squared R^2 = 9/11 < 1 (and
     comparison across all five norm-Euclidean imaginary quadratic rings
     d in {-3, -1, -7, -2, -11} plus non-Euclidean threshold d = -19),
     and Lean's rectangular rounding bound N(r) <= (15/16) N(b) < N(b).
  3. Exhaustive remainder-set verification via independent brute-force box
     enumeration (cross-checked against Lean's 4-candidate candQs formula)
     and complete division-chain tree exploration for A = -3 + 4*omega
     (N(A) = 45) and B = -5 + 2*omega (N(B) = 27):
       - All arbitrary Euclidean division chains (Chain false A B k):
         exact minimum length = 5, count of optimal 5-step chains, full
         length distribution, and explicit step-by-step witness.
       - All greedy minimal-remainder division chains (Chain true A B k),
         exploring every equal-norm tie branch:
         every greedy chain terminates in exactly 6 steps.
  4. Landscape scan of smaller-norm pairs in O = Z[omega] up to N(a) <= 45,
     N(b) <= 27 to locate the exact counterexample distribution and verify
     minimality properties.
"""
from collections import Counter
from datetime import datetime, timezone
from fractions import Fraction
import hashlib
import json
import math
import os
import re
import sys
import time


# ---------- Exact Arithmetic in O = Z[omega], omega^2 = omega - 3 ----------

def o_add(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
    return (u[0] + v[0], u[1] + v[1])


def o_sub(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
    return (u[0] - v[0], u[1] - v[1])


def o_mul(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
    return (u[0] * v[0] - 3 * u[1] * v[1], u[0] * v[1] + u[1] * v[0] + u[1] * v[1])


def o_conj(u: tuple[int, int]) -> tuple[int, int]:
    return (u[0] + u[1], -u[1])


def o_norm(u: tuple[int, int]) -> int:
    return u[0] * u[0] + u[0] * u[1] + 3 * u[1] * u[1]


def fmt_o(u: tuple[int, int]) -> str:
    x, y = u
    if y == 0:
        return str(x)
    if x == 0:
        if y == 1:
            return "w"
        if y == -1:
            return "-w"
        return f"{y}w"
    sign = "+" if y > 0 else "-"
    ay = abs(y)
    ystr = "w" if ay == 1 else f"{ay}w"
    return f"{x}{sign}{ystr}"


def brute_force_remainders(a: tuple[int, int], b: tuple[int, int]) -> list[tuple[tuple[int, int], tuple[int, int]]]:
    """Independently find ALL (q, r) with a = q*b + r and N(r) < N(b) by bounding box."""
    assert b != (0, 0)
    d = o_norm(b)
    c = o_mul(a, o_conj(b))
    # a / b = c / d in Q(sqrt(-11)); N(r) < d iff N(c - q*d) < d^2
    # Since (2*(c0 - q0*d) + (c1 - q1*d))^2 + 11*(c1 - q1*d)^2 < 4*d^2:
    # |c1 - q1*d| < 2*d / sqrt(11) < d, so q1 in [floor(c1/d) - 1, ceil(c1/d) + 1]
    # and |c0 - q0*d| <= |2*(c0 - q0*d) + (c1 - q1*d)|/2 + |c1 - q1*d|/2 < 1.5*d,
    # so we search a generous +/- 3 margin around the rational quotient (c0/d, c1/d).
    q0_center = c[0] // d
    q1_center = c[1] // d
    out = []
    for q1 in range(q1_center - 3, q1_center + 5):
        for q0 in range(q0_center - 3, q0_center + 5):
            q = (q0, q1)
            r = o_sub(a, o_mul(q, b))
            if o_norm(r) < d:
                assert o_add(o_mul(q, b), r) == a
                out.append((q, r))
    out.sort(key=lambda qr: (o_norm(qr[1]), qr[1], qr[0]))
    return out


def lean_cand_qs(a: tuple[int, int], b: tuple[int, int]) -> list[tuple[int, int]]:
    """Mirror of Lean's candQs using Python floor division (matches Lean Int.ediv for d > 0)."""
    d = o_norm(b)
    c = o_mul(a, o_conj(b))
    q2_0 = c[1] // d
    qs = []
    for q2 in (q2_0, q2_0 + 1):
        s = c[1] - q2 * d
        q1_0 = (2 * c[0] + s) // (2 * d)
        qs.append((q1_0, q2))
        qs.append((q1_0 + 1, q2))
    return qs


def lean_euclid_div(a: tuple[int, int], b: tuple[int, int]) -> tuple[tuple[int, int], tuple[int, int]]:
    """Mirror of Lean's euclid_div witness construction."""
    d = o_norm(b)
    c = o_mul(a, o_conj(b))
    q2 = (2 * c[1] + d) // (2 * d)
    s = c[1] - q2 * d
    q1 = (2 * c[0] + s + d) // (2 * d)
    q = (q1, q2)
    r = o_sub(a, o_mul(q, b))
    return q, r


def enumerate_chains(
    a: tuple[int, int], b: tuple[int, int], greedy: bool, check_cand_qs: bool = True
) -> list[list[dict]]:
    """Exhaustively enumerate ALL valid Euclidean division chains (or greedy chains with all ties)."""
    qr_list = brute_force_remainders(a, b)
    if check_cand_qs:
        lean_rems = sorted(
            r for r in (o_sub(a, o_mul(q, b)) for q in lean_cand_qs(a, b))
            if o_norm(r) < o_norm(b)
        )
        bf_rems = sorted(r for _, r in qr_list)
        assert lean_rems == bf_rems, f"candQs mismatch at a={a}, b={b}: {lean_rems} vs {bf_rems}"

    all_rems_meta = [
        {"q": list(q), "r": list(r), "norm_r": o_norm(r), "r_str": fmt_o(r)}
        for q, r in qr_list
    ]
    min_norm = min(o_norm(r) for _, r in qr_list)
    if greedy:
        selected = [(q, r) for q, r in qr_list if o_norm(r) == min_norm]
    else:
        selected = qr_list

    chains: list[list[dict]] = []
    for q, r in selected:
        step_info = {
            "a": list(a),
            "b": list(b),
            "q": list(q),
            "r": list(r),
            "norm_a": o_norm(a),
            "norm_b": o_norm(b),
            "norm_r": o_norm(r),
            "min_available_norm": min_norm,
            "num_valid_remainders": len(qr_list),
            "num_min_norm_ties": sum(1 for _, rr in qr_list if o_norm(rr) == min_norm),
            "all_valid_remainders": all_rems_meta,
        }
        if r == (0, 0):
            chains.append([step_info])
        else:
            for sub in enumerate_chains(b, r, greedy=greedy, check_cand_qs=check_cand_qs):
                chains.append([step_info] + sub)
    return chains


# ---------- Static Lean Hygiene ----------

def sha256_file(path: str) -> str:
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def strip_lean_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src = re.sub(r"--[^\n]*", "", src)
    return src


def audit_lean_hygiene(proof_path: str, stmt_path: str) -> dict:
    proof_raw = open(proof_path, encoding="utf-8").read()
    stmt_raw = open(stmt_path, encoding="utf-8").read()
    clean = strip_lean_comments(proof_raw)

    forbidden_tokens = ["sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern"]
    forbidden_hits = {}
    for tok in forbidden_tokens:
        hits = re.findall(rf"\b{tok}\b", clean)
        if hits:
            forbidden_hits[tok] = len(hits)

    thm_lemma_pat = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_.']+)", re.M)
    def_pat = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:def|abbrev|structure|inductive)\s+([A-Za-z0-9_.']+)", re.M)
    inst_pat = re.compile(r"^\s*(?:private\s+|local\s+)?instance\b", re.M)

    proof_thms = thm_lemma_pat.findall(clean)
    proof_defs = def_pat.findall(clean)
    proof_insts = inst_pat.findall(clean)

    stmt_clean = strip_lean_comments(stmt_raw)
    stmt_thms = thm_lemma_pat.findall(stmt_clean)
    stmt_defs = def_pat.findall(stmt_clean)

    has_solution_sig = bool(
        re.search(r"theorem\s+OMA\.solution\s*:\s*type_of%\s*@OMA\.S_mo_143065\.main", clean)
    )
    assert len(forbidden_hits) == 0, f"Forbidden tokens detected: {forbidden_hits}"
    assert has_solution_sig, "Missing OMA.solution signature matching OMA.S_mo_143065.main!"

    return {
        "proof_lines": len(proof_raw.splitlines()),
        "proof_bytes": os.path.getsize(proof_path),
        "statement_lines": len(stmt_raw.splitlines()),
        "statement_bytes": os.path.getsize(stmt_path),
        "theorem_and_lemma_count": len(proof_thms),
        "definition_and_structure_count": len(proof_defs),
        "instance_count": len(proof_insts),
        "proof_theorem_names": proof_thms,
        "proof_definition_names": proof_defs,
        "statement_theorem_names": stmt_thms,
        "statement_definition_names": stmt_defs,
        "forbidden_token_hits": forbidden_hits,
        "has_exact_solution_signature": has_solution_sig,
    }


# ---------- Ring & Voronoi Geometry Verification ----------

def verify_ring_and_voronoi() -> dict:
    # 1. Multiplicativity & positive-definiteness on [-10, 10]^2
    mult_checks = 0
    pos_checks = 0
    units = []
    for x in range(-10, 11):
        for y in range(-10, 11):
            n = o_norm((x, y))
            assert n >= 0
            assert (n == 0) == ((x, y) == (0, 0))
            if n == 1:
                units.append([x, y])
            pos_checks += 1
    for x1 in range(-4, 5):
        for y1 in range(-4, 5):
            for x2 in range(-4, 5):
                for y2 in range(-4, 5):
                    u, v = (x1, y1), (x2, y2)
                    assert o_norm(o_mul(u, v)) == o_norm(u) * o_norm(v)
                    mult_checks += 1
    assert sorted(units) == [[-1, 0], [1, 0]]

    # 2. Exact Euclidean minimum (squared Voronoi covering radius) across imaginary quadratic rings
    # For d < 0 squarefree:
    #   d = 1 mod 4: O_d = Z[(1 + sqrt(d))/2], circumcenter of triangle (0, 1, (1+sqrt(d))/2)
    #     has x = 1/2, y = (|d| - 1)/(4*sqrt(|d|)), so R^2 = 1/4 + (|d|-1)^2/(16*|d|) = (|d|+1)^2 / (16*|d|).
    #   d = 2, 3 mod 4: O_d = Z[sqrt(d)], rectangular Voronoi cell [-1/2,1/2] x [-sqrt(|d|)/2, sqrt(|d|)/2]
    #     has corner at (1/2, sqrt(|d|)/2), so R^2 = (1 + |d|) / 4.
    quad_fields = []
    for d in (-3, -1, -7, -2, -11, -19):
        abs_d = -d
        if d % 4 == 1:
            r2 = Fraction((abs_d + 1) ** 2, 16 * abs_d)
            basis = f"Z[(1 + sqrt({d}))/2]"
        else:
            r2 = Fraction(1 + abs_d, 4)
            basis = f"Z[sqrt({d})]"
        quad_fields.append({
            "d": d,
            "ring": basis,
            "voronoi_covering_radius_sq": f"{r2.numerator}/{r2.denominator}",
            "voronoi_covering_radius_sq_float": round(float(r2), 6),
            "is_norm_euclidean": r2 < 1,
        })

    # Verify Lean's euclid_div analytic bound N(r) <= (15/16) N(b) on sample pairs
    lean_div_checks = 0
    max_ratio = Fraction(0)
    max_ratio_pair = None
    for ax in range(-6, 7):
        for ay in range(-6, 7):
            for bx in range(-4, 5):
                for by in range(-4, 5):
                    if (bx, by) == (0, 0):
                        continue
                    q, r = lean_euclid_div((ax, ay), (bx, by))
                    assert o_add(o_mul(q, (bx, by)), r) == (ax, ay)
                    nr, nb = o_norm(r), o_norm((bx, by))
                    assert 16 * nr <= 15 * nb
                    assert nr < nb
                    ratio = Fraction(nr, nb)
                    if ratio > max_ratio:
                        max_ratio = ratio
                        max_ratio_pair = {"a": [ax, ay], "b": [bx, by], "r": list(r), "nr": nr, "nb": nb}
                    lean_div_checks += 1

    # Also verify exact Voronoi vertex (1/2 + (5/(2*sqrt(11))) i) has distance^2 = 9/11 to 0, 1, and omega
    # In exact rational coordinates (u, v) representing u + v*sqrt(-11):
    # 0 = (0, 0), 1 = (1, 0), omega = (1/2, 1/2), P = (1/2, 5/22).
    # dist^2((u1, v1), (u2, v2)) = (u1 - u2)^2 + 11*(v1 - v2)^2.
    def q_dist2(p1, p2):
        return (p1[0] - p2[0]) ** 2 + 11 * (p1[1] - p2[1]) ** 2

    P = (Fraction(1, 2), Fraction(5, 22))
    d0 = q_dist2(P, (Fraction(0), Fraction(0)))
    d1 = q_dist2(P, (Fraction(1), Fraction(0)))
    dw = q_dist2(P, (Fraction(1, 2), Fraction(1, 2)))
    assert d0 == d1 == dw == Fraction(9, 11)

    return {
        "positive_definiteness_grid_checks": pos_checks,
        "multiplicativity_grid_checks": mult_checks,
        "units_in_O": units,
        "voronoi_circumcenter_coords_in_1_and_sqrt_neg11": ["1/2", "5/22"],
        "voronoi_circumradius_sq_exact": "9/11",
        "lean_euclid_div_analytic_bound_exact": "15/16",
        "lean_euclid_div_grid_checks": lean_div_checks,
        "lean_euclid_div_max_observed_ratio": f"{max_ratio.numerator}/{max_ratio.denominator}",
        "lean_euclid_div_max_observed_pair": max_ratio_pair,
        "imaginary_quadratic_comparison": quad_fields,
    }


# ---------- Landscape Scan of Smaller Norm Pairs ----------

def scan_counterexample_landscape(max_norm_a: int = 45, max_norm_b: int = 27) -> dict:
    """Scan pairs (a, b) with 0 < N(b) < N(a) <= max_norm_a and N(b) <= max_norm_b
    modulo +/-1 sign and complex conjugation to find counterexamples where
    EVERY greedy chain is strictly longer than the shortest Euclidean chain."""
    # Enumerate all lattice points with norm <= max_norm_a
    pts_by_norm: dict[int, list[tuple[int, int]]] = {}
    max_y = int(math.isqrt((4 * max_norm_a) // 11)) + 1
    for y in range(-max_y, max_y + 1):
        for x in range(-int(math.isqrt(max_norm_a)) - abs(y) - 2, int(math.isqrt(max_norm_a)) + abs(y) + 3):
            n = o_norm((x, y))
            if 0 < n <= max_norm_a:
                pts_by_norm.setdefault(n, []).append((x, y))

    # Memoize min_any_len and (min_greedy_len, max_greedy_len)
    memo_any: dict[tuple[tuple[int, int], tuple[int, int]], int] = {}
    memo_greedy: dict[tuple[tuple[int, int], tuple[int, int]], tuple[int, int]] = {}

    def min_any(a: tuple[int, int], b: tuple[int, int]) -> int:
        key = (a, b)
        if key in memo_any:
            return memo_any[key]
        rems = [r for _, r in brute_force_remainders(a, b)]
        if (0, 0) in rems:
            memo_any[key] = 1
            return 1
        val = 1 + min(min_any(b, r) for r in rems)
        memo_any[key] = val
        return val

    def greedy_bounds(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
        key = (a, b)
        if key in memo_greedy:
            return memo_greedy[key]
        rems = [r for _, r in brute_force_remainders(a, b)]
        mn = min(o_norm(r) for r in rems)
        if mn == 0:
            memo_greedy[key] = (1, 1)
            return (1, 1)
        g_rems = [r for r in rems if o_norm(r) == mn]
        sub = [greedy_bounds(b, r) for r in g_rems]
        val = (1 + min(lo for lo, _ in sub), 1 + max(hi for _, hi in sub))
        memo_greedy[key] = val
        return val

    # Restrict b to canonical representative under +/-1 and conjugation:
    # b > 0 lexicographically and b <= conj(b) under sign symmetry
    def canon_b_list(nb: int) -> list[tuple[int, int]]:
        seen = set()
        out = []
        for b in pts_by_norm.get(nb, []):
            orbit = {b, (-b[0], -b[1]), o_conj(b), (-o_conj(b)[0], -o_conj(b)[1])}
            rep = min(orbit)
            if rep not in seen:
                seen.add(rep)
                out.append(rep)
        return sorted(out)

    pairs_tested = 0
    strict_counterexamples = []  # min_greedy > min_any (ALL greedy chains strictly worse)
    weak_counterexamples = []    # max_greedy > min_any (SOME greedy tie-break strictly worse)

    # First scan smaller norms up to (max_norm_a, max_norm_b)
    for na in range(2, max_norm_a + 1):
        a_pts = [a for a in pts_by_norm.get(na, []) if a > (0, 0)]  # mod +/-1 on a
        for nb in range(2, min(na - 1, max_norm_b) + 1):
            b_pts = canon_b_list(nb)
            for b in b_pts:
                for a in a_pts:
                    pairs_tested += 1
                    ma = min_any(a, b)
                    glo, ghi = greedy_bounds(a, b)
                    if glo > ma:
                        strict_counterexamples.append({
                            "a": list(a), "b": list(b),
                            "norm_a": na, "norm_b": nb,
                            "min_any_len": ma, "greedy_min_len": glo, "greedy_max_len": ghi,
                        })
                    elif ghi > ma:
                        weak_counterexamples.append({
                            "a": list(a), "b": list(b),
                            "norm_a": na, "norm_b": nb,
                            "min_any_len": ma, "greedy_min_len": glo, "greedy_max_len": ghi,
                        })

    min_strict_norm_pair = None
    if strict_counterexamples:
        strict_counterexamples.sort(key=lambda x: (x["norm_a"], x["norm_b"], x["norm_a"] + x["norm_b"]))
        min_strict_norm_pair = strict_counterexamples[0]

    min_weak_norm_pair = None
    if weak_counterexamples:
        weak_counterexamples.sort(key=lambda x: (x["norm_a"], x["norm_b"], x["norm_a"] + x["norm_b"]))
        min_weak_norm_pair = weak_counterexamples[0]

    return {
        "scan_bounds": {"max_norm_a": max_norm_a, "max_norm_b": max_norm_b},
        "symmetry_reduced_pairs_tested": pairs_tested,
        "strict_counterexample_count": len(strict_counterexamples),
        "weak_only_counterexample_count": len(weak_counterexamples),
        "smallest_strict_counterexample": min_strict_norm_pair,
        "smallest_weak_counterexample": min_weak_norm_pair,
        "strict_counterexamples_sample": strict_counterexamples[:10],
    }


def main():
    t0 = time.perf_counter()
    proof_path = sys.argv[1] if len(sys.argv) > 1 else "lean/mo-143065.lean"
    stmt_path = sys.argv[2] if len(sys.argv) > 2 else "lean/OMAStatements/S_mo_143065.lean"
    out_path = sys.argv[3] if len(sys.argv) > 3 else "reports/verification_report.json"

    hygiene = audit_lean_hygiene(proof_path, stmt_path)
    ring_voronoi = verify_ring_and_voronoi()

    A = (-3, 4)
    B = (-5, 2)
    assert o_norm(A) == 45 and o_norm(B) == 27

    all_chains = enumerate_chains(A, B, greedy=False, check_cand_qs=True)
    greedy_chains = enumerate_chains(A, B, greedy=True, check_cand_qs=True)

    all_len_dist = dict(sorted(Counter(len(c) for c in all_chains).items()))
    greedy_len_dist = dict(sorted(Counter(len(c) for c in greedy_chains).items()))

    min_any_len = min(len(c) for c in all_chains)
    max_any_len = max(len(c) for c in all_chains)
    assert min_any_len == 5, f"Expected min arbitrary chain length 5, got {min_any_len}"
    assert set(len(c) for c in greedy_chains) == {6}, f"Expected all greedy chains length 6, got {greedy_len_dist}"

    # Verify Lean's specific 5-step witness chain is among all_chains
    lean_witness_rems = [[-4, -1], [2, -2], [0, 1], [-1, 0], [0, 0]]
    matching_lean_witness = [
        c for c in all_chains if [s["r"] for s in c] == lean_witness_rems
    ]
    assert len(matching_lean_witness) == 1, "Lean 5-step witness chain not uniquely found!"
    optimal_5_chains = [c for c in all_chains if len(c) == 5]

    landscape = scan_counterexample_landscape(max_norm_a=45, max_norm_b=45)

    elapsed = round(time.perf_counter() - t0, 4)
    report = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "problem_id": "mo-143065",
        "proof_sha256": sha256_file(proof_path),
        "statement_sha256": sha256_file(stmt_path),
        "elapsed_seconds": elapsed,
        "static_hygiene": hygiene,
        "ring_and_voronoi_verification": ring_voronoi,
        "counterexample_verification": {
            "A": list(A),
            "B": list(B),
            "norm_A": o_norm(A),
            "norm_B": o_norm(B),
            "total_arbitrary_chains": len(all_chains),
            "arbitrary_chain_length_distribution": {str(k): v for k, v in all_len_dist.items()},
            "min_arbitrary_chain_length": min_any_len,
            "max_arbitrary_chain_length": max_any_len,
            "optimal_5_step_chain_count": len(optimal_5_chains),
            "lean_witness_5_step_chain": matching_lean_witness[0],
            "all_optimal_5_step_remainder_sequences": [
                [s["r"] for s in c] for c in optimal_5_chains
            ],
            "total_greedy_chains": len(greedy_chains),
            "greedy_chain_length_distribution": {str(k): v for k, v in greedy_len_dist.items()},
            "all_greedy_chains": greedy_chains,
        },
        "landscape_scan": landscape,
        "verdict": "VERIFIED_PASS",
    }

    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2, ensure_ascii=False)

    print(f"[STAGE 1 PASS] Verified mo-143065 in {elapsed}s")
    print(f"  Proof: {hygiene['proof_lines']} lines, {hygiene['proof_bytes']} bytes, "
          f"{hygiene['theorem_and_lemma_count']} thm/lem, {hygiene['definition_and_structure_count']} defs, "
          f"SHA-256={report['proof_sha256']}")
    print(f"  Statement: {hygiene['statement_lines']} lines, {hygiene['statement_bytes']} bytes, "
          f"SHA-256={report['statement_sha256']}")
    print(f"  Arbitrary chains for A={A} (N=45), B={B} (N=27): {len(all_chains)} total, "
          f"length dist={all_len_dist}, 5-step chains={len(optimal_5_chains)}")
    print(f"  Greedy chains for A={A}, B={B}: {len(greedy_chains)} total, length dist={greedy_len_dist}")
    print(f"  Landscape scan (0<N(b)<N(a)<=45): {landscape['symmetry_reduced_pairs_tested']} pairs, "
          f"{landscape['strict_counterexample_count']} strict, {landscape['weak_only_counterexample_count']} weak-only")
    if landscape["smallest_strict_counterexample"]:
        print(f"  Smallest strict counterexample: {landscape['smallest_strict_counterexample']}")


if __name__ == "__main__":
    main()
