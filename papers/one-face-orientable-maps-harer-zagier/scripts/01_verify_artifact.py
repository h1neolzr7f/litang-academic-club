#!/usr/bin/env python3
"""Stage 1: Independent Combinatorial, Bijection, and Static Hygiene Verification for oeis-a035319.

Performs (using Python stdlib only, zero shared code with Lean):
1. Static Lean 4 kernel hygiene audit on lean/oeis-a035319.lean (lines, bytes, SHA-256,
   declaration counts, zero sorry/admit/axiom/native_decide/unsafe/implemented_by/extern/partial).
2. Exhaustive brute-force enumeration of ALL fixed-point-free involutions on 4n darts for
   n = 1, 2, 3 (g = 0, 1, 2; totals 3, 105, 10,395):
   - Counts MapInvol(g) (single-face orientable maps: 1, 21, 1,485) and NonMapFPF(g) (2, 84, 8,910).
   - Verifies odd face-orbit count for every single involution and tabulates the Harer-Zagier
     genus/face-count distribution across all 10,503 involutions.
   - Verifies |drops(alpha)| = 2n for every single unicellular map (1,507 maps total).
   - Independently implements the exact Chapuy iterated 3-cycle forward/backward bijection
     (chapuyFwd / chapuyBwd) and exhaustively verifies left and right inversion across all
     2 + 84 + 8,910 = 8,996 pairs, recording loop iteration-depth distributions.
3. Exact arbitrary-precision integer verification of both closed forms
   (4n)! / (2^(2n) (2n+1)!) == (4n-1)!! / (2n+1) and exact divisibility for n = 0..50,
   plus cross-check against the Harer-Zagier 3-term recurrence for e = 1..10.
4. Emits reports/verification_report.json using strictly relative paths.
"""
import hashlib
import json
import math
import os
import re
import sys
import time
from collections import Counter
from datetime import datetime, timezone

PROOF_PATH = sys.argv[1] if len(sys.argv) > 1 else "lean/oeis-a035319.lean"
OUT_JSON = sys.argv[2] if len(sys.argv) > 2 else "reports/verification_report.json"
STMT_PATH = "lean/OMAStatements/S_oeis_a035319.lean"


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean_comments(src):
    s = re.sub(r"/-.*?-/", "", src, flags=re.S)
    out = []
    for line in s.splitlines():
        idx = line.find("--")
        out.append(line[:idx] if idx >= 0 else line)
    return "\n".join(out)


def static_hygiene_audit(src):
    code = strip_lean_comments(src)
    forbidden = {}
    for kw in ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern", "partial"):
        hits = re.findall(rf"\b{kw}\b", code)
        if hits:
            forbidden[kw] = len(hits)
    decide_count = len(re.findall(r"\bby\s+decide\b|\bdecide\b", code))
    thm_count = len(
        re.findall(
            r"^\s*(?:@\[[^\]]+\]\s+)*(?:private\s+|protected\s+)?(?:noncomputable\s+)?(?:theorem|lemma)\s+",
            code,
            flags=re.M,
        )
    )
    def_count = len(
        re.findall(
            r"^\s*(?:@\[[^\]]+\]\s+)*(?:private\s+|protected\s+)?(?:noncomputable\s+)?(?:def|abbrev|structure|inductive)\s+",
            code,
            flags=re.M,
        )
    )
    return {
        "lines": len(src.splitlines()),
        "bytes": len(src.encode("utf-8")),
        "forbidden_tokens": forbidden,
        "clean_kernel_hygiene": len(forbidden) == 0,
        "theorem_and_lemma_count": thm_count,
        "definition_count": def_count,
        "decide_occurrences": decide_count,
    }


def odd_double_fact(k):
    res = 1
    for i in range(1, k + 1, 2):
        res *= i
    return res


def perm_mul(p, q):
    """Composition (p * q)(x) = p[q[x]] matching Mathlib Equiv.Perm multiplication."""
    return tuple(p[q[x]] for x in range(len(p)))


def perm_inv(p):
    inv = [0] * len(p)
    for i, v in enumerate(p):
        inv[v] = i
    return tuple(inv)


def perm_conj(p, x):
    """p * x * p^-1."""
    pinv = perm_inv(p)
    return tuple(p[x[pinv[i]]] for i in range(len(p)))


def cyc3(N, a, b, c):
    """3-cycle a -> b -> c -> a (matching swap a b * swap b c)."""
    arr = list(range(N))
    arr[a] = b
    arr[b] = c
    arr[c] = a
    return tuple(arr)


def full_cycle_pos(r):
    """Canonical coordinate pos_r(r^k(0)) = k; returns None if r is not a single full cycle."""
    N = len(r)
    pos = [-1] * N
    cur = 0
    for k in range(N):
        if pos[cur] != -1:
            return None
        pos[cur] = k
        cur = r[cur]
    if cur != 0:
        return None
    return tuple(pos)


def orbits_of(s):
    """Return list of cycles (each as a tuple in forward s-order) and orbit index per element."""
    N = len(s)
    vis = [False] * N
    cycles = []
    for i in range(N):
        if not vis[i]:
            cyc = []
            cur = i
            while not vis[cur]:
                vis[cur] = True
                cyc.append(cur)
                cur = s[cur]
            cycles.append(tuple(cyc))
    return cycles


def orbit_mins(pos, s):
    """Return dict mapping each orbit minimum -> cycle tuple, and element -> orbit minimum."""
    cycles = orbits_of(s)
    min_to_cyc = {}
    elem_to_min = {}
    for cyc in cycles:
        m = min(cyc, key=lambda x: pos[x])
        min_to_cyc[m] = cyc
        for x in cyc:
            elem_to_min[x] = m
    return min_to_cyc, elem_to_min


def between_cycle(s, c, tau):
    """Elements strictly between c and tau along the forward s-orbit."""
    res = []
    cur = s[c]
    while cur != tau:
        res.append(cur)
        cur = s[cur]
    return res


def chapuy_fwd(alpha, tau):
    """Exact independent implementation of chapuyFwd(alpha, tau) returning (alpha_out, steps)."""
    N = len(alpha)
    r = tuple((i + 1) % N for i in range(N))
    s = perm_mul(alpha, r)
    steps = 0
    while True:
        pos = full_cycle_pos(r)
        assert pos is not None
        _, elem_to_min = orbit_mins(pos, s)
        c = elem_to_min[tau]
        if tau == c:
            break
        bet = between_cycle(s, c, tau)
        S = [u for u in bet if pos[tau] < pos[u]]
        assert S, "S must be nonempty under FwdInv"
        c_prime = min(S, key=lambda u: pos[u])
        g3 = cyc3(N, c, tau, c_prime)
        r = perm_mul(r, g3)
        s = perm_mul(s, g3)
        steps += 1
    q = full_cycle_pos(r)
    assert q is not None and q[0] == 0
    alpha_out = perm_conj(q, alpha)
    return alpha_out, steps


def chapuy_bwd(alpha):
    """Exact independent implementation of chapuyBwd(alpha) returning (alpha_rec, tau_rec, steps)."""
    N = len(alpha)
    r = tuple((i + 1) % N for i in range(N))
    s = perm_mul(alpha, r)
    pos0 = full_cycle_pos(r)
    min_to_cyc0, _ = orbit_mins(pos0, s)
    tau = max(min_to_cyc0.keys(), key=lambda m: pos0[m])
    steps = 0
    while True:
        pos = full_cycle_pos(r)
        assert pos is not None
        min_to_cyc, elem_to_min = orbit_mins(pos, s)
        if len(min_to_cyc) == 1:
            break
        m_tau = elem_to_min[tau]
        others = [m for m in min_to_cyc.keys() if m != m_tau]
        others.sort(key=lambda m: pos[m])
        b = others[-1]
        a = others[-2]
        g3 = cyc3(N, a, b, tau)
        r = perm_mul(r, g3)
        s = perm_mul(s, g3)
        steps += 1
    q = full_cycle_pos(r)
    assert q is not None and q[0] == 0
    alpha_rec = perm_conj(q, alpha)
    tau_rec = q[tau]
    return alpha_rec, tau_rec, steps


def gen_fpf_involutions(N):
    """Generate all fixed-point-free involutions on {0, ..., N-1}."""
    arr = [-1] * N

    def backtrack(first_free):
        while first_free < N and arr[first_free] != -1:
            first_free += 1
        if first_free == N:
            yield tuple(arr)
            return
        for j in range(first_free + 1, N):
            if arr[j] == -1:
                arr[first_free] = j
                arr[j] = first_free
                yield from backtrack(first_free + 1)
                arr[first_free] = -1
                arr[j] = -1

    yield from backtrack(0)


def verify_small_genera():
    t0 = time.time()
    per_n = []
    total_fpf = 0
    total_unicellular = 0
    total_non_unicellular = 0
    total_bijection_pairs = 0

    for n in (1, 2, 3):
        N = 4 * n
        rho = tuple((i + 1) % N for i in range(N))
        expected_fpf = odd_double_fact(4 * n - 1)
        expected_maps = expected_fpf // (2 * n + 1)
        expected_non_maps = expected_fpf - expected_maps

        maps = []
        non_maps = set()
        face_hist = Counter()

        for alpha in gen_fpf_involutions(N):
            s = perm_mul(alpha, rho)
            cycs = orbits_of(s)
            f_cnt = len(cycs)
            assert f_cnt % 2 == 1, f"Even orbit count {f_cnt} for n={n}!"
            face_hist[f_cnt] += 1
            if f_cnt == 1:
                maps.append(alpha)
            else:
                non_maps.add(alpha)

        assert len(maps) + len(non_maps) == expected_fpf
        assert len(maps) == expected_maps
        assert len(non_maps) == expected_non_maps

        # Verify drops cardinality and forward bijection on EVERY (alpha, tau) in MapPair
        seen_non_maps = {}
        fwd_step_hist = Counter()
        for alpha in maps:
            s = perm_mul(alpha, rho)
            sinv = perm_inv(s)
            drops = [tau for tau in range(1, N) if tau < sinv[tau]]
            assert len(drops) == 2 * n, f"Expected {2*n} drops, got {len(drops)}"
            for tau in drops:
                beta, steps = chapuy_fwd(alpha, tau)
                assert beta in non_maps, "chapuyFwd image not in NonMapFPF!"
                assert beta not in seen_non_maps, "chapuyFwd collision!"
                seen_non_maps[beta] = (alpha, tau)
                fwd_step_hist[steps] += 1
                # Verify right/left inverse immediately via chapuyBwd
                alpha_rec, tau_rec, bsteps = chapuy_bwd(beta)
                assert alpha_rec == alpha and tau_rec == tau, "chapuyBwd(chapuyFwd(p)) != p!"
                assert bsteps == steps, f"Step count mismatch: fwd={steps}, bwd={bsteps}"

        assert len(seen_non_maps) == len(non_maps), "chapuyFwd not surjective!"
        # Also verify right inverse from every beta in non_maps explicitly
        for beta in non_maps:
            alpha_rec, tau_rec, _ = chapuy_bwd(beta)
            beta_rec, _ = chapuy_fwd(alpha_rec, tau_rec)
            assert beta_rec == beta, "chapuyFwd(chapuyBwd(beta)) != beta!"

        total_fpf += expected_fpf
        total_unicellular += expected_maps
        total_non_unicellular += expected_non_maps
        total_bijection_pairs += len(seen_non_maps)

        per_n.append({
            "n_genus": n,
            "g_param": n - 1,
            "edges": 2 * n,
            "darts": N,
            "total_fpf_involutions": expected_fpf,
            "unicellular_maps": expected_maps,
            "non_unicellular_involutions": expected_non_maps,
            "drops_per_unicellular_map": 2 * n,
            "bijection_pairs_verified": len(seen_non_maps),
            "face_count_distribution": {str(k): face_hist[k] for k in sorted(face_hist)},
            "chapuy_loop_steps_distribution": {str(k): fwd_step_hist[k] for k in sorted(fwd_step_hist)},
        })

    return {
        "genera_exhaustively_verified": [1, 2, 3],
        "total_fpf_involutions_checked": total_fpf,
        "total_unicellular_maps_checked": total_unicellular,
        "total_non_unicellular_checked": total_non_unicellular,
        "total_chapuy_bijection_pairs_verified": total_bijection_pairs,
        "all_orbit_counts_odd": True,
        "all_drop_counts_exact_2n": True,
        "chapuy_bijection_exact_on_all_pairs": True,
        "per_genus_results": per_n,
        "elapsed_sec": round(time.time() - t0, 4),
    }


def verify_closed_forms_and_hz():
    """Verify closed-form equivalence and divisibility for n=0..50 plus Harer-Zagier recurrence."""
    rows = []
    for n in range(51):
        odf = odd_double_fact(4 * n - 1) if n > 0 else 1
        assert odf % (2 * n + 1) == 0
        c1 = odf // (2 * n + 1)
        num = math.factorial(4 * n)
        den = (2 ** (2 * n)) * math.factorial(2 * n + 1)
        assert num % den == 0
        c2 = num // den
        assert c1 == c2
        if n <= 10:
            rows.append({
                "n": n,
                "edges": 2 * n,
                "darts": 4 * n,
                "mapCount": c1,
                "oddDoubleFact_4n_minus_1": odf,
            })

    # Harer-Zagier recurrence for epsilon_g(e) = # rooted 1-vertex maps with e edges and genus g
    # (e + 1) * eps_g(e) = 2*(2e - 1) * eps_g(e - 1) + (2e - 1)*(e - 1)*(2e - 3) * eps_{g-1}(e - 2)
    # Wait: exact Harer-Zagier recurrence:
    # (e + 1) eps_g(e) = 2(2e - 1) eps_g(e - 1) + (2e - 1)(e - 1)(2e - 3) eps_{g - 1}(e - 2)  -- let's verify!
    # For e=2, g=1: 3 * eps_1(2) = 2*3*eps_1(1) + 3*1*1*eps_0(0) = 0 + 3*1 = 3 => eps_1(2) = 1. YES!
    # For e=4, g=2: let's compute eps table for e=0..10 and check eps_n(2n) == mapCount(n)!
    eps = {(0, 0): 1}
    hz_checked = []
    for e in range(1, 21):
        max_g = e // 2
        for g in range(max_g + 1):
            rhs = 2 * (2 * e - 1) * eps.get((e - 1, g), 0)
            if e >= 2 and g >= 1:
                rhs += (2 * e - 1) * (e - 1) * (2 * e - 3) * eps.get((e - 2, g - 1), 0)
            assert rhs % (e + 1) == 0
            eps[(e, g)] = rhs // (e + 1)
        if e % 2 == 0:
            n = e // 2
            val = eps[(e, n)]
            expected = odd_double_fact(4 * n - 1) // (2 * n + 1)
            assert val == expected, f"HZ mismatch at n={n}: {val} vs {expected}"
            # Also verify sum_g eps(2n, g) == (4n - 1)!!
            s_all = sum(eps[(e, g)] for g in range(n + 1))
            assert s_all == odd_double_fact(4 * n - 1)
            hz_checked.append({"n": n, "edges": e, "eps_n_2n": val, "sum_over_genera": s_all})

    return {
        "closed_form_range": [0, 50],
        "all_closed_forms_and_divisibility_verified": True,
        "harer_zagier_recurrence_range_n": [1, 10],
        "harer_zagier_all_exact": True,
        "first_terms_n_0_to_10": rows,
        "harer_zagier_checks": hz_checked,
    }


def main():
    src = open(PROOF_PATH, encoding="utf-8").read()
    rel_proof = os.path.relpath(PROOF_PATH, ".") if os.path.isabs(PROOF_PATH) else PROOF_PATH
    rel_stmt = STMT_PATH if os.path.isfile(STMT_PATH) else None
    report = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "problem_id": "oeis-a035319",
        "proof_file": rel_proof,
        "proof_sha256": sha256_file(PROOF_PATH),
        "statement_file": rel_stmt,
        "statement_sha256": sha256_file(STMT_PATH) if rel_stmt else None,
        "static_hygiene": static_hygiene_audit(src),
        "exhaustive_bijection_verification": verify_small_genera(),
        "closed_form_and_harer_zagier_verification": verify_closed_forms_and_hz(),
    }
    assert report["static_hygiene"]["clean_kernel_hygiene"], "Forbidden tokens found!"
    assert report["exhaustive_bijection_verification"]["chapuy_bijection_exact_on_all_pairs"]
    assert report["closed_form_and_harer_zagier_verification"]["harer_zagier_all_exact"]

    os.makedirs(os.path.dirname(OUT_JSON), exist_ok=True)
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
