#!/usr/bin/env python3
"""Enrich data/papers.json with curated tiers, statement audits, Lean signatures, and CI metadata."""
import hashlib
import json
import os
import re
import subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRATCH = os.path.dirname(ROOT)
DATA_PATH = os.path.join(ROOT, "data", "papers.json")

# Curated 3-tier academic classification based on primary-source MathOverflow/OEIS audit
TIER_META = {
    # === TIER 1: FLAGSHIP (10 papers: 8 original open problems + 2 major self-contained formalizations) ===
    "mo-514640": {
        "tier": "flagship",
        "novelty_category": "original_open_problem",
        "source_status": "MathOverflow unanswered (0 answers at submission; prior gap was dim in {9, 10})",
        "scope_audit": "Exact match to MathOverflow #514640. Establishes both dim <= 10 (explicit 10-word distance-3 resolving set) and dim >= 10 (275 canonical acyclic profiles / 7,066-token certificate).",
        "proof_technique_en": "Explicit 10-word resolving set certified via a balanced BST; lower bound via base-5 fiber linearization, a special-fiber acyclicity theorem, S_4 x S_9 canonicalization to 275 profiles, and a 7,066-token kernel-checked refutation tree.",
    },
    "mo-474314": {
        "tier": "flagship",
        "novelty_category": "original_open_problem",
        "source_status": "MathOverflow unanswered (0 answers at submission; asks about 7-connected or min-degree 7)",
        "scope_audit": "Refutes the formalized disjunction (SevenConnected G \\/ G.minDegree = 7 -> G.Colorable 5) via the minDegree = 7 branch using a 48-vertex, 177-edge straight-line 1-planar graph with chi(G) = 6 and kappa(G) = 3; the stronger 7-vertex-connected question remains open.",
        "proof_technique_en": "Bridges two nested copies of the 24-vertex 7-regular augmented rhombicuboctahedron with a K_6 clique on exact integer coordinates, verified 1-planar and non-5-colorable inside Lean 4.",
    },
    "mo-497814": {
        "tier": "flagship",
        "novelty_category": "original_open_problem",
        "source_status": "MathOverflow unanswered (0 answers, 5 upvotes; comment attempts stalled on circular induction)",
        "scope_audit": "Exact match to MathOverflow #497814 for all n >= 0 and nonempty admissible sequences I in the mod-2 Steenrod algebra.",
        "proof_technique_en": "Formalizes mod-2 Adem relations, Bullett-Macdonald generating-function identities, and Serre-Cartan admissible basis linear independence from scratch in Lean 4.",
    },
    "mo-499500": {
        "tier": "flagship",
        "novelty_category": "original_open_problem",
        "source_status": "MathOverflow unanswered (0 answers, 11 upvotes; posed by Noah Schweber in Aug 2025)",
        "scope_audit": "Exact match to the commutativity-forcing half (set A) of MathOverflow #499500; the dual question for set B is outside OMA.S_mo_499500.main and remains open.",
        "proof_technique_en": "Constructs noncommutative prime-characteristic rings via free associative algebras F_p<a,b> with shortlex leading-term transcendence and 1-pebble bisimulation against Z/pZ.",
    },
    "mo-156682": {
        "tier": "flagship",
        "novelty_category": "original_open_problem",
        "source_status": "MathOverflow unanswered for 12 years (0 answers, 7 upvotes; posed by Jack Schmidt in 2014)",
        "scope_audit": "Exact match to MathOverflow #156682 for finite simple groups.",
        "proof_technique_en": "Proves simplicity of SL_5(F_17) = PSL_5(F_17) from scratch and exhibits diagonal order-8 element diag(2,2,8,9,16) realizing the asymmetric 7-class fusion pattern.",
    },
    "mo-110769": {
        "tier": "flagship",
        "novelty_category": "original_open_problem",
        "source_status": "MathOverflow unanswered for 14 years (0 answers; posed 2012)",
        "scope_audit": "Matches the 5-part formalized benchmark specification OMA.S_mo_110769.main (combining finite-bucket obstructions at n=32, m=840/1024 with a general asymptotic lower bound in m and t). Does not claim a single universal closed-form optimal constant for all (n,m) beyond those 5 formalized clauses.",
        "proof_technique_en": "Combines biased Boolean Fourier analysis, Gram-matrix positive-semidefinite obstructions, and modular arithmetic (840-item obstruction) in 2,843 lines of Lean 4.",
    },
    "oeis-a205532": {
        "tier": "flagship",
        "novelty_category": "original_open_problem",
        "source_status": "OEIS A205532 open conjecture (posed by M. F. Hasler in 2012)",
        "scope_audit": "Exact match to Hasler's shift conjecture A205532(n) = A102295(n+1) for all n > 4 (0-indexed k >= 4).",
        "proof_technique_en": "Proves Frobenius collapse in quadratic quotient rings F_p[x]/(x^2 +- yx + 1) and classifies least quadratic nonresidues via Jacobi symbols, with finite verification up to p = 1009.",
    },
    "oeis-a172470": {
        "tier": "flagship",
        "novelty_category": "original_open_problem",
        "source_status": "OEIS A172470 open conjecture (posed by Stephen Crowley in 2010)",
        "scope_audit": "Exact match to Crowley's three-gap conjecture for A172468/A172470 using the OEIS floor and half-integer rounding conventions.",
        "proof_technique_en": "Establishes monotone step bounds on Im W_n(-ln(2)/2) combined with unimodular Farey approximation of 1/ln(2) to lock all gaps into {9, 52, 61}.",
    },
    "mo-375886": {
        "tier": "flagship",
        "novelty_category": "major_formalization",
        "source_status": "MathOverflow open numerical conjecture (0 answers; posed by Mats Granvik in 2020)",
        "scope_audit": "Exact match to MathOverflow #375886 (convergence of z_n to a limit L with Re(L) = 1/2). Largest Lean 4 proof in the archive (5,234 lines).",
        "proof_technique_en": "Self-contained complex interval arithmetic, certified Euler-Maclaurin remainder bounds, argument-principle isolation of the first zeta zero rho_1, and dominant-singularity asymptotics.",
    },
    "oeis-a035319": {
        "tier": "flagship",
        "novelty_category": "major_formalization",
        "source_status": "Classical Harer-Zagier formula (OEIS A035319); first complete Lean 4 purely bijective mechanization",
        "scope_audit": "Exact match to OEIS A035319 for all genus n >= 0.",
        "proof_technique_en": "Purely combinatorial mechanization of the iterated Chapuy 3-cycle slicing/gluing bijection with well-founded loops and explicit two-sided inverses (3,344 lines, 116 lemmas).",
    },

    # === TIER 2: SUBSTANTIAL FORMALIZATIONS & COMMUNITY PROOF MECHANIZATIONS (14 papers) ===
    "mo-430056": {
        "tier": "formalization",
        "novelty_category": "community_formalization",
        "source_status": "MathOverflow topology question (elementary mechanization avoiding algebraic topology)",
        "scope_audit": "Exact match to MathOverflow #430056 for finite unions of closed topological disks on S^2.",
        "proof_technique_en": "Elementary Sura-Bura separation, stereographic brick-wall grid loop construction, and explicit winding numbers (2,042 lines).",
    },
    "mo-297137": {
        "tier": "formalization",
        "novelty_category": "community_formalization",
        "source_status": "Classical discrete geometry result (MO #297137 Q1; 2D case well-known)",
        "scope_audit": "Exact match to Q1 (planar n-point sets) of MathOverflow #297137; higher-dimensional Q2 is outside scope.",
        "proof_technique_en": "Complex polar-angle calculus, Jarvis-march convex hull, wedge pigeonhole inequality, and sine-law rigidity (1,621 lines, zero decide).",
    },
    "mo-339700": {
        "tier": "formalization",
        "novelty_category": "community_formalization",
        "source_status": "MathOverflow answered; complete Zorn-free Lean 4 mechanization",
        "scope_audit": "Exact match to MathOverflow #339700, proving the stronger bounded distributive lattice version.",
        "proof_technique_en": "Diamond-spectrum encoding with Cantor-paired infinite-multiplicity products and elementary prime-filter Priestley duality (1,532 lines).",
    },
    "mo-467022": {
        "tier": "formalization",
        "novelty_category": "community_formalization",
        "source_status": "MathOverflow answered (Carbery-Wright / spherical Remez literature)",
        "scope_audit": "Exact match to MathOverflow #467022 with explicit dimension-free exponent c = 1/(10 max(d,1)).",
        "proof_technique_en": "Householder cones, great-circle slicing, and univariate Remez-type bounds formalized in 1,200 lines.",
    },
    "mo-173212": {
        "tier": "formalization",
        "novelty_category": "community_formalization",
        "source_status": "MathOverflow comment sketch (fedja); fully rigorous Lean 4 proof",
        "scope_audit": "Exact match to MathOverflow #173212 for even m >= 4 as (a,b) -> (0,-1).",
        "proof_technique_en": "Controlled pairing measures and uniform non-asymptotic remainder bounds (1,109 lines).",
    },
    "mo-131310": {
        "tier": "formalization",
        "novelty_category": "community_formalization",
        "source_status": "MathOverflow answered; non-asymptotic Lean 4 mechanization",
        "scope_audit": "Exact match to OMA.S_mo_131310.main for Erdos-Renyi G(n,p) local edge connectivity.",
        "proof_technique_en": "BondAlgebra cut decomposition and explicit Chernoff concentration bounds (1,107 lines).",
    },
    "mo-443843": {
        "tier": "formalization",
        "novelty_category": "community_formalization",
        "source_status": "MathOverflow negative answer noted in comments (Qixian Zhao); complete formal disproof",
        "scope_audit": "Exact match to MathOverflow #443843.",
        "proof_technique_en": "Constructs 3D module N = C[x,y]/(x,y)^2 over maximal unipotent subalgebra of sl_2(C) x sl_2(C) and proves non-retractability (996 lines).",
    },
    "mo-423475": {
        "tier": "formalization",
        "novelty_category": "community_formalization",
        "source_status": "Classical consequence of Thom transversality; Sard-free elementary Lean 4 proof",
        "scope_audit": "Exact match to MathOverflow #423475 for positive-dimensional smooth manifolds without boundary.",
        "proof_technique_en": "Sard-free quantitative pigeonhole avoidance and smooth bump-chart perturbations (740 lines).",
    },
    "mo-433260": {
        "tier": "formalization",
        "novelty_category": "community_formalization",
        "source_status": "Known finite projective geometry construction (Hall plane of order 9); explicit Lean 4 mechanization",
        "scope_audit": "Exact match to MathOverflow #433260.",
        "proof_technique_en": "Explicit 91-point Hall plane of order 9 with two distinct Baer involutions fixing the same 13-point PG(2,3) subplane (664 lines).",
    },
    "mo-281713": {
        "tier": "formalization",
        "novelty_category": "community_formalization",
        "source_status": "MathOverflow unanswered with comment heuristic (RaphaelB4); rigorous formalization",
        "scope_audit": "Exact match to OMA.S_mo_281713.main for PSD matrices with ||A||_2, ||B||_2 < 1.",
        "proof_technique_en": "Two-sided multiplicative Loewner-order comparison and infimum attainability for truncated matrix Neumann series (390 lines).",
    },
    "mo-447546": {
        "tier": "formalization",
        "novelty_category": "community_formalization",
        "source_status": "MathOverflow topology counterexample formalized in Lean 4",
        "scope_audit": "Exact match to OMA.S_mo_447546.main.",
        "proof_technique_en": "Explicit proper map f(t) = t(sin^2(1/t) + t) on [0,1] -> R refuting local fiber weak homotopy equivalence (378 lines).",
    },
    "mo-143065": {
        "tier": "formalization",
        "novelty_category": "community_formalization",
        "source_status": "Known algebraic number theory phenomenon in Z[(1+sqrt(-11))/2]; formal Lean 4 verification",
        "scope_audit": "Exact match to OMA.S_mo_143065.main (fixed witness pair A = -3+4w, B = -5+2w); broader Motzkin question noted in Scope.",
        "proof_technique_en": "Proves optimal Euclidean chain length 5 while every minimal-remainder chain (including ties) has length 6 (361 lines).",
    },
    "mo-415983": {
        "tier": "formalization",
        "novelty_category": "community_formalization",
        "source_status": "Combinatorial polytope upper bound formalized in Lean 4",
        "scope_audit": "Exact match to OMA.S_mo_415983.main.",
        "proof_technique_en": "Face-lattice support counting yielding extreme-point upper bound 2 + C(n,m)(2^m - 2) (325 lines).",
    },
    "mo-484164": {
        "tier": "formalization",
        "novelty_category": "community_formalization",
        "source_status": "MathOverflow unanswered elementary algebra question; formal Lean 4 proof",
        "scope_audit": "Exact match to OMA.S_mo_484164.main for bivariate Laurent polynomials.",
        "proof_technique_en": "Proves full-torus orbit transitivity and exhibits infinite cyclic orbit under (2,3)-scaling in two variables (250 lines).",
    },

    # === TIER 3: LITERAL-STATEMENT DISPROOFS, ERRATA & TECHNICAL NOTES (13 papers) ===
    "mo-138495": {
        "tier": "literal_note",
        "novelty_category": "literal_statement_disproof",
        "source_status": "Disproves literal disjoint formalization omitting 0 mod N; Monsky's original inclusive question remains open",
        "scope_audit": "SCOPE CAVEAT: Refutes OMA.S_mo_138495.main (which enforces disjoint C+ and C- without 0 mod N) at N=3 via g = G_3 F^2; does NOT refute Paul Monsky's inclusive convention.",
        "proof_technique_en": "Modular-form-free four-quadrant Eisenstein involution yielding F^4 + G_3 F + G_3^4 = 0 and a field-norm cube-root obstruction (1,247 lines).",
    },
    "mo-261580": {
        "tier": "literal_note",
        "novelty_category": "literal_statement_disproof",
        "source_status": "MathOverflow answered; formal counterexample via two couplings",
        "scope_audit": "Exact match to OMA.S_mo_261580.main; refutes uniqueness of difference law from marginals and Y < X.",
        "proof_technique_en": "Compares independent-increment and comonotonic quantile couplings (304 lines).",
    },
    "mo-182129": {
        "tier": "literal_note",
        "novelty_category": "literal_statement_disproof",
        "source_status": "Classical arc-analytic counterexample g(x,y) = x^3/(x^2+y^2) dx",
        "scope_audit": "Exact match to OMA.S_mo_182129.main.",
        "proof_technique_en": "Formalizes classical arc-analytic 1-form pullback smoothness vs failure of C^infty smoothness at origin (279 lines).",
    },
    "mo-124897": {
        "tier": "literal_note",
        "novelty_category": "literal_statement_disproof",
        "source_status": "Literal title counterexample using (C[X], d/dX) and C[X^2]",
        "scope_audit": "Refutes the literal universal lifting statement in OMA.S_mo_124897.main via C[X^2] in C[X].",
        "proof_technique_en": "Elementary degree-2 to degree-1 derivation obstruction D^2(X^2) = 2 != 0 (201 lines).",
    },
    "mo-331407": {
        "tier": "literal_note",
        "novelty_category": "narrow_verification_note",
        "source_status": "Calculus derivative bound formalized in Lean 4",
        "scope_audit": "Exact match to OMA.S_mo_331407.main (explicit Leibniz-rule upper bound).",
        "proof_technique_en": "Two-stage iterated Leibniz rule and triangle inequality (192 lines).",
    },
    "mo-271194": {
        "tier": "literal_note",
        "novelty_category": "narrow_verification_note",
        "source_status": "Conditional reduction assuming Skolem-Mahler-Lech arithmetic progression covering as hypothesis",
        "scope_audit": "SCOPE CAVEAT: Assumes the Skolem-Mahler-Lech covering theorem as an input hypothesis in OMA.S_mo_271194.main and formalizes the Vandermonde elimination step.",
        "proof_technique_en": "Matrix-free Vandermonde shift elimination under the SML hypothesis (166 lines).",
    },
    "mo-441514": {
        "tier": "literal_note",
        "novelty_category": "literal_statement_disproof",
        "source_status": "MO comments (Shapiro/Carlson) already noted naturality alone is too weak",
        "scope_audit": "Refutes the literal natural-section freeness statement OMA.S_mo_441514.main using a Boolean-OR writer monad.",
        "proof_technique_en": "Explicit non-free polynomial monad admitting a nontrivial natural Quine section (157 lines).",
    },
    "mo-92533": {
        "tier": "literal_note",
        "novelty_category": "literal_statement_disproof",
        "source_status": "Literal disproof via n = 1 degenerate rotation group SO(1) = {1}",
        "scope_audit": "SCOPE CAVEAT: Refutes OMA.S_mo_92533.main at n = 1 using indicator 1_{[0,1]} where SO(1) is trivial (higher-dimensional ball indicators also refute it).",
        "proof_technique_en": "Direct L^1 translate verification and zero of sinc Fourier transform for 1_{[0,1]} (127 lines).",
    },
    "mo-480706": {
        "tier": "literal_note",
        "novelty_category": "narrow_verification_note",
        "source_status": "Algorithmic counting equivalence (does not resolve closed form or asymptotic constant)",
        "scope_audit": "SCOPE CAVEAT: Proves equivalence between corner-to-corner grid Hamiltonian paths and the recursive continuation count; closed-form/asymptotic constant remains open.",
        "proof_technique_en": "Explicit Sigma-type bijection between path sets and recursive continuations (126 lines).",
    },
    "mo-499696": {
        "tier": "literal_note",
        "novelty_category": "literal_statement_disproof",
        "source_status": "Textbook exercise erratum (Gortz-Wedhorn Exercise 10.28(a)); answered on MO",
        "scope_audit": "Refutes OMA.S_mo_499696.main using (0,1] inside compact [0,1] (missing Noetherian/spectral hypothesis).",
        "proof_technique_en": "Elementary counterexample (0,1] in [0,1] (124 lines).",
    },
    "mo-26365": {
        "tier": "literal_note",
        "novelty_category": "literal_statement_disproof",
        "source_status": "Benchmark statement formalizes Projected Jacobi without PD hypothesis (MO asked Projected Gauss-Seidel)",
        "scope_audit": "SCOPE CAVEAT: Refutes OMA.S_mo_26365.main (Projected Jacobi without symmetry/PD assumptions) via a 3x3 nilpotent matrix; differs from the original MO Projected Gauss-Seidel context.",
        "proof_technique_en": "3x3 nilpotent Jacobi matrix converging in 3 steps unconstrained but diverging exponentially under orthant projection (110 lines).",
    },
    "mo-460923": {
        "tier": "literal_note",
        "novelty_category": "literal_statement_disproof",
        "source_status": "Direct 2x2 parabolic shear counterexample in SL_2(R)/SO(2)",
        "scope_audit": "Exact match to OMA.S_mo_460923.main.",
        "proof_technique_en": "Explicit 2x2 shear and diagonal matrix diag(6/5, 5/6) comparison (105 lines).",
    },
    "mo-368779": {
        "tier": "literal_note",
        "novelty_category": "narrow_verification_note",
        "source_status": "Algorithm correctness verification for finite directed-graph search",
        "scope_audit": "Verifies soundness and optimality of the finite search procedure in OMA.S_mo_368779.main.",
        "proof_technique_en": "Knaster-Tarski closure and finite search optimality proof (82 lines).",
    },
}

TIER_LABELS = {
    "flagship": ("核心精选", "Selected Highlight"),
    "formalization": ("实质形式化", "Substantial Formalization"),
    "literal_note": ("字面反例与笔记", "Literal Disproof / Technical Note"),
}


def extract_statement_info(slug: str):
    rdir = os.path.join(SCRATCH, slug)
    stmt_dir = os.path.join(rdir, "lean", "OMAStatements")
    stmt_file = sorted(os.listdir(stmt_dir))[0]
    stmt_path = os.path.join(stmt_dir, stmt_file)
    stmt_rel = f"lean/OMAStatements/{stmt_file}"
    stmt_raw = subprocess.check_output(["git", "show", f"HEAD:{stmt_rel}"], cwd=rdir)
    stmt_sha256 = hashlib.sha256(stmt_raw).hexdigest()
    stmt_blob_sha1 = hashlib.sha1(f"blob {len(stmt_raw)}\0".encode() + stmt_raw).hexdigest()
    stmt_txt = stmt_raw.decode("utf-8")
    rm_txt = open(os.path.join(rdir, "README.md"), encoding="utf-8").read()

    # Statement author
    m = re.search(r"Credit:\s*([^\n]+)", stmt_txt)
    author = m.group(1).strip() if m else ""
    if not author:
        m2 = re.search(r"formalized in Lean 4 by\s+`?([@A-Za-z0-9_.\- ]+?)`?(?:\s+as\b|\s+in\b|,|\))", rm_txt)
        if m2:
            author = m2.group(1).strip()
    if not author:
        m3 = re.search(r"formalized by\s+`?([@A-Za-z0-9_.\- ]+?)`?(?:\s+as\b|\s+in\b|,|\))", rm_txt)
        if m3:
            author = m3.group(1).strip()
    if not author:
        author = "lefttosolve2/open-math-agents benchmark"

    # Extract theorem main block cleanly
    idx = stmt_txt.find("theorem main")
    if idx != -1:
        thm_block = stmt_txt[idx:].strip()
        # Strip trailing `end OMA...`
        thm_lines = []
        for line in thm_block.splitlines():
            if line.startswith("end OMA"):
                break
            thm_lines.append(line)
        thm_lean = "\n".join(thm_lines).strip()
    else:
        thm_lean = stmt_txt.strip()

    # Mathlib rev & toolchain
    tc = open(os.path.join(rdir, "lean", "lean-toolchain"), encoding="utf-8").read().strip()
    lf = open(os.path.join(rdir, "lean", "lakefile.toml"), encoding="utf-8").read()
    m_rev = re.search(r'rev\s*=\s*"([^"]+)"', lf)
    mathlib_rev = m_rev.group(1) if m_rev else ""

    return {
        "statement_file": f"lean/OMAStatements/{stmt_file}",
        "statement_sha256": stmt_sha256,
        "statement_git_blob_sha1": stmt_blob_sha1,
        "statement_author": author,
        "statement_lean": thm_lean,
        "lean_toolchain": tc,
        "mathlib_rev": mathlib_rev,
    }


def main():
    data = json.load(open(DATA_PATH, encoding="utf-8"))
    papers = data["papers"]
    assert len(papers) == 37, f"Expected 37 papers, got {len(papers)}"

    tier_counts = {"flagship": 0, "formalization": 0, "literal_note": 0}
    for p in papers:
        pid = p["id"]
        assert pid in TIER_META, f"Missing TIER_META for {pid}"
        meta = TIER_META[pid]
        sinfo = extract_statement_info(p["slug"])

        tier = meta["tier"]
        tier_counts[tier] += 1
        zh_lbl, en_lbl = TIER_LABELS[tier]

        if pid == "mo-138495":
            p["title"] = (
                "A Formally Verified Disproof of the Disjoint Formalization of Monsky's Question "
                "on Trace-Zero Mod-Two Power Series (OMA.S_mo_138495)"
            )
        p["tier"] = tier
        p["tier_label_zh"] = zh_lbl
        p["tier_label_en"] = en_lbl
        p["novelty_category"] = meta["novelty_category"]
        p["source_status"] = meta["source_status"]
        p["scope_audit"] = meta["scope_audit"]
        p["proof_technique_en"] = meta["proof_technique_en"]
        p["statement_file"] = sinfo["statement_file"]
        p["statement_sha256"] = sinfo["statement_sha256"]
        p["statement_git_blob_sha1"] = sinfo["statement_git_blob_sha1"]
        p["upstream_statement_url"] = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/{pid}.lean"
        p["upstream_pr_status"] = "open (pending maintainer review; cited for timestamped provenance, not endorsement)"
        p["statement_author"] = sinfo["statement_author"]
        p["statement_lean"] = sinfo["statement_lean"]
        p["lean_toolchain"] = sinfo["lean_toolchain"]
        p["mathlib_rev"] = sinfo["mathlib_rev"]
        p["lean_ci_workflow"] = f"{p['github_url']}/actions/workflows/lean-verify.yml"
        p["lean_ci_badge"] = f"{p['github_url']}/actions/workflows/lean-verify.yml/badge.svg"
        p["deviations_url"] = f"{p['github_url']}/blob/main/DEVIATIONS.md"

    data["updated"] = "2026-12-04"
    data["tier_counts"] = tier_counts
    data["methodology_disclosure"] = (
        "Human problem curation and verification paired with AI-assisted proof exploration, "
        "Lean 4 formalization, and manuscript drafting. Mathematical validity does not rely on any LLM output: "
        "all 37 target statements are third-party frozen definitions from lefttosolve2/open-math-agents "
        "(with frozen statement SHA-256 hashes verified in catalog CI), all 37 repositories run live Lean 4.33.1 + Mathlib "
        "kernel compilation & #print axioms audits on GitHub-hosted Ubuntu runners, and all 37 repositories carry "
        "DEVIATIONS.md statement audits and independent zero-dependency Python verification scripts."
    )

    with open(DATA_PATH, "w", encoding="utf-8") as fp:
        json.dump(data, fp, ensure_ascii=False, indent=2)

    print(f"Enriched {len(papers)} papers successfully! tier_counts={tier_counts}")


if __name__ == "__main__":
    main()
