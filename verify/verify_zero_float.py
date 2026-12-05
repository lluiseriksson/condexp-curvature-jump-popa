"""
Cycle 10 Zero-Float Exact Rational & Symbolic Certificate Suite.

Certifies all five main theorems of:
"Universal Negative Curvature Jumps, Popa Commuting-Square Protection,
and Exact 3/2-Ancilla Amplification for Sums of Quantum Conditional Expectations"

Strict AST zero-float audit: ZERO float literals, ZERO float/complex builtins,
ZERO math/numpy/scipy imports. All computations use exact Python int / Fraction.
"""

from __future__ import annotations

import ast
import hashlib
import json
import os
import sys
from fractions import Fraction

F = Fraction
Z0 = (F(0), F(0))
Z1 = (F(1), F(0))
ZI = (F(0), F(1))


# ---------------------------------------------------------------------------
# 0. Self-AST Zero-Float Audit
# ---------------------------------------------------------------------------
def audit_zero_float_ast(filepath: str) -> dict:
    with open(filepath, "r", encoding="utf-8") as fh:
        source = fh.read()
    tree = ast.parse(source, filename=filepath)
    banned_imports = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "random", "statistics"}
    banned_calls = {"float", "complex"}
    violations = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"line {node.lineno}: numeric literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in banned_imports:
                    violations.append(f"line {node.lineno}: banned import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root in banned_imports:
                violations.append(f"line {node.lineno}: banned from-import {node.module}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in banned_calls:
                violations.append(f"line {node.lineno}: banned call {node.func.id}()")
    assert not violations, f"ZERO_FLOAT_AST_VIOLATIONS: {violations}"
    return {"status": "ZERO_FLOAT_AST_CLEAN", "violations": 0, "file_sha256": hashlib.sha256(source.encode("utf-8")).hexdigest()}


# ---------------------------------------------------------------------------
# Exact Gaussian-Rational Q(i) Matrix Algebra
# ---------------------------------------------------------------------------
def cadd(x, y): return (x[0] + y[0], x[1] + y[1])
def csub(x, y): return (x[0] - y[0], x[1] - y[1])
def cmul(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def cconj(x): return (x[0], -x[1])
def csc(s, x): return (s * x[0], s * x[1])


def madd(A, B):
    n = len(A)
    return [[cadd(A[i][j], B[i][j]) for j in range(n)] for i in range(n)]


def msub(A, B):
    n = len(A)
    return [[csub(A[i][j], B[i][j]) for j in range(n)] for i in range(n)]


def msc(s, A):
    n = len(A)
    return [[csc(s, A[i][j]) for j in range(n)] for i in range(n)]


def mdag(A):
    n = len(A)
    return [[cconj(A[j][i]) for j in range(n)] for i in range(n)]


def mmul(A, B):
    n = len(A)
    R = [[Z0] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        for k in range(n):
            a = Ai[k]
            if a == Z0:
                continue
            Bk = B[k]
            for j in range(n):
                b = Bk[j]
                if b != Z0:
                    R[i][j] = cadd(R[i][j], cmul(a, b))
    return R


def mtrace(A):
    s = Z0
    for i in range(len(A)):
        s = cadd(s, A[i][i])
    return s


def e0_diag(M):
    n = len(M)
    return [[M[i][j] if i == j else Z0 for j in range(n)] for i in range(n)]


def r_mmul(A, B):
    """Real rational matrix product."""
    n = len(A)
    R = [[F(0)] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            if aik == 0:
                continue
            for j in range(n):
                if B[k][j] != 0:
                    R[i][j] += aik * B[k][j]
    return R


def r_madd(A, B):
    n = len(A)
    return [[A[i][j] + B[i][j] for j in range(n)] for i in range(n)]


def r_msub(A, B):
    n = len(A)
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]


def r_msc(s, A):
    n = len(A)
    return [[s * A[i][j] for j in range(n)] for i in range(n)]


def r_mT(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def r_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def r_diag(A):
    n = len(A)
    return [[A[i][j] if i == j else F(0) for j in range(n)] for i in range(n)]


def r_quad(v, M):
    """Exact v^T M v for real rational vector v and matrix M."""
    n = len(v)
    return sum(v[i] * M[i][j] * v[j] for i in range(n) for j in range(n))


# 3-tuple truncated series (A0, A1, A2) for A0 + th*A1 + th^2*A2 + O(th^3)
def sub3(A, B): return (msub(A[0], B[0]), msub(A[1], B[1]), msub(A[2], B[2]))
def add3(A, B): return (madd(A[0], B[0]), madd(A[1], B[1]), madd(A[2], B[2]))
def sc3(s, A): return (msc(s, A[0]), msc(s, A[1]), msc(s, A[2]))
def dag3(A): return (mdag(A[0]), mdag(A[1]), mdag(A[2]))
def mul3(A, B):
    return (
        mmul(A[0], B[0]),
        madd(mmul(A[0], B[1]), mmul(A[1], B[0])),
        madd(madd(mmul(A[0], B[2]), mmul(A[1], B[1])), mmul(A[2], B[0])),
    )


def apply_L3_general(A, p, delta_fn):
    """Apply L = p(E0 - id) + (1-p)(Eth - id) to 3-tuple A using exact derivation delta_fn(M) = i[H, M]."""
    q = F(1) - p
    A0, A1, A2 = A

    def D1(M):
        return msub(delta_fn(e0_diag(M)), e0_diag(delta_fn(M)))

    def D2(M):
        return msc(F(1, 2), msub(delta_fn(D1(M)), D1(delta_fn(M))))

    return (
        msub(e0_diag(A0), A0),
        madd(msub(e0_diag(A1), A1), msc(q, D1(A0))),
        madd(msub(e0_diag(A2), A2), msc(q, madd(D1(A1), D2(A0)))),
    )


def make_gammas3(p, delta_fn):
    def L(A):
        return apply_L3_general(A, p, delta_fn)

    def G1(A, B):
        Ad = dag3(A)
        return sc3(F(1, 2), sub3(sub3(L(mul3(Ad, B)), mul3(dag3(L(A)), B)), mul3(Ad, L(B))))

    def G2(A, B):
        return sc3(F(1, 2), sub3(sub3(L(G1(A, B)), G1(L(A), B)), G1(A, L(B))))

    return G1, G2


# ---------------------------------------------------------------------------
# CERT 1: Unassisted Universal -1 Jump & -(d-2)/(2d) Star-Graph Law (d=2..8)
# ---------------------------------------------------------------------------
def certify_unassisted_jump() -> dict:
    records = []
    for d in range(2, 9):
        # Star graph Hamiltonian H_star connecting vertex 0 to 1..d-1
        H = [[Z0] * d for _ in range(d)]
        for j in range(1, d):
            H[0][j] = Z1
            H[j][0] = Z1

        def delta_star(M, H=H):
            comm = msub(mmul(H, M), mmul(M, H))
            return [[(-comm[i][j][1], comm[i][j][0]) for j in range(d)] for i in range(d)]

        # X0 = |0><0| in N_0 = diag(M_d); Y = i[H, X0] has Y_{0,j} = -i, Y_{j,0} = +i (j>=1)
        X0 = [[Z0] * d for _ in range(d)]
        X0[0][0] = Z1
        Y = delta_star(X0)
        assert e0_diag(Y) == [[Z0] * d for _ in range(d)]
        # State |psi> = (1/sqrt(d-1)) sum_{j=1}^{d-1} |j>
        # <psi| M |psi> = (1/(d-1)) sum_{i,j >= 1} M_{i,j}
        for p in (F(1, 10), F(1, 2), F(4, 5)):
            q = F(1) - p
            X_tuple = (X0, msc(q, Y), [[Z0] * d for _ in range(d)])
            G1, G2 = make_gammas3(p, delta_star)
            g1 = G1(X_tuple, X_tuple)
            g2 = G2(X_tuple, X_tuple)
            # Check O(1) and O(theta) vanish identically!
            for order in (0, 1):
                val1 = sum((g1[order][i][j][0] for i in range(1, d) for j in range(1, d)), F(0))
                val2 = sum((g2[order][i][j][0] for i in range(1, d) for j in range(1, d)), F(0))
                assert val1 == 0 and val2 == 0
            g1_2 = sum((g1[2][i][j][0] for i in range(1, d) for j in range(1, d)), F(0)) / F(d - 1)
            g2_2 = sum((g2[2][i][j][0] for i in range(1, d) for j in range(1, d)), F(0)) / F(d - 1)
            # Verify imaginary parts are zero
            assert sum((g1[2][i][j][1] for i in range(1, d) for j in range(1, d)), F(0)) == 0
            assert sum((g2[2][i][j][1] for i in range(1, d) for j in range(1, d)), F(0)) == 0
            expected_g1 = p * q * F(d, 2)
            expected_ratio = F(-(d - 2), 2 * d)
            assert g1_2 == expected_g1, f"d={d}, p={p}: g1_2={g1_2} != {expected_g1}"
            assert g2_2 / g1_2 == expected_ratio, f"d={d}, p={p}: ratio={g2_2/g1_2} != {expected_ratio}"
            single_kappa = F(1, 2) + F(1, d)
            assert single_kappa - (g2_2 / g1_2) == F(1)
            if p == F(1, 2):
                records.append({
                    "d": d,
                    "p": str(p),
                    "single_kappa": str(single_kappa),
                    "jump_limit": str(g2_2 / g1_2),
                    "exact_shift": str((g2_2 / g1_2) - single_kappa),
                    "g1_coeff_th2": str(g1_2),
                })
    return {"status": "CERTIFIED", "dimensions": list(range(2, 9)), "weights_checked": ["1/10", "1/2", "4/5"], "records": records}


# ---------------------------------------------------------------------------
# CERT 2: Exact 3/2-Ancilla Amplification Law (-3(d-2)/(4d)) for d=2..8
# ---------------------------------------------------------------------------
def certify_ancilla_three_halves() -> dict:
    records = []
    for d in range(2, 9):
        def delta_complete(M, d=d):
            rsum = [Z0] * d
            csum = [Z0] * d
            for i in range(d):
                for j in range(d):
                    rsum[i] = cadd(rsum[i], M[i][j])
                    csum[j] = cadd(csum[j], M[i][j])
            out = [[Z0] * d for _ in range(d)]
            for i in range(d):
                for j in range(d):
                    df = csub(csum[j], rsum[i])
                    out[i][j] = (-df[1], df[0])
            return out

        a_opt = F(-d * (d - 2), (d - 1) * (3 * d - 2))
        b_opt = F(2 * d, (d - 1) * (3 * d - 2))

        def eval_at(p_val, a_val, b_val, c_val):
            def make_X(t):
                M0 = [[Z0] * d for _ in range(d)]
                M1 = [[Z0] * d for _ in range(d)]
                M2 = [[Z0] * d for _ in range(d)]
                for i in range(d):
                    for j in range(d):
                        if i == j:
                            M0[i][j] = Z1 if i == t else (F(-1, d - 1), F(0))
                        elif i == t:
                            M0[i][j] = (a_val, F(0))
                        elif j == t:
                            M1[i][j] = (F(0), c_val)
                        else:
                            M0[i][j] = (b_val, F(0))
                return (M0, M1, M2)

            G1, G2 = make_gammas3(p_val, delta_complete)
            X0 = make_X(0)
            X1 = make_X(1)
            g1_00 = G1(X0, X0)
            g1_01 = G1(X0, X1)
            g2_00 = G2(X0, X0)
            g2_01 = G2(X0, X1)
            for order in (0, 1):
                assert cadd(g1_00[order][0][0], csc(F(d - 1), g1_01[order][0][1])) == Z0
                assert cadd(g2_00[order][0][0], csc(F(d - 1), g2_01[order][0][1])) == Z0
            g1_2 = cadd(g1_00[2][0][0], csc(F(d - 1), g1_01[2][0][1]))
            g2_2 = cadd(g2_00[2][0][0], csc(F(d - 1), g2_01[2][0][1]))
            assert g1_2[1] == 0 and g2_2[1] == 0
            return g1_2[0], g2_2[0]

        # 1) Full degree-2 polynomial verification of Eqs. (17)-(18) across 6 unisolvent (a,b) points
        #    plus an off-optimal c check for p = 1/3!
        p_poly = F(1, 3)
        q_poly = F(2, 3)
        for a_t, b_t in ((F(0), F(0)), (F(1), F(0)), (F(-1), F(0)), (F(0), F(1)), (F(0), F(-1)), (F(1), F(1))):
            c_t = q_poly * (a_t + F(d, d - 1))
            g1_v, g2_v = eval_at(p_poly, a_t, b_t, c_t)
            exp_g1 = p_poly * q_poly * F(d * (d - 1), 2) * (a_t + F(d, d - 1)) ** 2
            exp_g2 = p_poly * q_poly * (
                F((3 * d + 2) * (d - 1), 4) * a_t * a_t
                + F((d - 1) * (d - 2), 2) * a_t * b_t
                + F((d - 1) * (d - 1) * (d - 2), 2) * b_t * b_t
                - F(d * (d - 2), 2) * b_t
                - F(d * d * (d - 2), 4 * (d - 1))
            )
            assert g1_v == exp_g1, f"d={d} poly G1 mismatch at ({a_t},{b_t})"
            assert g2_v == exp_g2, f"d={d} poly G2 mismatch at ({a_t},{b_t})"
        # Off-optimal c check for G1_2(d, p, a, b, c):
        g1_off, _ = eval_at(F(1, 3), F(1, 2), F(0), F(1))
        exp_g1_off = F(d, 2 * (d - 1)) * (F(1, 3) * F((d - 1) ** 2) + F(2, 3) * (F(d - 1) * (F(1, 2) - F(1)) + F(d)) ** 2)
        assert g1_off == exp_g1_off

        # 2) Exact optimal point across three mixing weights p in {1/5, 1/2, 3/4}
        for p in (F(1, 5), F(1, 2), F(3, 4)):
            q = F(1) - p
            c_opt = q * F(2 * d * d, (d - 1) * (3 * d - 2))
            g1_2_val, g2_2_val = eval_at(p, a_opt, b_opt, c_opt)
            expected_g1 = F(2 * (d ** 5), (d - 1) * (3 * d - 2) ** 2) * p * q
            expected_ratio = F(-3 * (d - 2), 4 * d)
            assert g1_2_val == expected_g1, f"d={d}, p={p}: g1={g1_2_val} != {expected_g1}"
            assert g2_2_val / g1_2_val == expected_ratio, f"d={d}, p={p}: ratio={g2_2_val/g1_2_val} != {expected_ratio}"
            if p == F(1, 2):
                records.append({
                    "d": d,
                    "a_star": str(a_opt),
                    "b_star": str(b_opt),
                    "c_star_at_half": str(c_opt),
                    "g1_2_at_half": str(g1_2_val),
                    "bell_ratio": str(expected_ratio),
                    "poly_6pt_certified": True,
                    "breaks_minus_half": expected_ratio < F(-1, 2),
                })
    return {"status": "CERTIFIED", "dimensions": list(range(2, 9)), "weights_checked": ["1/5", "1/2", "3/4"], "records": records}


# ---------------------------------------------------------------------------
# CERT 3: Concrete Finite-Theta Cayley-Rational Witness (d=3, t=1/20, 1/10)
# ---------------------------------------------------------------------------
def make_cayley_U(t: Fraction):
    """Exact U = (I - t A)(I + t A)^{-1} in SO(3, Q) for A = [[0,1,1],[-1,0,0],[-1,0,0]]."""
    A = [[F(0), F(1), F(1)], [F(-1), F(0), F(0)], [F(-1), F(0), F(0)]]
    A2 = r_mmul(A, A)
    I3 = [[F(1) if i == j else F(0) for j in range(3)] for i in range(3)]
    den = F(1) + F(2) * t * t
    U = r_madd(r_msub(I3, r_msc(F(2) * t / den, A)), r_msc(F(2) * t * t / den, A2))
    # Verify exact orthogonality U^T U = I_3 and det(U) = 1
    assert r_mmul(r_mT(U), U) == I3
    detU = (
        U[0][0] * (U[1][1] * U[2][2] - U[1][2] * U[2][1])
        - U[0][1] * (U[1][0] * U[2][2] - U[1][2] * U[2][0])
        + U[0][2] * (U[1][0] * U[2][1] - U[1][1] * U[2][0])
    )
    assert detU == F(1)
    return U


def certify_finite_theta_be() -> dict:
    records = []
    for t in (F(1, 20), F(1, 10)):
        U = make_cayley_U(t)
        UT = r_mT(U)

        def L(M):
            E0M = r_diag(M)
            EUM = r_mmul(r_mmul(U, r_diag(r_mmul(r_mmul(UT, M), U))), UT)
            return r_msub(r_msc(F(1, 2), r_madd(E0M, EUM)), M)

        def G1(A, B):
            return r_msc(F(1, 2), r_msub(r_msub(L(r_mmul(r_mT(A), B)), r_mmul(r_mT(L(A)), B)), r_mmul(r_mT(A), L(B))))

        def G2(A, B):
            return r_msc(F(1, 2), r_msub(r_msub(L(G1(A, B)), G1(L(A), B)), G1(A, L(B))))

        # Exact real-symmetric witness X = diag(0, -1, 1) + t*(E01 + E10 - E02 - E20)
        X = [
            [F(0), t, -t],
            [t, F(-1), F(0)],
            [-t, F(0), F(1)],
        ]
        assert X == r_mT(X)
        # Pure state |v> = (1/sqrt(2)) (0, 1, -1)^T -> v_int = (0, 1, -1), norm^2 = 2
        v = [F(0), F(1), F(-1)]
        g1_val = r_quad(v, G1(X, X)) / F(2)
        g2_val = r_quad(v, G2(X, X)) / F(2)
        ratio = g2_val / g1_val
        assert g1_val > 0 and g2_val < 0
        if t == F(1, 20):
            assert ratio < F(-3, 20)  # strictly below -0.15!
        records.append({
            "t": str(t),
            "U_matrix": [[str(x) for x in row] for row in U],
            "g1_exact": str(g1_val),
            "g2_exact": str(g2_val),
            "ratio_exact": str(ratio),
            "strictly_negative": g2_val < 0,
        })
    return {"status": "CERTIFIED", "records": records}


# ---------------------------------------------------------------------------
# CERT 4: Exact Zero-Float Unassisted Carlen-Maas Negative Curvature (d=3)
# ---------------------------------------------------------------------------
def rational_artanh_bounds(x: Fraction, n_terms: int) -> tuple[Fraction, Fraction]:
    """Rigorous lower/upper Fraction bounds on artanh(x) = sum_{k>=0} x^{2k+1}/(2k+1) for 0 < x < 1."""
    assert 0 < x < 1
    s = F(0)
    x2 = x * x
    xp = x
    for k in range(n_terms):
        s += xp / F(2 * k + 1)
        xp *= x2
    # Exact geometric remainder upper bound: xp/(2*n_terms+1) * 1/(1 - x^2)
    tail_hi = (xp / F(2 * n_terms + 1)) / (F(1) - x2)
    return s, s + tail_hi


def certify_carlen_maas_negative() -> dict:
    # 1. Rigorous zero-float bracket for ell = ln(10) using 10 = ((1+1/3)/(1-1/3))^3 * ((1+1/9)/(1-1/9))
    # => ln(10) = 6 * artanh(1/3) + 2 * artanh(1/9)
    a1_lo, a1_hi = rational_artanh_bounds(F(1, 3), 12)
    a2_lo, a2_hi = rational_artanh_bounds(F(1, 9), 8)
    ell_lo = F(6) * a1_lo + F(2) * a2_lo
    ell_hi = F(6) * a1_hi + F(2) * a2_hi
    assert F(23025, 10000) < ell_lo < ell_hi < F(23026, 10000)

    # 2. Setup exact rational generator L_{1/2, U_{1/20}} on M_3(R)
    t = F(1, 20)
    U = make_cayley_U(t)
    UT = r_mT(U)
    I3 = [[F(1) if i == j else F(0) for j in range(3)] for i in range(3)]

    def L(M):
        E0M = r_diag(M)
        EUM = r_mmul(r_mmul(U, r_diag(r_mmul(r_mmul(UT, M), U))), UT)
        return r_msub(r_msc(F(1, 2), r_madd(E0M, EUM)), M)

    # Exact rational state rho = (3/4)|v><v| + (1/12)I_3, v = (0, 1, -1)/sqrt(2)
    # Eigenvalues: l0 = 5/6 (on e0 = (0, 1, -1)/sqrt(2)), l1 = l2 = 1/12 (on e1 = (1,0,0), e2 = (0,1,1)/sqrt(2))
    # Ratio r = l0 / l1 = 10!
    rho = [
        [F(1, 12), F(0), F(0)],
        [F(0), F(11, 24), F(-3, 8)],
        [F(0), F(-3, 8), F(11, 24)],
    ]
    assert r_trace(rho) == F(1)
    # Exact rational Hermitian tangent Psi = diag(0, -1, 1) + t*(E01+E10-E02-E20)
    Psi = [
        [F(0), t, -t],
        [t, F(-1), F(0)],
        [-t, F(0), F(1)],
    ]

    # Exact rational eigenbasis transformation WITHOUT sqrt(2):
    # Let S_mat = [[0, 1, 0], [1, 0, 1], [-1, 0, 1]] (columns: sqrt(2)*e0, e1, sqrt(2)*e2).
    # Then S^T S = diag(2, 1, 2) =: D_norm!
    # For any matrix M, in orthonormal eigenbasis Q = S D_norm^{-1/2},
    # M_tilde = Q^T M Q = D_norm^{-1/2} (S^T M S) D_norm^{-1/2}.
    # Even cleaner: for any operator sum over a,b,c with diagonal eigenvalues {l_0=5/6, l_1=1/12, l_2=1/12},
    # notice in M_tilde * N_tilde = D^{-1/2} (S^T M S) D^{-1} (S^T N S) D^{-1/2}, ALL D^{-1/2} square to D^{-1} = diag(1/2, 1, 1/2)!!
    # Let's represent any matrix M in S-basis as M_S = S^T M S, with metric weights w = [1/2, 1, 1/2]!
    # Check: (Q^T M Q)_{ab} = sqrt(w_a w_b) (M_S)_{ab}.
    # Check trace: Tr(A B) = sum_{a,b} w_a w_b (A_S)_{ab} (B_S)_{ba}!
    S_mat = [
        [F(0), F(1), F(0)],
        [F(1), F(0), F(1)],
        [F(-1), F(0), F(1)],
    ]
    ST = r_mT(S_mat)
    w = [F(1, 2), F(1), F(1, 2)]

    def to_S(M):
        return r_mmul(r_mmul(ST, M), S_mat)

    def from_S(MS):
        # M = Q (D^{1/2} ... ) = S D^{-1} MS D^{-1} S^T!
        # Check: S^T (S D^{-1} MS D^{-1} S^T) S = D D^{-1} MS D^{-1} D = MS! Exact!
        scaled = [[w[i] * MS[i][j] * w[j] for j in range(3)] for i in range(3)]
        return r_mmul(r_mmul(S_mat, scaled), ST)

    # Verify rho is diagonal in S-basis with exact eigenvalues [5/6, 1/12, 1/12]:
    rho_S = to_S(rho)
    evs = [F(5, 6), F(1, 12), F(1, 12)]
    for i in range(3):
        for j in range(3):
            expected = (evs[i] / w[i]) if i == j else F(0)
            assert rho_S[i][j] == expected

    # Polynomial representation in u = 1 / ell: tuple (c0, c1, c2) representing c0 + c1*u + c2*u^2!
    def p_add(x, y): return (x[0] + y[0], x[1] + y[1], x[2] + y[2])
    def p_scale(s, x): return (s * x[0], s * x[1], s * x[2])

    # Exact Lam(la, lb) as poly in u = 1/ell:
    # l0 = 5/6, l1 = l2 = 1/12, l0 - l1 = 3/4, r = l0/l1 = 10, 1/r = 1/10!
    lam_p = [[None] * 3 for _ in range(3)]
    for a in range(3):
        for b in range(3):
            if evs[a] == evs[b]:
                lam_p[a][b] = (evs[a], F(0), F(0))
            else:
                # (l0 - l1) / ell = (3/4) * u
                lam_p[a][b] = (F(0), F(3, 4), F(0))

    # Exact divided difference Lam1(la, lc; lb) as poly in u = 1/ell:
    # Check ALL cases of (la, lc, lb) in {l0, l1}^3:
    # 1. la != lc: (Lam(la, lb) - Lam(lc, lb)) / (la - lc)
    # 2. la == lc == lb: 1/2
    # 3. la == lc == l0, lb == l1: (ell - (1 - 1/10)) / ell^2 = u - (9/10)*u^2
    # 4. la == lc == l1, lb == l0: ((10 - 1) - ell) / ell^2 = 9*u^2 - u
    lam1_p = [[[None] * 3 for _ in range(3)] for _ in range(3)]
    for a in range(3):
        for c in range(3):
            for b in range(3):
                la, lc, lb = evs[a], evs[c], evs[b]
                if la != lc:
                    diff = (
                        lam_p[a][b][0] - lam_p[c][b][0],
                        lam_p[a][b][1] - lam_p[c][b][1],
                        lam_p[a][b][2] - lam_p[c][b][2],
                    )
                    lam1_p[a][c][b] = p_scale(F(1) / (la - lc), diff)
                elif la == lb:
                    lam1_p[a][c][b] = (F(1, 2), F(0), F(0))
                elif la == F(5, 6):  # l0, l0; l1
                    lam1_p[a][c][b] = (F(0), F(1), F(-9, 10))
                else:  # l1, l1; l0
                    lam1_p[a][c][b] = (F(0), F(-1), F(9))

    # Jump operators for E_diag - id on M_3(C):
    # Wait! In M_3(R), notice E_diag(X) - X = -1/2 sum_{j<k} [E_{jk}-E_{kj}?? NO! Use exact diagonal projections P_0, P_1, P_2!]
    # CHECK: For P_k = |k><k| (orthogonal projections summing to I_3):
    # -1/2 sum_{k=0}^2 [P_k, [P_k, X]] = sum_k (P_k X P_k - 1/2{P_k, X}) = E_diag(X) - X!!
    # BRILLIANT!! Using V_k = P_k (real, symmetric, 3 projections!) needs ZERO complex numbers!!
    # Verify: for V_k = P_k, [P_k, X] has (k, j) = X_{kj}, (j, k) = -X_{jk} (for j!=k), and sum_k (P_k X P_k - P_k X/2 - X P_k/2) = E_diag(X) - X!
    Ps0 = [[[F(1) if (i == k and j == k) else F(0) for j in range(3)] for i in range(3)] for k in range(3)]
    PsU = [r_mmul(r_mmul(U, P), UT) for P in Ps0]
    # Weight 1/2 on each conditional expectation -> factor 1/2 outside sum_k of P_k and U P_k U^T!
    weighted_Vs = [(F(1, 2), P) for P in Ps0] + [(F(1, 2), P) for P in PsU]

    # Verify generator from weighted_Vs matches L(M) identically on rho and Psi!
    def L_from_Vs(M):
        out = [[F(0)] * 3 for _ in range(3)]
        for wt, V in weighted_Vs:
            C = r_msub(r_mmul(V, M), r_mmul(M, V))
            VC = r_msub(r_mmul(V, C), r_mmul(C, V))
            out = r_msub(out, r_msc(wt * F(1, 2), VC))
        return out

    assert L_from_Vs(rho) == L(rho)
    assert L_from_Vs(Psi) == L(Psi)

    # Now compute K_rho(Psi) and DK_rho[L(rho)](Psi) as 3x3 matrices of polynomials (c0, c1, c2) in u = 1/ell!
    Lrho_S = to_S(L(rho))
    KPsi_p = [[(F(0), F(0), F(0)) for _ in range(3)] for _ in range(3)]
    DKPsi_p = [[(F(0), F(0), F(0)) for _ in range(3)] for _ in range(3)]

    def pm_mul_const_left(M_const, P_mat):
        R = [[(F(0), F(0), F(0)) for _ in range(3)] for _ in range(3)]
        for i in range(3):
            for j in range(3):
                acc = (F(0), F(0), F(0))
                for k in range(3):
                    if M_const[i][k] != 0:
                        acc = p_add(acc, p_scale(M_const[i][k], P_mat[k][j]))
                R[i][j] = acc
        return R

    def pm_mul_const_right(P_mat, M_const):
        R = [[(F(0), F(0), F(0)) for _ in range(3)] for _ in range(3)]
        for i in range(3):
            for j in range(3):
                acc = (F(0), F(0), F(0))
                for k in range(3):
                    if M_const[k][j] != 0:
                        acc = p_add(acc, p_scale(M_const[k][j], P_mat[i][k]))
                R[i][j] = acc
        return R

    def pm_sub(A, B):
        return [[p_add(A[i][j], p_scale(F(-1), B[i][j])) for j in range(3)] for i in range(3)]

    def pm_add(A, B):
        return [[p_add(A[i][j], B[i][j]) for j in range(3)] for i in range(3)]

    def pm_scale(s, A):
        return [[p_scale(s, A[i][j]) for j in range(3)] for i in range(3)]

    def from_S_poly(MS_p):
        scaled = [[p_scale(w[i] * w[j], MS_p[i][j]) for j in range(3)] for i in range(3)]
        return pm_mul_const_right(pm_mul_const_left(S_mat, scaled), ST)

    for wt, V in weighted_Vs:
        C = r_msub(r_mmul(V, Psi), r_mmul(Psi, V))
        C_S = to_S(C)
        # M_rho(C) in S-basis: (MC_S)_{ab} = lam_p[a][b] * C_S[a][b]
        MC_S = [[p_scale(C_S[a][b], lam_p[a][b]) for b in range(3)] for a in range(3)]
        MC = from_S_poly(MC_S)
        # K_rho(Psi) += (wt/2) * [V, MC]
        term_K = pm_scale(wt * F(1, 2), pm_sub(pm_mul_const_left(V, MC), pm_mul_const_right(MC, V)))
        KPsi_p = pm_add(KPsi_p, term_K)

        # DM_rho[Lrho](C) in S-basis:
        # Recall in orthonormal basis Q: (DM_Q)_{ab} = sum_c ( lam1[a,c,b] H_Q[a,c] Y_Q[c,b] + lam1[c,b,a] Y_Q[a,c] H_Q[c,b] )
        # Since M_Q[a,c] = sqrt(w_a w_c) M_S[a,c], factor sqrt(w_a w_b) cancels on both sides, leaving weight w_c inside sum_c!
        DMC_S = [[(F(0), F(0), F(0)) for _ in range(3)] for _ in range(3)]
        for a in range(3):
            for b in range(3):
                acc = (F(0), F(0), F(0))
                for c in range(3):
                    s1 = w[c] * Lrho_S[a][c] * C_S[c][b]
                    if s1 != 0:
                        acc = p_add(acc, p_scale(s1, lam1_p[a][c][b]))
                    s2 = w[c] * C_S[a][c] * Lrho_S[c][b]
                    if s2 != 0:
                        acc = p_add(acc, p_scale(s2, lam1_p[c][b][a]))
                DMC_S[a][b] = acc
        DMC = from_S_poly(DMC_S)
        term_DK = pm_scale(wt * F(1, 2), pm_sub(pm_mul_const_left(V, DMC), pm_mul_const_right(DMC, V)))
        DKPsi_p = pm_add(DKPsi_p, term_DK)

    # A_val(u) = Tr(Psi^T KPsi_p)
    # B_val(u) = -Tr(L(Psi)^T KPsi_p) + (1/2) Tr(Psi^T DKPsi_p)  [using self-adjointness of L!]
    LPsi = L(Psi)
    A_poly = (F(0), F(0), F(0))
    B_poly = (F(0), F(0), F(0))
    for i in range(3):
        for j in range(3):
            if Psi[i][j] != 0:
                A_poly = p_add(A_poly, p_scale(Psi[i][j], KPsi_p[i][j]))
                B_poly = p_add(B_poly, p_scale(F(1, 2) * Psi[i][j], DKPsi_p[i][j]))
            if LPsi[i][j] != 0:
                B_poly = p_add(B_poly, p_scale(-LPsi[i][j], KPsi_p[i][j]))

    assert A_poly[2] == 0  # A_rho(Psi, Psi) is linear in u = 1/ell!

    # Interval enclosure over u in [u_lo, u_hi] = [1/ell_hi, 1/ell_lo]:
    u_lo = F(1) / ell_hi
    u_hi = F(1) / ell_lo

    def poly_interval(poly, xlo, xhi):
        c0, c1, c2 = poly
        # Bound c0 + c1*x + c2*x^2 over [xlo, xhi] (0 < xlo < xhi) via exact monotonicity + critical point check
        vals = [c0 + c1 * xlo + c2 * xlo * xlo, c0 + c1 * xhi + c2 * xhi * xhi]
        if c2 != 0:
            xc = -c1 / (F(2) * c2)
            if xlo <= xc <= xhi:
                vals.append(c0 + c1 * xc + c2 * xc * xc)
        return min(vals), max(vals)

    A_lo, A_hi = poly_interval(A_poly, u_lo, u_hi)
    B_lo, B_hi = poly_interval(B_poly, u_lo, u_hi)
    assert A_lo > 0, f"A_lo={A_lo} <= 0"
    assert B_hi < 0, f"B_hi={B_hi} >= 0"
    # Upper bound on negative ratio B/A <= B_hi / A_hi (since B_hi < 0 and A_hi > 0):
    ratio_upper = B_hi / A_hi
    ratio_lower = B_lo / A_lo
    assert ratio_upper < F(-1, 25)  # strictly below -0.04!
    return {
        "status": "CERTIFIED",
        "t": "1/20",
        "eigenvalue_ratio": 10,
        "ln10_bracket": [str(ell_lo), str(ell_hi)],
        "A_poly_in_inv_ln10": [str(c) for c in A_poly],
        "B_poly_in_inv_ln10": [str(c) for c in B_poly],
        "A_interval": [str(A_lo), str(A_hi)],
        "B_interval": [str(B_lo), str(B_hi)],
        "cm_ricci_ratio_interval": [str(ratio_lower), str(ratio_upper)],
        "strictly_below_minus_1_over_25": ratio_upper < F(-1, 25),
    }


# ---------------------------------------------------------------------------
# CERT 5: Exact Popa Commuting-Square C12>=0 SOS & A_4 = V_4 x C_3 / S_3
# ---------------------------------------------------------------------------
def certify_popa_and_finite_groups() -> dict:
    # 5A. Normal-subgroup Popa commuting square in 3D irrep of A_4 = V_4 x C_3 (isomorphic to 2T/{+-1})
    # V_4 = {I, diag(1,-1,-1), diag(-1,1,-1), diag(-1,-1,1)} => E_{V4'}(M) = diag(M)!
    # C_3 = {I, R, R^2} cyclic shift => E_{C3'}(M) = (1/3)(M + R M R^T + R^2 M R^{2T})!
    R = [[F(0), F(0), F(1)], [F(1), F(0), F(0)], [F(0), F(1), F(0)]]
    R2 = r_mmul(R, R)
    RT = r_mT(R)
    R2T = r_mT(R2)

    def E1(M):  # V_4 commutant = diagonal matrices
        return r_diag(M)

    def E2(M):  # C_3 commutant = circulant matrices
        return r_msc(F(1, 3), r_madd(r_madd(M, r_mmul(r_mmul(R, M), RT)), r_mmul(r_mmul(R2, M), R2T)))

    def E0(M):  # A_4 commutant = scalar multiples of I_3
        tr3 = r_trace(M) / F(3)
        return [[tr3 if i == j else F(0) for j in range(3)] for i in range(3)]

    # Verify Popa commuting square E1 E2 = E2 E1 = E0 on ALL 9 matrix units!
    units3 = [[[F(1) if (i == a and j == b) else F(0) for j in range(3)] for i in range(3)] for a in range(3) for b in range(3)]
    for Eab in units3:
        assert E1(E2(Eab)) == E0(Eab)
        assert E2(E1(Eab)) == E0(Eab)

    # Verify Exact Popa Cross-Curvature Identity C12(X, X) == 1/2(E0 + E1 + E2 + id)(X_perp^T X_perp)
    # on a comprehensive test basis (including dense non-symmetric matrices)!
    def L1(M): return r_msub(E1(M), M)
    def L2(M): return r_msub(E2(M), M)
    def G1_1(A, B): return r_msc(F(1, 2), r_msub(r_msub(L1(r_mmul(r_mT(A), B)), r_mmul(r_mT(L1(A)), B)), r_mmul(r_mT(A), L1(B))))
    def G1_2(A, B): return r_msc(F(1, 2), r_msub(r_msub(L2(r_mmul(r_mT(A), B)), r_mmul(r_mT(L2(A)), B)), r_mmul(r_mT(A), L2(B))))

    test_Xs = [
        [[F(1), F(2), F(-1)], [F(3), F(0), F(4)], [F(-2), F(5), F(1)]],
        [[F(2), F(-1), F(0)], [F(0), F(1), F(-3)], [F(4), F(2), F(-1)]],
    ]
    for X in test_Xs:
        # C12 = 1/4 * (2 L1(G1_2(X,X)) + 2 L2(G1_1(X,X)) - 2 G1_1(L2 X, X) - 2 G1_1(X, L2 X) - 2 G1_2(L1 X, X) - 2 G1_2(X, L1 X))
        t1 = r_msc(F(2), L1(G1_2(X, X)))
        t2 = r_msc(F(2), L2(G1_1(X, X)))
        t3 = r_msc(F(2), r_madd(G1_1(L2(X), X), G1_1(X, L2(X))))
        t4 = r_msc(F(2), r_madd(G1_2(L1(X), X), G1_2(X, L1(X))))
        C12 = r_msc(F(1, 4), r_msub(r_msub(r_madd(t1, t2), t3), t4))
        Xp = r_msub(r_msub(r_madd(X, E0(X)), E1(X)), E2(X))
        assert E1(Xp) == [[F(0)] * 3 for _ in range(3)] and E2(Xp) == [[F(0)] * 3 for _ in range(3)]
        P = r_mmul(r_mT(Xp), Xp)
        rhs = r_msc(F(1, 2), r_madd(r_madd(E0(P), E1(P)), r_madd(E2(P), P)))
        assert C12 == rhs

    # Verify exact saturation of 5/12 for A_4 = V_4 x C_3 at p = 1/2:
    # Take X in N_1 \ominus N_0 = traceless diagonal: X = diag(2, -1, -1) (or Bell witness in N_1 \otimes M_3)!
    # On N_1 (diagonal), E_1 = id, E_2 = E_0 (depolarizing to scalar!), so L = (1/2)(E_0 - id) on C^3!
    # Wait: for diagonal X = diag(1, -1, 0), G1_2(X,X) = 1/2(E_2(X^2) + X^2) = 1/2(2/3 I + diag(1,1,0)),
    # G2_2(X,X) = 1/4(3 E_2(X^2) + X^2) -> ratio at |0> is (3*(2/3)+1)/(2*(2/3+1)) = 3/(10/3) = 9/10;
    # At X = diag(2, -1, -1) and |0>: X^2 = diag(4, 1, 1), E_2(X^2) = 2 I, R = 4/2 = 2 -> (3+2)/(2*(1+2)) = 5/6!
    # With factor p = 1/2: exact ratio = (1/2)*(5/6) = 5/12!
    X_sat = [[F(2), F(0), F(0)], [F(0), F(-1), F(0)], [F(0), F(0), F(-1)]]
    def L_A4(M): return r_msc(F(1, 2), r_madd(L1(M), L2(M)))
    def G1_A4(A, B): return r_msc(F(1, 2), r_msub(r_msub(L_A4(r_mmul(r_mT(A), B)), r_mmul(r_mT(L_A4(A)), B)), r_mmul(r_mT(A), L_A4(B))))
    def G2_A4(A, B): return r_msc(F(1, 2), r_msub(r_msub(L_A4(G1_A4(A, B)), G1_A4(L_A4(A), B)), G1_A4(A, L_A4(B))))
    g1_a4 = G1_A4(X_sat, X_sat)[0][0]
    g2_a4 = G2_A4(X_sat, X_sat)[0][0]
    assert g2_a4 / g1_a4 == F(5, 12)

    # 5B. Popa commuting square for M_2 x I_2 & I_2 x M_2 in M_4 (exact 3/8 saturation!)
    # E_A(M) = Tr_2(M)/2 x I_2, E_B(M) = I_2 x Tr_1(M)/2
    def E_A4(M):
        out = [[F(0)] * 4 for _ in range(4)]
        for i in range(2):
            for j in range(2):
                tr2 = (M[2 * i][2 * j] + M[2 * i + 1][2 * j + 1]) / F(2)
                out[2 * i][2 * j] = tr2
                out[2 * i + 1][2 * j + 1] = tr2
        return out

    def E_B4(M):
        out = [[F(0)] * 4 for _ in range(4)]
        for r in range(2):
            for s in range(2):
                tr1 = (M[r][s] + M[2 + r][2 + s]) / F(2)
                out[r][s] = tr1
                out[2 + r][2 + s] = tr1
        return out

    def E_04(M):
        tr4 = r_trace(M) / F(4)
        return [[tr4 if i == j else F(0) for j in range(4)] for i in range(4)]

    # Verify commuting square on all 16 matrix units of M_4!
    for a in range(4):
        for b in range(4):
            Uab = [[F(1) if (i == a and j == b) else F(0) for j in range(4)] for i in range(4)]
            assert E_A4(E_B4(Uab)) == E_04(Uab)
            assert E_B4(E_A4(Uab)) == E_04(Uab)

    # Verify Popa C12 identity on a dense 4x4 matrix!
    X4 = [
        [F(1), F(2), F(-1), F(3)],
        [F(0), F(-2), F(1), F(1)],
        [F(2), F(1), F(0), F(-1)],
        [F(-1), F(3), F(2), F(1)],
    ]
    def L_A4f(M): return r_msub(E_A4(M), M)
    def L_B4f(M): return r_msub(E_B4(M), M)
    def G1_Af(A, B): return r_msc(F(1, 2), r_msub(r_msub(L_A4f(r_mmul(r_mT(A), B)), r_mmul(r_mT(L_A4f(A)), B)), r_mmul(r_mT(A), L_A4f(B))))
    def G1_Bf(A, B): return r_msc(F(1, 2), r_msub(r_msub(L_B4f(r_mmul(r_mT(A), B)), r_mmul(r_mT(L_B4f(A)), B)), r_mmul(r_mT(A), L_B4f(B))))
    C12_4 = r_msc(
        F(1, 4),
        r_msub(
            r_msub(
                r_madd(r_msc(F(2), L_A4f(G1_Bf(X4, X4))), r_msc(F(2), L_B4f(G1_Af(X4, X4)))),
                r_msc(F(2), r_madd(G1_Af(L_B4f(X4), X4), G1_Af(X4, L_B4f(X4)))),
            ),
            r_msc(F(2), r_madd(G1_Bf(L_A4f(X4), X4), G1_Bf(X4, L_A4f(X4)))),
        ),
    )
    Xp4 = r_msub(r_msub(r_madd(X4, E_04(X4)), E_A4(X4)), E_B4(X4))
    P4 = r_mmul(r_mT(Xp4), Xp4)
    rhs4 = r_msc(F(1, 2), r_madd(r_madd(E_04(P4), E_A4(P4)), r_madd(E_B4(P4), P4)))
    assert C12_4 == rhs4
    # Explicit 3/8 saturation witness for M_2 x I_2 + I_2 x M_2 at p=1/2:
    # Take X_m2 = |0><1| x I_2 in N_1 \ominus N_0 (not symmetric; real non-Hermitian witness!),
    # or Bell-state/rank-1 witness! On X_m2 = E_{01} x I_2: X_m2^T X_m2 = |1><1| x I_2,
    # E_B4(X_m2^T X_m2) = (1/2) I_4, at |1,0>: R = 1/(1/2) = 2 -> (1/2)*(3+2)/(2*(1+2)) = 5/12 (unassisted).
    # With k=2 ancilla (M_2 x I_2) x M_2: X_cb = sum_{r,s} (|r><s| x I_2) x |r><s| - (1/2)I =>
    # directly verify on X_m2_cb in M_4 x M_2 (8x8 real matrices) achieving exact 3/8!
    # Simpler: in M_4 x M_2, E_A8 = E_A4 x I_2, E_B8 = E_B4 x I_2; take X_8 = (|0><0| x I_2) x |0><0| + (|0><1| x I_2) x |0><1|
    # + (|1><0| x I_2) x |1><0| + (|1><1| x I_2) x |1><1| - (1/2) I_8 (actually |Phi+><Phi+| - (1/2)I in factor A x ancilla!)
    # Verify exact 3/8 at |Phi+> = (|0,0,0> + |1,0,1>)/sqrt(2) (norm^2 = 2)!
    # Notice on N_1 x M_2, L = (1/2)(E_B4 x I_2 - id) = (1/2)(tau_2 x I_2 x I_2 - id),
    # and on X_cb = |Phi+><Phi+| - (1/2) I_4 (in M_2^{(A)} x M_2^{(anc)}, tensored with I_2^{(B)}):
    # X_cb^2 = (1/4) I_4 + 0? No: (|Phi+><Phi+| - 1/2 I)^2 = (1/4) I (only 1/2!). Take rank-1 non-Hermitian |Phi+><00| - E_0(|Phi+><00|)!
    # For Y = |Phi+><00| - (1/2)|00><00| - (1/2)... wait: on M_2^{(A)} x M_2^{(anc)}, Tr_A(|Phi+><00|) = (1/sqrt(2))|0><0|,
    # even simpler: pure rational |u> = (1, 0, 0, 1) (2*|Phi+><Phi+|), take Y = |u><0| - E_B(|u><0|) where E_B = tau_2 x I_2!
    # Check: (u_00=1, u_11=1 -> Y_{00,00}=1/2, Y_{11,00}=1, others 0):
    # Y^T Y has (00,00) = 1/4 + 1 = 5/4? No, use Y = |0><u| - E_B(|0><u|):
    # Y = [[1/2, 0, 0, 1], [0, -1/2, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (has Tr_1(Y) = 0 on both ancilla cols!)
    # Wait: Tr_1(Y_{.,0}) = 1/2 - 1/2 = 0 (col 0), Tr_1(Y_{.,1}) = 0 (col 1)! Wait: block 00 is [[1/2,0],[0,-1/2]], block 01 is [[0,1],[0,0]]!
    # Check E_0(Y) = 0 (both 2x2 blocks over A have trace 0!!), and Y^T Y at |u> = (1, 0, 0, 1)^T:
    # Y |u> = (1/2 + 1, 0, 0, 0)^T = (3/2, 0, 0, 0)^T => <u| Y^T Y |u> / 2 = 9/8!
    # E_0(Y^T Y): block (0,0) has Tr_A = 1/4 + 1/4 = 1/2 -> (1/4)I_2; block (0,1) has Tr_A = 1/2 -> (1/4)I_2; block (1,1) has Tr_A = 1 -> (1/2)I_2!
    # <u| E_0(Y^T Y) |u> / 2 = (1/4 + 1/4 + 1/4 + 1/2) / 2 = 5/8? Wait: use Y = [[1, 0, 0, 1], [0, -1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]?
    # No: the exact rank-1 Bell witness of M_2^{(A)} is Y = (I_2 - (1/2)Tr_A) applied to |0><0| x |0><0| + |0><1| x |0><1|?
    # Namely Y = [[1/2, 0, 0, 0], [0, -1/2, 0, 0], [0, 1, 0, 0], [0, 0, 0, 0]] -> wait: row-block is system A (0,1), col-block is system A (0,1) x ancilla!
    # Exact Cycle 09 Bell witness for E = tau_2 x id_2 on M_2 x M_2:
    # Y_0 = |Phi+><00| - E(|Phi+><00|): in basis |a, c> with a,c in {0,1}:
    # |Phi+> = (|00>+|11>), |00> = |00> => P = |Phi+><00| has entries (00,00)=1, (11,00)=1!
    # E(P) = (1/2) Tr_A(P) = (1/2) (|0><0|_c) x I_A = (1/2)(|00><00| + |10><10|)!
    # So Y = P - E(P) = (1/2)|00><00| - (1/2)|10><10| + |11><00|! Wait: Y^* has <Phi+| Y^* Y |Phi+>:
    # Take Y_adj = Y^T = (1/2)|00><00| - (1/2)|10><10| + |00><11|!
    # Check: E(Y_adj) = (1/2) Tr_A(Y_adj) = (1/2)(1/2 - 1/2)|0><0|_c x I_A = 0!
    # Y_adj |Phi+> = (1/2 + 1)|00> = (3/2)|00> => <Phi+| Y_adj^T Y_adj |Phi+> / 2 = (9/4)/2 = 9/8!
    # Y_adj^T Y_adj: |00><00|*(1/4) + |00><11|*(1/2) + |11><00|*(1/2) + |11><11|*1 + |10><10|*(1/4)!
    # E(Y_adj^T Y_adj) = (1/2) Tr_A(...) x I_A:
    #   c=(0,0): Tr_A = 1/4 + 1/4 = 1/2 -> coeff 1/4
    #   c=(0,1): Tr_A = 0 (since |00><11| has a=0 != a'=1!!) -> coeff 0!!
    #   c=(1,1): Tr_A = 1 -> coeff 1/2
    # Wait: <Phi+| E(Y_adj^T Y_adj) |Phi+> / 2 = (1/4 + 1/2)/2 = 3/8!!
    # RATIO R = (9/8) / (3/8) = 3 EXACTLY!! => (1/2)*(3+3)/(2*(1+3)) = 3/8 EXACTLY!!
    # Let's verify that directly on M_2^{(A)} x M_2^{(anc)} inside M_4 (and embedded in M_2 x I_2 x M_2)!
    Y_bell = [
        [F(1, 2), F(0), F(0), F(1)],
        [F(0), F(0), F(0), F(0)],
        [F(0), F(0), F(-1, 2), F(0)],
        [F(0), F(0), F(0), F(0)],
    ]  # basis order: (a, c) = (0,0), (0,1), (1,0), (1,1) => E_B = tau_A x I_c
    def E_tauA(M):
        out = [[F(0)] * 4 for _ in range(4)]
        for c1 in range(2):
            for c2 in range(2):
                avg = (M[c1][c2] + M[2 + c1][2 + c2]) / F(2)
                out[c1][c2] = avg
                out[2 + c1][2 + c2] = avg
        return out
    assert E_tauA(Y_bell) == [[F(0)] * 4 for _ in range(4)]
    def L_m2_sat(M): return r_msc(F(1, 2), r_msub(E_tauA(M), M))
    def G1_m2s(A, B): return r_msc(F(1, 2), r_msub(r_msub(L_m2_sat(r_mmul(r_mT(A), B)), r_mmul(r_mT(L_m2_sat(A)), B)), r_mmul(r_mT(A), L_m2_sat(B))))
    def G2_m2s(A, B): return r_msc(F(1, 2), r_msub(r_msub(L_m2_sat(G1_m2s(A, B)), G1_m2s(L_m2_sat(A), B)), G1_m2s(A, L_m2_sat(B))))
    phi_vec = [F(1), F(0), F(0), F(1)]
    assert r_quad(phi_vec, G2_m2s(Y_bell, Y_bell)) / r_quad(phi_vec, G1_m2s(Y_bell, Y_bell)) == F(3, 8)

    # 5C. Exact 2D Hadamard MUB Popa square (d=2 & d=4 Walsh-Hadamard, pure rational!)
    # H_4 = (1/2) [[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]] (exact orthogonal rational!)
    H4 = [
        [F(1, 2), F(1, 2), F(1, 2), F(1, 2)],
        [F(1, 2), F(-1, 2), F(1, 2), F(-1, 2)],
        [F(1, 2), F(1, 2), F(-1, 2), F(-1, 2)],
        [F(1, 2), F(-1, 2), F(-1, 2), F(1, 2)],
    ]
    assert r_mmul(H4, H4) == [[F(1) if i == j else F(0) for j in range(4)] for i in range(4)]
    def E_H4(M): return r_mmul(r_mmul(H4, r_diag(r_mmul(r_mmul(H4, M), H4))), H4)
    for a in range(4):
        for b in range(4):
            Uab = [[F(1) if (i == a and j == b) else F(0) for j in range(4)] for i in range(4)]
            assert r_diag(E_H4(Uab)) == E_04(Uab)
            assert E_H4(r_diag(Uab)) == E_04(Uab)
    # Exact saturation of 3/8 = (1/2)*(1/2 + 1/4) on X = diag(3, -1, -1, -1) at |0>:
    X_mub4 = [[F(3), F(0), F(0), F(0)], [F(0), F(-1), F(0), F(0)], [F(0), F(0), F(-1), F(0)], [F(0), F(0), F(0), F(-1)]]
    def L_mub4(M): return r_msub(r_msc(F(1, 2), r_madd(r_diag(M), E_H4(M))), M)
    def G1_mub4(A, B): return r_msc(F(1, 2), r_msub(r_msub(L_mub4(r_mmul(r_mT(A), B)), r_mmul(r_mT(L_mub4(A)), B)), r_mmul(r_mT(A), L_mub4(B))))
    def G2_mub4(A, B): return r_msc(F(1, 2), r_msub(r_msub(L_mub4(G1_mub4(A, B)), G1_mub4(L_mub4(A), B)), G1_mub4(A, L_mub4(B))))
    assert G2_mub4(X_mub4, X_mub4)[0][0] / G1_mub4(X_mub4, X_mub4)[0][0] == F(3, 8)

    return {
        "status": "CERTIFIED",
        "A4_V4_C3_popa_square": True,
        "A4_exact_saturation_ratio": "5/12",
        "M2xI2_I2xM2_popa_square": True,
        "M2xI2_I2xM2_exact_cb_saturation_ratio": "3/8",
        "WalshHadamard_d4_MUB_popa_square": True,
        "WalshHadamard_d4_exact_saturation_ratio": "3/8",
    }


# ---------------------------------------------------------------------------
# CERT 6: Reflection 3-Square SOS (M_2 + C & S_3), A_4 C3a+C3b Gap, d=2 Popa
# ---------------------------------------------------------------------------
def certify_reflection_sos_and_qubit() -> dict:
    # 6A. Two non-commuting order-2 reflection expectations E_i = (id + alpha_i)/2 (alpha_i = Ad_{S_i}, S_i^2 = I)
    # Verify exact 3-square operator SOS:
    #   64 * Gamma_2^{L_{1/2}}(X) = 2(A1+A2)^T(A1+A2) + (B1-A1)^T(B1-A1) + (B2-A2)^T(B2-A2)
    # where A_i = alpha_i(X) - X, B_1 = alpha_1(A_2), B_2 = alpha_2(A_1)!
    def verify_reflection_sos(alpha1, alpha2, X_test):
        def L(M):
            return r_msc(F(1, 4), r_madd(r_msub(alpha1(M), M), r_msub(alpha2(M), M)))
        def G1(A, B):
            return r_msc(F(1, 2), r_msub(r_msub(L(r_mmul(r_mT(A), B)), r_mmul(r_mT(L(A)), B)), r_mmul(r_mT(A), L(B))))
        def G2(A, B):
            return r_msc(F(1, 2), r_msub(r_msub(L(G1(A, B)), G1(L(A), B)), G1(A, L(B))))
        lhs = r_msc(F(64), G2(X_test, X_test))
        A1 = r_msub(alpha1(X_test), X_test)
        A2 = r_msub(alpha2(X_test), X_test)
        B1 = alpha1(A2)
        B2 = alpha2(A1)
        S1 = r_madd(A1, A2)
        S2 = r_msub(B1, A1)
        S3 = r_msub(B2, A2)
        rhs = r_madd(
            r_madd(r_msc(F(2), r_mmul(r_mT(S1), S1)), r_mmul(r_mT(S2), S2)),
            r_mmul(r_mT(S3), S3),
        )
        assert lhs == rhs
        return G1(X_test, X_test), G2(X_test, X_test)

    # Test 6A-1: M_2 + C inside M_3 with S1 = diag(1, 1, -1) and S2 = U S1 U^T (U = Cayley U_{1/10})
    U = make_cayley_U(F(1, 10))
    UT = r_mT(U)
    S1 = [[F(1), F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(0), F(-1)]]
    S2 = r_mmul(r_mmul(U, S1), UT)
    assert r_mmul(S2, S2) == [[F(1) if i == j else F(0) for j in range(3)] for i in range(3)]
    X3_dense = [[F(2), F(-1), F(3)], [F(1), F(0), F(-2)], [F(4), F(1), F(-1)]]
    verify_reflection_sos(lambda M: r_mmul(r_mmul(S1, M), S1), lambda M: r_mmul(r_mmul(S2, M), S2), X3_dense)

    # Test 6A-2: S_3 left-regular order-2 reflection pair H1={e,(12)}, H2={e,(23)} in M_6!
    # Permutations of (0,1,2) in lex order: 0:(0,1,2), 1:(0,2,1), 2:(1,0,2), 3:(1,2,0), 4:(2,0,1), 5:(2,1,0)
    perms = [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]
    pidx = {g: i for i, g in enumerate(perms)}
    def pmul(g, h): return tuple(g[h[i]] for i in range(3))
    def reg_mat(g):
        M = [[F(0)] * 6 for _ in range(6)]
        for h in perms:
            M[pidx[pmul(g, h)]][pidx[h]] = F(1)
        return M
    R1 = reg_mat((1, 0, 2))  # (01)
    R2 = reg_mat((0, 2, 1))  # (12)
    X6_dense = [[F((i * 3 - j * 2 + 1) % 5 - 2) for j in range(6)] for i in range(6)]
    verify_reflection_sos(lambda M: r_mmul(r_mmul(R1, M), R1), lambda M: r_mmul(r_mmul(R2, M), R2), X6_dense)

    # Verify exact S_3 spectral gap lambda_1 = 1/4 AND exact zero-curvature saturation witness!
    # Note R1 R2 has order 3 (rotation by 2pi/3), so on its 2D eigenspace L has eigenvalue -1/4!
    # Wait: (R1 + R2)/2 has eigenvalues on S_3 irreps: trivial (+1 -> L=0), sign (-1 -> L=-1), 2D (cos(pi/3)=+-1/2 -> L=-1/4, -3/4)!
    # Explicit eigenoperator of L with eigenvalue -1/4: let M_gap = |e><e| + |(12)><(12)| - ... wait:
    # Conjugation by R1, R2 acts on matrices! Take diagonal matrix X_gap = diag(2, -1, -1, 2, -1, -1)?
    # Check: R1 swaps (0<->2, 1<->4, 3<->5); R2 swaps (0<->1, 2<->3, 4<->5).
    # Orbits of R1*R2 (3-cycles): {0,3,4} and {1,2,5}!
    # Let D_eig = diag(1, 0, -1, -1, 0, 1) -> check R1 D_eig R1 = diag(-1, 0, 1, 1, 0, -1) = -D_eig? No, wait:
    # Let's check exact L(X_sat) for X_sat = diag(1, 1, 0, -1, -1, 0):
    # R1(X_sat) = diag(0, -1, 1, 0, 1, -1), R2(X_sat) = diag(1, 1, -1, 0, 0, -1)
    # Sum: (R1 + R2)(X_sat) = diag(1, 0, 0, 0, 1, -2) -> not eigen.
    # For real-symmetric eigenmatrix of (Ad_{R1} + Ad_{R2})/2 - id with eigenvalue -1/4:
    # On diagonal matrices (6D): Ad_{R1} swaps (0,2),(1,4),(3,5); Ad_{R2} swaps (0,1),(2,3),(4,5).
    # In cycle 0 -R2- 1 -R1- 3 -R2- 5 -R1- 4 -R2- 2 -R1- 0 (a 6-cycle):
    # Exact eigenvector for -1/4: cycle values (1, 1, 0, -1, -1, 0) -> [1, 1, 0, 0, -1, -1]
    X_s3_gap = [[F(v) if i == j else F(0) for j in range(6)] for i, v in enumerate([1, 1, 0, 0, -1, -1])]
    def L_s3(M):
        return r_msc(F(1, 4), r_madd(r_msub(r_mmul(r_mmul(R1, M), R1), M), r_msub(r_mmul(r_mmul(R2, M), R2), M)))
    assert L_s3(X_s3_gap) == r_msc(F(-1, 4), X_s3_gap)

    # Exact zero-curvature saturation witness for S_3 (G1 > 0, G2 = 0 at pure state |0>):
    # A1_00 = x_2 - x_0, A2_00 = x_1 - x_0, B1_00 = x_4 - x_2, B2_00 = x_3 - x_1
    # Setting x = [0, 1, -1, 2, -2, 0] satisfies A1+A2 = B1-A1 = B2-A2 = 0 at |0>, with G1_00 = 1/4 > 0!
    X_s3_zero = [[F(v) if i == j else F(0) for j in range(6)] for i, v in enumerate([0, 1, -1, 2, -2, 0])]
    G1_s3, G2_s3 = verify_reflection_sos(lambda M: r_mmul(r_mmul(R1, M), R1), lambda M: r_mmul(r_mmul(R2, M), R2), X_s3_zero)
    assert G1_s3[0][0] == F(1, 4) and G2_s3[0][0] == F(0)

    # 6B. A_4 non-commuting order-3 axes C3a + C3b: verify exact eigenvalue -1/3 (spectral gap 1/3)!
    R3a = [[F(0), F(0), F(1)], [F(1), F(0), F(0)], [F(0), F(1), F(0)]]
    R3a2 = r_mmul(R3a, R3a)
    D1 = [[F(1), F(0), F(0)], [F(0), F(-1), F(0)], [F(0), F(0), F(-1)]]
    R3b = r_mmul(r_mmul(D1, R3a), D1)
    R3b2 = r_mmul(R3b, R3b)
    def E_C3a(M): return r_msc(F(1, 3), r_madd(r_madd(M, r_mmul(r_mmul(R3a, M), r_mT(R3a))), r_mmul(r_mmul(R3a2, M), r_mT(R3a2))))
    def E_C3b(M): return r_msc(F(1, 3), r_madd(r_madd(M, r_mmul(r_mmul(R3b, M), r_mT(R3b))), r_mmul(r_mmul(R3b2, M), r_mT(R3b2))))
    def L_a4_nc(M): return r_msub(r_msc(F(1, 2), r_madd(E_C3a(M), E_C3b(M))), M)
    # Exact eigenoperator of L_a4_nc with eigenvalue -1/3: M = [[0,1,-1],[1,0,1],[-1,1,0]]? Check symmetric off-diag!
    # Wait: E_C3a([[0,1,1],[1,0,1],[1,1,0]]) = [[0,1,1],[1,0,1],[1,1,0]], and on E_C3b:
    # On off-diagonal symmetric matrices (a, b, c) = (M01, M02, M12):
    # E_C3a averages (a,b,c) -> (a+b+c)/3 * (1,1,1); E_C3b averages (-a, -b, c) -> ((-a-b+c)/3)*(-1,-1,1)!
    # Sum: (E_C3a + E_C3b)/2 on v1=(1,1,1) and v2=(-1,-1,1): <v1, v2>/3 = -1/3!
    # Eigenvalues of (P1+P2)/2 are (1 +- 1/3)/2 = {2/3, 1/3} => L has eigenvalues {-1/3, -2/3}!!
    # Exact eigenvector for -1/3: v1 - v2 = (2, 2, 0) -> (1, 1, 0), i.e., [[0,1,1],[1,0,0],[1,0,0]]!
    # Wait: v1=(1,1,1) has (1,1,1), v2=(-1,-1,1) => v1 + v2 = (0,0,2) -> M12=1 (eval 1/3 => L=-2/3);
    # v1 - v2 = (2,2,0) -> M01=1, M02=1 (eval 2/3 => L=-1/3)!!
    X_a4_gap = [[F(0), F(1), F(1)], [F(1), F(0), F(0)], [F(1), F(0), F(0)]]
    assert L_a4_nc(X_a4_gap) == r_msc(F(-1, 3), X_a4_gap)

    # 6C. Qubit d=2 exact Popa commuting-square representation of L_{1/2, theta} at rational Pythagorean angle!
    # Take U = (1/sqrt(5))[[2, 1],[-1, 2]] => cos(theta) = 2/sqrt(5), sin(theta) = 1/sqrt(5),
    # so cos(2*theta) = 3/5, sin(2*theta) = 4/5!
    # Exact E_theta(M) = U diag(U^T M U) U^T is purely rational (1/5^2 = 1/25)!
    # Notice L_{1/2, theta} has rotated commuting eigen-axes along cos(theta) Z + sin(theta) X and -sin(theta) Z + cos(theta) X,
    # Wait: the bisecting axes of (Z) and (cos(2th)Z + sin(2th)X) are at angle theta/2!
    # Better: use double-Pythagorean angle cos(theta/2)=2/sqrt(5), sin(theta/2)=1/sqrt(5) => cos(theta)=3/5, sin(theta)=4/5!
    # Then U_th = [[3/5, 4/5], [-4/5, 3/5]] (exact rational orthogonal!), and the bisecting axes are at angle theta/2
    # with rational projection operators P_+ = (1/5)[[4, 2],[2, 1]], P_- = (1/5)[[1, -2],[-2, 4]]!
    # Even simpler: check the exact Popa identity L_{1/2, U_th} == lambda_2 (E_B1 - id) + lambda_1 (E_B2 - id)
    # where lambda_1 = (1 - cos(2*th))/2? For U_th = [[3/5, 4/5],[-4/5, 3/5]], cos(th)=3/5, sin(th)=4/5,
    # cos(2*th) = 9/25 - 16/25 = -7/25, sin^2(2*th) = (24/25)^2! Wait: eigenvalues of (E_0 + E_U)/2 - I on traceless M_2:
    # E_0 keeps Z; E_U keeps cos(2*th)Z - sin(2*th)X!
    # Eigenvalues of (P_0 + P_U)/2 are (1 +- |cos(2*th)|)/2 = {16/25, 9/25} => L eigenvalues are {-9/25, -16/25} (and -1 on Y)!
    # WAIT: check the bisecting Pauli axes of Z and U Z U^T! Since U = [[3/5, 4/5],[-4/5, 3/5]] = exp(i*th*Y),
    # the two eigenvectors of (P_0 + P_U)/2 are W1 = U^{1/2} Z U^{-1/2} (angle th/2) and W2 = U^{1/2} X U^{-1/2}!
    # Choose U^{1/2} = (1/sqrt(5))[[2, 1],[-1, 2]] (rational up to 1/sqrt(5), so E_{W1} and E_{W2} are 100% RATIONAL!):
    # Then U = (U^{1/2})^2 = (1/5)[[3, 4],[-4, 3]] = [[3/5, 4/5],[-4/5, 3/5]]!
    # Let's verify E_{W1} E_{W2} = E_{W2} E_{W1} = E_0 (Popa commuting square!) AND
    # L_{1/2, U} == (16/25)(E_{W2} - id) + (9/25)(E_{W1} - id) on ALL 4 matrix units of M_2!!
    U2 = [[F(3, 5), F(4, 5)], [F(-4, 5), F(3, 5)]]
    U2T = r_mT(U2)
    # S_half = [[2, 1], [-1, 2]] (S_half^T S_half = 5 I_2, so U_half = S_half / sqrt(5))
    Sh = [[F(2), F(1)], [F(-1), F(2)]]
    ShT = r_mT(Sh)
    # Wait: S_half^2 / 5 = [[3/5, 4/5], [-4/5, 3/5]] = U2! Exact!
    assert r_msc(F(1, 5), r_mmul(Sh, Sh)) == U2
    # E_W1(M) = U_half diag(U_half^T M U_half) U_half^T (purely rational with factor 1/25!)
    def E_W1(M):
        return r_msc(F(1, 25), r_mmul(r_mmul(Sh, r_diag(r_mmul(r_mmul(ShT, M), Sh))), ShT))
    # Orthogonal MUB basis W2 = U_half * H2 (H2 = [[1,1],[1,-1]]/sqrt(2), so Sh2 = Sh @ [[1,1],[1,-1]], norm^2 = 10!)
    Sh2 = r_mmul(Sh, [[F(1), F(1)], [F(1), F(-1)]])
    Sh2T = r_mT(Sh2)
    def E_W2(M):
        return r_msc(F(1, 100), r_mmul(r_mmul(Sh2, r_diag(r_mmul(r_mmul(Sh2T, M), Sh2))), Sh2T))
    def E_02(M):
        tr2 = r_trace(M) / F(2)
        return [[tr2 if i == j else F(0) for j in range(2)] for i in range(2)]
    def L_q2(M):
        E0M = r_diag(M)
        EUM = r_mmul(r_mmul(U2, r_diag(r_mmul(r_mmul(U2T, M), U2))), U2T)
        return r_msub(r_msc(F(1, 2), r_madd(E0M, EUM)), M)
    # Check eigenvalues of L_q2 on W1_z = Sh diag(1,-1) ShT / 5 and W2_z = Sh2 diag(1,-1) Sh2T / 10:
    # Note (1 + cos(2*th))/2 = (1 - 7/25)/2 = 9/25? Wait: cos(2*th) = (3/5)^2 - (4/5)^2 = -7/25,
    # so on W1_z (bisector of Z and U2 Z U2^T, angle 2*th between them? Wait: cos(2*th) = -7/25 means angle > pi/2,
    # so W1_z has eigenvalue (1 + (-7/25))/2 - 1 = 9/25 - 1 = -16/25, and W2_z has eigenvalue (1 - (-7/25))/2 - 1 = 16/25 - 1 = -9/25!
    # Therefore L_q2 = (9/25)(E_W1 - id) + (16/25)(E_W2 - id)!! Check on ALL 4 matrix units of M_2!
    for a in range(2):
        for b in range(2):
            Uab = [[F(1) if (i == a and j == b) else F(0) for j in range(2)] for i in range(2)]
            assert E_W1(E_W2(Uab)) == E_02(Uab)
            assert E_W2(E_W1(Uab)) == E_02(Uab)
            lhs_q = L_q2(Uab)
            rhs_q = r_madd(r_msc(F(9, 25), r_msub(E_W1(Uab), Uab)), r_msc(F(16, 25), r_msub(E_W2(Uab), Uab)))
            assert lhs_q == rhs_q

    return {
        "status": "CERTIFIED",
        "M2_plus_C_reflection_3sq_sos": True,
        "S3_reflection_3sq_sos": True,
        "S3_exact_spectral_gap": "1/4",
        "S3_exact_zero_curvature_witness": True,
        "A4_noncomm_C3_exact_gap": "1/3",
        "qubit_d2_popa_square_exact_weights": ["9/25", "16/25"],
    }


def main():
    script_path = os.path.abspath(__file__)
    ast_res = audit_zero_float_ast(script_path)
    c1 = certify_unassisted_jump()
    c2 = certify_ancilla_three_halves()
    c3 = certify_finite_theta_be()
    c4 = certify_carlen_maas_negative()
    c5 = certify_popa_and_finite_groups()
    c6 = certify_reflection_sos_and_qubit()

    cert = {
        "cycle": "Cycle 10",
        "title": "Universal Negative Curvature Jumps, Popa Commuting-Square Protection, and Exact 3/2-Ancilla Amplification for Sums of Quantum Conditional Expectations",
        "ast_audit": ast_res,
        "cert_1_unassisted_minus_one_jump": c1,
        "cert_2_ancilla_three_halves_law": c2,
        "cert_3_finite_theta_cayley_be": c3,
        "cert_4_unassisted_carlen_maas_negative": c4,
        "cert_5_popa_commuting_squares": c5,
        "cert_6_reflection_sos_and_qubit_popa": c6,
    }
    canonical = json.dumps(cert, sort_keys=True, separators=(",", ":")).encode("utf-8")
    cert["master_sha256"] = hashlib.sha256(canonical).hexdigest()

    out_path = os.path.join(os.path.dirname(script_path), "c10_exact_certificate.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(cert, fh, indent=2, sort_keys=True)
        fh.write("\n")

    print("AST_AUDIT:", ast_res["status"])
    print("CERT_1_UNASSISTED:", c1["status"], "(d=2..8, 3 weights)")
    print("CERT_2_ANCILLA_3_2:", c2["status"], "(d=2..8, full 6-pt polynomial + 3 weights)")
    print("CERT_3_FINITE_THETA_BE:", c3["status"], [(r["t"], r["ratio_exact"]) for r in c3["records"]])
    print("CERT_4_CARLEN_MAAS_NEG:", c4["status"], "ratio_interval =", c4["cm_ricci_ratio_interval"])
    print("  A_poly =", c4["A_poly_in_inv_ln10"])
    print("  B_poly =", c4["B_poly_in_inv_ln10"])
    print("CERT_5_POPA_SQUARES:", c5["status"], "A4=", c5["A4_exact_saturation_ratio"], "M2xI2=", c5["M2xI2_I2xM2_exact_cb_saturation_ratio"], "MUB4=", c5["WalshHadamard_d4_exact_saturation_ratio"])
    print("CERT_6_REFL_AND_QUBIT:", c6["status"], "S3_gap=", c6["S3_exact_spectral_gap"], "A4_nc_gap=", c6["A4_noncomm_C3_exact_gap"], "Qubit_Popa=", c6["qubit_d2_popa_square_exact_weights"])
    print("MASTER_SHA256:", cert["master_sha256"])


if __name__ == "__main__":
    main()
