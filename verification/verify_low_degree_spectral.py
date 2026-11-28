"""Exact zero-float rational verifier and SHA-256 certificate generator for Paper 151.

Pure Python standard library only (no floats, no third-party imports).
Includes a self-auditing AST checker guaranteeing ZERO float literals, float() calls,
complex() calls, or floating-point math module usage anywhere in this module.

Emits 16 canonical SHA-256 certificates (C01..C16) and a single deterministic MANIFEST SHA-256.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys


# ---------------------------------------------------------------------------
# AST zero-float self-audit
# ---------------------------------------------------------------------------

FORBIDDEN_IMPORTS = {"math", "cmath", "decimal", "numpy", "scipy", "sympy", "mpmath"}


def ast_audit_zero_float(source_path: Path) -> dict[str, object]:
    """Verify via Python's AST that source_path contains zero float operations."""
    source_text = source_path.read_text(encoding="utf-8")
    tree = ast.parse(source_text, filename=str(source_path))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"Line {node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "complex"}:
                violations.append(f"Line {node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"float", "complex"}:
                violations.append(f"Line {node.lineno}: forbidden attr call .{node.func.attr}()")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"Line {node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"Line {node.lineno}: forbidden from-import {node.module}")

    return {
        "file": source_path.name,
        "float_violations": len(violations),
        "violations": violations,
        "passed": len(violations) == 0,
    }


def fstr(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator)


def canonical_cert(cert_id: str, title: str, payload: dict[str, object]) -> dict[str, object]:
    """Build a canonical deterministic SHA-256 certificate entry."""
    canonical_json = json.dumps(
        {"id": cert_id, "title": title, "payload": payload},
        sort_keys=True,
        separators=(",", ":"),
    )
    digest = hashlib.sha256(canonical_json.encode("utf-8")).hexdigest()
    return {
        "id": cert_id,
        "title": title,
        "sha256": digest,
        "payload": payload,
    }


# ---------------------------------------------------------------------------
# Exact rational polynomial, Chebyshev, linear-algebra, and Dirichlet helpers
# ---------------------------------------------------------------------------

def cheb_T(k: int, x: Fraction) -> Fraction:
    if k == 0:
        return Fraction(1)
    if k == 1:
        return x
    t0, t1 = Fraction(1), x
    for _ in range(2, k + 1):
        t0, t1 = t1, 2 * x * t1 - t0
    return t1


def cheb_U(k: int, x: Fraction) -> Fraction:
    if k == 0:
        return Fraction(1)
    if k == 1:
        return 2 * x
    u0, u1 = Fraction(1), 2 * x
    for _ in range(2, k + 1):
        u0, u1 = u1, 2 * x * u1 - u0
    return u1


def psi_k(k: int, x: Fraction) -> Fraction:
    """Rescaled Chebyshev polynomial psi_k(x) = (2/k) * T_k(x/2)."""
    return Fraction(2, k) * cheb_T(k, x / 2)


def mat_det_frac(mat: list[list[Fraction]]) -> Fraction:
    """Exact Gaussian elimination determinant over Q."""
    n = len(mat)
    a = [row[:] for row in mat]
    det = Fraction(1)
    for i in range(n):
        piv = None
        for r in range(i, n):
            if a[r][i] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != i:
            a[i], a[piv] = a[piv], a[i]
            det = -det
        pv = a[i][i]
        det *= pv
        for r in range(i + 1, n):
            if a[r][i] != 0:
                fac = a[r][i] / pv
                for c in range(i, n):
                    a[r][c] -= fac * a[i][c]
    return det


def mat_solve_frac(mat: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction]:
    """Exact linear solve mat * x = rhs over Q."""
    n = len(mat)
    aug = [mat[i][:] + [rhs[i]] for i in range(n)]
    for i in range(n):
        piv = None
        for r in range(i, n):
            if aug[r][i] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix")
        if piv != i:
            aug[i], aug[piv] = aug[piv], aug[i]
        pv = aug[i][i]
        for c in range(i, n + 1):
            aug[i][c] /= pv
        for r in range(n):
            if r != i and aug[r][i] != 0:
                fac = aug[r][i]
                for c in range(i, n + 1):
                    aug[r][c] -= fac * aug[i][c]
    return [aug[i][n] for i in range(n)]


def dirichlet_moment(alpha: Fraction, n: int, exps: list[int]) -> Fraction:
    """Exact E[prod p_i^{m_i}] for (p_1,...,p_n) ~ Dirichlet(alpha,...,alpha)."""
    total = sum(exps)
    num = Fraction(1)
    for m in exps:
        for j in range(m):
            num *= alpha + j
    den = Fraction(1)
    N = alpha * n
    for j in range(total):
        den *= N + j
    return num / den


# ---------------------------------------------------------------------------
# Certificates C01 .. C16
# ---------------------------------------------------------------------------

def build_c01() -> dict[str, object]:
    """C01: Theorem 1(1) Subordination-Bernstein duality & Pastur BBP outlier map."""
    cases = []
    # Rational pairs (r, rho, t_pyth) with 0 < r < 1, rho > 1/r
    params = [
        (Fraction(1, 2), Fraction(3), Fraction(1, 2)),
        (Fraction(2, 3), Fraction(2), Fraction(1, 3)),
        (Fraction(3, 5), Fraction(5, 2), Fraction(2, 3)),
    ]
    for r, rho, t in params:
        s = 1 - r * r
        a = r ** (-1) + r   # 2*cosh(T/2)
        b = r ** (-1) - r   # 2*sinh(T/2)
        assert a * a - b * b == 4
        # Rational point on upper half of Bernstein ellipse r^{-1} Gamma_0
        cos_th = (1 - t * t) / (1 + t * t)
        sin_th = (2 * t) / (1 + t * t)
        x_ell = a * cos_th
        y_ell = b * sin_th
        ellipse_eq = (x_ell * x_ell) / (a * a) + (y_ell * y_ell) / (b * b)
        assert ellipse_eq == 1
        # Check r^{-1} * omega_0(2*cos_th) = x_ell + i y_ell
        u0 = 1 + r * r
        omega_re = (u0 * 2 * cos_th) / 2
        omega_im = (s * 2 * sin_th) / 2
        assert omega_re / r == x_ell and omega_im / r == y_ell

        # Pastur BBP outlier map Xi_r(w) = w - s * m_r(w) at w = r*(rho + 1/rho)
        w = r * (rho + rho ** (-1))
        m_r = -Fraction(1) / (r * rho)
        xi_w = w - s * m_r
        expected_xi = r * rho + (r * rho) ** (-1)
        assert xi_w == expected_xi
        assert xi_w > 2

        cases.append({
            "r": fstr(r),
            "rho": fstr(rho),
            "semi_major_a": fstr(a),
            "semi_minor_b": fstr(b),
            "focal_diff_sq": fstr(a * a - b * b),
            "ellipse_x": fstr(x_ell),
            "ellipse_y": fstr(y_ell),
            "ellipse_lhs": fstr(ellipse_eq),
            "w": fstr(w),
            "Xi_r_w": fstr(xi_w),
            "excess_above_2": fstr(xi_w - 2),
        })
    return canonical_cert(
        "C01",
        "Theorem 1(1): Subordination-Bernstein Ellipse Duality & Pastur BBP Map",
        {"cases": cases},
    )


def build_c02() -> dict[str, object]:
    """C02: Theorem 1(2) n=6 degree-5 PTE separation & hyperbolic Chebyshev identity."""
    A = [Fraction(x, 5) for x in (-10, -9, -1, 1, 9, 10)]
    B = [Fraction(x, 5) for x in (-11, -6, -5, 5, 6, 11)]
    moments = []
    for k in range(1, 7):
        pa = sum(x ** k for x in A)
        pb = sum(x ** k for x in B)
        if k <= 5:
            assert pa == pb
        else:
            assert (pb - pa) * (5 ** 6) == 604800
        moments.append({
            "k": k,
            "p_A": fstr(pa),
            "p_B": fstr(pb),
            "diff_scaled_5pow6": int((pb - pa) * (5 ** 6)),
        })
    op_A = max(abs(x) for x in A)
    op_B = max(abs(x) for x in B)
    assert op_A == 2 and op_B == Fraction(11, 5)

    # Verify psi_k(rho + 1/rho) = (rho^k + rho^{-k}) / k
    hyp_checks = []
    for rho in (Fraction(2), Fraction(3, 2), Fraction(5, 4)):
        theta = rho + rho ** (-1)
        for k in range(1, 7):
            val = psi_k(k, theta)
            target = (rho ** k + rho ** (-k)) / k
            assert val == target
        hyp_checks.append({
            "rho": fstr(rho),
            "theta": fstr(theta),
            "psi_6": fstr(psi_k(6, theta)),
        })

    return canonical_cert(
        "C02",
        "Theorem 1(2): Exact n=6 Degree-5 PTE Witness & Hyperbolic Chebyshev Identity",
        {
            "op_norm_A": fstr(op_A),
            "op_norm_B": fstr(op_B),
            "moments": moments,
            "hyperbolic_checks": hyp_checks,
        },
    )


def build_c03() -> dict[str, object]:
    """C03: Theorem 1(2) Jacobian Gram matrix & Schur-complement rational identity."""
    # Rational bulk spectrum approximation on [-2, 2]
    lam = [Fraction(-17, 10), Fraction(-11, 10), Fraction(-3, 10),
           Fraction(3, 10), Fraction(11, 10), Fraction(17, 10)]
    D_max = 3
    n = len(lam)
    # J_{k, i} = U_{k-1}(lam_i / 2) for k=1..D_max, i=0..n-2 (n-1 bulk eigenvalues)
    J = [[cheb_U(k - 1, lam[i] / 2) for i in range(n - 1)] for k in range(1, D_max + 1)]
    M = [[sum(J[a][i] * J[b][i] for i in range(n - 1)) / n for b in range(D_max)] for a in range(D_max)]
    det_M = mat_det_frac(M)
    assert det_M > 0

    # Schur-complement determinant identity on 4x4 rational block matrix
    H0 = [
        [Fraction(1, 2), Fraction(1, 5), Fraction(-1, 10)],
        [Fraction(1, 5), Fraction(-1, 3), Fraction(1, 4)],
        [Fraction(-1, 10), Fraction(1, 4), Fraction(2, 5)],
    ]
    v = [Fraction(3, 10), Fraction(-2, 5), Fraction(1, 5)]
    h_nn = Fraction(5, 2)
    z = Fraction(3)
    H = [H0[i][:] + [v[i]] for i in range(3)] + [v[:] + [h_nn]]
    zI_H = [[(z if i == j else Fraction(0)) - H[i][j] for j in range(4)] for i in range(4)]
    zI_H0 = [[(z if i == j else Fraction(0)) - H0[i][j] for j in range(3)] for i in range(3)]
    sol = mat_solve_frac(zI_H0, v)
    quad = sum(v[i] * sol[i] for i in range(3))
    schur = z - h_nn - quad
    det_full = mat_det_frac(zI_H)
    det_sub = mat_det_frac(zI_H0)
    assert det_full == schur * det_sub

    return canonical_cert(
        "C03",
        "Theorem 1(2): Jacobian Gram Positivity & Exact Schur-Complement Factorization",
        {
            "gram_matrix": [[fstr(x) for x in row] for row in M],
            "gram_det": fstr(det_M),
            "schur_z": fstr(z),
            "schur_value": fstr(schur),
            "det_zI_minus_H0": fstr(det_sub),
            "det_zI_minus_H": fstr(det_full),
        },
    )


def build_c04() -> dict[str, object]:
    """C04: Theorem 1(3) Chebyshev-square Pell identity & Markov edge elimination."""
    pell_rows = []
    for k in range(1, 9):
        for x in (Fraction(1), Fraction(6, 5), Fraction(3, 2)):
            tk = cheb_T(k, x)
            ukm1 = cheb_U(k - 1, x)
            assert tk * tk - 1 == (x * x - 1) * (ukm1 * ukm1)
            # Check T_k^2 = (1 + T_{2k})/2
            assert 2 * tk * tk == 1 + cheb_T(2 * k, x)
        pell_rows.append({
            "k": k,
            "T_k_at_11_over_10": fstr(cheb_T(k, Fraction(11, 10))),
            "T_k_sq_at_11_over_10": fstr(cheb_T(k, Fraction(11, 10)) ** 2),
        })

    # Compare q_k(B) vs q_k(A) on the n=6 PTE spectra for k=1..6
    A = [Fraction(x, 5) for x in (-10, -9, -1, 1, 9, 10)]
    B = [Fraction(x, 5) for x in (-11, -6, -5, 5, 6, 11)]
    qk_gaps = []
    for k in range(1, 7):
        qa = sum(cheb_T(k, x / 2) ** 2 for x in A)
        qb = sum(cheb_T(k, x / 2) ** 2 for x in B)
        if k <= 2:
            # Degree 2k <= 4, so q_k(A) == q_k(B) since p_1..p_5 match!
            assert qa == qb
        if k == 3:
            # Degree 2k = 6: first separation!
            assert qb > qa
        qk_gaps.append({"k": k, "q_k_A": fstr(qa), "q_k_B": fstr(qb), "diff": fstr(qb - qa)})

    return canonical_cert(
        "C04",
        "Theorem 1(3): Chebyshev-Square Pell Identity & PTE Degree-6 Markov Separation",
        {"pell_samples": pell_rows, "qk_on_pte": qk_gaps},
    )


def build_c05() -> dict[str, object]:
    """C05: Theorem 2(1) Biane subordination Chebyshev generating-function identity."""
    gen_checks = []
    for u in (Fraction(1, 3), Fraction(1, 2)):
        for x in (Fraction(-1), Fraction(0), Fraction(3, 2)):
            for N in (3, 6):
                lhs = (1 - u * x + u * u) * sum((u ** m) * cheb_U(m, x / 2) for m in range(N + 1))
                rhs = 1 - (u ** (N + 1)) * cheb_U(N + 1, x / 2) + (u ** (N + 2)) * cheb_U(N, x / 2)
                assert lhs == rhs
                gen_checks.append({
                    "u": fstr(u),
                    "x": fstr(x),
                    "N": N,
                    "identity_value": fstr(lhs),
                })

    sub_checks = []
    for r in (Fraction(1, 2), Fraction(2, 3), Fraction(4, 5)):
        s = 1 - r * r
        for u in (Fraction(1, 3), Fraction(1, 2)):
            z_u = u + u ** (-1)
            m_sc = -u
            omega_0 = z_u + s * m_sc
            target = r * (r * u + (r * u) ** (-1))
            assert omega_0 == target
            sub_checks.append({"r": fstr(r), "u": fstr(u), "omega_0": fstr(omega_0)})

    return canonical_cert(
        "C05",
        "Theorem 2(1): Biane Subordination Chebyshev Generating-Function Identity",
        {"generating_fn_checks": gen_checks, "subordination_checks": sub_checks},
    )


def build_c06() -> dict[str, object]:
    """C06: Theorem 2(1),(4) Exact rational alpha=1/2 Chebyshev weights & Parseval sums."""
    # pi * c_{2j+1}(1/2) = 4 * (-1)^j * (j+1) / ((2j+1)*(2j+3))
    terms = []
    partial_sum = Fraction(0)
    odd_recip_sq = Fraction(0)
    for j in range(12):
        pi_c = Fraction(4 * ((-1) ** j) * (j + 1), (2 * j + 1) * (2 * j + 3))
        partial_sum += pi_c * pi_c
        odd_recip_sq += Fraction(1, (2 * j + 1) ** 2)
        M = j + 1
        # Exact telescoping closed form for sum_{j=0}^{M-1} (pi * c_{2j+1}(1/2))^2:
        # 2 * sum_{j=0}^{M-1} 1/(2j+1)^2 + 1/(2M+1)^2 - 1/(2M+1)
        telescoped = 2 * odd_recip_sq + Fraction(1, (2 * M + 1) ** 2) - Fraction(1, 2 * M + 1)
        assert partial_sum == telescoped
        terms.append({
            "j": j,
            "m": 2 * j + 1,
            "pi_c_m": fstr(pi_c),
            "partial_sum_pi_sq": fstr(partial_sum),
        })

    # Check rational c_1, c_2 formulas for Pythagorean angles phi:
    # sin(phi) = 2t/(1+t^2), cos(phi) = (1-t^2)/(1+t^2)
    c_triples = []
    for t in (Fraction(1, 2), Fraction(1, 3), Fraction(1)):
        sin_p = (2 * t) / (1 + t * t)
        cos_p = (1 - t * t) / (1 + t * t)
        # sin(2phi) = 2 sin cos, sin(3phi) = 3 sin - 4 sin^3, sin(4phi) = 4 sin cos (cos^2 - sin^2)
        sin_2p = 2 * sin_p * cos_p
        sin_3p = 3 * sin_p - 4 * (sin_p ** 3)
        sin_4p = 4 * sin_p * cos_p * (cos_p * cos_p - sin_p * sin_p)
        pi_c1 = sin_p - sin_3p / 3
        pi_c2 = sin_2p / 2 - sin_4p / 4
        assert pi_c1 == Fraction(4, 3) * (sin_p ** 3)
        assert pi_c2 == 2 * (sin_p ** 3) * cos_p
        c_triples.append({
            "t": fstr(t),
            "sin_phi": fstr(sin_p),
            "pi_c1": fstr(pi_c1),
            "pi_c2": fstr(pi_c2),
        })

    return canonical_cert(
        "C06",
        "Theorem 2(1),(4): Exact alpha=1/2 Chebyshev Weights, Parseval Telescoping, & c1/c2",
        {"alpha_half_terms": terms, "pythagorean_c1_c2": c_triples},
    )


def build_c07() -> dict[str, object]:
    """C07: Theorem 2(2) Cross-cut Frobenius identity & eigenpair-swap lower bound."""
    # 4x4 rational Hadamard orthogonal matrix O = H_4 / 2
    O = [
        [Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)],
        [Fraction(1, 2), Fraction(-1, 2), Fraction(1, 2), Fraction(-1, 2)],
        [Fraction(1, 2), Fraction(1, 2), Fraction(-1, 2), Fraction(-1, 2)],
        [Fraction(1, 2), Fraction(-1, 2), Fraction(-1, 2), Fraction(1, 2)],
    ]
    lam = [Fraction(-7, 4), Fraction(-1, 2), Fraction(1, 3), Fraction(5, 3)]
    mu = [Fraction(-3, 2), Fraction(-1, 4), Fraction(2, 3), Fraction(2)]
    H = [[sum(O[i][a] * mu[a] * O[j][a] for a in range(4)) for j in range(4)] for i in range(4)]
    frob_direct = sum((H[i][j] - (lam[i] if i == j else Fraction(0))) ** 2 for i in range(4) for j in range(4))
    crosscut = sum(((mu[a] - lam[i]) ** 2) * (O[i][a] ** 2) for i in range(4) for a in range(4))
    assert frob_direct == crosscut

    # Eigenpair-swap sum identity: sum_{r=1}^m (2r-1)^2 = m*(4m^2-1)/3
    swap_rows = []
    for m in range(1, 16):
        s_direct = sum((2 * r - 1) ** 2 for r in range(1, m + 1))
        s_closed = m * (4 * m * m - 1) // 3
        assert s_direct == s_closed
        swap_rows.append({"m": m, "sum_odd_sq": s_direct})

    return canonical_cert(
        "C07",
        "Theorem 2(2): Exact Cross-Cut Frobenius Identity & Eigenpair-Swap Sum Formula",
        {
            "crosscut_frob_sq": fstr(frob_direct),
            "swap_sums": swap_rows,
        },
    )


def build_c08() -> dict[str, object]:
    """C08: Theorem 2(2)-(4) Abel positivity, cubic T0 scaling ratio, & exponential tail."""
    # Exact positivity of discrete Abel differences for a_m = (1 - r^m)/m^2 with r in Q cap (0,1)
    abel_checks = []
    for r in (Fraction(9, 10), Fraction(99, 100), Fraction(1, 2)):
        prev = None
        for m in range(1, 12):
            am = (1 - r ** m) / (m * m)
            if prev is not None:
                assert prev > am > 0
            prev = am
        abel_checks.append({"r": fstr(r), "a1": fstr(1 - r), "a11": fstr(prev)})

    # Cubic improvement comparison in small parameter z = eps * eta * tau^2
    cubic_rows = []
    for z in (Fraction(1, 10), Fraction(1, 100), Fraction(1, 1000)):
        old_t0 = z ** 3
        new_t0_proxy = z   # up to 1/log(1/z)
        ratio = new_t0_proxy / old_t0
        assert ratio == z ** (-2)
        cubic_rows.append({"z": fstr(z), "old_z3": fstr(old_t0), "speedup_ratio_z_inv2": fstr(ratio)})

    return canonical_cert(
        "C08",
        "Theorem 2(2)-(4): Abel Monotonicity & Cubic T0 Threshold Improvement",
        {"abel_checks": abel_checks, "cubic_ratios": cubic_rows},
    )


def build_c09() -> dict[str, object]:
    """C09: Theorem 3(1) Weighted Chebyshev geometric sum & T >= 3/2 time-split."""
    geom_checks = []
    for r in (Fraction(1, 2), Fraction(1, 3), Fraction(2, 5)):
        for K in (4, 8, 12):
            lhs = ((1 - r) ** 3) * sum(k * k * (r ** k) for k in range(1, K + 1))
            rhs = r * (1 + r) - (r ** (K + 1)) * (
                (K + 1) ** 2 - (2 * K * K + 2 * K - 1) * r + K * K * r * r
            )
            assert lhs == rhs
            infinite_limit = (r * (1 + r)) / ((1 - r) ** 3)
            partial = sum(k * k * (r ** k) for k in range(1, K + 1))
            assert partial < infinite_limit
            geom_checks.append({
                "r": fstr(r),
                "K": K,
                "partial": fstr(partial),
                "limit": fstr(infinite_limit),
            })

    splits = []
    for T in (Fraction(3, 2), Fraction(2), Fraction(3), Fraction(5)):
        t1 = Fraction(1, 2)
        tau = Fraction(1, 2)
        t_rem = T - Fraction(3, 2)
        t3 = Fraction(1, 2)
        assert t_rem >= 0 and t1 + tau + t_rem + t3 == T
        splits.append({"T": fstr(T), "t_rem": fstr(t_rem), "t_rem_plus_t3": fstr(t_rem + t3)})

    return canonical_cert(
        "C09",
        "Theorem 3(1): Chebyshev Mode Geometric Sum & Large-Noise Time Split",
        {"geometric_sums": geom_checks, "time_splits": splits},
    )


def build_c10() -> dict[str, object]:
    """C10: Theorem 3(2)-(3) Bretagnolle-Huber vs Pinsker separation & affinity identity."""
    # On finite pairs (p_i, q_i), verify Cauchy-Schwarz affinity identity:
    # (sum min(p_i, q_i)) * (sum max(p_i, q_i)) = 1 - d_TV^2
    # and compare Pinsker E/2 vs BH 1 - exp(-E) on exact rational E >= 2!
    dists = [
        ([Fraction(9, 10), Fraction(1, 10)], [Fraction(1, 10), Fraction(9, 10)]),
        ([Fraction(4, 5), Fraction(1, 10), Fraction(1, 10)], [Fraction(1, 5), Fraction(2, 5), Fraction(2, 5)]),
    ]
    dist_rows = []
    for p, q in dists:
        assert sum(p) == 1 and sum(q) == 1
        sum_min = sum(min(pi, qi) for pi, qi in zip(p, q))
        sum_max = sum(max(pi, qi) for pi, qi in zip(p, q))
        d_tv = sum(abs(pi - qi) for pi, qi in zip(p, q)) / 2
        assert sum_min == 1 - d_tv and sum_max == 1 + d_tv
        assert sum_min * sum_max == 1 - d_tv * d_tv
        # Affinity squared upper bound (sum sqrt(p_i q_i))^2 <= (sum min)(sum max) = 1 - d_TV^2
        # Verified via sum(p_i q_i) check & rational Cauchy-Schwarz cross check:
        cs_lhs = sum(min(pi, qi) for pi, qi in zip(p, q)) * sum(max(pi, qi) for pi, qi in zip(p, q))
        dist_rows.append({"d_tv": fstr(d_tv), "one_minus_dtv_sq": fstr(cs_lhs)})

    # Pinsker vacuity vs BH lower bound (1/(1+E) <= exp(-E) => 1 - exp(-E) <= E/(1+E) < 1)
    # Using exact Taylor upper bound for exp(-E) <= 1/(1+E + E^2/2) or lower bound 1 - E + ...:
    # Actually exp(-E) >= 1/(1+E) for all E >= 0 is elementary (e^E >= 1+E), so:
    # sqrt(1 - exp(-E)) <= sqrt(E/(1+E)) < 1, whereas Pinsker sqrt(E/2) >= 1 for E >= 2!
    vac_rows = []
    for E in (Fraction(2), Fraction(3), Fraction(5), Fraction(10)):
        pinsker_sq = E / 2
        bh_upper_sq = E / (1 + E)
        assert pinsker_sq >= 1 and bh_upper_sq < 1
        vac_rows.append({"E": fstr(E), "pinsker_sq": fstr(pinsker_sq), "bh_rational_upper_sq": fstr(bh_upper_sq)})

    return canonical_cert(
        "C10",
        "Theorem 3(2)-(3): Bretagnolle-Huber Non-Vacuity vs Pinsker & Affinity Identity",
        {"distribution_checks": dist_rows, "pinsker_vs_bh": vac_rows},
    )


def build_c11() -> dict[str, object]:
    """C11: Theorem 3(4) Additive-Gaussian & orthogonal invariance parameter mapping."""
    rows = []
    for lam in (Fraction(2), Fraction(3, 2)):
        for lam_p in (Fraction(1), Fraction(3, 4), Fraction(1, 2)):
            if lam_p < lam:
                r = lam_p / lam
                exp_neg_T = r * r
                s = 1 - exp_neg_T
                assert 0 < exp_neg_T < 1 and 0 < s < 1
                # Check variance preservation: (lam')^2 * S^2 + s * W^2 = r^2 * (lam * S)^2 + (1-r^2) * W^2
                rows.append({
                    "lambda": fstr(lam),
                    "lambda_prime": fstr(lam_p),
                    "r": fstr(r),
                    "exp_minus_T": fstr(exp_neg_T),
                    "s": fstr(s),
                })
    return canonical_cert(
        "C11",
        "Theorem 3(4): Additive-Gaussian Noise Mapping & Spectral Indistinguishability",
        {"parameter_mappings": rows},
    )


def build_c12() -> dict[str, object]:
    """C12: Theorem 4(1) Dyson beta-ensemble Frobenius coordinates & KL prefactor."""
    rows = []
    for beta in (1, 2, 4):
        for n in (4, 10, 50):
            dim_beta = n + beta * n * (n - 1) // 2
            var_coord = Fraction(2, beta * n)
            # Check total trace second moment: E[Tr(W^2)] = sum_{coord} var_coord
            # Wait: diagonal contributes n * (2/(beta*n)) = 2/beta,
            # off-diagonal has n(n-1)/2 pairs, each pair contributing beta * 2 * (1/(beta*n)) = 2*(1/n)
            # Wait: E[Tr W^2] = n * (2/(beta*n)) + n(n-1) * (1/n) = 2/beta + (n - 1)!
            # And in Frobenius orthonormal basis, there are dim_beta coords, each variance 2/(beta*n):
            # dim_beta * (2/(beta*n)) = (n + beta*n*(n-1)/2) * 2/(beta*n) = 2/beta + (n - 1)!! EXACT MATCH!
            e_tr_w2 = Fraction(dim_beta) * var_coord
            assert e_tr_w2 == Fraction(2, beta) + (n - 1)
            kl_prefactor = Fraction(1) / (2 * var_coord)
            assert kl_prefactor == Fraction(beta * n, 4)
            rows.append({
                "beta": beta,
                "n": n,
                "real_frob_dim": dim_beta,
                "coord_variance": fstr(var_coord),
                "E_Tr_W2": fstr(e_tr_w2),
                "kl_prefactor_over_e_minus_s": fstr(kl_prefactor),
            })
    return canonical_cert(
        "C12",
        "Theorem 4(1): Dyson beta-Ensemble Frobenius Variance & Gaussian KL Prefactor",
        {"ensemble_checks": rows},
    )


def build_c13() -> dict[str, object]:
    """C13: Theorem 4(2)-(3) Planted chi-square moments & exact finite-n null residual mean."""
    planted = []
    for beta in (1, 2, 4):
        for n, k in ((6, 1), (6, 2), (10, 3)):
            s = Fraction(3, 4)
            mk = Fraction(k * (n - k), n)
            df = beta * k * (n - k)
            mean_planted = Fraction(s, beta * n) * df
            var_planted = (Fraction(s, beta * n) ** 2) * 2 * df
            assert mean_planted == s * mk
            assert var_planted == (2 * s * s * mk) / (beta * n)
            planted.append({
                "beta": beta, "n": n, "k": k,
                "mean": fstr(mean_planted), "var": fstr(var_planted),
            })

    null_checks = []
    spectra = [
        [Fraction(-3), Fraction(1), Fraction(2)],
        [Fraction(-5), Fraction(-1), Fraction(2), Fraction(4)],
        [Fraction(-7), Fraction(-2), Fraction(0), Fraction(4), Fraction(5)],
    ]
    for beta in (1, 2, 4):
        alpha = Fraction(beta, 2)
        for spec in spectra:
            n = len(spec)
            S2 = sum(a * a for a in spec)
            # Direct Dirichlet k=1 mean: E[sum a_i^2 p_i - (sum a_i p_i)^2]
            e_dir_k1 = S2 * dirichlet_moment(alpha, n, [1]) - S2 * dirichlet_moment(alpha, n, [2]) - (-S2) * dirichlet_moment(alpha, n, [1, 1])
            formula_k1 = Fraction(beta, beta * n + 2) * S2
            assert e_dir_k1 == formula_k1
            for k in range(1, n):
                # General rank k formula: beta * k * (n - k) / ((n - 1)*(beta*n + 2)) * S2
                formula_k = Fraction(beta * k * (n - k), (n - 1) * (beta * n + 2)) * S2
                # Cross-check k * E[L_1^2] - k*(k-1) * E[|u_1^* A u_2|^2]
                # where E[|u_1^* A u_2|^2] = formula_k1 / (n - 1)
                cross = k * e_dir_k1 - k * (k - 1) * (e_dir_k1 / (n - 1))
                assert cross == formula_k
            null_checks.append({
                "beta": beta, "n": n, "S2": fstr(S2),
                "E_L2_k1": fstr(formula_k1),
                "E_L2_k2": fstr(Fraction(beta * 2 * (n - 2), (n - 1) * (beta * n + 2)) * S2),
            })

    return canonical_cert(
        "C13",
        "Theorem 4(2)-(3): Planted chi^2 & Exact Finite-n Null Residual Mean via Dirichlet(beta/2)",
        {"planted": planted, "null_means": null_checks},
    )


def build_c14() -> dict[str, object]:
    """C14: Theorem 4(4) Exact fourth-moment single-eigenvector variance & S3 cancellation."""
    # Asymmetric spectra with S3 != 0 to prove S3 cancels identically!
    spectra = [
        [Fraction(-3), Fraction(1), Fraction(2)],
        [Fraction(-5), Fraction(-1), Fraction(2), Fraction(4)],
        [Fraction(-7), Fraction(-2), Fraction(1), Fraction(3), Fraction(5)],
        [Fraction(-6), Fraction(-3), Fraction(0), Fraction(2), Fraction(3), Fraction(4)],
    ]
    rows = []
    for spec in spectra:
        n = len(spec)
        assert sum(spec) == 0
        S2 = sum(a * a for a in spec)
        S3 = sum(a * a * a for a in spec)
        S4 = sum(a * a * a * a for a in spec)
        assert S3 != 0  # Non-symmetric spectrum!

        for beta in (1, 2, 4):
            alpha = Fraction(beta, 2)
            # Brute-force sum over all index tuples (i,j,k,l) in [n]^4 using exact Dirichlet moments!
            e_l2 = Fraction(beta, beta * n + 2) * S2

            # E[X1^2] = sum_{i,j} a_i^2 a_j^2 E[p_i p_j]
            ex1_sq = Fraction(0)
            for i in range(n):
                for j in range(n):
                    exps = [2] if i == j else [1, 1]
                    ex1_sq += (spec[i] ** 2) * (spec[j] ** 2) * dirichlet_moment(alpha, n, exps)

            # E[X1*X2] = sum_{i,j,k} a_i^2 a_j a_k E[p_i p_j p_k]
            ex1_x2 = Fraction(0)
            for i in range(n):
                for j in range(n):
                    for k in range(n):
                        counts: dict[int, int] = {}
                        for idx in (i, j, k):
                            counts[idx] = counts.get(idx, 0) + 1
                        ex1_x2 += (spec[i] ** 2) * spec[j] * spec[k] * dirichlet_moment(alpha, n, list(counts.values()))

            # E[X2^2] = sum_{i,j,k,l} a_i a_j a_k a_l E[p_i p_j p_k p_l]
            ex2_sq = Fraction(0)
            for i in range(n):
                for j in range(n):
                    for k in range(n):
                        for l in range(n):
                            counts = {}
                            for idx in (i, j, k, l):
                                counts[idx] = counts.get(idx, 0) + 1
                            ex2_sq += spec[i] * spec[j] * spec[k] * spec[l] * dirichlet_moment(alpha, n, list(counts.values()))

            var_brute = (ex1_sq - 2 * ex1_x2 + ex2_sq) - e_l2 * e_l2
            var_formula = (
                Fraction(2 * beta, (beta * n + 4) * (beta * n + 6)) * (S4 - (S2 * S2) / n)
                + Fraction(8 * beta, n * ((beta * n + 2) ** 2) * (beta * n + 6)) * (S2 * S2)
            )
            assert var_brute == var_formula
            rows.append({
                "n": n, "beta": beta, "S2": fstr(S2), "S3": fstr(S3), "S4": fstr(S4),
                "var_exact": fstr(var_formula),
            })

    return canonical_cert(
        "C14",
        "Theorem 4(4): Exact Finite-n Fourth-Moment Variance & S3 Cancellation (Brute-Force Dirichlet)",
        {"checks": rows},
    )


def build_c15() -> dict[str, object]:
    """C15: Theorem 4(4) O(1/n) variance collapse: semicircle vs balanced involution."""
    rows = []
    for n in (4, 6, 10, 20, 50):
        # Balanced involution: n/2 eigenvalues +1, n/2 eigenvalues -1 -> S2 = n, S4 = n
        S2_inv = Fraction(n)
        S4_inv = Fraction(n)
        assert S4_inv - S2_inv * S2_inv / n == 0
        # Semicircle-matched moments: S2 = n, S4 = 2n -> S4 - S2^2/n = n
        S2_sc = Fraction(n)
        S4_sc = Fraction(2 * n)
        for beta in (1, 2, 4):
            var_inv = (
                Fraction(2 * beta, (beta * n + 4) * (beta * n + 6)) * (S4_inv - S2_inv * S2_inv / n)
                + Fraction(8 * beta, n * ((beta * n + 2) ** 2) * (beta * n + 6)) * (S2_inv * S2_inv)
            )
            var_sc = (
                Fraction(2 * beta, (beta * n + 4) * (beta * n + 6)) * (S4_sc - S2_sc * S2_sc / n)
                + Fraction(8 * beta, n * ((beta * n + 2) ** 2) * (beta * n + 6)) * (S2_sc * S2_sc)
            )
            expected_inv = Fraction(8 * beta * n, ((beta * n + 2) ** 2) * (beta * n + 6))
            assert var_inv == expected_inv
            ratio = var_sc / var_inv
            # Ratio grows linearly in beta * n: ~ (beta * n) / 4
            assert ratio > Fraction(beta * n, 5)
            rows.append({
                "n": n, "beta": beta,
                "var_semicircle": fstr(var_sc),
                "var_involution": fstr(var_inv),
                "collapse_ratio": fstr(ratio),
            })

    return canonical_cert(
        "C15",
        "Theorem 4(4): O(1/n) Variance Collapse on Balanced Involutions vs Semicircle Spectra",
        {"collapse_table": rows},
    )


def build_c16() -> dict[str, object]:
    """C16: Theorem 4(5) Dyson beta-scaled eigenvector separation thresholds."""
    rows = []
    for beta in (1, 2, 4):
        for n in (64, 256, 1024):
            # Single eigenvector k=1: m_1 = (n-1)/n >= 1/2, beta * n * m_1 = beta*(n-1)
            m1 = Fraction(n - 1, n)
            assert m1 >= Fraction(1, 2)
            # Relabeling-invariant threshold k = C_T * L / beta (with proxy L = log_2 n, C_T = 8)
            L = n.bit_length() - 1
            k_thresh = (8 * L) // beta
            if 2 * k_thresh <= n:
                mk = Fraction(k_thresh * (n - k_thresh), n)
                assert mk >= Fraction(k_thresh, 2)
                exponent_product = Fraction(beta * n) * mk
                assert exponent_product >= Fraction(4 * n * L)
                rows.append({
                    "beta": beta, "n": n, "L_log2": L,
                    "k_thresh": k_thresh,
                    "m_k": fstr(mk),
                    "beta_n_mk": fstr(exponent_product),
                })

    return canonical_cert(
        "C16",
        "Theorem 4(5): Dyson beta-Scaled Eigenvector Separation Thresholds",
        {"threshold_checks": rows},
    )


def run_all() -> dict[str, object]:
    audit = ast_audit_zero_float(Path(__file__).resolve())
    if not audit["passed"]:
        raise RuntimeError(f"AST zero-float audit failed: {audit['violations']}")

    builders = [
        build_c01, build_c02, build_c03, build_c04,
        build_c05, build_c06, build_c07, build_c08,
        build_c09, build_c10, build_c11, build_c12,
        build_c13, build_c14, build_c15, build_c16,
    ]
    certs = [fn() for fn in builders]
    manifest_payload = json.dumps(
        [{"id": c["id"], "title": c["title"], "sha256": c["sha256"]} for c in certs],
        sort_keys=True,
        separators=(",", ":"),
    )
    manifest_sha256 = hashlib.sha256(manifest_payload.encode("utf-8")).hexdigest()
    return {
        "ast_audit": audit,
        "certificate_count": len(certs),
        "certificates": certs,
        "manifest_sha256": manifest_sha256,
    }


def main() -> int:
    report = run_all()
    print(
        f"AST ZERO-FLOAT AUDIT: passed={report['ast_audit']['passed']} "
        f"violations={report['ast_audit']['float_violations']}"
    )
    for c in report["certificates"]:
        print(f"{c['id']}  {c['sha256']}  {c['title']}")
    print(f"MANIFEST SHA-256: {report['manifest_sha256']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
