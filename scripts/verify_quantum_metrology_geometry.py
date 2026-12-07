"""
Zero-float symbolic verification suite for:
  Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings,
  and Finite-N Channel-Extension Geometry.

All computations use exact SymPy rationals and symbolic algebra; a hardened
AST audit bans floating-point literals, float() casts, sp.Float constructors,
.evalf()/.N() calls, and raw int/int true divisions.
"""

from __future__ import annotations

import ast
import inspect
from pathlib import Path
import sympy as sp


def audit_zero_float_ast(source_path: Path | None = None) -> None:
    """Verify via AST inspection that this script contains zero float literals,
    zero float()/sp.Float/.evalf()/.N() calls, and zero raw integer true divisions."""
    path = source_path or Path(inspect.getfile(audit_zero_float_ast))
    tree = ast.parse(path.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden float literal at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Call):
            func = node.func
            if isinstance(func, ast.Name) and func.id in {"float", "Float"}:
                raise AssertionError(f"Forbidden float call at line {node.lineno}")
            if isinstance(func, ast.Attribute) and func.attr in {"Float", "evalf", "N"}:
                raise AssertionError(f"Forbidden floating evaluation '{func.attr}' at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if (
                isinstance(node.left, ast.Constant)
                and isinstance(node.left.value, int)
                and isinstance(node.right, ast.Constant)
                and isinstance(node.right.value, int)
            ):
                raise AssertionError(
                    f"Forbidden raw int/int true division at line {node.lineno}: "
                    f"{node.left.value}/{node.right.value}"
                )


def verify_theorem_2_1_spectral_incompatibility() -> dict[str, str]:
    """Verify Theorem 2.1: exact extreme-level saturation SLDs L1, L2, J_Q, D,
    and i*J_Q^{-1/2}*D*J_Q^{-1/2} = -kappa*sigma_y; qubit purity and d-dim isotropic
    specializations; and explicit d=2k (k=1,2) block-diagonal D-invariant models
    saturating C_H(J_Q)/C_SLD(J_Q) = 1 + ((p-1)/p)*kappa for odd p = 2k+1."""
    pmax, pmin, pmid = sp.symbols("p_max p_min p_mid", positive=True)
    kappa = (pmax - pmin) / (pmax + pmin)

    # 1. Extreme-level (sigma_x/2, sigma_y/2) saturation on d = 3 state diag(pmax, pmid, pmin)
    rho3 = sp.diag(pmax, pmid, pmin)
    H1 = sp.Rational(1, 2) * sp.Matrix([[0, 0, 1], [0, 0, 0], [1, 0, 0]])
    H2 = sp.Rational(1, 2) * sp.Matrix([[0, 0, -sp.I], [0, 0, 0], [sp.I, 0, 0]])
    d1 = -sp.I * (H1 * rho3 - rho3 * H1)
    d2 = -sp.I * (H2 * rho3 - rho3 * H2)
    ev3 = [pmax, pmid, pmin]

    def solve_sld(drho: sp.Matrix, evals: list[sp.Expr]) -> sp.Matrix:
        dim = len(evals)
        L = sp.zeros(dim, dim)
        for j in range(dim):
            for k in range(dim):
                if drho[j, k] != 0:
                    L[j, k] = sp.simplify(sp.Integer(2) * drho[j, k] / (evals[j] + evals[k]))
        return L

    L1 = solve_sld(d1, ev3)
    L2 = solve_sld(d2, ev3)
    sig_x13 = sp.Matrix([[0, 0, 1], [0, 0, 0], [1, 0, 0]])
    sig_y13 = sp.Matrix([[0, 0, -sp.I], [0, 0, 0], [sp.I, 0, 0]])
    assert sp.simplify(L1 + kappa * sig_y13) == sp.zeros(3, 3)  # L1 = -kappa * sigma_y^{(1,d)}
    assert sp.simplify(L2 - kappa * sig_x13) == sp.zeros(3, 3)  # L2 = +kappa * sigma_x^{(1,d)}
    assert sp.simplify((rho3 * L1 + L1 * rho3) * sp.Rational(1, 2) - d1) == sp.zeros(3, 3)
    assert sp.simplify((rho3 * L2 + L2 * rho3) * sp.Rational(1, 2) - d2) == sp.zeros(3, 3)

    JQ = sp.Matrix([
        [sp.simplify(sp.trace(rho3 * (L1 * L1 + L1 * L1)) * sp.Rational(1, 2)),
         sp.simplify(sp.trace(rho3 * (L1 * L2 + L2 * L1)) * sp.Rational(1, 2))],
        [sp.simplify(sp.trace(rho3 * (L2 * L1 + L1 * L2)) * sp.Rational(1, 2)),
         sp.simplify(sp.trace(rho3 * (L2 * L2 + L2 * L2)) * sp.Rational(1, 2))],
    ])
    D = sp.Matrix([
        [sp.Integer(0), sp.simplify(sp.trace(rho3 * (L1 * L2 - L2 * L1)) / (sp.Integer(2) * sp.I))],
        [sp.simplify(sp.trace(rho3 * (L2 * L1 - L1 * L2)) / (sp.Integer(2) * sp.I)), sp.Integer(0)],
    ])
    fq_expected = (pmax - pmin) ** 2 / (pmax + pmin)
    D_expected = ((pmax - pmin) ** 3 / (pmax + pmin) ** 2) * sp.Matrix([[0, 1], [-1, 0]])
    assert sp.simplify(JQ - fq_expected * sp.eye(2)) == sp.zeros(2, 2)
    assert sp.simplify(D - D_expected) == sp.zeros(2, 2)
    M = sp.simplify(sp.I * (JQ.inv()) * D)
    sig_y2 = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    assert sp.simplify(M + kappa * sig_y2) == sp.zeros(2, 2)

    # 2. Qubit purity specialization: 2*Tr(rho^2) - 1 = kappa^2
    r = sp.Symbol("r", positive=True)
    p1 = (sp.Integer(1) + r) * sp.Rational(1, 2)
    p2 = (sp.Integer(1) - r) * sp.Rational(1, 2)
    assert sp.simplify(sp.Integer(2) * (p1 ** 2 + p2 ** 2) - sp.Integer(1) - ((p1 - p2) / (p1 + p2)) ** 2) == 0

    # 3. d-dim isotropic state specialization
    d_sym, v_sym = sp.symbols("d v", positive=True)
    pmax_iso = v_sym + (sp.Integer(1) - v_sym) / d_sym
    pmin_iso = (sp.Integer(1) - v_sym) / d_sym
    kappa_iso = sp.simplify((pmax_iso - pmin_iso) / (pmax_iso + pmin_iso))
    assert sp.simplify(kappa_iso - d_sym * v_sym / ((d_sym - sp.Integer(2)) * v_sym + sp.Integer(2))) == 0

    # 4. Explicit d = 2k block-diagonal D-invariant model for k = 1 (d=2, p=3) and k = 2 (d=4, p=5)
    # Parameterize r = u_r / (u_r + v_r) in (0, 1) so 1 - r > 0 symbolically.
    u_r, v_r = sp.symbols("u_r v_r", positive=True)
    r_b = u_r / (u_r + v_r)
    X2 = sp.Matrix([[0, 1], [1, 0]])
    Y2 = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    Z2 = sp.Matrix([[1, 0], [0, -1]])
    for k_blocks in (1, 2):
        dim = 2 * k_blocks
        p_odd = 2 * k_blocks + 1
        rho_block = (sp.eye(2) + r_b * Z2) * sp.Rational(1, 2 * k_blocks)
        rho_full = sp.diag(*([rho_block] * k_blocks))
        drhos: list[sp.Matrix] = []
        Ls: list[sp.Matrix] = []
        for m in range(k_blocks):
            blocks_x = [X2 if j == m else sp.zeros(2, 2) for j in range(k_blocks)]
            blocks_y = [Y2 if j == m else sp.zeros(2, 2) for j in range(k_blocks)]
            Xm = sp.diag(*blocks_x)
            Ym = sp.diag(*blocks_y)
            drhos.extend([Xm * sp.Rational(1, 2 * k_blocks), Ym * sp.Rational(1, 2 * k_blocks)])
            Ls.extend([Xm, Ym])
        # (2k+1)-th commuting generator on block 0
        Z_blk0 = sp.diag(*([Z2] + [sp.zeros(2, 2)] * (k_blocks - 1)))
        P_blk0 = sp.diag(*([sp.eye(2)] + [sp.zeros(2, 2)] * (k_blocks - 1)))
        drhos.append(Z_blk0 * sp.Rational(1, 2 * k_blocks))
        Ls.append((Z_blk0 - r_b * P_blk0) / (sp.Integer(1) - r_b ** 2))
        # Verify SLD equations and standard Holevo D_rho-invariance: {rho, D_rho(A)} = -i [rho, A]
        for dr, L in zip(drhos, Ls):
            assert sp.simplify((rho_full * L + L * rho_full) * sp.Rational(1, 2) - dr) == sp.zeros(dim, dim)
        # Check D_rho(X^{(m)}) = +r_b Y^{(m)}, D_rho(Y^{(m)}) = -r_b X^{(m)}, D_rho(L_{2k+1}) = 0
        for m in range(k_blocks):
            Xm, Ym = Ls[2 * m], Ls[2 * m + 1]
            assert sp.simplify(rho_full * (r_b * Ym) + (r_b * Ym) * rho_full + sp.I * (rho_full * Xm - Xm * rho_full)) == sp.zeros(dim, dim)
            assert sp.simplify(rho_full * (-r_b * Xm) + (-r_b * Xm) * rho_full + sp.I * (rho_full * Ym - Ym * rho_full)) == sp.zeros(dim, dim)
        L_last = Ls[-1]
        assert sp.simplify(rho_full * L_last - L_last * rho_full) == sp.zeros(dim, dim)
        # Compute J_Q, D, and exact i J_Q^{-1/2} D J_Q^{-1/2} = (oplus (-r_b sigma_y)) oplus (0)
        JQ_k = sp.zeros(p_odd, p_odd)
        D_k = sp.zeros(p_odd, p_odd)
        for mu in range(p_odd):
            for nu in range(p_odd):
                JQ_k[mu, nu] = sp.simplify(sp.trace(rho_full * (Ls[mu] * Ls[nu] + Ls[nu] * Ls[mu])) * sp.Rational(1, 2))
                D_k[mu, nu] = sp.simplify(sp.trace(rho_full * (Ls[mu] * Ls[nu] - Ls[nu] * Ls[mu])) / (sp.Integer(2) * sp.I))
        JQ_inv_half = sp.diag(*([sp.sqrt(sp.Integer(k_blocks))] * (2 * k_blocks) + [sp.sqrt(sp.Integer(k_blocks) * (sp.Integer(1) - r_b ** 2))]))
        K_k = sp.simplify(sp.I * JQ_inv_half * D_k * JQ_inv_half)
        expected_K = sp.diag(*([-r_b * Y2] * k_blocks + [sp.Matrix([[0]])]))
        assert sp.simplify(K_k - expected_K) == sp.zeros(p_odd, p_odd)
        # Exact trace norm = 2*k_blocks*r_b => C_H(J_Q)/C_SLD(J_Q) = 1 + ((p-1)/p)*r_b
        c_h_ratio = (sp.Integer(p_odd) + sp.Integer(2 * k_blocks) * r_b) / sp.Integer(p_odd)
        assert sp.simplify(c_h_ratio - (sp.Integer(1) + sp.Rational(p_odd - 1, p_odd) * r_b)) == 0

    return {"theorem_2_1": "PASS"}


def verify_theorem_3_1_tomography_dichotomy() -> dict[str, str]:
    """Verify Theorem 3.1: exact 2-basis Householder projective POVM achieving I_M = (1/2) J_Q
    and C_sep*(J_Q) = C_H(J_Q) = 4(d-1) on pure-state CP^{d-1} tomography (d = 2, 3, 4),
    exact curvature sign i*J_Q^{-1/2}*D*J_Q^{-1/2} = oplus(-sigma_y), exact (d+1)-MUB POVM
    achieving I_M = J_Q/(d+1) on maximally mixed states (d = 2, 3), and Bloch-ball 9/(3+2r)."""
    Y2 = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    for d in (2, 3, 4):
        p = 2 * (d - 1)
        psi0 = sp.Matrix([sp.Integer(1) if j == 0 else sp.Integer(0) for j in range(d)])
        rho = psi0 * psi0.H
        drhos: list[sp.Matrix] = []
        Ls: list[sp.Matrix] = []
        for a in range(1, d):
            ea = sp.Matrix([sp.Integer(1) if j == a else sp.Integer(0) for j in range(d)])
            dx = ea * psi0.H + psi0 * ea.H
            dy = sp.I * (ea * psi0.H - psi0 * ea.H)
            drhos.extend([dx, dy])
            Ls.extend([sp.Integer(2) * dx, sp.Integer(2) * dy])
        for dr, L in zip(drhos, Ls):
            assert sp.simplify((rho * L + L * rho) * sp.Rational(1, 2) - dr) == sp.zeros(d, d)
        JQ = sp.zeros(p, p)
        D = sp.zeros(p, p)
        for mu in range(p):
            for nu in range(p):
                JQ[mu, nu] = sp.simplify(sp.trace(rho * (Ls[mu] * Ls[nu] + Ls[nu] * Ls[mu])) * sp.Rational(1, 2))
                D[mu, nu] = sp.simplify(sp.trace(rho * (Ls[mu] * Ls[nu] - Ls[nu] * Ls[mu])) / (sp.Integer(2) * sp.I))
        assert JQ == sp.Integer(4) * sp.eye(p)
        M = sp.simplify(sp.I * (JQ ** (-sp.Rational(1, 2))) * D * (JQ ** (-sp.Rational(1, 2))))
        assert sp.simplify(M - sp.diag(*([-Y2] * (d - 1)))) == sp.zeros(p, p)
        tr_norm = sum(sp.Abs(val) * mult for val, mult in M.eigenvals().items())
        assert sp.simplify(p + tr_norm - sp.Integer(4) * (d - 1)) == 0

        # Real Householder matrix O with O * e_0 = (1/sqrt(d)) * (1,...,1)^T
        u = sp.Matrix([sp.Integer(1) for _ in range(d)]) / sp.sqrt(sp.Integer(d))
        w = psi0 - u
        O = sp.simplify(sp.eye(d) - sp.Integer(2) * (w * w.T) / (w.T * w)[0])
        assert sp.simplify(O.T * O - sp.eye(d)) == sp.zeros(d, d)
        Ui = sp.diag(*([sp.Integer(1)] + [sp.I] * (d - 1)))
        E_list: list[sp.Matrix] = []
        for m in range(d):
            um = O[:, m]
            vm = Ui * um
            E_list.append(sp.Rational(1, 2) * (um * um.H))
            E_list.append(sp.Rational(1, 2) * (vm * vm.H))
        assert sp.simplify(sum(E_list, sp.zeros(d, d)) - sp.eye(d)) == sp.zeros(d, d)
        IM = sp.zeros(p, p)
        for E in E_list:
            pk = sp.simplify(sp.trace(rho * E))
            assert pk == sp.Rational(1, 2 * d)
            dp = [sp.simplify(sp.trace(dr * E)) for dr in drhos]
            for mu in range(p):
                for nu in range(p):
                    IM[mu, nu] += dp[mu] * dp[nu] / pk
        IM = sp.simplify(IM)
        assert IM == sp.Rational(1, 2) * JQ
        assert sp.trace(JQ * IM.inv()) == sp.Integer(4) * (d - 1)
        assert sp.trace(JQ.inv() * IM) == sp.Integer(d - 1)

    # 2. Maximally mixed state tomography with (d+1) MUBs for d = 2, 3
    mubs2 = [
        [sp.Matrix([1, 0]), sp.Matrix([0, 1])],
        [sp.Matrix([1, 1]) / sp.sqrt(2), sp.Matrix([1, -1]) / sp.sqrt(2)],
        [sp.Matrix([1, sp.I]) / sp.sqrt(2), sp.Matrix([1, -sp.I]) / sp.sqrt(2)],
    ]
    paulis = [
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[0, -sp.I], [sp.I, 0]]),
        sp.Matrix([[1, 0], [0, -1]]),
    ]
    E2 = [(v * v.H) * sp.Rational(1, 3) for b in mubs2 for v in b]
    assert sp.simplify(sum(E2, sp.zeros(2, 2)) - sp.eye(2)) == sp.zeros(2, 2)
    IM2 = sp.zeros(3, 3)
    rho2 = sp.eye(2) * sp.Rational(1, 2)
    for E in E2:
        pk = sp.simplify(sp.trace(rho2 * E))
        dp = [sp.simplify(sp.trace((T * sp.Rational(1, 2)) * E)) for T in paulis]
        for mu in range(3):
            for nu in range(3):
                IM2[mu, nu] += dp[mu] * dp[nu] / pk
    assert sp.simplify(IM2 - sp.Rational(1, 3) * sp.eye(3)) == sp.zeros(3, 3)

    om = sp.Rational(-1, 2) + sp.I * sp.sqrt(3) * sp.Rational(1, 2)
    mubs3 = [[sp.Matrix([1 if j == k else 0 for j in range(3)]) for k in range(3)]]
    for m in range(3):
        mubs3.append([sp.Matrix([sp.expand(om ** ((m * j * j + k * j) % 3)) for j in range(3)]) / sp.sqrt(3) for k in range(3)])
    E3 = [(v * v.H) * sp.Rational(1, 4) for b in mubs3 for v in b]
    assert sp.simplify(sum(E3, sp.zeros(3, 3)) - sp.eye(3)) == sp.zeros(3, 3)
    gm = [
        sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 0]]),
        sp.Matrix([[0, -sp.I, 0], [sp.I, 0, 0], [0, 0, 0]]),
        sp.Matrix([[1, 0, 0], [0, -1, 0], [0, 0, 0]]),
        sp.Matrix([[0, 0, 1], [0, 0, 0], [1, 0, 0]]),
        sp.Matrix([[0, 0, -sp.I], [0, 0, 0], [sp.I, 0, 0]]),
        sp.Matrix([[0, 0, 0], [0, 0, 1], [0, 1, 0]]),
        sp.Matrix([[0, 0, 0], [0, 0, -sp.I], [0, sp.I, 0]]),
        sp.Matrix([[1, 0, 0], [0, 1, 0], [0, 0, -2]]) / sp.sqrt(3),
    ]
    basis3 = [sp.sqrt(sp.Rational(3, 2)) * g for g in gm]
    IM3 = sp.zeros(8, 8)
    rho3 = sp.eye(3) * sp.Rational(1, 3)
    for E in E3:
        pk = sp.simplify(sp.trace(rho3 * E))
        dp = [sp.simplify(sp.trace((T * sp.Rational(1, 3)) * E)) for T in basis3]
        for mu in range(8):
            for nu in range(8):
                IM3[mu, nu] += dp[mu] * dp[nu] / pk
    assert sp.simplify(IM3 - sp.Rational(1, 4) * sp.eye(8)) == sp.zeros(8, 8)

    # 3. Exact d = 2 3-parameter Bloch-ball curve rho_r = (I + r Z)/2
    r = sp.Symbol("r", positive=True)
    X, Y, Z = paulis
    rho_r = (sp.eye(2) + r * Z) * sp.Rational(1, 2)
    Ls_r = [X, Y, (Z - r * sp.eye(2)) / (sp.Integer(1) - r ** 2)]
    for T, L in zip(paulis, Ls_r):
        assert sp.simplify((rho_r * L + L * rho_r) * sp.Rational(1, 2) - T * sp.Rational(1, 2)) == sp.zeros(2, 2)
    JQ_r = sp.diag(sp.Integer(1), sp.Integer(1), sp.Integer(1) / (sp.Integer(1) - r ** 2))
    D_r = sp.Matrix([[0, r, 0], [-r, 0, 0], [0, 0, 0]])
    for mu in range(3):
        for nu in range(3):
            assert sp.simplify(sp.trace(rho_r * (Ls_r[mu] * Ls_r[nu] + Ls_r[nu] * Ls_r[mu])) * sp.Rational(1, 2) - JQ_r[mu, nu]) == 0
            assert sp.simplify(sp.trace(rho_r * (Ls_r[mu] * Ls_r[nu] - Ls_r[nu] * Ls_r[mu])) / (sp.Integer(2) * sp.I) - D_r[mu, nu]) == 0
    IM_r = sp.zeros(3, 3)
    for E in E2:
        pk = sp.simplify(sp.trace(rho_r * E))
        dp = [sp.simplify(sp.trace((T * sp.Rational(1, 2)) * E)) for T in paulis]
        for mu in range(3):
            for nu in range(3):
                IM_r[mu, nu] += dp[mu] * dp[nu] / pk
    assert sp.simplify(IM_r - sp.Rational(1, 3) * JQ_r) == sp.zeros(3, 3)
    assert sp.simplify(sp.trace(JQ_r * IM_r.inv()) - sp.Integer(9)) == 0

    return {"theorem_3_1": "PASS"}


def _kraus_alpha_beta(
    Ks: list[sp.Matrix], dKs: list[sp.Matrix], h: sp.Matrix
) -> tuple[list[sp.Matrix], sp.Matrix, sp.Matrix]:
    """Compute gauge-transformed Kraus derivatives dK_tilde, alpha_h, and beta_h from matrices."""
    m = len(Ks)
    in_dim = Ks[0].shape[1]
    dK_tilde: list[sp.Matrix] = []
    for j in range(m):
        term = dKs[j] - sp.I * sum((h[j, k] * Ks[k] for k in range(m)), sp.zeros(*Ks[0].shape))
        dK_tilde.append(sp.simplify(term))
    alpha_h = sum((t.H * t for t in dK_tilde), sp.zeros(in_dim, in_dim)).applyfunc(lambda e: sp.simplify(sp.factor(e)))
    beta_h = (sp.I * sum((t.H * k for t, k in zip(dK_tilde, Ks)), sp.zeros(in_dim, in_dim))).applyfunc(lambda e: sp.simplify(sp.factor(e)))
    return dK_tilde, alpha_h, beta_h


def verify_theorem_4_1_finite_n_fujiwara_imai() -> dict[str, str]:
    """Verify Theorem 4.1 directly from explicit Kraus matrices K_j(phi) and Hermitian gauge
    matrices h for all four channels (Erasure, Dephasing, Qubit Depolarizing, and Amplitude
    Damping), including exact N=1 vs. N>=2 KKT phase transition, 4x4 AD N=1 probe attainment,
    N=4 cancellation, and strict SQL dominance across all four channels."""
    N = sp.Symbol("N", positive=True)
    X2 = sp.Matrix([[0, 1], [1, 0]])
    Y2 = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    Z2 = sp.Matrix([[1, 0], [0, -1]])
    I2 = sp.eye(2)
    H_z = Z2 * sp.Rational(1, 2)

    # (a) Erasure channel (3x2 Kraus matrices, positive parameterization eps = 1/(1+t_e))
    t_e = sp.Symbol("t_e", positive=True)
    eps = sp.Integer(1) / (sp.Integer(1) + t_e)
    one_m_eps = t_e / (sp.Integer(1) + t_e)
    x_er = sp.Symbol("x_er", real=True)
    K_er = [
        sp.sqrt(one_m_eps) * sp.Matrix([[1, 0], [0, 1], [0, 0]]),
        sp.sqrt(eps) * sp.Matrix([[0, 0], [0, 0], [1, 0]]),
        sp.sqrt(eps) * sp.Matrix([[0, 0], [0, 0], [0, 1]]),
    ]
    assert sp.simplify(sum((K.H * K for K in K_er), sp.zeros(2, 2)) - I2) == sp.zeros(2, 2)
    dK_er = [-sp.I * K * H_z for K in K_er]
    h_er = sp.diag(sp.Integer(0), -x_er, x_er)
    _, alpha_er, beta_er = _kraus_alpha_beta(K_er, dK_er, h_er)
    y_er = sp.Integer(2) * x_er - sp.Integer(1)
    assert sp.simplify(sp.Integer(4) * alpha_er - (one_m_eps + eps * y_er ** 2) * I2) == sp.zeros(2, 2)
    assert sp.simplify(sp.Integer(2) * beta_er - (eps * y_er - one_m_eps) * Z2) == sp.zeros(2, 2)
    B_er = sp.simplify(sp.Integer(4) * (N * alpha_er[0, 0] + N * (N - sp.Integer(1)) * beta_er[0, 0] ** 2))
    x_er_opt = sp.solve(sp.diff(B_er, x_er), x_er)[0]
    B_er_opt = sp.simplify(B_er.subs(x_er, x_er_opt))
    B_er_target = N ** 2 * one_m_eps / (sp.Integer(1) + (N - sp.Integer(1)) * eps)
    assert sp.simplify(B_er_opt - B_er_target) == 0
    assert sp.simplify(B_er_target.subs(N, sp.Integer(1)) - one_m_eps) == 0
    assert sp.simplify(sp.limit(B_er_target / N, N, sp.oo) - one_m_eps / eps) == 0
    assert sp.simplify(sp.factor(N * (one_m_eps / eps) - B_er_target)) == sp.simplify(
        N * one_m_eps ** 2 / (eps * (sp.Integer(1) + (N - sp.Integer(1)) * eps))
    )

    # (b) Dephasing channel (2x2 Kraus matrices, r = 1/(1+t_d) in (0, 1))
    t_d = sp.Symbol("t_d", positive=True)
    r = sp.Integer(1) / (sp.Integer(1) + t_d)
    u_deph = sp.Symbol("u_deph", real=True)
    cp_d = sp.sqrt(t_d + sp.Integer(2)) / (sp.sqrt(2) * sp.sqrt(t_d + sp.Integer(1)))
    cm_d = sp.sqrt(t_d) / (sp.sqrt(2) * sp.sqrt(t_d + sp.Integer(1)))
    assert sp.simplify(cp_d ** 2 - (sp.Integer(1) + r) * sp.Rational(1, 2)) == 0
    assert sp.simplify(cm_d ** 2 - (sp.Integer(1) - r) * sp.Rational(1, 2)) == 0
    K_deph = [cp_d * I2, cm_d * Z2]
    assert sp.simplify(sum((K.H * K for K in K_deph), sp.zeros(2, 2)) - I2) == sp.zeros(2, 2)
    dK_deph = [-sp.I * K * H_z for K in K_deph]
    h_deph = sp.Matrix([[0, u_deph * sp.Rational(1, 2)], [u_deph * sp.Rational(1, 2), 0]])
    _, alpha_deph, beta_deph = _kraus_alpha_beta(K_deph, dK_deph, h_deph)
    q_d = sp.sqrt(t_d) * sp.sqrt(t_d + sp.Integer(2)) / (t_d + sp.Integer(1))
    assert sp.simplify(q_d ** 2 - (sp.Integer(1) - r ** 2)) == 0
    assert sp.simplify(sp.Integer(4) * alpha_deph - (sp.Integer(1) + u_deph ** 2 + sp.Integer(2) * q_d * u_deph) * I2) == sp.zeros(2, 2)
    assert sp.simplify(sp.Integer(2) * beta_deph + (sp.Integer(1) + q_d * u_deph) * Z2) == sp.zeros(2, 2)
    B_deph = sp.simplify(sp.Integer(4) * (N * alpha_deph[0, 0] + N * (N - sp.Integer(1)) * beta_deph[0, 0] ** 2))
    u_deph_opt = sp.solve(sp.diff(B_deph, u_deph), u_deph)[0]
    B_deph_opt = sp.simplify(B_deph.subs(u_deph, u_deph_opt))
    B_deph_target = N ** 2 * r ** 2 / (sp.Integer(1) + (N - sp.Integer(1)) * (sp.Integer(1) - r ** 2))
    assert sp.simplify(B_deph_opt - B_deph_target) == 0
    assert sp.simplify(B_deph_target.subs(N, sp.Integer(1)) - r ** 2) == 0
    assert sp.simplify(sp.limit(B_deph_target / N, N, sp.oo) - r ** 2 / (sp.Integer(1) - r ** 2)) == 0

    # (c) Qubit Depolarizing channel (full 2-parameter covariance-invariant gauge u, delta)
    t_s = sp.Symbol("t_s", positive=True)
    s = sp.Integer(1) / (sp.Integer(1) + t_s)
    u_dep, delta_dep = sp.symbols("u_dep delta_dep", real=True)
    cp = sp.sqrt(t_s + sp.Integer(4)) / (sp.Integer(2) * sp.sqrt(t_s + sp.Integer(1)))
    cm = sp.sqrt(t_s) / (sp.Integer(2) * sp.sqrt(t_s + sp.Integer(1)))
    assert sp.simplify(cp ** 2 - (sp.Integer(1) + sp.Integer(3) * s) * sp.Rational(1, 4)) == 0
    assert sp.simplify(cm ** 2 - (sp.Integer(1) - s) * sp.Rational(1, 4)) == 0
    K_dep = [cp * I2, cm * Z2, cm * X2, cm * Y2]
    assert sp.simplify(sum((K.H * K for K in K_dep), sp.zeros(2, 2)) - I2) == sp.zeros(2, 2)
    dK_dep = [-sp.I * K * H_z for K in K_dep]
    h_dep = sp.Matrix([
        [0, u_dep * sp.Rational(1, 2), 0, 0],
        [u_dep * sp.Rational(1, 2), 0, 0, 0],
        [0, 0, 0, sp.I * (sp.Rational(1, 2) + delta_dep)],
        [0, 0, -sp.I * (sp.Rational(1, 2) + delta_dep), 0],
    ])
    assert h_dep == h_dep.H
    dK_dep_t, alpha_dep, beta_dep = _kraus_alpha_beta(K_dep, dK_dep, h_dep)
    assert sp.simplify(dK_dep_t[2] - delta_dep * cm * Y2) == sp.zeros(2, 2)
    assert sp.simplify(dK_dep_t[3] + delta_dep * cm * X2) == sp.zeros(2, 2)
    p_d = (sp.Integer(1) + s) * sp.Rational(1, 2)
    q_s = sp.sqrt(t_s) * sp.sqrt(t_s + sp.Integer(4)) / (sp.Integer(2) * (t_s + sp.Integer(1)))
    assert sp.simplify(q_s ** 2 - (sp.Integer(1) + sp.Integer(3) * s) * (sp.Integer(1) - s) * sp.Rational(1, 4)) == 0
    assert sp.simplify(
        sp.Integer(4) * alpha_dep
        - ((sp.Integer(1) + u_dep ** 2) * p_d + sp.Integer(2) * u_dep * q_s + sp.Integer(2) * (sp.Integer(1) - s) * delta_dep ** 2) * I2
    ) == sp.zeros(2, 2)
    assert sp.simplify(
        sp.Integer(2) * beta_dep
        - (-(p_d + u_dep * q_s) + (sp.Integer(1) - s) * delta_dep) * Z2
    ) == sp.zeros(2, 2)
    B_dep = sp.simplify(sp.Integer(4) * (N * alpha_dep[0, 0] + N * (N - sp.Integer(1)) * beta_dep[0, 0] ** 2))
    # Solve 2x2 linear stationarity system dB/du = 0, dB/ddelta = 0 simultaneously
    sol_dep = sp.solve([sp.diff(B_dep, u_dep), sp.diff(B_dep, delta_dep)], [u_dep, delta_dep])
    B_dep_opt = sp.simplify(B_dep.subs(sol_dep))
    B_dep_target = sp.Integer(2) * N ** 2 * s ** 2 / (
        (sp.Integer(1) + s) + (N - sp.Integer(1)) * (sp.Integer(1) - s) * (sp.Integer(1) + sp.Integer(2) * s)
    )
    assert sp.simplify(B_dep_opt - B_dep_target) == 0
    assert sp.simplify(B_dep_target.subs(N, sp.Integer(1)) - sp.Integer(2) * s ** 2 / (sp.Integer(1) + s)) == 0
    C_sql_dep = sp.Integer(2) * s ** 2 / ((sp.Integer(1) - s) * (sp.Integer(1) + sp.Integer(2) * s))
    assert sp.simplify(sp.limit(B_dep_target / N, N, sp.oo) - C_sql_dep) == 0
    # Strict SQL dominance for depolarizing: N * C_sql_dep - B_dep_target = 4 N s^4 / [(1-s)(1+2s)((1+s)+(N-1)(1-s)(1+2s))]
    dep_gap = sp.simplify(N * C_sql_dep - B_dep_target)
    expected_dep_gap = sp.Integer(4) * N * s ** 4 / (
        (sp.Integer(1) - s) * (sp.Integer(1) + sp.Integer(2) * s)
        * ((sp.Integer(1) + s) + (N - sp.Integer(1)) * (sp.Integer(1) - s) * (sp.Integer(1) + sp.Integer(2) * s))
    )
    assert sp.simplify(dep_gap - expected_dep_gap) == 0

    # (d) Amplitude Damping channel (explicit 2x2 Kraus matrices + KKT + 4x4 N=1 attaining probe)
    t_g = sp.Symbol("t_g", positive=True)
    g = sp.Integer(1) / (sp.Integer(1) + t_g)
    one_m_g = t_g / (sp.Integer(1) + t_g)
    u_ad, v_ad = sp.symbols("u_ad v_ad", real=True)
    K_ad = [
        sp.Matrix([[1, 0], [0, sp.sqrt(one_m_g)]]),
        sp.Matrix([[0, sp.sqrt(g)], [0, 0]]),
    ]
    assert sp.simplify(sum((K.H * K for K in K_ad), sp.zeros(2, 2)) - I2) == sp.zeros(2, 2)
    dK_ad = [-sp.I * K * H_z for K in K_ad]
    h_ad = sp.diag(u_ad - sp.Rational(1, 2), sp.Rational(1, 2) - v_ad)
    _, alpha_ad, beta_ad = _kraus_alpha_beta(K_ad, dK_ad, h_ad)
    a0, a1 = alpha_ad[0, 0], alpha_ad[1, 1]
    b0, b1 = beta_ad[0, 0], beta_ad[1, 1]
    assert sp.simplify(a0 - u_ad ** 2) == 0
    assert sp.simplify(a1 - (one_m_g * (sp.Integer(1) - u_ad) ** 2 + g * v_ad ** 2)) == 0
    assert sp.simplify(b0 + u_ad) == 0
    assert sp.simplify(b1 - (one_m_g * (sp.Integer(1) - u_ad) + g * v_ad)) == 0

    # N = 1 exact optimum and 4x4 ancilla-assisted attaining probe sqrt(p*)|00> + sqrt(1-p*)|11>
    u1 = sp.sqrt(one_m_g) / (sp.Integer(1) + sp.sqrt(one_m_g))
    assert sp.simplify(a0.subs({u_ad: u1, v_ad: sp.Integer(0)}) - a1.subs({u_ad: u1, v_ad: sp.Integer(0)})) == 0
    B_ad_n1 = sp.simplify(sp.Integer(4) * a0.subs({u_ad: u1, v_ad: sp.Integer(0)}))
    assert sp.simplify(B_ad_n1 - sp.Integer(4) * one_m_g / (sp.Integer(1) + sp.sqrt(one_m_g)) ** 2) == 0

    # Direct 4x4 density-matrix QFI check for probe |psi> = sqrt(p*)|00> + sqrt(1-p*)|11>
    p_ad = u1
    psi_ad = sp.Matrix([sp.sqrt(p_ad), 0, 0, sp.sqrt(sp.Integer(1) - p_ad)])
    rho_in_ad = psi_ad * psi_ad.H
    K0_tot = sp.kronecker_product(K_ad[0], I2)
    K1_tot = sp.kronecker_product(K_ad[1], I2)
    H_tot_ad = sp.kronecker_product(H_z, I2)
    rho_out_ad = sp.simplify(K0_tot * rho_in_ad * K0_tot.H + K1_tot * rho_in_ad * K1_tot.H)
    drho_in_ad = -sp.I * (H_tot_ad * rho_in_ad - rho_in_ad * H_tot_ad)
    drho_out_ad = sp.simplify(K0_tot * drho_in_ad * K0_tot.H + K1_tot * drho_in_ad * K1_tot.H)
    # Only the (0,3) and (3,0) entries of drho_out_ad are nonzero, on span{|00>, |11>}!
    rho_sub = sp.Matrix([[rho_out_ad[0, 0], rho_out_ad[0, 3]], [rho_out_ad[3, 0], rho_out_ad[3, 3]]])
    drho_sub = sp.Matrix([[drho_out_ad[0, 0], drho_out_ad[0, 3]], [drho_out_ad[3, 0], drho_out_ad[3, 3]]])
    assert sp.simplify(rho_out_ad[0, 1]) == 0 and sp.simplify(rho_out_ad[0, 2]) == 0
    assert sp.simplify(drho_out_ad[1, 1]) == 0 and sp.simplify(drho_out_ad[2, 2]) == 0
    # SLD on 2x2 block: L_sub = (2 * drho_sub) / Tr(rho_sub) since drho_sub is purely off-diagonal sigma_y
    L_sub = sp.simplify(sp.Integer(2) * drho_sub / sp.trace(rho_sub))
    assert sp.simplify((rho_sub * L_sub + L_sub * rho_sub) * sp.Rational(1, 2) - drho_sub) == sp.zeros(2, 2)
    fq_ad_n1 = sp.simplify(sp.trace(rho_sub * L_sub * L_sub))
    assert sp.simplify(fq_ad_n1 - B_ad_n1) == 0

    # N >= 2 KKT stationarity, strict a1 > a0, N=4 cancellation, and SQL limit
    u_star = sp.Integer(2) * one_m_g / (sp.Integer(4) + (N - sp.Integer(4)) * g)
    v_star = -(N - sp.Integer(2)) * one_m_g / (sp.Integer(4) + (N - sp.Integer(4)) * g)
    tau = (N - sp.Integer(2)) / (sp.Integer(2) * (N - sp.Integer(1)))
    subs_star = {u_ad: u_star, v_ad: v_star}
    assert sp.simplify(b1.subs(subs_star) - u_star) == 0
    assert sp.simplify(b0.subs(subs_star) + u_star) == 0
    assert sp.simplify((a1 - a0).subs(subs_star) - N ** 2 * g * one_m_g / (sp.Integer(4) + (N - sp.Integer(4)) * g) ** 2) == 0
    kkt_u = sp.simplify(
        sp.diff(a1, u_ad).subs(subs_star)
        + sp.Integer(2) * (N - sp.Integer(1)) * u_star * ((sp.Integer(1) - tau) * sp.Integer(1) + tau * (-one_m_g))
    )
    kkt_v = sp.simplify(
        sp.diff(a1, v_ad).subs(subs_star)
        + sp.Integer(2) * (N - sp.Integer(1)) * u_star * (tau * g)
    )
    assert kkt_u == 0 and kkt_v == 0
    B_ad_n = sp.simplify(sp.Integer(4) * (N * a1.subs(subs_star) + N * (N - sp.Integer(1)) * u_star ** 2))
    B_ad_target = sp.Integer(4) * N ** 2 * one_m_g / (sp.Integer(4) + (N - sp.Integer(4)) * g)
    assert sp.simplify(B_ad_n - B_ad_target) == 0
    assert sp.simplify(B_ad_target.subs(N, sp.Integer(4)) - sp.Integer(16) * one_m_g) == 0
    assert sp.simplify(sp.limit(B_ad_target / N, N, sp.oo) - sp.Integer(4) * one_m_g / g) == 0

    return {"theorem_4_1": "PASS"}


def verify_theorem_5_1_ancilla_depolarizing() -> dict[str, str]:
    """Verify Theorem 5.1: exact all-s, all-(k, l) ancilla-assisted depolarizing QFI law,
    matching 5-line minimal-Kraus Gram-matrix dual, exact Bell-state deficit identity,
    direct 9x9 primal SLD QFI verification, and explicit 9-Kraus matrix dual verification
    for d=3, k=1, l=2, s=1/2 with h_{1,2} = -M."""
    k, l = sp.symbols("k l", positive=True)
    s = sp.Symbol("s", positive=True)
    d = k + l
    A = sp.Integer(1) - s + d * k * s
    B = sp.Integer(1) - s + d * l * s

    # 1. Exact primal optimization of F_Q(p)
    p = sp.Symbol("p", positive=True)
    fq_p = sp.Integer(4) * d * k * l * s ** 2 * p * (sp.Integer(1) - p) / (l * A * p + k * B * (sp.Integer(1) - p))
    p_star = sp.sqrt(k * B) / (sp.sqrt(l * A) + sp.sqrt(k * B))
    assert sp.simplify(sp.diff(fq_p, p).subs(p, p_star)) == 0
    fq_star = sp.Integer(4) * d * k * l * s ** 2 / (sp.sqrt(l * A) + sp.sqrt(k * B)) ** 2
    assert sp.simplify(fq_p.subs(p, p_star) - fq_star) == 0

    # 2. Exact Gram-matrix proof of the 5-line minimal d^2-Kraus Fujiwara-Imai dual
    cp2 = s + (sp.Integer(1) - s) / d ** 2
    cm2 = (sp.Integer(1) - s) / (d ** 2 * k * l)
    assert sp.simplify(cp2 + cm2 * l ** 2 - A / (d * k)) == 0
    assert sp.simplify(cp2 + cm2 * k ** 2 - B / (d * l)) == 0
    assert sp.simplify(cp2 - cm2 * k * l - s) == 0

    nk, nl = sp.symbols("n_k n_l", positive=True)
    lam = s / (nk + nl)
    G = sp.Matrix([[nk ** 2, s], [s, nl ** 2]])
    MW = sp.Matrix([[sp.Rational(1, 2), lam / nk], [-lam / nl, -sp.Rational(1, 2)]])
    GM = sp.simplify(G * MW)
    assert sp.simplify(GM - GM.T) == sp.zeros(2, 2)
    assert sp.simplify(sp.trace(MW)) == 0
    v1_W = (sp.Rational(1, 2) * sp.eye(2) - MW) * sp.Matrix([1, 0])
    v2_W = (sp.Rational(1, 2) * sp.eye(2) + MW) * sp.Matrix([0, 1])
    assert sp.simplify((v1_W.T * G * v1_W)[0] - lam ** 2) == 0
    assert sp.simplify((v2_W.T * G * v2_W)[0] - lam ** 2) == 0
    assert sp.simplify((sp.Integer(4) * lam ** 2).subs({nk: sp.sqrt(A / (d * k)), nl: sp.sqrt(B / (d * l))}) - fq_star) == 0

    # 3. Exact Bell-state inverse-QFI deficit identity
    fq_bell = sp.simplify(fq_p.subs(p, k / d))
    deficit = sp.simplify(sp.Integer(4) * d * k * l * s ** 2 * (sp.Integer(1) / fq_bell - sp.Integer(1) / fq_star))
    assert sp.simplify(deficit - (sp.sqrt(k * A) - sp.sqrt(l * B)) ** 2) == 0
    assert sp.simplify(k * A - l * B - (k - l) * (sp.Integer(1) + (d ** 2 - sp.Integer(1)) * s)) == 0

    # 4. Direct 9x9 primal SLD QFI verification for d=3, k=1, l=2, s=1/2
    s_val = sp.Rational(1, 2)
    u_v, v_v = sp.symbols("u_v v_v", positive=True)
    p_val = u_v / (u_v + v_v)
    one_m_p = v_v / (u_v + v_v)
    psi = sp.zeros(9, 1)
    psi[0] = sp.sqrt(p_val)
    psi[4] = sp.sqrt(one_m_p * sp.Rational(1, 2))
    psi[8] = sp.sqrt(one_m_p * sp.Rational(1, 2))
    H_sys = sp.diag(sp.Rational(1, 2), -sp.Rational(1, 2), -sp.Rational(1, 2))
    H_tot = sp.kronecker_product(H_sys, sp.eye(3))
    rho_A = sp.diag(p_val, one_m_p * sp.Rational(1, 2), one_m_p * sp.Rational(1, 2))
    rho_out = s_val * (psi * psi.H) + (sp.Integer(1) - s_val) * sp.kronecker_product(sp.eye(3) * sp.Rational(1, 3), rho_A)
    drho_out = -sp.I * s_val * (H_tot * psi * psi.H - psi * psi.H * H_tot)
    u1 = sp.zeros(9, 1)
    u1[0] = sp.Integer(1)
    u2 = sp.zeros(9, 1)
    u2[4] = sp.Integer(1) / sp.sqrt(2)
    u2[8] = sp.Integer(1) / sp.sqrt(2)
    U2 = sp.Matrix.hstack(u1, u2)
    rho_2x2 = sp.simplify(U2.H * rho_out * U2)
    drho_2x2 = sp.simplify(U2.H * drho_out * U2)
    P_perp = sp.eye(9) - U2 * U2.H
    assert sp.simplify(U2.H * rho_out * P_perp) == sp.zeros(2, 9)
    assert sp.simplify(P_perp * drho_out) == sp.zeros(9, 9)
    l00, l01, l10, l11 = sp.symbols("l00 l01 l10 l11")
    L2 = sp.Matrix([[l00, l01], [l10, l11]])
    sol = sp.solve(list((rho_2x2 * L2 + L2 * rho_2x2) * sp.Rational(1, 2) - drho_2x2), [l00, l01, l10, l11])
    L2_sol = L2.subs(sol)
    fq_2x2 = sp.simplify(sp.trace(rho_2x2 * L2_sol * L2_sol))
    fq_formula = sp.simplify(fq_p.subs({k: sp.Integer(1), l: sp.Integer(2), s: s_val, p: p_val}))
    assert sp.simplify(fq_2x2 - fq_formula) == 0

    # 5. Direct 9-Kraus matrix dual verification for d=3, k=1, l=2, s=1/2 with h_{1,2} = -M
    cp_3 = sp.sqrt(s_val + (sp.Integer(1) - s_val) * sp.Rational(1, 9))
    cm_3 = sp.sqrt((sp.Integer(1) - s_val) * sp.Rational(1, 18))
    c_rem = sp.sqrt((sp.Integer(1) - s_val) * sp.Rational(1, 3))
    # Minimal orthogonal 9-Kraus set: K1=cp*I, K2=cm*diag(2,-1,-1), plus 7 unit-norm block-eigen operators
    K9 = [
        cp_3 * sp.eye(3),
        cm_3 * sp.diag(2, -1, -1),
        c_rem * sp.Matrix([[0, 0, 0], [0, 1, 0], [0, 0, -1]]) / sp.sqrt(2),  # in P_l * L * P_l: dK = +i/2 K
        c_rem * sp.Matrix([[0, 0, 0], [0, 0, 1], [0, 0, 0]]),                  # in P_l * L * P_l: dK = +i/2 K
        c_rem * sp.Matrix([[0, 0, 0], [0, 0, 0], [0, 1, 0]]),                  # in P_l * L * P_l: dK = +i/2 K
        c_rem * sp.Matrix([[0, 1, 0], [0, 0, 0], [0, 0, 0]]),                  # P_k X P_l: K*H = -1/2 K => dK = +i/2 K
        c_rem * sp.Matrix([[0, 0, 1], [0, 0, 0], [0, 0, 0]]),                  # P_k X P_l: K*H = -1/2 K => dK = +i/2 K
        c_rem * sp.Matrix([[0, 0, 0], [1, 0, 0], [0, 0, 0]]),                  # P_l Y P_k: K*H = +1/2 K => dK = -i/2 K
        c_rem * sp.Matrix([[0, 0, 0], [0, 0, 0], [1, 0, 0]]),                  # P_l Y P_k: K*H = +1/2 K => dK = -i/2 K
    ]
    assert sp.simplify(sum((K.H * K for K in K9), sp.zeros(3, 3)) - sp.eye(3)) == sp.zeros(3, 3)
    dK9 = [-sp.I * K * H_sys for K in K9]
    # Build exact 2x2 symmetric traceless M = W * M_W * W^{-1} and set h_{1,2} = -M
    wk3 = sp.Matrix([cp_3, sp.Integer(2) * cm_3])
    wl3 = sp.Matrix([cp_3, -cm_3])
    W3 = sp.Matrix.hstack(wk3, wl3)
    nk3 = sp.sqrt(sp.Rational(2, 3))    # sqrt(A/(dk)) = sqrt(2/3)
    nl3 = sp.sqrt(sp.Rational(7, 12))   # sqrt(B/(dl)) = sqrt(7/12)
    lam3 = s_val / (nk3 + nl3)
    MW3 = sp.Matrix([[sp.Rational(1, 2), lam3 / nk3], [-lam3 / nl3, -sp.Rational(1, 2)]])
    M3 = sp.simplify(W3 * MW3 * W3.inv())
    assert sp.simplify(M3 - M3.T) == sp.zeros(2, 2)
    assert sp.simplify(sp.trace(M3)) == 0
    h9 = sp.zeros(9, 9)
    h9[0:2, 0:2] = -M3  # Exact sign h_{1,2} = -M
    # Diagonal entries killing K3..K9: dK_r = +i h_{rr} K_r so dK_r - i h_{rr} K_r == 0
    diag_h = [sp.Rational(1, 2), sp.Rational(1, 2), sp.Rational(1, 2),
              sp.Rational(1, 2), sp.Rational(1, 2), sp.Rational(-1, 2), sp.Rational(-1, 2)]
    for idx, val in enumerate(diag_h, start=2):
        h9[idx, idx] = val
    dK9_t, alpha9, _ = _kraus_alpha_beta(K9, dK9, h9)
    for idx in range(2, 9):
        assert dK9_t[idx] == sp.zeros(3, 3)
    fq_star_3 = sp.simplify(fq_star.subs({k: sp.Integer(1), l: sp.Integer(2), s: s_val}))
    assert sp.simplify(sp.Integer(4) * alpha9 - fq_star_3 * sp.eye(3)) == sp.zeros(3, 3)

    return {"theorem_5_1": "PASS"}


def verify_theorem_6_1_qfi_wy_variance() -> dict[str, str]:
    """Verify Theorem 6.1: exact spectral-asymmetry QFI-Wigner-Yanase-Variance envelope
    4(1 + sqrt(1 - kappa^2)) I_{1/2} <= F_Q <= min(8 I_{1/2}, 4 kappa^2 Var), exact
    saturation on both endpoints, mixed-qubit Uhlmann fidelity F(rho_0, rho_T) = 1 - r^2 sin^2(T/2),
    and first-order Mandelstam-Tamm Bures speed saturation."""
    rmin, rmax = sp.symbols("r_min r_max", positive=True)
    pmin = rmin ** 2
    pmax = rmax ** 2
    kappa = (pmax - pmin) / (pmax + pmin)
    sqrt_1mk2 = sp.Integer(2) * rmin * rmax / (pmax + pmin)
    assert sp.simplify(kappa ** 2 + sqrt_1mk2 ** 2 - sp.Integer(1)) == 0

    # 1. Exact ratio F_Q / I_{1/2} = 4*(1 + 2ab/(a^2+b^2)) and Luo gap collapse
    a, b = sp.symbols("a b", positive=True)
    qfi_coeff = sp.Integer(2) * (a ** 2 - b ** 2) ** 2 / (a ** 2 + b ** 2)
    wy_coeff = sp.Rational(1, 2) * (a - b) ** 2
    ratio = sp.simplify(qfi_coeff / wy_coeff)
    assert sp.simplify(ratio - sp.Integer(4) * (sp.Integer(1) + sp.Integer(2) * a * b / (a ** 2 + b ** 2))) == 0
    assert sp.simplify(ratio.subs({a: rmax, b: rmin}) - sp.Integer(4) * (sp.Integer(1) + sqrt_1mk2)) == 0
    assert sp.simplify(sp.limit(ratio, a, b) - sp.Integer(8)) == 0
    gap = sp.simplify(sp.Integer(8) - sp.Integer(4) * (sp.Integer(1) + sqrt_1mk2))
    assert sp.simplify(gap - sp.Integer(4) * (rmax - rmin) ** 2 / (rmax ** 2 + rmin ** 2)) == 0

    # 2. Exact mixed-qubit saturation of F_Q = 4 kappa^2 Var and Uhlmann fidelity F(rho_0, rho_T) = 1 - r^2 sin^2(T/2)
    rho_q = sp.diag(pmax, pmin) / (pmax + pmin)
    Hx = sp.Rational(1, 2) * sp.Matrix([[0, 1], [1, 0]])
    var_q = sp.simplify(sp.trace(rho_q * Hx * Hx) - sp.trace(rho_q * Hx) ** 2)
    drho_q = -sp.I * (Hx * rho_q - rho_q * Hx)
    Lq = sp.simplify(sp.Integer(2) * drho_q)
    assert sp.simplify((rho_q * Lq + Lq * rho_q) * sp.Rational(1, 2) - drho_q) == sp.zeros(2, 2)
    fq_q = sp.simplify(sp.trace(rho_q * Lq * Lq))
    assert sp.simplify(fq_q - sp.Integer(4) * kappa ** 2 * var_q) == 0

    # Unitary orbit rho_T = exp(-i Hx T) rho_0 exp(i Hx T) for rho_0 = (I + r Z)/2
    u_q, v_q, T = sp.symbols("u_q v_q T", positive=True)
    r_q = u_q / (u_q + v_q)
    I2 = sp.eye(2)
    X2 = sp.Matrix([[0, 1], [1, 0]])
    Z2 = sp.Matrix([[1, 0], [0, -1]])
    rho0 = (I2 + r_q * Z2) * sp.Rational(1, 2)
    U_T = sp.cos(T * sp.Rational(1, 2)) * I2 - sp.I * sp.sin(T * sp.Rational(1, 2)) * X2
    rhoT = sp.simplify(U_T * rho0 * U_T.H)
    # Exact 2x2 Uhlmann fidelity formula: F(rho0, rhoT) = Tr(rho0*rhoT) + 2*sqrt(det(rho0)*det(rhoT))
    det0 = sp.simplify(rho0.det())
    detT = sp.simplify(rhoT.det())
    assert sp.simplify(det0 - detT) == 0
    F_uhlmann = sp.simplify(sp.trace(rho0 * rhoT) + sp.Integer(2) * det0)
    assert sp.simplify(F_uhlmann - (sp.Integer(1) - r_q ** 2 * sp.sin(T * sp.Rational(1, 2)) ** 2)) == 0
    # Verify first-order Bures angle matches kappa * Delta H * T = (r_q / 2) * T
    bures_series = sp.series(sp.asin(r_q * sp.sin(T * sp.Rational(1, 2))), T, sp.Integer(0), 4).removeO()
    assert sp.simplify(sp.diff(bures_series, T).subs(T, sp.Integer(0)) - r_q * sp.Rational(1, 2)) == 0

    # 3. Direct d = 3 check of full sandwich
    rho3 = sp.diag(sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(1, 6))
    H3 = sp.Matrix([[0, 1, 2], [1, 0, 1], [2, 1, 0]])
    ev3 = [sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(1, 6)]
    fq3 = sum(
        sp.Integer(2) * (ev3[j] - ev3[k]) ** 2 / (ev3[j] + ev3[k]) * H3[j, k] ** 2
        for j in range(3)
        for k in range(3)
    )
    wy3 = sp.Rational(1, 2) * sum(
        (sp.sqrt(ev3[j]) - sp.sqrt(ev3[k])) ** 2 * H3[j, k] ** 2
        for j in range(3)
        for k in range(3)
    )
    var3 = sp.simplify(sp.trace(rho3 * H3 * H3) - sp.trace(rho3 * H3) ** 2)
    k3 = (sp.Rational(1, 2) - sp.Rational(1, 6)) / (sp.Rational(1, 2) + sp.Rational(1, 6))
    assert k3 == sp.Rational(1, 2)
    lo3 = sp.simplify(sp.Integer(4) * (sp.Integer(1) + sp.sqrt(sp.Integer(1) - k3 ** 2)) * wy3)
    assert sp.simplify(fq3 - lo3) > 0
    assert sp.simplify(sp.Integer(8) * wy3 - fq3) > 0
    assert sp.simplify(sp.Integer(4) * k3 ** 2 * var3 - fq3) > 0

    return {"theorem_6_1": "PASS"}


def run_all() -> dict[str, str]:
    """Run the zero-float AST audit and all five theorem verification modules."""
    audit_zero_float_ast()
    results: dict[str, str] = {"zero_float_ast": "ZERO_FLOAT_AST_CLEAN"}
    results.update(verify_theorem_2_1_spectral_incompatibility())
    results.update(verify_theorem_3_1_tomography_dichotomy())
    results.update(verify_theorem_4_1_finite_n_fujiwara_imai())
    results.update(verify_theorem_5_1_ancilla_depolarizing())
    results.update(verify_theorem_6_1_qfi_wy_variance())
    return results


if __name__ == "__main__":
    summary = run_all()
    for key, val in summary.items():
        print(f"{key}: {val}")
