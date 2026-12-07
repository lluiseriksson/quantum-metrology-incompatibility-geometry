# Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-$N$ Channel-Extension Geometry

[![Verify Lean 4 & Zero-Float SymPy](https://github.com/lluiseriksson/quantum-metrology-incompatibility-geometry/actions/workflows/verify.yml/badge.svg)](https://github.com/lluiseriksson/quantum-metrology-incompatibility-geometry/actions/workflows/verify.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Licenses:** Manuscript under **CC-BY-4.0**; Lean 4 formalization and verification code under **MIT**.

## Overview

This repository accompanies the manuscript *Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-$N$ Channel-Extension Geometry* and provides a dual machine-checked verification suite:

1. **Theorem 2.1 (Spectral Incompatibility Ceiling & Odd-Parameter Holevo–SLD Parity):** Universal spectral bound $R(\rho) \le \kappa(\rho) := \frac{p_{\max}-p_{\min}}{p_{\max}+p_{\min}}$, canonical parity bound $C_H(J_Q)/C_{\mathrm{SLD}}(J_Q) \le 1 + \frac{p-1}{p}\kappa(\rho) \le 2 - \frac{1}{p} < 2$ for every odd $p = 2k+1$, and exact $D$-invariant saturation.
2. **Theorem 3.1 (Gill–Massar vs. Holevo Separation & $(d+1)$-vs.-$1$ Full-Tomography Dichotomy):** Exact $(d+1)$-fold collective advantage for maximally mixed full tomography ($p = d^2 - 1$, attained by any complex projective $2$-design) versus strictly zero collective advantage ($1\times$) for pure-state full tomography on $\mathbb{C}\mathbb{P}^{d-1}$ ($p = 2(d-1)$, explicitly attained by a $2$-basis Householder projective POVM for every $d \ge 2$), plus the exact Bloch-ball curve $9/(3 + 2r)$.
3. **Theorem 4.1 (Exact Non-Asymptotic Finite-$N$ Fujiwara–Imai Channel-Extension Laws):** Unified closed-form finite-$N$ QFI upper bounds across erasure, dephasing, qubit depolarizing ($\frac{2N^2 s^2}{(1+s)+(N-1)(1-s)(1+2s)}$, sharing the harmonic form $N^2 F_Q^{(1)}/(1+(N-1)/N^*)$ and matching the exact asymptotic SQL ceilings), and amplitude damping channels, including the exact convex KKT phase transition at $N = 1$ vs. $N \ge 2$ ($\tau = \frac{N-2}{2(N-1)} \in [0, 1/2)$) and exact $N = 4$ denominator cancellation $F_Q(\mathrm{AD}_\gamma^{\otimes 4}) \le 16(1 - \gamma)$.
4. **Theorem 5.1 (Exact All-$s$, All-$(k,\ell)$ Ancilla-Assisted Depolarizing Law & Bell-State Suboptimality):** Global primal-dual proof via a minimal $d^2$-Kraus Gram-matrix Fujiwara–Imai dual yielding $F_Q^{\mathrm{anc},*} = \frac{4 d k \ell s^2}{(\sqrt{\ell A} + \sqrt{k B})^2}$ and exact deficit identity $4 d k \ell s^2(F_Q(\ket{\Phi_d})^{-1} - (F_Q^{\mathrm{anc},*})^{-1}) = (\sqrt{k A} - \sqrt{\ell B})^2 \ge 0$, proving strict suboptimality of $\ket{\Phi_d}$ whenever $k \ne \ell$.
5. **Theorem 6.1 (Spectral-Asymmetry QFI–Wigner–Yanase–Variance Envelope & Speed Limit):** Exact bracket $4(1 + \sqrt{1 - \kappa^2}) I_{1/2} \le F_Q \le \min(8 I_{1/2}, 4\kappa^2\Var)$, quadratic collapse of Luo's factor-2 gap as $\kappa \to 0^+$, and the strictly tightened unitary speed limit $T \ge \frac{\arccos\sqrt{F(\rho_0,\rho_T)}}{\kappa(\rho_0)\Delta H_{\mathrm{std}}(\rho_0)}$.

## Repository Layout

- `lean/QuantumMetrologyGeometry.lean` — 26 substantive zero-Mathlib Lean 4.36.0 theorems (`0 sorry`, `-DwarningAsError=true`, core axioms only).
- `lean/AuditAxioms.lean` — 1:1 `#print axioms` audit across all 26 theorems.
- `scripts/verify_quantum_metrology_geometry.py` — Hardened AST-audited zero-float SymPy symbolic verification suite.
- `tests/test_quantum_metrology_geometry.py` — 6 `pytest` checks wrapping the AST audit and all 5 master theorems.
- `manuscript/main.tex` — Publication-grade LaTeX manuscript with Table 1 and dual-panel TikZ Figure 1.

## Reproducing All Checks

```bash
# Lean 4.36.0 standalone build & axiom audit
cd lean && lake build && lake env lean -DwarningAsError=true AuditAxioms.lean

# Zero-float AST audit & SymPy pytest suite
python scripts/verify_quantum_metrology_geometry.py
pytest -v
```
