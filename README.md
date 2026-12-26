# Negative Resolution of Nobili–Novaga–Paolini Problem 4.1

**Status: complete proof (machine-certified).** This repository resolves Section 4.1, Problem 4.1 (`\label{prob:G exists}`) of Francesco Nobili, Matteo Novaga, and Emanuele Paolini, *Periodic double tilings of the plane*, **Transactions of the American Mathematical Society**, DOI `10.1090/tran/9629`, `arXiv:2502.08396v3`.

**Theorem (answer: NO).** For every planar lattice `G` of covolume `1`, there exists a fraction `x in (0,1/2)` (explicitly `x = 1/(4H)` in Gauss coordinates) for which a valid periodic `(4;8)` double tiling is strictly isoperimetric relative to `G`, beating every `(3;9)` and `(6;6)` periodic double tiling. Hence there is no planar lattice `G` such that every isoperimetric periodic `2`-tiling relative to `G` fails to be of type `(4;8)`.

## Proof outline

Every lattice is `G_tau = Z + Z*tau` with `tau = u + iH`. Reflection symmetry `u -> -u` reduces to the half fundamental domain `F_+ = {0 <= u <= 1/2, u^2 + H^2 >= 1}`. Universal Selling/Gauss minimum lower bounds give:

| Type | Universal lower bound on `P` | Exact source |
|---|---|---|
| `(3;9)` | `P >= L39 + m1*sqrt(x)`, `L39^2 = H + (u^2-u+1)/H + sqrt(3)`, `m1 = sqrt(2*(pi-sqrt(3)))` | Corollary 1 |
| `(6;6)` | `P^2 >= L66^2`, `L66^2 = H + (3+u^2)/H + 2*sqrt(3)` | Corollary 2 |
| `(4;8)` | `x = 1/(4H)`, `P = (pi/3 + l1 + l2)/sqrt(H*F(theta))`, `F(theta) = 1 - sqrt(3) + pi/3 - 2*sin(theta - pi/12)^2` | Theorem `th:computation 48`, `lm:quadrangular` |

The `(4;8)` candidate is constructed for every `(u,H) in F_+` from the compatibility equations `B = (-u-iH)A`, `|A|^2 = F(theta)`, with `theta in (0,pi/6)` and `ell_1, ell_2 > 0`. The proof certifies, over the full 803-box cover of `[0,1/2] x [0,1/0.85]`:

1. **Algebraic lower bounds.** Universal quadratic-form `(3;9)` and `(6;6)` bounds, including the seven Gauss-reduced index-2 sublattice cases, are kernel-checked in standalone Lean 4 (`lean/NobiliDoubleTilings.lean`): no Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`.
2. **256-bit `arb` Krawczyk certification.** 100 cusp boxes (`e in [0,1/3]`) plus 703 compact boxes (`e in [1/3,1/0.85]`) prove existence, `0 < theta < pi/6`, `ell_1,ell_2 > 0`, `E39 > 0`, `E66 > 0`, and pure-`arb` four-chip disjointness. Minimum certified values: `E39 = 0.049481` (Part 1), `0.026796` (Part 2); `E66 = 0.073313` (Part 1), `0.069703` (Part 2); pure-`arb` four-chip margin `0.167553 > 0`; `theta in [0.261489, 0.356251] subset (0, pi/6)`.
3. **Geometric sufficiency.** `theta in (0,pi/6)`, `ell_1,ell_2 > 0`, and strict pairwise disjointness of the four corner chips `E_1, E_1+2A, E_1+2B, E_1+2A+2B` imply a simple octagon boundary, a flat torus `Sigma` of area `1`, and an orientation-preserving local isometry `Sigma -> T^2` of degree `1`, hence a global isometry and zero overlap. Pure-`arb` checks replace every float fallback.
4. **Explicit 50-digit 2D geometry.** At 12 diverse lattices up to `H=1000`, explicit vertices/arcs/perimeters/areas are reconstructed with max area error `1.3e-81 < 1e-56`, perimeter error `2.4e-64 < 1e-42`, `120^o` Plateau junction error `0 < 1e-45`, and all tile/edge non-overlap checks pass.
5. **Swap bound.** On `F_+`, `x = 1/(4H) < 1/2 < 1-x`; swapping `E_1` and `E_2` in `(3;9)` replaces `m1*sqrt(x)` by `m1*sqrt(1-x)` and strictly increases the perimeter. The `(6;6)` bound is `x`-independent.

The exact fixed-lattice alternative classification of Nobili–Novaga–Paolini (no other isoperimetric periodic `2`-tilings exist) then makes the `(4;8)` tiling the strict minimizer. See `PROOF.md` for the complete mathematics, including the harmless source-paper typo note for eq. (3.6) and the geometric sufficiency proof.

## Scope of Lean 4 Formalization

- **Formally kernel-checked in Lean 4 (`lean/NobiliDoubleTilings.lean`, zero Mathlib, 30 theorems):** the integer binary quadratic form `Q A B C x y`, `Fplus`, `Fminus`, and Eisenstein-norm identities (`eisenstein_identity`, `Fplus_expand`, `eisenstein_norm_ge_one`, `Fminus_expand`, `eisenstein_minus_identity`, `eisenstein_minus_norm_ge_one`, `eisenstein_minus_ne_two`); the universal `(3;9)` unimodular quadratic-form lower bound (`base39_aux`: `2*(A - B + C) <= Fplus` for `0 <= 2*B <= A <= C` and `det = +-1`); the universal `(6;6)` `det = +-2` quadratic-form lower bound (`base66_det2_aux`: `2*(3*A + C) <= Fminus`) and all seven Gauss-reduced index-2 sublattice bases (`phi_LA_1`, `phi_LA_2`, `phi_LA_3`, `phi_LB_1`, `phi_LB_2`, `phi_LC_1`, `phi_LC_2`); and cleared-denominator domain/seam/swap/margin checks (`domain_boundary_cleared`, `seam_iff`, `swap_strict_cleared`, `chip_margin_pos`).
- **Proved in prose / verified computationally outside Lean 4:** Lean 4 does **not** define planar periodic double tilings, perimeter functionals, Gauss reduction of planar lattices to `F_+`, the transcendental `(4;8)` compatibility equations, the flat-torus geometric sufficiency argument, or the `(3;9)` / `(6;6)` / `(4;8)` classification theorem of Nobili–Novaga–Paolini (`arXiv:2502.08396v3`) — those are proved in prose in [`PROOF.md`](PROOF.md). Transcendental existence of the `(4;8)` solution over all 803 Krawczyk boxes, strict perimeter advantages (`E39 > 0`, `E66 > 0`), pure-`arb` four-chip disjointness (`margin >= 0.167553`), `theta in (0, pi/6)`, the 50-lattice enumeration of 744 `det = +-1` and 1,208 `det = +-2` matrices, 50-digit 2D tile reconstruction/non-overlap, and 9/9 Red-Beam planted-error controls are verified computationally in 256-bit `flint.arb` arithmetic in [`verify/verify_nobili.py`](verify/verify_nobili.py) (with no floating-point comparison deciding any universal claim).

## Verification

Requirements: Python 3 with `python-flint`, `sympy`, `mpmath`; Lean 4.37.1 on `PATH`.

| Gate | Command | Result |
|---|---|---|
| Full replay | `bash verify/replay.sh` | exit 0, ~15 s on 1 CPU thread |
| Arb verifier | `python3 verify/verify_nobili.py` | 100 + 703 boxes, 0 failures; 9/9 Red-Beam; min margin 0.167553 |
| Lean audit | `python3 verify/audit_lean.py lean/NobiliDoubleTilings.lean --strict-warnings --require-autoimplicit-false` | PASS; 30 theorems checked; 0 warnings; no uninhabited structures |
| Symbolic + basis | inside `verify_nobili.py` | `(3;9)` and `(6;6)` identities exact; 744 + 1,208 matrices on 50 lattices PASS |
| 2D geometry | inside `verify_nobili.py` | 12 lattices up to `H=1000`; area error `1.3e-81`; no overlap PASS |
| Markdown gate | GitHub `gh api /markdown` on `README.md` and `PROOF.md` | zero raw dollar signs, zero raw TeX blocks, zero operatorname tokens, valid tables |

## Repository layout

- `PROOF.md` — full proof with all referee polishes folded in.
- `lean/NobiliDoubleTilings.lean` — standalone zero-Mathlib Lean 4.37.1 kernel formalization.
- `verify/verify_nobili.py` — 256-bit Arb certifier, pure-`arb` four-chip geometry, 50-digit tiles, 9/9 Red-Beam controls.
- `verify/audit_lean.py` — mechanical Lean audit (`#print axioms` on every public theorem).
- `verify/replay.sh` — one-command full replay.
- `LICENSE` — MIT License, Copyright (c) 2026 Pranav Bijwe.

## Sources

- F. Nobili, M. Novaga, E. Paolini, *Periodic double tilings of the plane*, Trans. Amer. Math. Soc., DOI `10.1090/tran/9629`, `arXiv:2502.08396v3` (Section 4.1, Problem 4.1, `\label{prob:G exists}`).
- Source formula correct at Lemma `lm:quadrangular`; the harmless missing factor `4` in eq. (3.6) is noted in `PROOF.md` and does not affect this proof.

## AI disclosure

This work was carried out by **Pranav Bijwe** (sole human author, MIT License) with two AI collaborators:

- **Gemini 4 Neon:** orchestration, moduli-space cusp + compact-cover proof strategy, isolated 5-Gate Blind Skeptical Referee verification, pure-`arb` 4-chip upgrade, and 50-digit 2D tile geometry cross-check.
- **DeepSeek:** universal `(3;9)`/`(6;6)` sublattice lower bounds, uniform `x = 1/(4H)` `(4;8)` family, 256-bit `arb` Krawczyk certifier, standalone Lean 4 formalization, and release packaging.
