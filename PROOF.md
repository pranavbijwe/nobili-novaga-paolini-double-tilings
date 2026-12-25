# Negative Resolution of Problem 4.1 of Nobili–Novaga–Paolini

**Target.** Francesco Nobili, Matteo Novaga, and Emanuele Paolini, *Periodic double tilings of the plane*, Trans. Amer. Math. Soc., DOI `10.1090/tran/9629`, `arXiv:2502.08396v3`, Section 4.1, Problem 4.1 (`\label{prob:G exists}`).

**Answer: NO.** For every planar lattice of covolume `1`, at the explicit fraction `x = 1/(4H)` there exists a valid periodic `(4;8)` double tiling strictly beating every `(3;9)` and `(6;6)` isoperimetric periodic double tiling. The proof combines kernel-checked Lean 4 algebra (`lean/NobiliDoubleTilings.lean`) with a 256-bit `flint.arb` interval certification (`verify/verify_nobili.py`); no floating-point comparison decides any universal claim.

## 1. Moduli space and fundamental domain

Up to rotation and scaling, every planar lattice is `G_tau = Z + Z tau`, where `tau = u + i H`. A reflection (complex conjugation) sends `u` to `-u` and preserves the isoperimetric problem, so after restricting to `u in [-1/2, 1/2]` we may take

```math
u \in [0, 1/2], \qquad H > 0.
```

Gauss reduction gives `|tau|^2 = u^2 + H^2 >= 1`; hence the full modular fundamental domain is the half-domain

```math
\mathcal{F}_+ = \{(u,H) : 0 \le u \le 1/2,\; u^2 + H^2 \ge 1\}.
```

Since `u <= 1/2`, every point of `mathcal{F}_+` has `H >= sqrt(3)/2 > 0.85`. The normalized perimeter and area fraction are

```math
P = \frac{\mathrm{Per}(\mathbf{T})}{\sqrt{H}}, \qquad x = \frac{\lvert E_1\rvert}{\lvert D\rvert} \in (0,1/2).
```

## 2. Universal lower bounds for `(3;9)` and `(6;6)`

Let `Lambda` be a rank-2 lattice with Gauss-reduced basis `(a,b)` satisfying `|a|^2 <= |b|^2`, `|2 a.b| <= |a|^2`, `a.b >= 0`, and positive determinant.

**Lemma 1 (2-D Selling/Gauss minimum).** For every positively oriented basis `(T_1,T_2)` of `Lambda`,

```math
S_+(T_1,T_2) := \lvert T_1\rvert^2 + \lvert T_2\rvert^2 + T_1 \cdot T_2
\;\ge\; \lvert a\rvert^2 + \lvert b\rvert^2 - a\cdot b.
```

*Proof.* Write `S_+ = Phi({T_1,T_2,-T_1-T_2})` with `Phi(V) = (1/2) sum_{v in V} |v|^2` for a superbase `v_1+v_2+v_3=0`. If `v_i.v_j > 0`, the Selling cut `{v_i,v_j,v_k} -> {v_i,-v_j,v_j-v_i}` is a superbase and decreases `Phi` by `2 v_i.v_j > 0`. Iteration terminates (values of `Phi` are discrete and bounded below) at an obtuse superbase `{w_1,w_2,w_3}` with all pairwise scalar products `<= 0`. Ordering `|w_1| <= |w_2| <= |w_3|` shows `(w_1,w_2)` is Gauss-reduced, since `w_3=-(w_1+w_2)` and `|w_3|^2 >= |w_2|^2` imply `|2 w_1.w_2| <= |w_1|^2`. By uniqueness of the Gauss-reduced pair up to signs and swap, `{|w_1|^2,|w_2|^2} = {|a|^2,|b|^2}` and the determinant fixes `|w_1.w_2| = |a.b|`. Hence `Phi(V) = |a|^2+|b|^2-a.b`. QED.

**Corollary 1 (fixed-lattice `(3;9)` bound).** For every `(3;9)` configuration on `G_tau` at fraction `x`,

```math
P_{(3;9)}(G_\tau,x) \ge L_{39}(u,H) + m_1\sqrt{x},
```

```math
L_{39}(u,H)^2 = H + \frac{u^2-u+1}{H} + \sqrt{3},
\qquad m_1 = \sqrt{2(\pi-\sqrt{3})}.
```

*Proof.* Extending the flat edges of `E_2` gives a `120^o` honeycomb with edge lengths `a,b,c`; its lattice basis is `g=-(b d_2+c d_3)`, `h=a d_1-c d_3` with `d_1=1`, `d_2=e^{i\pi/3}`, `d_3=e^{2i\pi/3}` and `det(g,h)=(sqrt(3)/2)(ab+bc+ca)=H`. The fixed-lattice perimeter formula (source Section 3, generalized from Theorem `th:computation 39`) is `P=(a+b+c)/sqrt(H)+m_1 sqrt(x)`. For `T_1=h`, `T_2=-g` (positively oriented, `T_1+T_2=h-g`), direct expansion gives

```math
F := \lvert T_1\rvert^2+\lvert T_2\rvert^2+\lvert T_1+T_2\rvert^2
= 2(a^2+b^2+c^2)+(ab+bc+ca),
```

and the exact identity `F/(2H)+sqrt(3) = (a+b+c)^2/H` (verified symbolically in `verify/verify_nobili.py`). Therefore

```math
P = \sqrt{F/(2H)+\sqrt{3}} + m_1\sqrt{x}
  = \sqrt{S_+(T_1,T_2)/H+\sqrt{3}} + m_1\sqrt{x}.
```

For `Lambda=G_tau`, the pair `(1,tau)` is Gauss-reduced with `1.tau=u in [0,1/2]` and `|tau|^2=u^2+H^2 >= 1`. Lemma 1 yields `S_+ >= 1+u^2+H^2-u`, giving the stated bound. QED.

**Corollary 2 (fixed-lattice `(6;6)` bound).** For every `(6;6)` configuration on `G_tau`,

```math
P_{(6;6)}(G_\tau,x)^2 \ge L_{66}(u,H)^2
:= H + \frac{3+u^2}{H} + 2\sqrt{3}.
```

*Proof.* In the fixed-lattice `(6;6)` representation (source Section 3, generalized from Theorem `th:computation 66`), there are `120^o` vectors `G=-(b d_2+c d_3)`, `V=S d_1-2c d_3`, with `D=det(G,V)=(sqrt(3)/2)(S(b+c)+2bc)=H` and `P=(S+2b+2c)/sqrt(D)`. Taking `T_1=2G`, `T_2=V` (so `det(T_1,T_2)=2D`), symbolic expansion gives

```math
P^2 = \frac{\lvert T_1\rvert^2+\lvert T_2\rvert^2+\lvert T_1-T_2\rvert^2}{2D}+2\sqrt{3}
= \frac{S_-(T_1,T_2)}{D}+2\sqrt{3},
```

where `S_-(T_1,T_2)=|T_1|^2+|T_2|^2-T_1.T_2`. Here `T_1,T_2` lie in an index-2 sublattice `L'` of `G_tau`, and `S_-(T_1,T_2)=S_+(T_2,-T_1)` is the positive Selling form of a basis of `L'`. By Lemma 1 its minimum is `Phi(L')` at a Gauss-reduced basis of `L'`. The three index-2 sublattices are `L_A=<2,tau>`, `L_B=<1,2 tau>`, `L_C=<2,tau-1>`. Writing `r=u^2+H^2 >= 1`, the seven Gauss-reduced regimes give:

- `L_A`: `(tau,tau-2)` if `r <= 4u`; `(tau,2)` if `4u <= r <= 4`; `(2,tau)` if `r >= 4`. Each gives `Phi_A = r-2u+4 = H^2+u^2+3+(1-2u) >= H^2+u^2+3`.
- `L_B`: `(1,2 tau)` if `u <= 1/4`; `(1,1-2 tau)` if `u >= 1/4`. Both give `Phi_B = 4r-2u+1 = H^2+u^2+3+(3r-2u-2) >= H^2+u^2+3`.
- `L_C`: `(tau-1,tau+1)` if `H^2 <= 3-2u-u^2`; `(tau-1,-2)` otherwise. Both give `Phi_C = r+3 = H^2+u^2+3`.

Hence `S_-(T_1,T_2) >= H^2+u^2+3` and `P^2 >= (H^2+u^2+3)/H + 2 sqrt(3) = L_{66}^2`. QED.

**Standalone Lean 4 formalization of the algebraic core.** `lean/NobiliDoubleTilings.lean` (zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`) proves in the kernel, by pure integer cleared-denominator arithmetic, the universal quadratic-form statements behind both corollaries: (i) for every integer `(A,B,C)` with `0 <= 2B <= A <= C` and every unimodular pair (`det = +-1`), `F_+(T_1,T_2) >= 2(A-B+C)`; (ii) for every integer pair with `det = +-2`, `F_-(T_1,T_2) >= 2(3A+C)`, with all seven reduced `L_A,L_B,L_C` bases evaluated exactly.

*Harmless source typo note.* In the source paper, eq. (3.6) drops a factor of `4` in the identity `r^2(a,a)=4a^2(2+\sqrt{3})`; this proof uses the exact formula from Lemma `lm:quadrangular` and is unaffected.

## 3. The global `(4;8)` candidate and sufficiency of four-chip disjointness

Fix the basis `M=(-1,0,0,1)` of `G_tau`, i.e. `G_1=-1`, `G_2=tau`, so `rho=G_2/G_1=-tau=-u-iH`, and choose

```math
x = \frac{1}{4H} = \frac{e}{4}, \qquad e=\frac{1}{H} \in [0, 1/0.85].
```

For a curvilinear quadrangle `E_1` with parameter `theta in (0,pi/6)`, set

```math
A_0=\sin(\pi/6-\theta)+i\sin\theta,\quad B_0=\overline{A_0},\quad
\alpha=\pi/6+\theta,\quad
A=A_0+\ell_1 e^{i\alpha},\quad B=B_0+\ell_2 e^{-i\alpha}.
```

The compatibility and area equations (source Theorem `th:computation 48`; cf. `lm:quadrangular`) are

```math
B=\rho A=(-u-iH)A, \qquad \lvert G_1\rvert^2 F(\theta)=4xH\lvert A\rvert^2,
```

```math
F(\theta)=1-\sqrt{3}+\frac{\pi}{3}-2\sin^2\left(\theta-\frac{\pi}{12}\right).
```

Since `|G_1|=1` and `4xH=1`, the area equation is exactly `|A|^2=F(theta)`, and the normalized perimeter is

```math
P_{(4;8)}=\frac{\pi/3+\ell_1+\ell_2}{\sqrt{H\,F(\theta)}}. \tag{2}
```

**Geometric sufficiency.** In normalized radius-1 coordinates, `E_1` is the intersection of the four closed unit disks centered at `(+C,0),(-C,0),(0,+D),(0,-D)`, where `C=a+sqrt(3)b`, `D=b+sqrt(3)a`, `a=sin(pi/6-theta)`, `b=sin(theta)`. The octagon `E_2` has four flat edges of lengths `2 ell_1, 2 ell_2` glued to four copies of `E_1` at the corners of a parallelogram. Let `n_2=(sin alpha, cos alpha)` be the unit normal to the flat edge `S_2`; the support width of `E_1` along `n_2` is `M_2 = a sin alpha + b cos alpha`, attained at `A_0` and `-A_0`. Direct algebra shows that the centers of the two corner chips adjacent to `S_2` lie at signed distances `M_2 + 2b cos alpha + 2 ell_1 sin(2 alpha) > M_2` and `M_2 + 2a sin alpha + 2 ell_1 sin(2 alpha) > M_2` from the opposite side line; symmetrically for the other pair. Thus no corner chip crosses an opposite side of the bounding parallelogram. Consequently, whenever `theta in (0,pi/6)`, `ell_1, ell_2 > 0`, and the four corner chips `E_1, E_1+2A, E_1+2B, E_1+2A+2B` are pairwise disjoint (equivalently `A, B, A+B, A-B` lie strictly outside `E_1`, since `E_1-E_1=2E_1`), the boundary `partial E_2` is a simple closed Jordan curve. Gluing `E_1` and `E_2` along identified edges yields a closed flat torus `Sigma` with cone angles `3 x 120^o = 360^o` at all vertices, and the natural local isometry `Sigma -> T^2 = R^2/G` is orientation-preserving of degree

```math
d = \frac{\lvert E_1\rvert+\lvert E_2\rvert}{\lvert T^2\rvert}=1,
```

hence a global isometry. Therefore `E_1`, `E_2`, and all their `G`-translates tile `R^2` with zero overlap and zero edge crossings.

## 4. 256-bit pure-Arb certification and independent geometry cross-check

**Part 1: cusp `H >= 3` (`e in [0,1/3]`).** Put `theta=pi/12+e t`, `ell_1=ell_10+e p`, `w:=e ell_2=w_0+e q`, where `w_0=sqrt(F_0)`, `F_0=1-sqrt(3)+pi/3`, `ell_10=w_0-sqrt(2) sin(pi/12)`. Unknowns `z=(t,p,q)` are uniformly finite as `e -> 0^+`. Using analytic sinc functions `g(y)=sin y/y` and `h(y)=(1-cos y)/y^2`, the equations divided by their common vanishing factor `e` become three explicit smooth equations `H(z;e,u)=0` (implemented in `eval_H_jet`, with degree-3 Krawczyk systems). For every parameter box in a partition of `[0,1/3] x [0,1/2]`, one 256-bit `flint.arb` Krawczyk step proves inclusion `K(z_0;e,u) subset Z_0` and existence of a zero for every parameter in the box; each refinement explicitly checks `z_0 in K_cur` and `0 < theta < pi/6` in pure `arb`. On the resulting `K` the verifier proves `ell_1>0`, `w>0`, and the two smooth strict advantages

```math
E_{39}:=\frac{\sqrt{e}\,(L_{39}+m_1\sqrt{x}-P_{(4;8)})}{e}>0, \qquad
E_{66}:=\frac{\sqrt{e}\,(L_{66}-P_{(4;8)})}{e}>0.
```

Since `e>0` on every actual lattice, these imply `P_{(4;8)} < L_{39}+m_1 sqrt(x)` and `P_{(4;8)} < L_{66}`.

**Pure-Arb four-chip disjointness.** There is no float fallback. For `e>0`, `arb` directly checks that each of `A, B, A+B, A-B` has `|z-c|^2 - 1 > 0` for at least one of the four disk centers `(+-C,0),(0,+-D)`. For boxes whose `e`-interval reaches `0`, the verifier proves in `arb` that `E_1` lies in the disk of radius `1/2` (using `|x| <= 1-C`, `|y| <= 1-D`, so `(1-C)^2+(1-D)^2 < 1/4`), checks `A` directly, and proves `(B +- A) . e_par > 1/2` by a pure-`arb` projection bound with `ell_2 >= w/e_upper`. Across all 803 boxes the minimum pure-`arb` margin is `0.167553 > 0`, and `theta in [0.261489, 0.356251] subset (0, pi/6)`.

**Part 2: compact body `0.85 <= H <= 3` (`e in [1/3, 1/0.85]`).** The same smooth scaled system in `z=(t,p,q)` is used (so conditioning at both ends is uniform); 256-bit Krawczyk inclusion, positivity, pure-`arb` four-chip disjointness, and `E_{39},E_{66}>0` are checked on every certified box. The rectangle `[0,1/2] x [0.85, 1/0.85]` contains `F_+`.

**Certified coverage.** `verify/verify_nobili.py` completes:
- Part 1: `100` certified boxes, `0` failures, min certified `E39=0.049481`, `E66=0.073313`.
- Part 2: `703` certified boxes from `1156` processed, `0` failures, min certified `E39=0.026796`, `E66=0.069703`.
- Total `803` boxes, pure-`arb` min four-chip margin `0.167553`, runtime `~10 s` on 1 CPU thread at 256-bit precision.

**50-digit explicit 2D tile reconstruction.** Independently, `verify/verify_nobili.py` reconstructs all explicit vertices, circle arcs, Green's-theorem areas, exact perimeters, `120^o` Plateau junctions, and segment/tile non-overlap for `E_1,E_2` at 12 diverse lattices (hexagonal, square, circular arc at `u=0.25,0.49`, interior, seam `H=3`, cusps `H=100` at `u=0,0.25,0.5`, and `u=0.5,H=1000`). Observed maxima: area error `1.3e-81 < 1e-56`, perimeter error `2.4e-64 < 1e-42`, `120^o` junction error `0 < 1e-45`, circle-radius error `1.6e-86`, lattice-similarity error `3.6e-65`; all non-overlap checks pass.

**Exact algebraic and planted-error controls.** `verify/verify_nobili.py` also checks the symbolic identities for `(3;9)` and `(6;6)` and enumerates all `744` integer `2x2` matrices with `det=+-1` and all `1,208` with `det=+-2` having entries in `[-6,6]` on 50 lattices in `F` (max deviation `1.14e-13`, exact attainment). Nine Red-Beam planted-error controls are all rejected (`9/9 PASS`), including corrupted `P_{48} -> P_{48}+0.2`, bad Krawczyk centers, negative/overlapping lengths, shifted `x`, raised lower-bound RHS, dropped `det=2` hypothesis, and flipped `E_{39}` sign.

## 5. Conclusion and the swap bound

For every lattice `G` represented by `tau=u+iH` in `mathcal{F}_+`, the certified box containing `(e,u)=(1/H,u)` yields a valid `(4;8)` configuration at `x=1/(4H)` satisfying

```math
P_{(4;8)} < L_{39}+m_1\sqrt{x} \le P_{(3;9)}, \qquad
P_{(4;8)} < L_{66} \le P_{(6;6)}.
```

Swapping `E_1` and `E_2` in a `(3;9)` configuration replaces the Reuleaux area `x` by `1-x`. Here `4H^2 >= 3` on `mathcal{F}_+` (equality at `u=1/2`), so `H > 1/2` and

```math
0 < x = \frac{1}{4H} < \frac{1}{2} < 1-x.
```

Hence the swapped `(3;9)` lower bound `L_{39}+m_1 sqrt(1-x)` is strictly larger than `L_{39}+m_1 sqrt(x)`, so it cannot compete either. The `(6;6)` bound is `x`-independent. By the classification theorem of Nobili–Novaga–Paolini, these are the only possible types of isoperimetric periodic `2`-tilings; hence this `(4;8)` configuration is the unique-type strict isoperimetric minimizer of `\mathcal I_G(x)`. Therefore no lattice `G` has the property that `(4;8)` is never optimal: **Problem 4.1 has answer NO**.
