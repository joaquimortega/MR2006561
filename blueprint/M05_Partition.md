# M05 — Partition into quasi-squares: Theorem 8, Remark 3, Corollary 10

**Lean file:** `MarcoMassanedaOrtega/Partition.lean` (namespace `MMO`).

**Paper:** pp. 871–874 (Theorem 8, Remark 3 and the proof of Theorem 8, pp. 871–873; Corollary 10, pp. 873–874).
PDF pages 10–13.

**Statements covered.**

| Paper | Lean | Remark |
|---|---|---|
| quasi-squares | `Box`, `Box.toSet`, `Box.centre`, `Box.width`, `Box.height`, `Box.IsRatioLE` | half-open `[x₁,x₂) × [y₁,y₂)` |
| Theorem 8 (a)–(d) | `IsQuasiSquarePartition`, `theorem8` | (c), (d) in a stronger form |
| Theorem 8 (a): `μ = Σ μ_k` | `IsQuasiSquarePartition.sum_restrict` | |
| Theorem 8 (c) | `IsQuasiSquarePartition.diam_le`, `le_diam` | `C > 0` (NOTEBOOK B2) |
| Remark 3 | `remark3` (uniform constants, scale `ρ_{s⁻¹μ}`), `remark3'` (scale `ρ_μ`) | real masses `s > 0` |
| — | `massRadius_inv_smul_ge` | growth of the scale with the mass (Theorem 41) |
| — | `IsQuasiSquarePartition.centre_mem`, `.separated`, `quasiSquarePartition_encard_le` | centres separated, bounded overlap of dilates |
| — | `Box.measurableSet_toSet`, `Box.centre_mem_toSet`, `Box.measure_toSet_eq_gaugeBall` | boxes vs. the rectangles `R^s_α` of Remark 4 |
| Corollary 10 | `corollary10` | general cover `R`, enlarged cells `S ⊇ R` |

**Depends on.**
- M00 `Basic.lean`: `rhoBall`, `IsDoublingMeasure`.
- M02 core API: `IsDoublingMeasure.{one_le_const, measure_ball_pos, measure_closedBall_lt_top, measure_re_eq, measure_im_eq,
  strictMonoOn_measure_ball, massRadius_pos, measure_ball_massRadius, measure_ball_lt_one_iff, tendsto_measure_ball_atTop,
  smul, measure_ball_two_pow_le, one_le_measure_ball_iff}`, `massRadius_comparison`, `measure_rhoBall_bounds`,
  `massRadius_smul_comparison`.
- M03 core API: `IsRhoSeparatedWith`, `encard_setOf_mem_rhoBall_le`.
- M04: `lemma9` (for `corollary10`), `gaugeBall`, `rectGauge` (for `Box.measure_toSet_eq_gaugeBall`).
- Vendored OC (`OrtegaCerdaMultipliers/Partition/Rectangles.lean`, proved): `OC.rect`, `OC.IsRectLE`, `OC.midThird`,
  `OC.measurableSet_rect`, `OC.rect_disjoint_x/y`, `OC.rect_union_x/y`, `OC.rect_continuous_toReal`,
  `OC.continuous_measure_rect_right`, `OC.swapReIm` and `OC.rectCore_map_swap_*` (to transfer the `x`-direction
  continuity to the `y`-direction), `OC.rect_inner_outer`, `OC.rectRatioBound`, `OC.one_le_rectRatioBound`,
  **`OC.exists_rect_partition`** (bisection and slicing into mass-one pieces).
- Mathlib: `intermediate_value_Icc`, `MeasureTheory.Measure.restrict_iUnion`, `MeasureTheory.Measure.sum`,
  `Denumerable.ofEncodableOfInfinite`, `Denumerable.eqv`, `Metric.diam_mono`, `Metric.dist_le_diam_of_mem`,
  `Metric.isBounded_closedBall`, `Complex.abs_re_le_norm`, `Complex.abs_im_le_norm`, `Complex.norm_le_abs_re_add_abs_im`,
  `Nat.ceil`, `Real.rpow_le_rpow`.

**Used by.**
- M06 (`isBalancedCells_of_partition`, `lemma15` applications): `IsQuasiSquarePartition`, `.separated`, `.subset_closedBall`,
  `.sum_restrict`.
- M08, Theorem 14: cells of mass `Mk` (`remark3`, `s = Mk`; see §6 for why not `remark3'`), `corollary10` with `S = R`, bounded overlap
  (`quasiSquarePartition_encard_le`).
- M09, Theorem 17: cells of mass `2πmN` for `Δφ` (`remark3` for `(2π)⁻¹Δφ` with `s = mN`).
- M14, Lemma 37: `corollary10` with `S_k = C·R_k ∪ (nodes of R_k)`, `S_k ⊆ D̄(c_k, Tρ(c_k))`.
- M17, Theorem 41: cells of mass `Mn` for `(1−ε)Δφ/2π` (`remark3`, scale `ρ_{μ/s}`, so that the half-width of the cells
  grows with `n` by `massRadius_inv_smul_ge`); Theorem 43 is applied to the cells through
  `Box.measure_toSet_eq_gaugeBall` (a box with centre `c`, ratio `α = height/width ∈ [L⁻¹, L]` and half-width `w/2` has the
  measure of `R^{s}_α(c)` with `s = w/(2ρ(c))`).

---

## 1. The paper

**Theorem 8 (p. 871).** "Let `μ` be a positive doubling measure non-identically zero. There exists a 'partition' of `ℂ`
into rectangles `R_k` with sides parallel to the coordinate axis such that:
(a) `μ = Σ_k μ_k`, where `μ_k := μ|R_k` satisfy `μ_k(ℂ) = 1`.
(b) `R_k` are quasi-squares: there exists a ratio `e > 1` depending only on `C_μ` such that the ratio of sides of each
`R_k` lies in the interval `[1/e, e]`.
(c) There exists `C < 0` such that `C^{−1}ρ(a_k) ≤ diam(R_k) ≤ Cρ(a_k)`, where `a_k` denotes the centre of `R_k`.
(d) `⋃_k \overline{R_k} = ℂ` and the interiors of `R_k` are pairwise disjoint."

**Remark 3 (p. 871).** "Dividing the original measure by `s ∈ ℝ⁺` we obtain a partition of `ℂ` into quasi-squares of
mass `s`."

**Proof (pp. 871–873), summary.** "It is enough to partition the plane in quasi-squares of constant entire mass, because by
a stopping-time argument of [O] these can then be split into quasi-squares of mass 1." Then a recursive construction: a
rectangle `ABCD` centred at `0` of entire mass with sides `l ≤ L`, `l ≥ L/2`, `l^{1−β} ≥ 12√2 C₀` (constants of (5));
a square `Q₁` of side `3L`; the quasi-square `R = ABB'A'` is enlarged inside `ABB̃Ã` (`|AÃ| = 2|AA'|`) to a rectangle
`R₁` of entire mass, using that `R' = A'B'B̃Ã` contains a disc `D(λ, ρ(λ))` (estimate `ρ(λ)/l ≤ 6√2ρ(λ)/|λ| ≤ … ≤ 1/2`);
`R₂` on the opposite side; then `R₃`, `R₄` on the other two sides of `Q₂`, producing `Q₃ = A₃B₃C₃D₃` "with ratio of sides
lying in `[1/2, 2]`" which is a disjoint union of 5 quasi-squares of entire mass; repeat. "To prove (c) assume that `R` is
a quasi-square of mass 1, centre `a` and sidelengths `l, L`. Here `R ⊂ D(a, L√2)`, hence `ρ(a) ≳ L ≳ diam(R)`. Also,
`D(a, l) ⊂ R` and `diam(R) ≲ l ≲ ρ(a)`."

- **[NOTEBOOK] (= B2, T).** (c): "There exists `C < 0`" should be `C > 0`.
- **[NOTEBOOK] (E, in the proof of (c)).** From `R ⊂ D(a, L√2)` and `μ(R) = 1` one gets `μ(D(a, L√2)) ≥ 1`, i.e.
  `ρ(a) ≤ L√2 ≲ diam(R)`: the printed "`ρ(a) ≳ L ≳ diam(R)`" has the first inequality reversed, and as printed the lower
  bound `diam(R) ≳ ρ(a)` is never proved. Also `D(a, l) ⊂ R` should be `D(a, l/2) ⊂ R` (`l` is the shorter side). The
  correct argument is in §3.3 below.
- **[NOTEBOOK] (T).** "quasi-squares of constant entire mass": the masses are integers ("entire" = *entier*) but not
  constant; what is needed (and constructed) is a partition into quasi-squares of *integer* mass.
- **[NOTEBOOK] (G).** The claims "`Q₃` has ratio of sides in `[1/2, 2]`" and that the recursion can be continued with the
  same inequalities (`l^{1−β} ≥ 12√2C₀` for the new sizes, `λ ∈ R'` with `|λ| ≲ l`) are not checked in the paper; the
  "partition" (d) is only up to boundaries. We replace the construction by a simpler one (§2.3, §3.1) whose invariants
  are explicit, and obtain an exact partition into half-open boxes.
- **[NOTEBOOK] (S).** With a *global* doubling measure the hypotheses of the stopping-time argument ([O, Lemma 4],
  formalized as `OC.exists_rect_partition`) hold with scale-free constants: the middle third of a ratio-`≤ 3` rectangle of
  mass `> Cd⁵` has mass `> 1`, and the doubling inequality `μ(D(w,4r)) ≤ Cd³ μ(D(w, r/2))` holds at all scales. So the
  final ratio `e` depends only on `Cd`, as claimed.

**Corollary 10 (pp. 873–874).** "Let `{R_k}_k` be a partition of `ℂ`, as in Theorem 8. Define
`F(z,s) = ⋃_{k: R_k ⊂ D^s(z)} R_k` and `G(z,s) = ⋃_{k: R_k ∩ D^s(z) ≠ ∅} R_k`. There exists a positive function `ε(s)`
with `lim_{s→∞} ε(s)/s = 0` and such that for all `z ∈ ℂ` and `s > 0` (a) `G(z,s) ⊂ D^{s+ε(s)}(z)`.
(b) `D^{s−ε(s)}(z) ⊂ F(z,s)`." Proof: "As the previous lemma, using Theorem 8(c)."

- The proof is correct once Lemma 9 is corrected (M04, NOTEBOOK B3); we get `ε(s) = A(1+s)^{1−δ}`.
- **[NOTEBOOK] (S).** Lemma 37 (p. 902) applies Corollary 10 to the *dilated* cells `CR_p` ("`D^{t−ε(t)}(z) ⊂
  ⋃_{p: CR_p ⊂ D^t(z)} R_p`"), which is not literally Corollary 10. We state Corollary 10 for a cover `R_k` and arbitrary
  enlarged cells `S_k ⊇ R_k` with `S_k ⊆ D̄(c_k, Tρ(c_k))`; Lemma 37 is then a direct instance.

---

## 2. Design decisions

### 2.1 Boxes and the partition structure
- `Box` is a structure of four reals; `Box.toSet b = OC.rect b.x₁ b.x₂ b.y₁ b.y₂ = [x₁,x₂) × [y₁,y₂)`. Half-open boxes give
  an exact partition (disjoint, covering) and make `OC.exists_rect_partition` directly applicable. Users who need open
  rectangles (Theorem 43) use `Box.measure_toSet_eq_gaugeBall` (boundary lines are null).
- `IsQuasiSquarePartition μ ν s L a A R` (cells `R : ℕ → Box`):
  `ratio` (non-degenerate, side ratio `≤ L`), `pairwise_disjoint`, `iUnion_eq` (cover), `measure_eq` (`μ(R k) = s`),
  `ball_subset` (`D(c_k, aρ_ν(c_k)) ⊆ R k`), `subset_closedBall` (`R k ⊆ D̄(c_k, Aρ_ν(c_k))`), `c_k = (R k).centre`.
  The inner/outer discs imply (c) of Theorem 8 (`diam_le`, `le_diam`) and are what the users need (separation of centres,
  bounded overlap, Corollary 10, cells for M06).
- **The scale measure `ν` is a separate argument.** For mass `s` one applies Theorem 8 to `s⁻¹μ`, and the inner/outer
  discs are naturally at the scale `ρ_{s⁻¹μ}` with constants depending only on `Cd` (`remark3`). Converting to `ρ_μ`
  (`remark3'`) costs a constant depending on `s` (`massRadius_smul_comparison`). Theorem 41 needs to know that cells of
  large mass are large in units of `ρ_μ`; this follows from `remark3` and `massRadius_inv_smul_ge`.
- **Real masses.** `s : ℝ`, `s > 0`, `μ(R k) = ENNReal.ofReal s`. Users: `s = 2πmN` (Theorem 17 with `μ = Δφ`), `s = Mk`
  (Theorem 14), `s = Mn` for `μ = (1−ε)Δφ/2π` (Theorem 41).
- **Index type `ℕ`.** The construction produces a countably infinite family; it is re-indexed by `ℕ` with
  `Denumerable`.

### 2.2 Bounded overlap
Instead of a fixed dilation factor, `quasiSquarePartition_encard_le Cd a T` bounds, for any `T`, the number of cells `k`
with `z ∈ D̄(c_k, Tρ_ν(c_k))`. Any dilate `C·R_k` (homothety from the centre) satisfies `C·R_k ⊆ D̄(c_k, CAρ_ν(c_k))`.

### 2.3 The coarse partition (replacing the paper's recursive construction)
The fine pieces come from `OC.exists_rect_partition`, which splits a rectangle of side ratio `≤ 3` and positive integer
mass `n` into `n` pieces of mass `1` with ratio `≤ L(Cd)`. So we only need *some* partition of `ℂ` into rectangles of
ratio `≤ 3` and positive integer mass. We build it with the **cyclic-strip construction** (§3.1): an initial square of
integer mass, then strips added on the top, right, bottom, left sides in turn, each of the full length `ℓ` of the side and
of height `t ∈ [ℓ/2, ℓ]` chosen by the intermediate value theorem so that the strip has integer mass. This is the paper's
spiral idea, with two simplifications: each strip is a single rectangle of ratio `≤ 2` (no need for "entire mass
extensions" inside a larger square), and the invariants (ratio of the growing rectangle in `[1/3, 3]`, all sides
`≥ S*`) are explicit. The square-annuli alternative suggested in the task (annuli `Q_{k+1} ∖ Q_k`, split by moving cuts)
also works but needs four integer-mass constraints per annulus; the strips need one per step.

---

## 3. Detailed proofs

Throughout `μ` satisfies `IsDoublingMeasure μ Cd`, `ρ = massRadius μ > 0`, `ρ₀ := ρ(0)`, and `(A₁, δ₁, η₁)` are the
constants of `massRadius_comparison Cd`. All rectangles are `OC.rect x₁ x₂ y₁ y₂`. Lines are null (`measure_re_eq`,
`measure_im_eq`), so `t ↦ μ(rect x₁ x₂ y (y + t))` and `t ↦ μ(rect x (x+t) y₁ y₂)` are continuous and nondecreasing on
`[0, ∞)` (`OC.rect_continuous_toReal` for the `x`-direction; the `y`-direction by `OC.swapReIm`, as in
`OC.rectCore_bisect_y`), and every bounded rectangle has finite mass (`measure_closedBall_lt_top`).

### 3.1 The coarse partition

**Lemma (coarse).** There are rectangles `B_j = rect x₁ʲ x₂ʲ y₁ʲ y₂ʲ`, `j ∈ ℕ`, pairwise disjoint, covering `ℂ`, with
`IsRectLE 3` and `μ(B_j) = n_j ∈ ℕ`, `n_j ≥ 1`.

*Choice of `S*`.* For `ℓ ≥ ρ₀/4`, `1 + 4ℓ/ρ₀ ≤ 8ℓ/ρ₀`, so `A₁ρ₀(1 + 4ℓ/ρ₀)^{1−δ₁} ≤ 8A₁ ρ₀^{δ₁} ℓ^{1−δ₁}`. Put
`S* := max (ρ₀/4) ((32 A₁)^{1/δ₁} ρ₀)`. Then for every `ℓ ≥ S*` and every `p` with `|p| ≤ 4ℓ`:
`ρ(p) ≤ A₁ρ₀(1 + |p|/ρ₀)^{1−δ₁} ≤ ℓ/4` (`massRadius_comparison` with `z = 0`, `ζ = p`; `qdist μ 0 p = |p|/ρ₀`).

*Initial square.* `g(S) := μ(rect (−S/2) (S/2) (−S/2) (S/2))` is continuous nondecreasing, `g(S*) > 0` (the square contains
a disc, `measure_ball_pos`), and `g(S) → ∞` (it contains `D(0, S/2)`; `tendsto_measure_ball_atTop`). Let
`n₀ := ⌈g(S*)⌉ ≥ 1` and choose `S' > S*` with `g(S') ≥ n₀`; by `intermediate_value_Icc` there is `S₀ ∈ [S*, S']` with
`g(S₀) = n₀`. `B₀ := Q₀ := rect (−S₀/2) (S₀/2) (−S₀/2) (S₀/2)` (ratio `1`).

*Steps.* Given `Q_n = rect x₁ x₂ y₁ y₂ ∋ 0` with width `W = x₂ − x₁`, height `H = y₂ − y₁`, both `≥ S₀`, define `Q_{n+1}`
and the strip `T_n` according to `n mod 4`:
- `0` (top): `ℓ := W`, `T_n := rect x₁ x₂ y₂ (y₂ + t)`, `Q_{n+1} := rect x₁ x₂ y₁ (y₂ + t)`;
- `1` (right): `ℓ := H`, `T_n := rect x₂ (x₂ + t) y₁ y₂`, `Q_{n+1} := rect x₁ (x₂ + t) y₁ y₂`;
- `2` (bottom): `ℓ := W`, `T_n := rect x₁ x₂ (y₁ − t) y₁`, `Q_{n+1} := rect x₁ x₂ (y₁ − t) y₂`;
- `3` (left): `ℓ := H`, `T_n := rect (x₁ − t) x₁ y₁ y₂`, `Q_{n+1} := rect (x₁ − t) x₂ y₁ y₂`;
where `t ∈ [ℓ/2, ℓ]` is chosen as follows. Let `f(t) := μ(T_n(t))` (strip of height `t`). The two half-strips of height
`ℓ/2` (`t ∈ [0, ℓ/2)` and `[ℓ/2, ℓ)`) are `ℓ × ℓ/2` rectangles; each contains the disc `D(p, ℓ/4)` about its centre `p`.

*Ratio invariant.* Before a vertical step (`n mod 4 ∈ {0, 2}`) `H/W ∈ [1/2, 6/5]`; before a horizontal step `H/W ∈ [1, 11/5]`.
Proof by induction: initially `H/W = 1`. Vertical step from `r = H/W ∈ [1/2, 6/5]`: `H' = H + t`, `t ∈ [W/2, W]`, so
`H'/W ∈ [r + 1/2, r + 1] ⊆ [1, 11/5]`. Horizontal step from `u = H/W ∈ [1, 11/5]`: `W' = W + t`, `t ∈ [H/2, H]`, so
`H/W' = u/(1 + t/W) ∈ [u/(1+u), 2u/(2+u)] ⊆ [1/2, 22/21] ⊆ [1/2, 6/5]`. In particular `Q_n` always has ratio `≤ 3`.

*Location of `p`.* Since `0 ∈ Q_n`, for every point `p` of the closed rectangle `Q_n ∪ T_n(ℓ)`:
`|p| ≤ |Re p| + |Im p| ≤` (its width) `+` (its height). Top step: width `W = ℓ`, height `H + ℓ ≤ (6/5)ℓ + ℓ`, so
`|p| ≤ 3.2ℓ`. Right step: width `W + ℓ ≤ 2ℓ` (`W ≤ H = ℓ`), height `ℓ`, so `|p| ≤ 3ℓ`. Same for bottom/left. So `|p| ≤ 4ℓ`.

*Integer mass.* `ℓ ≥ S₀ ≥ S*` (sides never decrease), so `ρ(p) ≤ ℓ/4` for both half-strip centres, whence
`μ(D(p, ℓ/4)) ≥ μ(D(p, ρ(p))) = 1` (`measure_ball_massRadius`). Thus `f(ℓ/2) ≥ 1` and `f(ℓ) ≥ f(ℓ/2) + 1`. Let
`n := ⌈f(ℓ/2)⌉`; then `1 ≤ n ≤ f(ℓ/2) + 1 ≤ f(ℓ)`, and by `intermediate_value_Icc` on `[ℓ/2, ℓ]` there is `t` with
`f(t) = n`. The strip `T_n` has sides `ℓ` and `t ∈ [ℓ/2, ℓ]`, so ratio `≤ 2` (`IsRectLE 3`), and integer mass `n ≥ 1`.

*Exhaustion and disjointness.* `T_n` and `Q_n` are disjoint and `Q_{n+1} = Q_n ∪ T_n` (`OC.rect_disjoint_x/y`,
`OC.rect_union_x/y`). Each side of `Q` moves outwards by `t ≥ ℓ/2 ≥ S₀/2` once every four steps, so
`Q_{4n} ⊇ rect (−(n+1)S₀/2) ((n+1)S₀/2) (−(n+1)S₀/2) ((n+1)S₀/2)` and `⋃_n Q_n = ℂ`. Put `B_{n+1} := T_n`; then
`{B_j}` is a disjoint cover of `ℂ` by rectangles of ratio `≤ 3` and positive integer mass. ∎

(In Lean: a `structure` of the state `(x₁, x₂, y₁, y₂)` and a recursive function `ℕ → state` using `Classical.choose` for
`t`; the invariants are proved by induction on `n`.)

### 3.2 The fine partition and Theorem 8

Apply `OC.exists_rect_partition` with `ν := μ`, `P := fun _ _ _ _ ↦ True` (trivially hereditary), `hfin` from bounded
rectangles, and
- `C₀ := ⌈(Cd : ℝ)^5⌉₊`. *Check of `hC₀`:* for a rectangle of ratio `≤ 3`, `OC.rect_inner_outer` (with `L = 3`) gives
  `p, r > 0` with `ball p r ⊆ midThird` and `rect ⊆ ball p (18 r)`; five doublings give
  `μ(rect) ≤ μ(ball p (32 r)) ≤ Cd⁵ μ(ball p r) ≤ Cd⁵ μ(midThird)`. So `μ(midThird) ≤ 1` forces `μ(rect) ≤ Cd⁵ ≤ C₀`;
  contrapositively `C₀ < μ(rect) → 1 < μ(midThird)`.
- `σ := fun x₁ x₂ y₁ y₂ ↦ max (x₂ − x₁) (y₂ − y₁)`, `κ := 1`, `C_E := (Cd:ℝ)^3`. *Check of `hσ`:* `κ·maxside ≤ σ` trivially,
  and `μ(ball w (4r)) ≤ Cd³ μ(ball w (r/2))` for all `r > 0` (three doublings; `ENNReal.ofReal (Cd^3) = Cd^3`).
Let `L := OC.rectRatioBound C₀ (Cd^3) 1` (`≥ 1` by `OC.one_le_rectRatioBound`; it depends only on `Cd`). For every coarse
rectangle `B_j` (mass `n_j ≥ 1`, `IsRectLE 3`) we obtain `q_j : Fin n_j → ℝ⁴`, pairwise disjoint boxes with union `B_j`,
each of mass `1` and `IsRectLE L`.

*Re-indexing.* `ι := Σ j : ℕ, Fin n_j` is `Encodable` and `Infinite` (each `n_j ≥ 1`), so `Denumerable.ofEncodableOfInfinite`
gives `e : ℕ ≃ ι`. Put `R k := ⟨q_{(e k).1} (e k).2⟩` (as a `Box`). Disjointness: inside a coarse block from `q_j`, across
blocks from the disjointness of the `B_j`. Cover: `⋃ B_j = ℂ` and each `B_j` is the union of its pieces. Mass `1`, ratio
`≤ L`.

### 3.3 Inner and outer discs (Theorem 8 (c), corrected)

Let `b` be a box with `IsRatioLE L b`, `μ(b) = 1`, centre `c`, sides `w, h`, `m := min w h`, `M := max w h ≤ L m`.
- `ball c (m/2) ⊆ b`: if `|ζ − c| < m/2` then `|Re ζ − Re c| < w/2` and `|Im ζ − Im c| < h/2` (`Complex.abs_re_le_norm`,
  `abs_im_le_norm`), so `x₁ < Re ζ < x₂`, `y₁ < Im ζ < y₂`.
- `b ⊆ closedBall c M ⊆ closedBall c (L m)`: `|ζ − c| ≤ |Re(ζ−c)| + |Im(ζ−c)| ≤ w/2 + h/2 ≤ M`.
- `m/2 ≤ ρ(c)`: otherwise `μ(ball c (m/2)) > μ(ball c ρ(c)) = 1` (`strictMonoOn_measure_ball`,
  `measure_ball_massRadius`), contradicting `μ(ball c (m/2)) ≤ μ(b) = 1`.
- `ρ(c) ≤ L m`: otherwise pick `t ∈ (Lm, ρ(c))`; `μ(b) ≤ μ(ball c t) < 1` (`measure_ball_lt_one_iff`, no positivity hypothesis), contradiction.
Hence `ball c (ρ(c)/(2L)) ⊆ ball c (m/2) ⊆ b` and `b ⊆ closedBall c (Lm) ⊆ closedBall c (2Lρ(c))`.

**`theorem8`**: with `L` as in §3.2, `a := 1/(2L)`, `A := 2L`; the partition of §3.2 satisfies all fields of
`IsQuasiSquarePartition μ μ 1 L a A R`.

### 3.4 Remark 3

- `remark3`: same `L, a, A` as `theorem8`. For `s > 0`, `μ_s := ENNReal.ofReal s⁻¹ • μ` is `IsDoublingMeasure μ_s Cd`
  (`IsDoublingMeasure.smul`, `ofReal s⁻¹ ≠ 0, ≠ ∞`). `theorem8` for `μ_s` gives `R` with `μ_s(R k) = 1`, i.e.
  `μ(R k) = ofReal s` (`ENNReal.mul_eq_one_iff`-style: `ofReal s⁻¹ * μ(R k) = 1 ⇒ μ(R k) = (ofReal s⁻¹)⁻¹ = ofReal s`,
  `ENNReal.ofReal_inv_of_pos`). All other fields are unchanged (scale `ρ_{μ_s}`).
- `remark3'`: from `remark3` and `massRadius_smul_comparison Cd s⁻¹` (constant `A' ≥ 1` with
  `A'⁻¹ρ_μ ≤ ρ_{μ_s} ≤ A'ρ_μ`): `ball c (a A'⁻¹ ρ_μ(c)) ⊆ ball c (aρ_{μ_s}(c))` and
  `closedBall c (Aρ_{μ_s}(c)) ⊆ closedBall c (A A' ρ_μ(c))`. Constants `(L, a/A', A A')`.
- `massRadius_inv_smul_ge`: let `(γ₀, A₀)` from `measure_rhoBall_bounds Cd` (`γ₀ ≤ 1`). For `t ≥ 1` and `z`, put
  `R' := ρ_{μ_t}(z)` (`μ_t = ofReal t⁻¹ • μ`). Then `μ(ball z R') = t` (`measure_ball_massRadius` for `μ_t`), so
  `R' ≥ ρ_μ(z)` (`measure_ball_lt_one_iff`, `t ≥ 1`). With `r := R'/ρ_μ(z) ≥ 1`, `ball z R' = rhoBall μ z r` and
  `t ≤ A₀ r^{1/γ₀}`, so `r ≥ (t/A₀)^{γ₀}`: `ρ_{μ_t}(z) ≥ A₀^{−γ₀} t^{γ₀} ρ_μ(z)`. Constants `c = A₀^{−γ₀}`, `γ = γ₀`.

### 3.5 Properties of a quasi-square partition

Let `hP : IsQuasiSquarePartition μ ν s L a A R`.
- `centre_mem`: `ratio` gives `x₁ < x₂`, `y₁ < y₂`, then `Box.centre_mem_toSet` (the centre has `x₁ < (x₁+x₂)/2 < x₂`).
- `sum_restrict`: `Measure.restrict_iUnion` (pairwise disjoint, measurable `Box.measurableSet_toSet`) and `iUnion_eq`:
  `Measure.sum (fun k ↦ μ.restrict (R k)) = μ.restrict (⋃ R k) = μ.restrict univ = μ`.
- `separated`: suppose `k ≠ l` and `dist c_k c_l < a max(ρ_ν(c_k), ρ_ν(c_l))`; w.l.o.g. the max is `ρ_ν(c_k)`. Then
  `c_l ∈ ball c_k (aρ_ν(c_k)) ⊆ R k` and `c_l ∈ R l` (`centre_mem`), contradicting disjointness.
- `diam_le`: `R k ⊆ closedBall c_k (Aρ_ν(c_k))` and `R k ≠ ∅` give `Aρ_ν(c_k) ≥ 0` and
  `diam (R k) ≤ diam (closedBall …) ≤ 2Aρ_ν(c_k)` (`Metric.diam_mono`, `Metric.diam_closedBall`).
- `le_diam`: if `aρ_ν(c_k) ≤ 0` trivial (`Metric.diam_nonneg`). Otherwise for `0 < t < aρ_ν(c_k)` the points `c_k ± t` lie in
  `ball c_k (aρ_ν(c_k)) ⊆ R k`, and `R k` is bounded, so `2t ≤ diam (R k)` (`Metric.dist_le_diam_of_mem`); let `t ↑ aρ`.
- `quasiSquarePartition_encard_le` (`a > 0`): if `dist z c_k ≤ Tρ_ν(c_k)` then `z ∈ rhoBall ν c_k (T + 1)` (open disc of
  radius `(T+1)ρ_ν(c_k) > Tρ_ν(c_k)`, `ρ_ν > 0`). The map `k ↦ c_k` is injective (by `separated`, `a > 0`, `ρ_ν > 0`) and
  `range c` is `IsRhoSeparatedWith ν a` (from `separated`), so
  `#{k | …} ≤ #{w ∈ range c | z ∈ rhoBall ν w (T+1)} ≤ N`, with `N` from `encard_setOf_mem_rhoBall_le Cd a (T+1)` (bounded
  overlap of `ρ`-discs around a separated set; `Set.encard_le_encard_of_injOn`). Take `Q := N`.

### 3.6 Corollary 10

Let `(A₉, δ₉)` from `lemma9 Cd`. Put `r₀ := 2T⁺A₁(1 + T⁺)^{η₁} + 1` (`T⁺ = max T 0`), `A := A₉ r₀`, `δ := δ₉`.
If `T < 0` every `S k` is empty, (a) is trivial and the hypotheses of (b) are contradictory (`R k ⊆ S k = ∅`, but the
`R k` cover `ℂ`). Assume `T ≥ 0`.

*Claim.* If `ζ ∈ S k`, then `S k ⊆ ball ζ (r₀ ρ(ζ)) = rhoBall μ ζ r₀`. Indeed `dist ζ c_k ≤ Tρ(c_k)`, so
`ρ(c_k) ≤ A₁ ρ(ζ)(1 + qdist μ c_k ζ)^{η₁} ≤ A₁(1+T)^{η₁} ρ(ζ)` (`massRadius_comparison`, second inequality, with
`(z, ζ) = (c_k, ζ)`), and every `w ∈ S k` has `dist w ζ ≤ dist w c_k + dist c_k ζ ≤ 2Tρ(c_k) ≤ (r₀ − 1)ρ(ζ) < r₀ρ(ζ)`.

(a) If `ζ ∈ S k ∩ D^s(z)`, then `S k ⊆ rhoBall μ ζ r₀ ⊆ flowerG μ r₀ z s ⊆ rhoBall μ z (s + A₉ r₀ (1+s)^{1−δ₉})`
(`lemma9` (a)).

(b) Let `ζ ∈ rhoBall μ z (s − A₉ r₀(1+s)^{1−δ₉})`; by `lemma9` (b), `rhoBall μ ζ r₀ ⊆ rhoBall μ z s`. Since the `R k` cover
`ℂ`, `ζ ∈ R k ⊆ S k` for some `k`; by the claim `S k ⊆ rhoBall μ ζ r₀ ⊆ rhoBall μ z s`, so `ζ ∈ ⋃_{S k ⊆ D^s(z)} R k`.

`ε(s) = A(1 + s)^{1−δ}` and `ε(s)/s → 0`. The paper's statement is the case `S = R`, `c_k = (R k).centre`,
`T = A` (from `subset_closedBall`), with `ρ = ρ_ν`, `ν = μ` (`theorem8`, `remark3'`).

### 3.7 `Box.measure_toSet_eq_gaugeBall`

For `x₁ < x₂`, `y₁ < y₂`, `w := x₂ − x₁`, `h := y₂ − y₁`, `α := h/w > 0`, `c` the centre:
`gaugeBall (rectGauge α) c (w/2) = {ζ : |Re ζ − Re c| < w/2 ∧ |Im ζ − Im c| < h/2} = (x₁, x₂) × (y₁, y₂)` (`mem_rhoRect`-type
computation, `α·(w/2) = h/2`). It is contained in `[x₁,x₂) × [y₁,y₂)`, and the difference is contained in
`{Re = x₁} ∪ {Im = y₁}`, which is `μ`-null (`measure_re_eq`, `measure_im_eq`). So the measures agree
(`measure_mono` and `measure_union_le`). For Theorem 43: with `ν` doubling, `gaugeBall (rectGauge α) c (w/2) =
rhoRect ν c α (w/(2ρ_ν(c)))` (`ρ_ν(c) > 0`).

---

## 4. Lean statements (verbatim from `MarcoMassanedaOrtega/Partition.lean`)

```lean
import MarcoMassanedaOrtega.Corona
import OrtegaCerdaMultipliers.Partition.Rectangles

/-!
# M05 — Partition of `ℂ` into quasi-squares of constant mass (paper, pp. 871–874)

Blueprint: `blueprint/M05_Partition.md`.

* `Box`: half-open axis-parallel rectangles `[x₁, x₂) × [y₁, y₂)` (`Box.toSet = OC.rect …`).
* `IsQuasiSquarePartition μ ν s L a A R`: the boxes `R k`, `k : ℕ`, are pairwise disjoint, cover
  `ℂ`, have `μ`-mass `s`, side ratio `≤ L`, and `D(c_k, a ρ_ν(c_k)) ⊆ R k ⊆ D̄(c_k, A ρ_ν(c_k))`
  for the centre `c_k`.  The measure `ν` that fixes the scale `ρ_ν` is a separate argument, so
  that the constants can be uniform in the mass (`remark3`).
* **Theorem 8** (`theorem8`, mass `1`), **Remark 3** (`remark3`, mass `s` with constants depending
  only on `Cd`, at the scale `ρ_{μ/s}`; `remark3'`, at the scale `ρ_μ`), Theorem 8(c)
  (`IsQuasiSquarePartition.diam_le`, `le_diam`), the decomposition `μ = Σ_k μ|R_k`
  (`IsQuasiSquarePartition.sum_restrict`), separation of the centres and bounded overlap of the
  dilated cells.
* **Corollary 10** (`corollary10`), for a cover `R k` and enlarged cells `S k ⊇ R k` (the dilated
  quasi-squares together with their nodes, as in Lemma 37).

The construction: a coarse partition of `ℂ` into rectangles of side ratio `≤ 3` and positive
integer mass (an initial square and strips added cyclically on the four sides, each of integer
mass by the intermediate value theorem), then OC's bisection-and-slicing `OC.exists_rect_partition`
inside each coarse rectangle.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Boxes -/

/-- An axis-parallel rectangle, given by its sides; its set is the half-open
`[x₁, x₂) × [y₁, y₂)`. -/
structure Box where
  x₁ : ℝ
  x₂ : ℝ
  y₁ : ℝ
  y₂ : ℝ

namespace Box

/-- The half-open rectangle `[x₁, x₂) × [y₁, y₂)`. -/
def toSet (b : Box) : Set ℂ := OC.rect b.x₁ b.x₂ b.y₁ b.y₂

/-- The centre `((x₁ + x₂)/2, (y₁ + y₂)/2)`. -/
def centre (b : Box) : ℂ := ⟨(b.x₁ + b.x₂) / 2, (b.y₁ + b.y₂) / 2⟩

/-- The horizontal side `x₂ - x₁`. -/
def width (b : Box) : ℝ := b.x₂ - b.x₁

/-- The vertical side `y₂ - y₁`. -/
def height (b : Box) : ℝ := b.y₂ - b.y₁

/-- Non-degenerate box with side ratio at most `L` (`OC.IsRectLE`). -/
def IsRatioLE (L : ℝ) (b : Box) : Prop := OC.IsRectLE L b.x₁ b.x₂ b.y₁ b.y₂

theorem measurableSet_toSet (b : Box) : MeasurableSet b.toSet := sorry

theorem centre_mem_toSet {b : Box} (hx : b.x₁ < b.x₂) (hy : b.y₁ < b.y₂) :
    b.centre ∈ b.toSet := sorry

/-- A non-degenerate box has the same measure as the open rectangle `R^s_α(c)` of Remark 4 with
the same centre, `α = height/width` and half-width `width/2` (the boundary is null). -/
theorem measure_toSet_eq_gaugeBall {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    {b : Box} (hx : b.x₁ < b.x₂) (hy : b.y₁ < b.y₂) :
    μ b.toSet = μ (gaugeBall (rectGauge (b.height / b.width)) b.centre (b.width / 2)) := sorry

end Box

/-! ## Quasi-square partitions -/

/-- A partition of `ℂ` into the quasi-squares `R k` of `μ`-mass `s`, of side ratio `≤ L`, with
`D(c_k, a ρ_ν(c_k)) ⊆ R k ⊆ D̄(c_k, A ρ_ν(c_k))` for the centres `c_k` (Theorem 8 (a)–(d),
p. 871; (c) and (d) in a stronger form). -/
structure IsQuasiSquarePartition (μ ν : Measure ℂ) (s L a A : ℝ) (R : ℕ → Box) : Prop where
  ratio : ∀ k, (R k).IsRatioLE L
  pairwise_disjoint : Pairwise (Function.onFun Disjoint fun k ↦ (R k).toSet)
  iUnion_eq : ⋃ k, (R k).toSet = univ
  measure_eq : ∀ k, μ (R k).toSet = ENNReal.ofReal s
  ball_subset : ∀ k, ball (R k).centre (a * massRadius ν (R k).centre) ⊆ (R k).toSet
  subset_closedBall : ∀ k, (R k).toSet ⊆ closedBall (R k).centre (A * massRadius ν (R k).centre)

/-- **Theorem 8** (p. 871): a partition of `ℂ` into quasi-squares of mass `1`, with constants
`L, a, A` depending only on the doubling constant. -/
theorem theorem8 (Cd : ℝ≥0) :
    ∃ L a A : ℝ, 1 ≤ L ∧ 0 < a ∧ 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∃ R : ℕ → Box, IsQuasiSquarePartition μ μ 1 L a A R := sorry

/-- **Remark 3** (p. 871), uniform form: quasi-squares of mass `s`, obtained from Theorem 8 for
`s⁻¹ μ`.  The constants depend only on `Cd`; the scale is `ρ_{s⁻¹μ}`. -/
theorem remark3 (Cd : ℝ≥0) :
    ∃ L a A : ℝ, 1 ≤ L ∧ 0 < a ∧ 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ s : ℝ, 0 < s → ∃ R : ℕ → Box, IsQuasiSquarePartition μ (ENNReal.ofReal s⁻¹ • μ) s L a A R :=
  sorry

/-- **Remark 3** at the scale `ρ_μ`: the constants depend on `Cd` and `s`. -/
theorem remark3' (Cd : ℝ≥0) (s : ℝ) (hs : 0 < s) :
    ∃ L a A : ℝ, 1 ≤ L ∧ 0 < a ∧ 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∃ R : ℕ → Box, IsQuasiSquarePartition μ μ s L a A R := sorry

/-- Growth of the scale with the mass: `ρ_{t⁻¹μ}(z) ≥ c t^γ ρ_μ(z)` for `t ≥ 1` (so quasi-squares
of large mass are large in units of `ρ_μ`; used in Theorem 41). -/
theorem massRadius_inv_smul_ge (Cd : ℝ≥0) :
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ t : ℝ, 1 ≤ t →
      ∀ z : ℂ, c * t ^ γ * massRadius μ z ≤ massRadius (ENNReal.ofReal t⁻¹ • μ) z := sorry

namespace IsQuasiSquarePartition

variable {μ ν : Measure ℂ} {s L a A : ℝ} {R : ℕ → Box}

theorem centre_mem (hP : IsQuasiSquarePartition μ ν s L a A R) (k : ℕ) :
    (R k).centre ∈ (R k).toSet := sorry

/-- (a) of Theorem 8: `μ = Σ_k μ|R_k`. -/
theorem sum_restrict (hP : IsQuasiSquarePartition μ ν s L a A R) :
    Measure.sum (fun k ↦ μ.restrict (R k).toSet) = μ := sorry

/-- The centres are `a`-separated at the scale `ρ_ν`. -/
theorem separated (hP : IsQuasiSquarePartition μ ν s L a A R) :
    ∀ k l, k ≠ l → a * max (massRadius ν (R k).centre) (massRadius ν (R l).centre) ≤
      dist (R k).centre (R l).centre := sorry

/-- (c) of Theorem 8 (with `C > 0`, not the printed `C < 0`; NOTEBOOK, B2): upper bound. -/
theorem diam_le (hP : IsQuasiSquarePartition μ ν s L a A R) (k : ℕ) :
    Metric.diam (R k).toSet ≤ 2 * A * massRadius ν (R k).centre := sorry

/-- (c) of Theorem 8: lower bound. -/
theorem le_diam (hP : IsQuasiSquarePartition μ ν s L a A R) (k : ℕ) :
    2 * a * massRadius ν (R k).centre ≤ Metric.diam (R k).toSet := sorry

end IsQuasiSquarePartition

/-- Bounded overlap of the dilated quasi-squares: every `z` lies in at most `Q` of the discs
`D̄(c_k, T ρ_ν(c_k))`. -/
theorem quasiSquarePartition_encard_le (Cd : ℝ≥0) (a T : ℝ) (ha : 0 < a) :
    ∃ Q : ℕ, ∀ (μ ν : Measure ℂ) (s L A : ℝ) (R : ℕ → Box), IsDoublingMeasure ν Cd →
      IsQuasiSquarePartition μ ν s L a A R → ∀ z : ℂ,
        {k | dist z (R k).centre ≤ T * massRadius ν (R k).centre}.encard ≤ Q := sorry

/-- **Corollary 10** (p. 873), for a cover `R` and enlarged cells `S k ⊇ R k` contained in
`D̄(c_k, T ρ(c_k))` (for the paper's statement take `S = R`): with `ε(s) = A (1 + s)^{1-δ}`,
`⋃_{S_k ∩ D^s(z) ≠ ∅} S_k ⊆ D^{s+ε(s)}(z)` (so `G(z, s) ⊆ D^{s+ε(s)}(z)`) and
`D^{s-ε(s)}(z) ⊆ ⋃_{S_k ⊆ D^s(z)} R_k` (so `D^{s-ε(s)}(z) ⊆ F(z, s)`). -/
theorem corollary10 (Cd : ℝ≥0) (T : ℝ) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ < 1 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (R S : ℕ → Set ℂ) (c : ℕ → ℂ), (⋃ k, R k) = univ → (∀ k, R k ⊆ S k) →
      (∀ k, S k ⊆ closedBall (c k) (T * massRadius μ (c k))) → ∀ (z : ℂ) (s : ℝ), 0 ≤ s →
        (⋃ k ∈ {k | (S k ∩ rhoBall μ z s).Nonempty}, S k) ⊆
            rhoBall μ z (s + A * (1 + s) ^ (1 - δ)) ∧
          rhoBall μ z (s - A * (1 + s) ^ (1 - δ)) ⊆ ⋃ k ∈ {k | S k ⊆ rhoBall μ z s}, R k := sorry

end MMO
```

---

## 5. Implementation notes

- **Files.** `Partition.lean` (statements, §3.3–3.7) and a helper `Partition/Coarse.lean` for the strip construction
  (§3.1, ~400 lines) and `Partition/Theorem8.lean` (§3.2, the call to `OC.exists_rect_partition` and the re-indexing).
- **Continuity of strip masses.** For the top/bottom strips use `OC.swapReIm` (`preimage_swapReIm_rect`,
  `rectCore_map_swap_rect`) to reduce to `OC.rect_continuous_toReal`, exactly as `OC.rectCore_bisect_y` does.
- **`OC.exists_rect_partition` output** is `Fin n → ℝ × ℝ × ℝ × ℝ`; convert with `fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩`.
  `Box.toSet ⟨x₁, x₂, y₁, y₂⟩ = OC.rect x₁ x₂ y₁ y₂` is `rfl`.
- **The masses `n_j`.** `OC.exists_rect_partition` wants `ν (rect …) = (n : ℝ≥0∞)` with `n : ℕ`; the IVT gives
  `(μ (rect …)).toReal = n`; convert with `OC.rect_eq_natCast_of_toReal`.
- **Re-indexing.** `Denumerable.eqv (Σ j, Fin (n j))` after `Encodable` (`Sigma.encodable`, `Fin.encodable`) and
  `Infinite` (`Infinite.of_injective (fun j ↦ ⟨j, ⟨0, hn j⟩⟩)`).

## 6. Interface

**Needed from other modules.** Only the M02/M03 core API and M04 (`lemma9`, `gaugeBall`, `rectGauge`, `mem_rhoRect`).

**Provided** (§4): `Box` and its API, `IsQuasiSquarePartition` and its lemmas, `theorem8`, `remark3`, `remark3'`,
`massRadius_inv_smul_ge`, `quasiSquarePartition_encard_le`, `corollary10`.

How the users get their cells:
- **Use `remark3` (uniform constants) whenever the mass depends on a parameter that is chosen after the separation of the
  cell centres** — this is the case in Theorems 14, 17, 41: the moment order `m ≥ m₀(Cd, a)` is chosen after `a`, and the
  mass (`2πmN`, `Mk`, `Mn`) after `m` (M06 §5). With `remark3'` the separation constant would depend on the mass and the
  choice would be circular.
- *Theorem 17 (M09)*: `remark3 Cd` for `μ' = (2π)⁻¹ • Δφ` with `s = mN` (cells of `Δφ`-mass `2πmN`), scale `ρ_{s⁻¹μ'}`;
  M06 works with `α_k = μ'|R_k`.
- *Theorem 14 (M08)*: `remark3 Cd` with `s = Mk`.
- *Theorem 41 (M17)*: `remark3 Cd` applied to `μ' = ofReal ((1−ε)/(2π)) • Δφ` with `s = M n` (cells at scale
  `ρ_{μ'/s}`; their half-width is `≥ a ρ_{μ'/s}(c) ≥ a c₁ s^{γ} ρ_{μ'}(c)` by `massRadius_inv_smul_ge`, so `R_k = R^{s_k}_{α_k}`
  with `s_k → ∞` as `n → ∞`, uniformly; `α_k = height/width ∈ [L⁻¹, L]`).
- *Lemma 37 (M14)*: `corollary10` with `R` the cells of Theorem 17 and `S k := C·R_k ∪ Λ_k`.

## 7. NOTEBOOK items (summary)

| # | Page | Printed | Correct | Type |
|---|---|---|---|---|
| 1 | 871 | Theorem 8(c): "There exists `C < 0`" | `C > 0` | T (= B2) |
| 2 | 873 | proof of (c): "`R ⊂ D(a,L√2)`, hence `ρ(a) ≳ L ≳ diam(R)`" | "hence `ρ(a) ≲ L ≲ diam(R)`"; and `D(a, l/2) ⊂ R`, not `D(a, l)` | E (proof) |
| 3 | 871 | "quasi-squares of constant entire mass" | "of integer mass" (masses are not constant) | T |
| 4 | 872–873 | recursive construction; "`Q₃` has ratio in `[1/2,2]`" | unproved; replaced by the cyclic-strip construction with explicit invariants (§3.1) | G |
| 5 | 871 | (d) partition up to boundaries | exact partition into half-open boxes | S |
| 6 | 871 | stopping-time argument of [O] | with a global doubling measure its hypotheses hold with scale-free constants (`C₀ = ⌈Cd⁵⌉`, `C_E = Cd³`), so `e = e(C_μ)` | S |
| 7 | 902 | Lemma 37 applies Corollary 10 to `CR_p` | Corollary 10 stated for enlarged cells `S_k ⊇ R_k` | S |
