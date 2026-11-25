# M04 — Corona lemmas: Lemma 9, Lemma 11, Lemma 12, Remark 4

**Lean file:** `MarcoMassanedaOrtega/Corona.lean` (namespace `MMO`).

**Paper:** pp. 873–875 (from "Lemmas 1 and 2 give control on how large a disc `D^r(ζ)` can be…" to the end of Remark 4).
PDF pages 12–14.

**Statements covered.**

| Paper | Lean | Remark |
|---|---|---|
| `F_r(z,s)`, `G_r(z,s)` (p. 873) | `flowerF`, `flowerG` | names from the TeX label `flors` |
| Lemma 9 (p. 873) | `lemma9` | corrected `ε(s)` (NOTEBOOK B3) |
| Lemma 9 for rectangles ("similarly to the proof of Lemma 9", p. 906) | `lemma9_gauge` | the paper's claim; M17 proves its inclusions directly |
| Lemma 12 (p. 874) | `lemma12` | new proof (NOTEBOOK B18) |
| Lemma 12, rectangle version (Remark 4) | `lemma12_gauge` | |
| "version of Lemma 1 for doubling measures in `ℝ⁺`" (p. 875) | `interval_decay` | stated and proved here |
| quantitative Lemma 11 | `annular_decay`, `annular_decay_gauge` | the form the proofs really use |
| Lemma 11 (p. 874) | `lemma11` | uniform in `z` and in `μ` |
| Lemma 11, quantitative (what the proof gives) | `lemma11_quant`, `lemma11_ratio` | at every scale; `lemma11_ratio` for M14 |
| Remark 4 (p. 875) | `remark4` | for the half-open quasi-squares; second limit corrected (NOTEBOOK B26) |
| quasi-squares `R^r_α(z)` (pp. 875, 905–906) | `rhoRect`, `mem_rhoRect`, `measurableSet_rhoRect` | half-open, definitionally an `OC.rect` |
| open rectangles `Q^r_α(z)` (proof device) | `rectGauge`, `gaugeBall`, `rhoRectOpen`, `mem_rhoRectOpen`, `measure_rhoRect_eq_open` | balls of a gauge; same mass as `rhoRect` |
| gauges | `IsComparableGauge`, `isComparableGauge_norm`, `isComparableGauge_rectGauge`, `gaugeBall_norm` | |

**Depends on** (resolved; every name exists with the statement used).
- **M00** (`Basic.lean`, `Defs.lean`): `massRadius`, `rhoBall`, `qdist` (§3.2), `IsDoublingMeasure` (field
  `measure_ball_lt_top`, §3.5).
- **M02** (`Doubling/Basic.lean`): `IsDoublingMeasure.massRadius_pos` (§3), `.measure_ball_two_pow_le` (iterated doubling,
  §3.3, §3.5), `.one_le_const` (§3.5), `.measure_re_eq`, `.measure_im_eq` (lines are null; `measure_rhoRect_eq_open`,
  §3.1), `massRadius_comparison` (first conjunct, §3.2: `ρ(ζ) ≤ A ρ(z) (1 + qdist μ z ζ)^{1−δ}` is the only doubling
  input of Lemma 9).
- **OC** (vendored, `OrtegaCerdaMultipliers/Partition/Rectangles.lean`): `OC.rect`, `OC.rect_mem_iff`,
  `OC.measurableSet_rect` (§3.1).
- Mathlib (all checked with `grep` in `.lake/packages/mathlib/Mathlib` or `#check`): `MeasureTheory.Measure.map_apply`,
  `Real.ball_eq_Ioo`, `Metric.ball_subset_ball'`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_union_le`,
  `MeasureTheory.measure_mono_null`,
  `MeasureTheory.measure_biUnion_finset`, `MeasureTheory.measure_biUnion_finset_le`, `MeasureTheory.measure_sdiff_le_iff_le_add`
  (the current name of `measure_diff_le_iff_le_add`), `tsub_le_iff_right`, `finite_cover_balls_of_compact` (root namespace;
  also `IsCompact.finite_cover_balls`),
  `Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall` (alternative in §3.3), `Real.rpow_le_rpow`,
  `Real.rpow_natCast`, `Real.rpow_inv_rpow`, `ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_one`,
  `Complex.abs_re_le_norm`, `Complex.abs_im_le_norm`, `Complex.norm_le_abs_re_add_abs_im`, `Real.rpow_le_self_of_one_le`,
  `Real.mul_rpow`, `Set.subset_sdiff_union`, `mul_le_mul_left`, `Filter.Tendsto`.

**Used by.**
- M05: `lemma9`, `flowerG` (`corollary10`); `rhoRect`, `gaugeBall`, `rectGauge`, `rhoRectOpen`, `measure_rhoRect_eq_open`
  (`Box.toSet_eq_rhoRect`, `Box.measure_toSet_eq_gaugeBall`).
- M08, Theorem 14 (smoothing of `μ`): `lemma11`.
- M12, Lemma 26 (densities of weak limits): `lemma11` (with `ε ≡ 1`).
- M14, Lemma 37 (density of nets): `lemma11_ratio`.
- M16, Theorem 39 / Lemma 40 (hence M18, Theorem 44, through M16): `lemma11`.
- M17, Theorems 41 and 43: the quasi-squares `rhoRect μ z α r` (half-open) and `remark4`; the cells of M05 are quasi-squares
  by `Box.toSet_eq_rhoRect`. (M17 proves the inclusions of its Theorem 43 directly; `lemma9_gauge` has no consumer and is
  kept as the paper's claim on p. 906.)

---

## 1. The paper

**Regions (p. 873).** "Given a doubling measure `μ` and given `z ∈ ℂ` and `0 < r < s`, consider the associated regions
`F_r(z,s) = {ζ : D^r(ζ) ⊂ D^s(z)}` and `G_r(z,s) = ⋃_{ζ∈D^s(z)} D^r(ζ)`. By definition `F_r(z,s) ⊂ D^s(z) ⊂ G_r(z,s)`.
Let `γ` be the constant given by Lemma 1."

**Lemma 9 (p. 873).** "Let `r > 0` be fixed. There exists `c > 0` such that if `ε(s) = cr/s^{γ²}`, for all `z ∈ ℂ` and
`s > r` we have (a) `G_r(z,s) ⊂ D^{s+ε(s)}(z)`. (b) `D^{s−ε(s)}(z) ⊂ F_r(z,s)`."
Proof (printed): "Applying Lemma 1 to `D^r(ζ)` and `D^s(z)`, and using (4), we have
`s^{γ²}/r ≲ sρ(z)/(rρ(ζ)) ≲ s^{1/γ²}/r`. (a) If `ζ ∈ D^s(z)` we have `sρ(z) + rρ(ζ) ≤ sρ(z)(1 + cr/s^{γ²})` for some
`c > 0`. (b) `D^r(ζ) ⊂ D^s(z)` when `|ζ−z| + rρ(ζ) ≤ sρ(z)`. For `ζ ∈ D^{s−ε(s)}(z)`
`|ζ−z| + rρ(ζ) ≤ (s−ε(s))ρ(z) + c₁sρ(z)(r/s^{γ²})`. Thus if `(s−ε(s))ρ(z)+csρ(z)(r/s^{γ²}) ≤ sρ(z)` we have
`D^{s−ε(s)}(z) ⊂ F_r(z,s)`."

- **[NOTEBOOK] (= B3, E).** The proof shows `G_r(z,s) ⊂ D(z, s(1 + cr/s^{γ²})ρ(z)) = D^{s + c r s^{1−γ²}}(z)`: the radius
  increment is `s·cr/s^{γ²}`, so `ε(s)` must be `c r s^{1−γ²}`, not `cr/s^{γ²}`. **As printed, (a) is false:** for Lebesgue
  measure `ρ ≡ π^{−1/2}`, `G_r(z,s) = D^{s+r}(z)`, and `D^{s+r}(z) ⊄ D^{s + cr/s^{γ²}}(z)` as soon as `c s^{−γ²} < 1`.
  Only `ε(s)/s → 0` is used later, which holds for `c r s^{1−γ²}`.
- **[NOTEBOOK] (S).** The restriction `s > r` is not needed. We state Lemma 9 for all `r ≥ 0`, `s ≥ 0` with
  `ε(s) = A r (1+s)^{1−δ}`; `δ ∈ (0,1)` comes from Lemma 2 / `massRadius_comparison` and plays the role of `γ²`.
- **[NOTEBOOK] (T, minor).** In the printed proof, `s^{γ²}/r ≲ sρ(z)/(rρ(ζ))` needs (4) for `D^r(ζ)` with `r > 1`
  (the lower bound in (4) is for `r > 1`); the constant depends on `r`. With Lemma 2 the argument is one line (§3.2).

**Lemma 11 (p. 874).** "Let `ε(r)` be a positive function such that `lim_{r→∞} ε(r)/r = 0`. Then
`lim_{r→∞} μ(D^{r+ε(r)}(z))/μ(D^r(z)) = lim_{r→∞} μ(D^{r−ε(r)}(z))/μ(D^r(z)) = 1` uniformly in `z ∈ ℂ`."

**Lemma 12 (p. 874).** "For every `z ∈ ℂ` define the measure `ν_z` on `ℝ⁺` by
`ν_z(A) = μ({ζ = z + re^{iθ} : r ∈ A})`, `A ⊂ ℝ⁺`. Then `ν_z` is doubling and there exists `K` independent of `z` such
that `C_{ν_z} ≤ K C_μ`."
Proof (printed): "Given `x ∈ ℝ⁺` and `r > 0` let `I^r(x) = (x−r, x+r) ∩ ℝ⁺`. … Let
`A^r_z(x) = {ζ = z + se^{iθ} : s ≥ 0, |s−x| < r}`. By definition `ν_z(I^{2r}(x)) = μ(A^{2r}_z(x))`. Split `A^{2r}_z(x)`
into `k := [2π/4r]` sectors `S_j = {… |s − x| < 2r, (j−1)2π/k ≤ θ < j 2π/k}`. Being `μ` doubling there exists `K > 0` such
that `μ(S_j) ≤ KC_μ μ(S̃_j)`, where `S̃_j` is half the sector … Since the `S̃_j`'s are disjoint and `∪_j S̃_j ⊂ A^r_z(x)` …
`ν_z(I^{2r})(x) = … ≤ KC_μ ν_z(I^r(x))`."

- **[NOTEBOOK] (= B18, T/G).** The number of sectors `k = [2π/4r]` does not depend on `x` and is dimensionally wrong (it
  compares an angle with a length): the sectors have opening angle `2π/k ≈ 4r`, so at distance `≈ x` from `z` each one is
  an arc of length `≈ 4rx` and radial width `4r`, i.e. of length `≈ x` times its width. This ratio is unbounded (and not
  even scale-invariant), so `μ(S_j)` is not comparable to `μ(S̃_j)` with a uniform constant; moreover `k = 0` for
  `r > π/2`. For `x < 2r` the "sectors" all contain
  points near `z` and are not quasi-discs either. One needs `k ≃ x/r` *and* a separate treatment of `x ≲ r`. We give a
  different, complete proof: for `x < 2r` the annulus `A^r` contains a disc `D(w, r)` with `|w − z| = x` and `A^{2r}`
  is inside `D(w, 6r)`; for `x ≥ 2r` cover `A^{2r}` by the discs `D(w, 3r)`, `w` running over a maximal `r`-separated
  subset of the circle `|w − z| = x`, whose discs `D(w, r/2)` are disjoint and lie in `A^r`. This gives `C_{ν_z} ≤ C_μ³`
  (a power of `C_μ`, not `K C_μ`; harmless).
- **[NOTEBOOK] (= B24, T).** "`ν_z(I^{2r})(x)`" should be `ν_z(I^{2r}(x))`.
- **[NOTEBOOK] (S, formalization remark; not a gap of the paper).** The paper takes `x ∈ ℝ⁺` and
  `I^r(x) = (x−r,x+r) ∩ ℝ⁺`, i.e. `ν_z` is doubling on the metric space `ℝ⁺`. We take `ν_z` as a measure on `ℝ` (carried by
  `[0, ∞)`), and then doubling holds only at centres `x ≥ 0`: for `x = −3r/2`, `(x − r, x + r) ∩ [0, ∞) = ∅` but
  `ν_z(I^{2r}(x)) = μ(D(z, r/2)) > 0`. So `lemma12` is stated for `x ≥ 0`, and the one-dimensional decay lemma
  (§3.4) is proved under this restricted doubling.

**Proof of Lemma 11 (p. 875).** "It is enough to see that `lim_{r→∞} μ(D^{r+ε(r)}(z)∖D^r(z))/μ(D^r(z)) = 0` uniformly
in `z`. By definition of `ν_z` we have `μ(D^{r+ε(r)}(z)∖D^r(z))/μ(D^r(z)) = ν_z((rρ(z),(r+ε(r))ρ(z)))/ν_z((0,r))`, and by
the corresponding version of Lemma 1 for doubling measures in `ℝ⁺`, and by Lemma 12, there exists `K > 0` independent of
`z` such that `ν_z((rρ(z),(r+ε(r))ρ(z)))/ν_z((0,r)) ≤ K(ε(r)/r)^γ`."

- **[NOTEBOOK] (= B25, T).** The denominator `ν_z((0,r))` should be `ν_z((0, rρ(z)))` (twice).
- **[NOTEBOOK] (G).** "It is enough to see that [the outer annulus is small]" only covers the first limit. The second
  limit needs the inner annulus `D^r(z) ∖ D^{r−ε(r)}(z)`, which is handled by the same estimate (we prove both, §3.5).
- **[NOTEBOOK] (G, minor).** "The corresponding version of Lemma 1 for doubling measures in `ℝ⁺`" is not in [C] in
  this form (Christ's Lemma 2.1 is for `ℂ`), although annular decay for doubling measures on the line is standard. It is
  stated and proved here as `interval_decay` (§3.4).

**Remark 4 (p. 875).** "An analogous result is true if in the definition of `ν_z` we use, instead of a radial projection
with respect to `z`, a projection associated to quasi-squares of a fixed ratio `α ∈ [e^{−1}, e]` … Let `Q^r_α(z)` denote
the rectangle with vertices `z+r(1+iα)`, `z+r(1−iα)`, `z−r(1+iα)` and `z−r(1−iα)`. Given `z ∈ ℂ` consider the measure
`ν_z` in `ℝ` such that `ν_z(I^r(x)) = μ(Q^{x+r}_α(z) ∖ Q^{x−r}_α(z))` on any interval `I^r(x)`. As before, there exists
`K > 0` independent of `z ∈ ℂ` and `α ∈ [e^{−1}, e]` such that `ν_z` is doubling with `C_ν ≤ KC_μ`. Therefore, if
`R^r_α(z) := Q^{rρ(z)}_α(z)`, `lim_{r→∞} μ(R^{r+ε(r)}_α(z))/μ(R^r_α(z)) = lim_{r→∞} μ(R^{r+ε(r)}_α(z))/μ(R^r_α(z)) = 1`
uniformly in `z`."

- **[NOTEBOOK] (= B26, T).** The two displayed limits are identical; the second one should have `R^{r−ε(r)}_α(z)`.
- **[NOTEBOOK] (S).** `Q^t_α(z)` is the ball of radius `t` of the gauge `N_α(w) = max(|Re w|, |Im w|/α)`, which is
  comparable to `|w|` with constant `2e` for `α ∈ [e^{−1}, e]`. So Remark 4 is literally Lemma 11 for a different norm,
  and the uniformity in `α` is uniformity in the comparability constant. We prove Lemma 12, the decay estimate and
  Lemma 9 once for such gauges.

---

## 2. Design decisions

1. **Uniform constants.** Every quantitative statement has the form `∀ Cd (parameters), ∃ constants, ∀ μ,
   IsDoublingMeasure μ Cd → …` (README §2.6). Lemma 11 and Remark 4 are uniform in `z`, in `μ`, and (Remark 4) in
   `α ∈ [L⁻¹, L]`.
2. **`ν_z` as a pushforward.** `radialProj μ z = μ.map (ζ ↦ ‖ζ − z‖)`, a measure on `ℝ` carried by `[0,∞)`. Since
   `ζ ↦ ‖ζ − z‖` is continuous, `radialProj μ z (ball x r) = μ({ζ : |‖ζ − z‖ − x| < r})` (`Measure.map_apply`), which is the
   paper's `μ(A^r_z(x))` (for `x ≥ 0`; `ball x r = Ioo (x−r) (x+r)` by `Real.ball_eq_Ioo`). Doubling is stated only for
   centres `x ≥ 0` (§1, NOTEBOOK).
3. **Gauges.** `IsComparableGauge N c`: `N(t w) = t N(w)` for `t ≥ 0`, `N(−w) = N(w)`, `N(v + w) ≤ N(v) + N(w)`,
   `‖w‖ ≤ c N(w)`, `N(w) ≤ c‖w‖`, `1 ≤ c`. Instances: `‖·‖` (`c = 1`) and `rectGauge α = max(|Re|, |Im|/α)` (`c = 2L` for
   `α ∈ [L⁻¹, L]`). `gaugeBall N z t = {w : N(w − z) < t}`; `gaugeBall ‖·‖ z t = ball z t`.
4. **Quasi-squares: half-open `rhoRect` (exported), open `rhoRectOpen` (proof device).** The paper's
   `R^r_α(z) = Q^{rρ(z)}_α(z)` (vertices `z ± rρ(z)(1 ± iα)`) is
   `rhoRect μ z α r := OC.rect (x − rρ) (x + rρ) (y − αrρ) (y + αrρ)` (`z = x + iy`, `ρ = ρ(z)`), the **half-open** rectangle
   `[x − rρ, x + rρ) × [y − αrρ, y + αrρ)`. Reasons: the cells of an exact partition of `ℂ` must be half-open, and M05's
   cells are `OC.rect`s (`Box.toSet_eq_rhoRect`: every box is a `rhoRect` around its centre); Theorem 43 counts points
   (`encard`), which is boundary-sensitive. The argument order `(α r)` follows the paper's `R^r_α`: ratio first,
   size last. For the proofs the open rectangle `rhoRectOpen μ z α r := gaugeBall (rectGauge α) z (rρ(z))` is used:
   it is a gauge ball, so Lemma 12, annular decay and Lemma 9 apply. For a doubling `μ` and `α > 0` both have the same mass
   (`measure_rhoRect_eq_open`: the difference lies in two lines, which are null), so `remark4` is stated for `rhoRect`
   and proved for `rhoRectOpen`.
5. **Lemma 11 in quantitative form.** The users of Lemma 11 need it in different forms: M08, M12 and M16 the limit form
   for an `ε = o(r)` (of either sign in M08) (`lemma11`); M14 the scale-invariant ratio form `μ(D^s) ≤ (1+η)μ(D^r)` for
   `s ≤ (1+θ)r` (`lemma11_ratio`), which follows from the bound `μ(D^{r+t}) ≤ (1 + A(t/r)^γ)μ(D^r)` for `0 ≤ t ≤ r` at
   every scale (`lemma11_quant`). The quantitative `annular_decay` (`μ(D(z,R+h)∖D(z,R)) ≤ A(h/R)^γ μ(D(z,R))`) serves
   all of them.
   `lemma11` is stated without a sign condition on `ε` (if `ε(r) < 0` the inequalities are trivial), so it has no unused
   hypothesis.
6. **Lemma 11 as two inequalities.** The paper's "`lim (ratio) = 1` uniformly" is equivalent to: for every `η > 0` there is
   `R₀` with `μ(D^{r+ε(r)}) ≤ (1+η)μ(D^r)` and `μ(D^r) ≤ (1+η)μ(D^{r−ε(r)})` for `r ≥ R₀` (the ratios are `≥ 1`, resp.
   `≤ 1`, automatically when `ε ≥ 0`). This avoids `ℝ≥0∞` division (README §2.4).
7. **Lemma 9 with `ε(s) = A r (1+s)^{1−δ}`**, for all `r ≥ 0`, `s ≥ 0` (the paper: `s > r`). `D^{s−ε(s)}(z) = ∅` when
   `s ≤ ε(s)` (Mathlib: `ball z t = ∅` for `t ≤ 0`), so (b) is trivially true there.
8. **Names.** `flowerF`, `flowerG` (the TeX label of Lemma 9 is `flors`, "flowers").

---

## 3. Detailed proofs

Throughout, `μ` is a measure with `IsDoublingMeasure μ Cd`; `ρ = massRadius μ`; `ρ > 0` everywhere
(`IsDoublingMeasure.massRadius_pos`). Doubling is used in the iterated form `μ(D(w, 2^k t)) ≤ Cd^k μ(D(w, t))`
(`IsDoublingMeasure.measure_ball_two_pow_le`, with `measure_mono` for radii `≤ 2^k t`). Let `(A₁, δ₁, η₁)` be the
constants of `massRadius_comparison Cd`:
`ρ(ζ) ≤ A₁ ρ(z)(1 + qdist μ z ζ)^{1−δ₁}` and `ρ(z) ≤ A₁ ρ(ζ)(1 + qdist μ z ζ)^{η₁}` for all `z, ζ`, with `0 < δ₁ < 1`.

### 3.1 Gauges and quasi-squares

Write `t := rρ(z)`, `x := z.re`, `y := z.im`.
- `mem_rhoRect` (no hypothesis): by definition (`OC.rect_mem_iff`, which is `Iff.rfl`) `w ∈ rhoRect μ z α r ↔
  (x − t ≤ w.re ∧ w.re < x + t) ∧ (y − αrρ(z) ≤ w.im ∧ w.im < y + αrρ(z))`; subtract `x`, resp. `y`
  (`Complex.sub_re`, `Complex.sub_im`, `sub_le_iff_le_add`, `sub_lt_iff_lt_add'`; `linarith` in each direction).
- `measurableSet_rhoRect`: `OC.measurableSet_rect _ _ _ _` (the definition is an `OC.rect`).
- `mem_rhoRectOpen` (`α > 0`): `w ∈ rhoRectOpen μ z α r ↔ max |(w−z).re| (|(w−z).im|/α) < rρ(z) ↔ |(w−z).re| < rρ(z) ∧
  |(w−z).im| < α r ρ(z)` (`max_lt_iff`, `div_lt_iff₀`).
- `measure_rhoRect_eq_open` (`μ` doubling, `α > 0`; every `r`). Put `t := rρ(z)`, so `αrρ(z) = αt`.
  *(i) `rhoRectOpen μ z α r ⊆ rhoRect μ z α r`:* by `mem_rhoRectOpen`, `|(w−z).re| < t` and `|(w−z).im| < αt`, so
  `−t < (w−z).re < t`, `−αt < (w−z).im < αt` (`abs_lt`), and `mem_rhoRect` applies.
  *(ii) `rhoRect μ z α r ⊆ rhoRectOpen μ z α r ∪ {w | w.re = x − t} ∪ {w | w.im = y − αt}`:* if `w ∈ rhoRect` lies on
  neither line, the two non-strict inequalities of `mem_rhoRect` are strict, so `|(w−z).re| < t`, `|(w−z).im| < αt`
  and `w ∈ rhoRectOpen` (`mem_rhoRectOpen`).
  Hence `μ(rhoRectOpen) ≤ μ(rhoRect) ≤ μ(rhoRectOpen) + μ{re = x − t} + μ{im = y − αt} = μ(rhoRectOpen)`
  (`measure_mono`, `measure_union_le`, `IsDoublingMeasure.measure_re_eq`, `.measure_im_eq`). No case distinction on the
  sign of `t` is needed: for `t ≤ 0` both sets are empty and (i), (ii) hold trivially. `α > 0` is needed: for `α ≤ 0`
  the half-open rectangle is empty while the gauge ball `{|Re(w − z)| < t}` is a vertical strip (`|Im|/α ≤ 0`).
- `isComparableGauge_norm`: `‖(t:ℂ) w‖ = |t| ‖w‖ = t‖w‖` for `t ≥ 0` (`norm_mul`, `Complex.norm_real`); the rest is the
  triangle inequality; `c = 1`.
- `isComparableGauge_rectGauge` (`1 ≤ L`, `L⁻¹ ≤ α ≤ L`, so `α > 0`): homogeneity since `(t w).re = t w.re`,
  `(t w).im = t w.im` for real `t`; symmetry; subadditivity coordinatewise (`abs_add`, `max_le`, `add_div`).
  `‖w‖ ≤ |w.re| + |w.im| ≤ N + αN ≤ (1+L)N ≤ 2L N` (`Complex.norm_le_abs_re_add_abs_im`); `N = max(|re|, |im|/α) ≤
  max(‖w‖, L‖w‖) = L‖w‖ ≤ 2L‖w‖` (`Complex.abs_re_le_norm`, `Complex.abs_im_le_norm`, `1/α ≤ L`); `1 ≤ 2L`.
- `gaugeBall_norm`: `w ∈ ball z t ↔ dist w z < t ↔ ‖w − z‖ < t` (`dist_eq_norm`).
- Consequences used below, for an `IsComparableGauge N c`: `N(0) = 0` (homogeneity with `t = 0`); the reverse triangle
  inequality `|N(a) − N(b)| ≤ N(a − b)` (from `add_le` and `neg`); hence `N` is `c`-Lipschitz, continuous and measurable;
  `ball z (t/c) ⊆ gaugeBall N z t ⊆ ball z (c t)` for `t ≥ 0`.

### 3.2 Lemma 9 (`lemma9`, `lemma9_gauge`)

Take `A := A₁`, `δ := δ₁` (for `lemma9`) and `A := (max c 1)² A₁`, `δ := δ₁` (for `lemma9_gauge`; `= c² A₁` as soon as an
`IsComparableGauge N c` is given, since then `c ≥ 1`; the `max` makes `0 < A` hold for every `c`). Fix `z`, `r ≥ 0`, `s ≥ 0`, and
put `ε := A r (1+s)^{1−δ} ≥ 0`.

*Key inequality.* If `‖ζ − z‖ < c s ρ(z)` (with `c = 1` for discs), then `qdist μ z ζ = ‖z−ζ‖/ρ(z) < cs`, so by
`massRadius_comparison` and monotonicity of `x ↦ x^{1−δ}` on `[0,∞)` (`Real.rpow_le_rpow`, exponent `1 − δ > 0`):
`ρ(ζ) ≤ A₁ρ(z)(1 + cs)^{1−δ} ≤ A₁ c ρ(z)(1+s)^{1−δ}`, using `1 + cs ≤ c(1+s)` (as `c ≥ 1`),
`(c(1+s))^{1−δ} = c^{1−δ}(1+s)^{1−δ}` (`Real.mul_rpow`) and `c^{1−δ} ≤ c` (`Real.rpow_le_self_of_one_le`-type bound,
`c ≥ 1`, `1 − δ ≤ 1`). Hence `c r ρ(ζ) ≤ c² A₁ r (1+s)^{1−δ} ρ(z) = ε ρ(z)` (`r ≥ 0`).

*(a), discs.* Let `w ∈ flowerG μ r z s`: `w ∈ D(ζ, rρ(ζ))` for some `ζ` with `‖ζ − z‖ < sρ(z)`. Then
`‖w − z‖ ≤ ‖w − ζ‖ + ‖ζ − z‖ < rρ(ζ) + sρ(z) ≤ (s + ε)ρ(z)`, i.e. `w ∈ rhoBall μ z (s + ε)`. (If `r = 0` the inner disc is
empty.)

*(b), discs.* Let `ζ ∈ rhoBall μ z (s − ε)`, so `s − ε > 0` and `‖ζ − z‖ < (s−ε)ρ(z) ≤ sρ(z)`. By the key inequality
`rρ(ζ) ≤ ερ(z)`, so `rρ(ζ) + dist ζ z < sρ(z)` and `ball ζ (rρ(ζ)) ⊆ ball z (sρ(z))` (`Metric.ball_subset_ball'`), i.e.
`ζ ∈ flowerF μ r z s`.

*(a), gauge.* `w ∈ ball ζ (rρ(ζ))`, `N(ζ − z) < sρ(z)`. Then `‖ζ − z‖ ≤ c N(ζ − z) < c s ρ(z)`, and
`N(w − z) ≤ N(w − ζ) + N(ζ − z) ≤ c‖w − ζ‖ + N(ζ − z) < c r ρ(ζ) + sρ(z) ≤ (s + ε)ρ(z)`.

*(b), gauge.* `N(ζ − z) < (s − ε)ρ(z)`: as before `c r ρ(ζ) ≤ ερ(z)` and for `w ∈ ball ζ (rρ(ζ))`,
`N(w − z) < c r ρ(ζ) + (s − ε)ρ(z) ≤ sρ(z)`.

Constants: `A = A₁` (resp. `(max c 1)² A₁`), `δ = δ₁`, depending only on `Cd` (and `c`). `0 < A`, `0 < δ < 1` from
`massRadius_comparison`.

### 3.3 Lemma 12 (`lemma12`, `lemma12_gauge`)

We prove the gauge version; `lemma12` is the case `N = ‖·‖`, `c = 1` (`isComparableGauge_norm`; there the constant is
`K = Cd³` with the sharper bookkeeping indicated in brackets).

Fix `z`, `x ≥ 0`, `r > 0`. Write `A^t := {ζ : |N(ζ − z) − x| < t}` (for `t > 0`). Since `ζ ↦ N(ζ − z)` is continuous
(§3.1), `Measure.map_apply` gives `gaugeProj μ N z (ball x t) = μ(A^t)` (with `Real.ball_eq_Ioo`). Let
`k := ⌈log₂(12 c²)⌉₊` and `K := Cd^k`. We show `μ(A^{2r}) ≤ K μ(A^r)`.

*Case 1: `x < 2r`.* Put `w := z + (x / N(1))·1`. Then `N(1) ≥ ‖1‖/c > 0` and `N(w − z) = (x/N(1)) N(1) = x`. 
- `gaugeBall N w r ⊆ A^r`: for `N(ζ − w) < r`, `|N(ζ − z) − N(w − z)| ≤ N(ζ − w) < r` (reverse triangle).
- `ball w (r/c) ⊆ gaugeBall N w r` (§3.1).
- `A^{2r} ⊆ gaugeBall N z (x + 2r) ⊆ gaugeBall N w (2x + 2r) ⊆ gaugeBall N w (6r) ⊆ ball w (6cr)`
  (`N(ζ − w) ≤ N(ζ − z) + N(z − w) = N(ζ − z) + x`; `x < 2r`).
- `μ(ball w (6cr)) ≤ Cd^k μ(ball w (r/c))` since `6cr ≤ 2^k (r/c)` (`2^k ≥ 12c² ≥ 6c²`).
So `μ(A^{2r}) ≤ Cd^k μ(A^r)`. [Discs: `A^{2r} ⊆ ball w (6r) ⊆ ball w (8r)`, `μ(ball w (8r)) ≤ Cd³ μ(ball w r)` and
`ball w r ⊆ A^r`.]

*Case 2: `x ≥ 2r`.* Let `S := {w : N(w − z) = x}`; it is closed (continuity) and bounded (`‖w − z‖ ≤ cx`), hence compact.
Let `ε₀ := r/(2c)`.
- *A finite maximal `2ε₀`-separated subset `W ⊆ S`.* By `finite_cover_balls_of_compact` (root namespace) there is a finite `T ⊆ S`
  with `S ⊆ ⋃_{y∈T} ball y ε₀`. Every `W ⊆ S` with pairwise distances `≥ 2ε₀` has `#W ≤ #T` (a ball of radius `ε₀`
  contains at most one point of `W`; choose for each `w ∈ W` a `y ∈ T` with `w ∈ ball y ε₀`; this map is injective). Among
  the finite `2ε₀`-separated subsets of `S` (there is one: `∅`) choose one, `W`, of maximal cardinality
  (`Nat.findGreatest` on `n ≤ #T`). Maximality gives: every `y ∈ S` has some `w ∈ W` with `‖y − w‖ < 2ε₀ = r/c`
  (otherwise `W ∪ {y}` is larger and still separated).
- The discs `ball w ε₀`, `w ∈ W`, are pairwise disjoint, and `ball w ε₀ ⊆ gaugeBall N w (r/2) ⊆ A^r` (as in Case 1, since
  `N(w − z) = x`).
- *Covering.* Let `ζ ∈ A^{2r}`. Then `N(ζ − z) > x − 2r ≥ 0`, so `ζ ≠ z`. Put `t := x/N(ζ − z) ≥ 0` and
  `ζ' := z + t(ζ − z)`. Then `N(ζ' − z) = t N(ζ − z) = x`, so `ζ' ∈ S`, and `ζ − ζ' = (1 − t)(ζ − z)`, whence
  `N(ζ − ζ') = |1 − t| N(ζ − z) = |N(ζ − z) − x| < 2r` (homogeneity, and `neg` when `1 − t < 0`). Pick `w ∈ W` with
  `‖ζ' − w‖ < r/c`, so `N(ζ' − w) < r`. Then `N(ζ − w) < 3r` and `‖ζ − w‖ < 3cr`.
  Hence `A^{2r} ⊆ ⋃_{w∈W} ball w (3cr)`.
- `μ(ball w (3cr)) ≤ Cd^k μ(ball w ε₀)` since `3cr = 6c² ε₀ ≤ 2^k ε₀`.
- `μ(A^{2r}) ≤ Σ_{w∈W} μ(ball w (3cr)) ≤ Cd^k Σ_{w∈W} μ(ball w ε₀) = Cd^k μ(⋃_{w∈W} ball w ε₀) ≤ Cd^k μ(A^r)`
  (`measure_biUnion_finset_le`, `measure_biUnion_finset` for the disjoint union, `measure_mono`).
  [Discs: `W` maximal `r`-separated on the circle, `ball w (r/2)` disjoint inside `A^r`, `A^{2r} ⊆ ⋃ ball w (3r)`,
  `μ(ball w (3r)) ≤ μ(ball w (4r)) ≤ Cd³ μ(ball w (r/2))`.]

Constant: `K = Cd^{⌈log₂(12c²)⌉₊}`, depending only on `Cd`, `c`. (Alternative to the maximal separated set:
`Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall` with the family `closedBall w ε₀`, `w ∈ S`, `τ = 4`; the
disjoint subfamily is finite because its centres lie in the compact `S` and are `2ε₀`-separated. The constant becomes a
slightly larger power of `Cd`.)

### 3.4 The one-dimensional decay lemma (`interval_decay`)

Let `ν` be a measure on `ℝ`, finite on balls, with `ν(ball x (2t)) ≤ K ν(ball x t)` for `x ≥ 0`, `t > 0`. Put
`K' := max K 1`, `θ := max (1 − K'^{−3}) (1/2) ∈ [1/2, 1)`, `γ := −log₂ θ = log(1/θ)/log 2 ∈ (0, 1]`, and
`A := max (K' θ^{−3}) (K'² 8^γ)`. Fix `0 < h ≤ R`; note `ball R h = Ioo (R − h) (R + h)` and `ball (R/2) (R/2) = Ioo 0 R`.

*Large `h`: `h > R/8`.* `Ioo (R−h) (R+h) ⊆ ball (R/2) (2R)` and two doublings at the centre `R/2 ≥ 0` give
`ν(ball R h) ≤ K'² ν(Ioo 0 R) ≤ K'² 8^γ (h/R)^γ ν(Ioo 0 R)` since `8h/R > 1`.

*Small `h`: `h ≤ R/8`.* Let `n := ⌊log₂(R/(4h))⌋₊ ≥ 1`, so `2^n h ≤ R/4` and `n > log₂(R/h) − 3`. For `0 ≤ j ≤ n` let
`J_j := ball R (2^j h)`. For `j < n` let `x_j := R − 3·2^{j−1} h` (`2^{j−1} := 2^j/2`); since `2^{j+1}h ≤ R/4`,
`x_j ≥ 13R/16 > 0`.
- `ball x_j (2^{j−1}h) = Ioo (R − 2^{j+1}h) (R − 2^j h) ⊆ J_{j+1} ∖ J_j`.
- `J_{j+1} ⊆ ball x_j (8·2^{j−1}h)` (the endpoints of `J_{j+1}` are at distance `2^{j−1}h` and `7·2^{j−1}h` from `x_j`),
  so three doublings at the centre `x_j ≥ 0` give `ν(J_{j+1}) ≤ K'³ ν(ball x_j (2^{j−1}h))`.
- Hence `ν(J_j) + K'^{−3} ν(J_{j+1}) ≤ ν(J_j) + ν(ball x_j (2^{j−1}h)) ≤ ν(J_{j+1})`, i.e. (all finite)
  `ν(J_j) ≤ (1 − K'^{−3}) ν(J_{j+1}) ≤ θ ν(J_{j+1})`.
- Iterating, `ν(J_0) ≤ θ^n ν(J_n)`. Also `J_n ⊆ Ioo (3R/4) (5R/4) ⊆ ball (R/2) R`, so `ν(J_n) ≤ K' ν(Ioo 0 R)`.
- `θ^n ≤ θ^{log₂(R/h) − 3} = θ^{−3} (h/R)^γ` (`θ < 1`, `n ≥ log₂(R/h) − 3`, `θ^{log₂ y} = y^{log₂ θ} = y^{−γ}`).
So `ν(ball R h) ≤ K' θ^{−3} (h/R)^γ ν(Ioo 0 R)`. In both cases the bound `A (h/R)^γ ν(Ioo 0 R)` holds. `A, γ` depend only
on `K`.

(The paper's "version of Lemma 1 for doubling measures in `ℝ⁺`" also includes an upper bound; it is not needed.)

### 3.5 Annular decay (`annular_decay_gauge`, `annular_decay`)

Let `(K, …)` be from `lemma12_gauge Cd c`, `(A₂, γ)` from `interval_decay K`, `k₂ := ⌈log₂(2c²)⌉₊`, and
`A := max (A₂ 2^γ) (Cd^{k₂} 2^γ)`. Fix `μ`, `N`, `z`, `0 < R`, `0 ≤ h ≤ R`, and let `ν := gaugeProj μ N z`. Then
`ν(ball x t) = μ({ζ : |N(ζ−z) − x| < t}) ≤ μ(ball z (c(x+t))) < ∞` (`IsDoublingMeasure.measure_ball_lt_top`), and `ν` is
doubling at centres `x ≥ 0` with constant `K` (`lemma12_gauge`). Also
`ν(Ioo 0 R) = μ({0 < N(ζ − z) < R}) ≤ μ(gaugeBall N z R)`.
- `h = 0`: both annuli are empty.
- `0 < h`, `2h ≤ R`: the outer annulus `{R ≤ N(ζ−z) < R + h}` and the inner annulus `{R − h ≤ N(ζ−z) < R}` are both
  contained in `{|N(ζ−z) − R| < 2h}`, whose `μ`-measure is `ν(ball R (2h)) ≤ A₂ (2h/R)^γ ν(Ioo 0 R) ≤
  A₂ 2^γ (h/R)^γ μ(gaugeBall N z R)` (`interval_decay` with `R`, `2h ≤ R`).
- `2h > R`: outer annulus `⊆ gaugeBall N z (2R) ⊆ ball z (2cR)` and
  `μ(ball z (2cR)) ≤ Cd^{k₂} μ(ball z (R/c)) ≤ Cd^{k₂} μ(gaugeBall N z R)`; inner annulus `⊆ gaugeBall N z R`. Since
  `(h/R)^γ ≥ 2^{−γ}` and `Cd ≥ 1` (`one_le_const`), both are `≤ A (h/R)^γ μ(gaugeBall N z R)`.

`annular_decay` is the case `N = ‖·‖`, `c = 1` (`gaugeBall_norm`).

### 3.6 Lemma 11 and Remark 4 (`lemma11`, `remark4`)

Let `(A, γ)` be from `annular_decay Cd` (for `remark4`: from `annular_decay_gauge Cd (2L)`; every `rectGauge α` with
`α ∈ [L⁻¹, L]` is an `IsComparableGauge … (2L)` by `isComparableGauge_rectGauge`). Given `η > 0` choose `θ ∈ (0, 1/2]`
with `A θ^γ ≤ η/(1+η)`; then `1 + Aθ^γ ≤ 1 + η` and `(1 − Aθ^γ)^{−1} ≤ 1 + η`. Since `ε(r)/r → 0`, there is `R₀ > 0` with
`|ε(r)| ≤ θ r` for all `r ≥ R₀` (`Metric.tendsto_atTop`/`Filter.Tendsto.eventually` with `abs_sub_lt_iff`, then take
`R₀ ≥ 1`). This `R₀` depends only on `ε, η, Cd` (and `L`): it is independent of `μ` and `z`.

Fix `r ≥ R₀`, `z`, and put `R := rρ(z) > 0`, `h := |ε(r)| ρ(z)`, so `0 ≤ h ≤ θR ≤ R` and `(h/R)^γ ≤ θ^γ`.
- *Outer.* If `ε(r) ≤ 0`, `D^{r+ε(r)}(z) ⊆ D^r(z)` and the claim follows from `1 ≤ 1 + η`. Otherwise
  `rhoBall μ z (r + ε r) = ball z (R + h)` and
  `μ(ball z (R+h)) ≤ μ(ball z R) + μ(ball z (R+h) ∖ ball z R) ≤ (1 + Aθ^γ) μ(ball z R) ≤ (1+η) μ(D^r(z))`.
- *Inner.* If `ε(r) ≤ 0`, `D^r(z) ⊆ D^{r−ε(r)}(z)`. Otherwise `rhoBall μ z (r − ε r) = ball z (R − h)` and
  `μ(ball z R) ≤ μ(ball z (R − h)) + Aθ^γ μ(ball z R)`; as `μ(ball z R) < ∞`, `(1 − Aθ^γ) μ(ball z R) ≤ μ(ball z (R−h))`
  (`measure_sdiff_le_iff_le_add`, `tsub_le_iff_right`; or pass to `toReal`), hence
  `μ(D^r(z)) ≤ (1+η) μ(D^{r−ε(r)}(z))`.

`remark4`: `α ∈ [L⁻¹, L]` with `L ≥ 1` gives `α > 0`, so `measure_rhoRect_eq_open` rewrites the three masses
`μ(rhoRect μ z α t)` (`t = r + ε(r), r, r − ε(r)`) as `μ(rhoRectOpen μ z α t)`, and
`rhoRectOpen μ z α t = gaugeBall (rectGauge α) z (tρ(z))` by definition. The argument above, with `annular_decay_gauge Cd
(2L)` for `N = rectGauge α` (an `IsComparableGauge … (2L)` by `isComparableGauge_rectGauge`), `R = rρ(z)` and
`h = |ε(r)|ρ(z)`, proves the two inequalities for the gauge balls; `R₀` depends only on `Cd, L, ε, η`.

### 3.7 Quantitative forms of Lemma 11 (`lemma11_quant`, `lemma11_ratio`)

*`lemma11_quant`.* `(A, γ) :=` the constants of `annular_decay Cd`. Fix `μ`, `z`, `0 < r`, `0 ≤ t ≤ r`; `ρ := ρ(z) > 0`,
`R := rρ > 0`, `h := tρ ∈ [0, R]`. Then `rhoBall μ z (r + t) = ball z (R + h)` (`add_mul`), `rhoBall μ z r = ball z R`,
and `h/R = t/r` (`mul_div_mul_right`, `ρ ≠ 0`). Since `ball z (R+h) ⊆ ball z R ∪ (ball z (R+h) ∖ ball z R)`
(`Set.subset_sdiff_union`: `s ⊆ s \ t ∪ t`, and `Set.union_comm`),
`μ(ball z (R+h)) ≤ μ(ball z R) + μ(ball z (R+h) ∖ ball z R) ≤ μ(ball z R) + ofReal(A(h/R)^γ) μ(ball z R)`
(`measure_union_le`, first conjunct of `annular_decay`), and
`μ(ball z R) + ofReal(A(t/r)^γ) μ(ball z R) = ofReal(1 + A(t/r)^γ) μ(ball z R)` (`add_mul`, `one_mul`,
`ENNReal.ofReal_add` with `0 ≤ 1`, `0 ≤ A(t/r)^γ` (`Real.rpow_nonneg`), `ENNReal.ofReal_one`). Same constants `A, γ`.

*`lemma11_ratio`.* `(A, γ) :=` the constants of `lemma11_quant Cd`. Given `η > 0` put `θ := min 1 ((η/A)^{γ⁻¹}) > 0`
(`Real.rpow_pos_of_pos`); it depends only on `Cd, η`. Fix `μ`, `z`, `0 < r`, `s ≤ (1+θ)r`.
- *`s ≤ r`.* `sρ(z) ≤ rρ(z)`, so `rhoBall μ z s ⊆ rhoBall μ z r` (`Metric.ball_subset_ball`; for `s ≤ 0` the left side is
  empty anyway) and `μ(D^s) ≤ μ(D^r) ≤ ofReal(1+η) μ(D^r)` (`measure_mono`, `1 ≤ ofReal(1+η)`, `le_mul_of_one_le_left`).
- *`r < s`.* `t := s − r ∈ (0, θr]`; as `θ ≤ 1`, `t ≤ r`, and `0 ≤ t/r ≤ θ`. `lemma11_quant` with `r, t` gives
  `μ(D^s) = μ(D^{r+t}) ≤ ofReal(1 + A(t/r)^γ) μ(D^r)`. Now `(t/r)^γ ≤ θ^γ ≤ ((η/A)^{γ⁻¹})^γ = η/A`
  (`Real.rpow_le_rpow` twice, `γ > 0`; `Real.rpow_inv_rpow` with `η/A ≥ 0`, `γ ≠ 0`), so `1 + A(t/r)^γ ≤ 1 + η` and
  `ofReal(1 + A(t/r)^γ) ≤ ofReal(1 + η)` (`ENNReal.ofReal_le_ofReal`, then `mul_le_mul_left : b ≤ c → b * a ≤ c * a`, or `gcongr`).

---

## 4. Lean statements (verbatim copy of `MarcoMassanedaOrtega/Corona.lean`, proofs omitted)

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Integrals

/-!
# M04 — Corona lemmas (paper, §2.1, pp. 873–875)

Blueprint: `blueprint/M04_Corona.md`.

* **Lemma 9** (`lemma9`, and the gauge form `lemma9_gauge` used for rectangles): the regions
  `F_r(z, s) = {ζ : D^r(ζ) ⊆ D^s(z)}` and `G_r(z, s) = ⋃_{ζ ∈ D^s(z)} D^r(ζ)` are squeezed
  between `D^{s ∓ ε(s)}(z)`.  The printed `ε(s) = c r / s^{γ²}` is corrected to
  `ε(s) = A r (1 + s)^{1-δ}` (NOTEBOOK, B3).
* **Lemma 12** (`lemma12`, `lemma12_gauge`): the radial projection `ν_z` of `μ` is doubling at
  every centre `x ≥ 0`, with constant `Cd³`.  The printed sector argument is replaced by a
  covering argument (NOTEBOOK, B18).
* the one-dimensional decay lemma (`interval_decay`, the "version of Lemma 1 for doubling measures
  on `ℝ⁺`" quoted in the proof of Lemma 11);
* **annular decay** (`annular_decay`, `annular_decay_gauge`): the quantitative form of Lemma 11,
  `μ(D(z, R + h) \ D(z, R)) ≲ (h/R)^γ μ(D(z, R))`;
* **Lemma 11** (`lemma11`) and **Remark 4** (`remark4`, rectangles `R^r_α(z)`), in the limit form,
  uniform in `z`, in `μ` (doubling constant `Cd`) and, for Remark 4, in `α ∈ [L⁻¹, L]`;
  the quantitative forms `lemma11_quant` (`μ(D^{r+t}) ≤ (1 + A(t/r)^γ) μ(D^r)`) and
  `lemma11_ratio` (`μ(D^s) ≤ (1 + η) μ(D^r)` for `s ≤ (1 + θ) r`).

The quasi-squares `R^r_α(z)` of Remark 4 are the **half-open** rectangles `rhoRect μ z α r`
(definitionally an `OC.rect`, so that the cells of an exact partition, M05, are of this form).
For the proofs we use the open rectangles `rhoRectOpen μ z α r`, which are the balls of the gauge
`max(|Re w|, |Im w|/α)`: Lemma 12, annular decay and Lemma 9 are proved once for a gauge comparable
to the Euclidean norm (`IsComparableGauge`), and the boundary is `μ`-null
(`measure_rhoRect_eq_open`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Gauges and rectangles -/

/-- A *gauge* on `ℂ` comparable to the Euclidean norm with constant `c ≥ 1`: positively
homogeneous, symmetric, subadditive and `c⁻¹ ‖w‖ ≤ N w ≤ c ‖w‖`.  Its balls are the discs
(`N = ‖·‖`) or the rectangles `Q^t_α` of Remark 4 (`N = rectGauge α`). -/
structure IsComparableGauge (N : ℂ → ℝ) (c : ℝ) : Prop where
  one_le : 1 ≤ c
  smul : ∀ (t : ℝ) (w : ℂ), 0 ≤ t → N (t * w) = t * N w
  neg : ∀ w : ℂ, N (-w) = N w
  add_le : ∀ v w : ℂ, N (v + w) ≤ N v + N w
  norm_le : ∀ w : ℂ, ‖w‖ ≤ c * N w
  le_norm : ∀ w : ℂ, N w ≤ c * ‖w‖

/-- The gauge ball `{w : N(w - z) < t}`. -/
def gaugeBall (N : ℂ → ℝ) (z : ℂ) (t : ℝ) : Set ℂ :=
  {w | N (w - z) < t}

/-- The rectangle gauge `max(|Re w|, |Im w|/α)`.  Its ball of radius `t` centred at `z` is the
open rectangle `Q^t_α(z)` with vertices `z ± t(1 ± iα)` (Remark 4, p. 875). -/
def rectGauge (α : ℝ) (w : ℂ) : ℝ :=
  max |w.re| (|w.im| / α)

/-- **The quasi-square** `R^r_α(z)` (Remark 4, p. 875; also pp. 905–906): the half-open rectangle
`[x - rρ, x + rρ) × [y - αrρ, y + αrρ)` centred at `z = x + iy`, `ρ = ρ(z)`, i.e. with vertices
`z ± rρ(z)(1 ± iα)`.  It is definitionally an `OC.rect`, so the cells of the exact partitions of
M05 are quasi-squares (`Box.toSet_eq_rhoRect`).  Half-open, so that partitions are exact and
point counts (Theorem 43) are not ambiguous; for `μ` the boundary is null
(`measure_rhoRect_eq_open`). -/
def rhoRect (μ : Measure ℂ) (z : ℂ) (α r : ℝ) : Set ℂ :=
  OC.rect (z.re - r * massRadius μ z) (z.re + r * massRadius μ z)
    (z.im - α * r * massRadius μ z) (z.im + α * r * massRadius μ z)

theorem mem_rhoRect {μ : Measure ℂ} {z w : ℂ} {α r : ℝ} :
    w ∈ rhoRect μ z α r ↔
      (-(r * massRadius μ z) ≤ (w - z).re ∧ (w - z).re < r * massRadius μ z) ∧
        (-(α * r * massRadius μ z) ≤ (w - z).im ∧ (w - z).im < α * r * massRadius μ z) := by
  …

theorem measurableSet_rhoRect (μ : Measure ℂ) (z : ℂ) (α r : ℝ) :
    MeasurableSet (rhoRect μ z α r) := by
  …

/-- The open rectangle `Q^{rρ(z)}_α(z)`, the ball of radius `rρ(z)` of the gauge `rectGauge α`:
the proof device for Remark 4 (Lemma 12 and annular decay for gauges). -/
def rhoRectOpen (μ : Measure ℂ) (z : ℂ) (α r : ℝ) : Set ℂ :=
  gaugeBall (rectGauge α) z (r * massRadius μ z)

theorem mem_rhoRectOpen {μ : Measure ℂ} {z w : ℂ} {α r : ℝ} (hα : 0 < α) :
    w ∈ rhoRectOpen μ z α r ↔
      |(w - z).re| < r * massRadius μ z ∧ |(w - z).im| < α * (r * massRadius μ z) := by
  …

/-- The half-open and the open quasi-squares have the same mass: they differ by parts of two
lines, which are null for a doubling measure. -/
theorem measure_rhoRect_eq_open {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    (z : ℂ) {α : ℝ} (hα : 0 < α) (r : ℝ) :
    μ (rhoRect μ z α r) = μ (rhoRectOpen μ z α r) := by
  …

theorem isComparableGauge_norm : IsComparableGauge (fun w : ℂ ↦ ‖w‖) 1 := by
  …

/-- The rectangle gauges with ratio `α ∈ [L⁻¹, L]` are comparable to the norm with the uniform
constant `2L`. -/
theorem isComparableGauge_rectGauge {L α : ℝ} (hL : 1 ≤ L) (hα₁ : L⁻¹ ≤ α) (hα₂ : α ≤ L) :
    IsComparableGauge (rectGauge α) (2 * L) := by
  …

theorem gaugeBall_norm (z : ℂ) (t : ℝ) : gaugeBall (fun w : ℂ ↦ ‖w‖) z t = ball z t := by
  …

/-! ### Elementary properties of comparable gauges (implementation helpers, blueprint §3.1) -/

namespace IsComparableGauge

variable {N : ℂ → ℝ} {c : ℝ}

theorem pos_const (hN : IsComparableGauge N c) : 0 < c := by
  …

theorem zero (hN : IsComparableGauge N c) : N 0 = 0 := by
  …

theorem nonneg (hN : IsComparableGauge N c) (w : ℂ) : 0 ≤ N w := by
  …

theorem pos (hN : IsComparableGauge N c) {w : ℂ} (hw : w ≠ 0) : 0 < N w := by
  …

/-- Homogeneity for real factors of any sign: `N(t w) = |t| N(w)`. -/
theorem smul_abs (hN : IsComparableGauge N c) (t : ℝ) (w : ℂ) : N (t * w) = |t| * N w := by
  …

/-- The reverse triangle inequality `|N(a) - N(b)| ≤ N(a - b)`. -/
theorem abs_sub_le (hN : IsComparableGauge N c) (a b : ℂ) : |N a - N b| ≤ N (a - b) := by
  …

theorem lipschitzWith (hN : IsComparableGauge N c) : LipschitzWith (Real.toNNReal c) N := by
  …

theorem continuous (hN : IsComparableGauge N c) : Continuous N :=
  hN.lipschitzWith.continuous

theorem measurable_sub (hN : IsComparableGauge N c) (z : ℂ) : Measurable fun ζ ↦ N (ζ - z) :=
  (hN.continuous.comp (continuous_id.sub continuous_const)).measurable

theorem ball_subset_gaugeBall (hN : IsComparableGauge N c) (z : ℂ) (t : ℝ) :
    ball z (t / c) ⊆ gaugeBall N z t := by
  …

theorem gaugeBall_subset_ball (hN : IsComparableGauge N c) (z : ℂ) (t : ℝ) :
    gaugeBall N z t ⊆ ball z (c * t) := by
  …

/-- Projection on the gauge sphere `{N(· - z) = x}`, `x ≥ 0`: every `ζ` has a point `ζ'` on it
with `N(ζ - ζ') = |N(ζ - z) - x|` (radial projection; for `ζ = z` any point of the sphere). -/
theorem exists_proj (hN : IsComparableGauge N c) (z ζ : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ∃ ζ' : ℂ, N (ζ' - z) = x ∧ N (ζ - ζ') = |N (ζ - z) - x| := by
  …

end IsComparableGauge

/-! ## Lemma 9 -/

/-- `F_r(z, s) = {ζ : D^r(ζ) ⊆ D^s(z)}` (paper, p. 873). -/
def flowerF (μ : Measure ℂ) (r : ℝ) (z : ℂ) (s : ℝ) : Set ℂ :=
  {ζ | rhoBall μ ζ r ⊆ rhoBall μ z s}

/-- `G_r(z, s) = ⋃_{ζ ∈ D^s(z)} D^r(ζ)` (paper, p. 873). -/
def flowerG (μ : Measure ℂ) (r : ℝ) (z : ℂ) (s : ℝ) : Set ℂ :=
  ⋃ ζ ∈ rhoBall μ z s, rhoBall μ ζ r

/-- **Lemma 9 for a gauge** (the paper's "similarly to the proof of Lemma 9" for the rectangles
`R^s_α(z)` in the proof of Theorem 43, p. 906):
`⋃_{ζ ∈ B_N(z, sρ(z))} D(ζ, rρ(ζ)) ⊆ B_N(z, (s + ε(s))ρ(z))` and
`B_N(z, (s - ε(s))ρ(z)) ⊆ {ζ : D(ζ, rρ(ζ)) ⊆ B_N(z, sρ(z))}`, `ε(s) = A r (1 + s)^{1-δ}`, with
`A` depending only on `Cd` and the comparability constant `c` of the gauge. -/
theorem lemma9_gauge (Cd : ℝ≥0) (c : ℝ) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ < 1 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ N : ℂ → ℝ, IsComparableGauge N c → ∀ (z : ℂ) (r s : ℝ), 0 ≤ r → 0 ≤ s →
        (⋃ ζ ∈ gaugeBall N z (s * massRadius μ z), ball ζ (r * massRadius μ ζ)) ⊆
            gaugeBall N z ((s + A * r * (1 + s) ^ (1 - δ)) * massRadius μ z) ∧
          gaugeBall N z ((s - A * r * (1 + s) ^ (1 - δ)) * massRadius μ z) ⊆
            {ζ | ball ζ (r * massRadius μ ζ) ⊆ gaugeBall N z (s * massRadius μ z)} := by
  …

/-- **Lemma 9** (p. 873), corrected: with `ε(s) = A r (1 + s)^{1-δ}` (so `ε(s)/s → 0`),
`G_r(z, s) ⊆ D^{s + ε(s)}(z)` and `D^{s - ε(s)}(z) ⊆ F_r(z, s)`, for all `z`, `r ≥ 0`, `s ≥ 0`.
(The printed `ε(s) = c r / s^{γ²}` makes (a) false already for Lebesgue measure; NOTEBOOK, B3.) -/
theorem lemma9 (Cd : ℝ≥0) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ < 1 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z : ℂ) (r s : ℝ), 0 ≤ r → 0 ≤ s →
        flowerG μ r z s ⊆ rhoBall μ z (s + A * r * (1 + s) ^ (1 - δ)) ∧
          rhoBall μ z (s - A * r * (1 + s) ^ (1 - δ)) ⊆ flowerF μ r z s := by
  …

/-! ## Lemma 12: the projected measures are doubling -/

/-- The radial projection of Lemma 12, `ν_z(A) = μ({z + r e^{iθ} : r ∈ A})`, as a measure on
`ℝ` (carried by `[0, ∞)`). -/
def radialProj (μ : Measure ℂ) (z : ℂ) : Measure ℝ :=
  μ.map fun ζ ↦ ‖ζ - z‖

/-- The projection associated with a gauge `N` (Remark 4): `ν(A) = μ({ζ : N(ζ - z) ∈ A})`. -/
def gaugeProj (μ : Measure ℂ) (N : ℂ → ℝ) (z : ℂ) : Measure ℝ :=
  μ.map fun ζ ↦ N (ζ - z)

/-- The projection measure of a set: `ν(B) = μ({ζ : N(ζ - z) ∈ B})`. -/
theorem gaugeProj_apply {N : ℂ → ℝ} {c : ℝ} (hN : IsComparableGauge N c) (μ : Measure ℂ)
    (z : ℂ) {B : Set ℝ} (hB : MeasurableSet B) :
    gaugeProj μ N z B = μ {ζ | N (ζ - z) ∈ B} := by
  …

/-- `ν(I^t(x)) = μ({ζ : |N(ζ - z) - x| < t})` (the "annulus" `A^t_z(x)` of the paper). -/
theorem gaugeProj_ball {N : ℂ → ℝ} {c : ℝ} (hN : IsComparableGauge N c) (μ : Measure ℂ)
    (z : ℂ) (x t : ℝ) :
    gaugeProj μ N z (ball x t) = μ {ζ | |N (ζ - z) - x| < t} := by
  …

/-- **Lemma 12 for a gauge, explicit constant** (blueprint §3.3, with Vitali's covering lemma in
place of a maximal separated set): `ν(I^{2r}(x)) ≤ Cd^k ν(I^r(x))` for `x ≥ 0`, `r > 0`, whenever
`6c² ≤ 2^k`.  The balls `D(b, r/(2c))` centred on the gauge sphere `{N(· - z) = x}` given by
`Vitali.exists_disjoint_subfamily_covering_enlargement` are disjoint, lie in `A^r` and, enlarged
to `D(b, 3cr)`, cover `A^{2r}`; their family is countable (disjoint open sets of `ℂ`). -/
theorem gaugeProj_ball_two_mul_le {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    {N : ℂ → ℝ} {c : ℝ} (hN : IsComparableGauge N c) {k : ℕ} (hk : 6 * c ^ 2 ≤ 2 ^ k) (z : ℂ)
    {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    gaugeProj μ N z (ball x (2 * r)) ≤ (Cd : ℝ≥0∞) ^ k * gaugeProj μ N z (ball x r) := by
  …

/-- **Lemma 12 for a gauge** (the projection of Remark 4): the constant depends only on `Cd` and
the comparability constant `c`. -/
theorem lemma12_gauge (Cd : ℝ≥0) (c : ℝ) :
    ∃ K : ℝ≥0, ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ N : ℂ → ℝ, IsComparableGauge N c →
      ∀ (z : ℂ) (x r : ℝ), 0 ≤ x → 0 < r →
        gaugeProj μ N z (ball x (2 * r)) ≤ K * gaugeProj μ N z (ball x r) := by
  …

/-- **Lemma 12** (p. 874), with a corrected proof (NOTEBOOK, B18): `ν_z` is doubling at every
centre `x ≥ 0`, `ν_z(I^{2r}(x)) ≤ K ν_z(I^r(x))`, with `K` depending only on `Cd` (the proof
gives `K = Cd³`), uniformly in `z` and `μ`.  (For centres `x < 0` the inequality fails.) -/
theorem lemma12 (Cd : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (x r : ℝ), 0 ≤ x → 0 < r →
      radialProj μ z (ball x (2 * r)) ≤ K * radialProj μ z (ball x r) := by
  …

/-! ## The one-dimensional decay lemma and annular decay (quantitative Lemma 11) -/

/-- Iterated doubling at a nonnegative centre, for a measure on `ℝ` doubling at centres `x ≥ 0`. -/
theorem measure_ball_two_pow_le_of_doubling_nonneg {ν : Measure ℝ} {K : ℝ≥0}
    (hd : ∀ x r : ℝ, 0 ≤ x → 0 < r → ν (ball x (2 * r)) ≤ K * ν (ball x r))
    {x : ℝ} (hx : 0 ≤ x) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ν (ball x (2 ^ k * r)) ≤ (K : ℝ≥0∞) ^ k * ν (ball x r) := by
  …

/-- One step of the one-dimensional decay (blueprint §3.4):
`ν(I^h(R)) ≤ (1 - K⁻³) ν(I^{2h}(R))`, because `I^{h/2}(R - 3h/2)` is disjoint from `I^h(R)`,
lies in `I^{2h}(R)` and carries at least `K⁻³ ν(I^{2h}(R))` (three doublings at
`R - 3h/2 ≥ 0`). -/
theorem interval_decay_step {ν : Measure ℝ} {K : ℝ≥0} (hK : 1 ≤ K)
    (hfin : ∀ x r : ℝ, ν (ball x r) < ∞)
    (hd : ∀ x r : ℝ, 0 ≤ x → 0 < r → ν (ball x (2 * r)) ≤ K * ν (ball x r))
    {R h : ℝ} (hh : 0 < h) (hhR : 3 * h ≤ 2 * R) :
    ν (ball R h) ≤ ENNReal.ofReal (1 - ((K : ℝ) ^ 3)⁻¹) * ν (ball R (2 * h)) := by
  …

/-- **Decay of intervals for measures on `ℝ` doubling at centres `x ≥ 0`** (the "version of
Lemma 1 for doubling measures in `ℝ⁺`" used in the proof of Lemma 11):
`ν((R - h, R + h)) ≤ A (h/R)^γ ν((0, R))` for `0 < h ≤ R`, with `A, γ` depending only on the
doubling constant `K`. -/
theorem interval_decay (K : ℝ≥0) :
    ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ ∀ ν : Measure ℝ, (∀ x r : ℝ, ν (ball x r) < ∞) →
      (∀ x r : ℝ, 0 ≤ x → 0 < r → ν (ball x (2 * r)) ≤ K * ν (ball x r)) →
      ∀ R h : ℝ, 0 < R → 0 < h → h ≤ R →
        ν (ball R h) ≤ ENNReal.ofReal (A * (h / R) ^ γ) * ν (Ioo 0 R) := by
  …

/-- Gauge-projected balls have finite measure. -/
private theorem annular_decay_gauge_proj_lt_top {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {N : ℂ → ℝ} {c : ℝ} (hN : IsComparableGauge N c) (z : ℂ)
    (x t : ℝ) : gaugeProj μ N z (ball x t) < ∞ := by
  …

/-- Both gauge annuli of width `h` lie in `{|N(ζ - z) - R| < 2h}`. -/
private theorem annular_decay_gauge_subset (N : ℂ → ℝ) (z : ℂ) (R : ℝ) {h : ℝ} (hh : 0 < h) :
    gaugeBall N z (R + h) \ gaugeBall N z R ⊆ {ζ | |N (ζ - z) - R| < 2 * h} ∧
      gaugeBall N z R \ gaugeBall N z (R - h) ⊆ {ζ | |N (ζ - z) - R| < 2 * h} := by
  …

/-- **Annular decay for gauge balls** (quantitative Lemma 11 / Remark 4): for `0 ≤ h ≤ R`, the
gauge annuli of width `h` at the outer and inner side of `B_N(z, R)` carry at most
`A (h/R)^γ μ(B_N(z, R))`. -/
theorem annular_decay_gauge (Cd : ℝ≥0) (c : ℝ) :
    ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ N : ℂ → ℝ, IsComparableGauge N c → ∀ (z : ℂ) (R h : ℝ), 0 < R → 0 ≤ h → h ≤ R →
        μ (gaugeBall N z (R + h) \ gaugeBall N z R) ≤
            ENNReal.ofReal (A * (h / R) ^ γ) * μ (gaugeBall N z R) ∧
          μ (gaugeBall N z R \ gaugeBall N z (R - h)) ≤
            ENNReal.ofReal (A * (h / R) ^ γ) * μ (gaugeBall N z R) := by
  …

/-- **Annular decay for discs** (quantitative Lemma 11):
`μ(D(z, R + h) \ D(z, R)) ≤ A (h/R)^γ μ(D(z, R))` and
`μ(D(z, R) \ D(z, R - h)) ≤ A (h/R)^γ μ(D(z, R))` for `0 ≤ h ≤ R`. -/
theorem annular_decay (Cd : ℝ≥0) :
    ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z : ℂ) (R h : ℝ), 0 < R → 0 ≤ h → h ≤ R →
        μ (ball z (R + h) \ ball z R) ≤ ENNReal.ofReal (A * (h / R) ^ γ) * μ (ball z R) ∧
          μ (ball z R \ ball z (R - h)) ≤ ENNReal.ofReal (A * (h / R) ^ γ) * μ (ball z R) := by
  …

/-! ## Lemma 11 and Remark 4 (limit form) -/

/-- `μ(s) ≤ μ(t) + μ(s \ t)`. -/
private theorem measure_le_add_sdiff (μ : Measure ℂ) (s t : Set ℂ) : μ s ≤ μ t + μ (s \ t) :=
  calc μ s ≤ μ (t ∪ s \ t) := measure_mono fun x hx ↦ by
        by_cases hxt : x ∈ t
        · exact Or.inl hxt
        · exact Or.inr ⟨hx, hxt⟩
    _ ≤ μ t + μ (s \ t) := measure_union_le _ _

theorem gaugeBall_mono {N : ℂ → ℝ} (z : ℂ) {t t' : ℝ} (h : t ≤ t') :
    gaugeBall N z t ⊆ gaugeBall N z t' :=
  fun _ hw ↦ lt_of_lt_of_le hw h

/-- **Lemma 11 for gauge balls, at every scale** (the common core of `lemma11`, `lemma11_ratio`
and `remark4`): for `η > 0` there is `θ > 0`, depending only on `Cd`, `c` and `η`, with
`μ(B_N(z, R + h)) ≤ (1 + η) μ(B_N(z, R))` and `μ(B_N(z, R)) ≤ (1 + η) μ(B_N(z, R - h))` whenever
`|h| ≤ θ R` (either sign of `h`). -/
theorem gauge_ratio (Cd : ℝ≥0) (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ N : ℂ → ℝ,
      IsComparableGauge N c → ∀ (z : ℂ) (R h : ℝ), 0 < R → |h| ≤ θ * R →
        μ (gaugeBall N z (R + h)) ≤ ENNReal.ofReal (1 + η) * μ (gaugeBall N z R) ∧
          μ (gaugeBall N z R) ≤ ENNReal.ofReal (1 + η) * μ (gaugeBall N z (R - h)) := by
  …

/-- From `ε(r)/r → 0`: there is `R₀ ≥ 1` with `|ε(r)| ≤ θ r` for `r ≥ R₀`. -/
theorem exists_abs_le_of_tendsto {ε : ℝ → ℝ} (hε : Tendsto (fun r ↦ ε r / r) atTop (𝓝 0))
    {θ : ℝ} (hθ : 0 < θ) : ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r → |ε r| ≤ θ * r := by
  …

/-- **Lemma 11** (p. 874): if `ε(r)/r → 0` then `μ(D^{r ± ε(r)}(z))/μ(D^r(z)) → 1` uniformly in
`z` (and in `μ` with doubling constant `Cd`).  Stated as: for every `η > 0` there is `R₀` with
`μ(D^{r+ε(r)}(z)) ≤ (1 + η) μ(D^r(z))` and `μ(D^r(z)) ≤ (1 + η) μ(D^{r-ε(r)}(z))` for `r ≥ R₀`.
(The sign of `ε` plays no role.) -/
theorem lemma11 (Cd : ℝ≥0) (ε : ℝ → ℝ) (hε : Tendsto (fun r ↦ ε r / r) atTop (𝓝 0)) (η : ℝ)
    (hη : 0 < η) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (r : ℝ), R₀ ≤ r →
      μ (rhoBall μ z (r + ε r)) ≤ ENNReal.ofReal (1 + η) * μ (rhoBall μ z r) ∧
        μ (rhoBall μ z r) ≤ ENNReal.ofReal (1 + η) * μ (rhoBall μ z (r - ε r)) := by
  …

/-- **Lemma 11, quantitative form** (what the proof gives, at every scale):
`μ(D^{r+t}(z)) ≤ (1 + A (t/r)^γ) μ(D^r(z))` for `0 ≤ t ≤ r`, with `A, γ` depending only on `Cd`.
(Used for densities of weak limits, M12.) -/
theorem lemma11_quant (Cd : ℝ≥0) :
    ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (r t : ℝ),
      0 < r → 0 ≤ t → t ≤ r →
        μ (rhoBall μ z (r + t)) ≤ ENNReal.ofReal (1 + A * (t / r) ^ γ) * μ (rhoBall μ z r) := by
  …

/-- **Lemma 11, scale-invariant ratio form**: for every `η > 0` there is `θ > 0`, depending only
on `Cd` and `η`, with `μ(D^s(z)) ≤ (1 + η) μ(D^r(z))` whenever `0 < r` and `s ≤ (1 + θ) r`.
(Used for densities in M14, Lemma 37, and M16, Theorem 39.) -/
theorem lemma11_ratio (Cd : ℝ≥0) :
    ∀ η : ℝ, 0 < η → ∃ θ : ℝ, 0 < θ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z : ℂ) (r s : ℝ), 0 < r → s ≤ (1 + θ) * r →
        μ (rhoBall μ z s) ≤ ENNReal.ofReal (1 + η) * μ (rhoBall μ z r) := by
  …

/-- **Remark 4** (p. 875), with the second limit corrected to `r - ε(r)` (NOTEBOOK, B26): the
analogue of Lemma 11 for the (half-open) quasi-squares `R^r_α(z)`, uniformly in `z`, in `μ` and
in the ratio `α ∈ [L⁻¹, L]`. -/
theorem remark4 (Cd : ℝ≥0) (L : ℝ) (hL : 1 ≤ L) (ε : ℝ → ℝ)
    (hε : Tendsto (fun r ↦ ε r / r) atTop (𝓝 0)) (η : ℝ) (hη : 0 < η) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (α r : ℝ),
      L⁻¹ ≤ α → α ≤ L → R₀ ≤ r →
        μ (rhoRect μ z α (r + ε r)) ≤ ENNReal.ofReal (1 + η) * μ (rhoRect μ z α r) ∧
          μ (rhoRect μ z α r) ≤ ENNReal.ofReal (1 + η) * μ (rhoRect μ z α (r - ε r)) := by
  …

end MMO
```

---

## 5. Implementation notes

- **File size.** All of M04 fits in `Corona.lean` (estimated 900–1200 lines). If it grows, split
  `Corona/Gauge.lean` (§3.1), `Corona/Lemma9.lean`, `Corona/Lemma12.lean` (§3.3), `Corona/Decay.lean` (§3.4–3.6).
- **Measurability of the gauges.** Prove once, as an implementation helper (not part of the interface),
  `IsComparableGauge.lipschitz : LipschitzWith ⟨c, _⟩ N` (from `add_le`, `neg`, `le_norm`, §3.1), then use
  `LipschitzWith.continuous` and `Continuous.measurable`; then `Measure.map_apply` for `gaugeProj`.
- **Iterated doubling.** Use the core lemma `IsDoublingMeasure.measure_ball_two_pow_le :
  μ (ball z (2 ^ k * r)) ≤ Cd ^ k * μ (ball z r)` together with `measure_mono` for `t' ≤ 2^k t`.
- **Quasi-squares.** `rhoRect` is an `OC.rect`, so `OC.rect_mem_iff` (`Iff.rfl`) and `OC.measurableSet_rect` apply
  directly; prove `remark4` by `rw [measure_rhoRect_eq_open hμ z hα]` (three times) and the gauge-ball statement.
- **The maximal separated subset** (§3.3) is the only combinatorial step. A clean route: `Finset`s `W ⊆ T'`… is not
  available since `W ⊆ S` is arbitrary; use `Nat.findGreatest (fun n ↦ ∃ W : Finset ℂ, ↑W ⊆ S ∧ W.card = n ∧
  (W : Set ℂ).Pairwise (fun a b ↦ 2 * ε₀ ≤ dist a b)) T.card`. The Vitali alternative avoids this.
- **`interval_decay`.** Work with `ν.real` or with `ℝ≥0∞` and `tsub_le_iff_right`; the iteration is an induction
  on `n − j`. `θ^{log₂ y}` is cleanest written as `Real.exp (log θ * log y / log 2)`; or avoid logarithms by proving
  `θ^n ≤ θ^{-3} (h/R)^γ` from `2^{n+3} ≥ R/h` and `θ = 2^{−γ}` (`Real.rpow_natCast`, `Real.rpow_le_rpow_left_iff`).
- **Lemma 11 from the filter hypothesis.** `hε : Tendsto (fun r ↦ ε r / r) atTop (𝓝 0)` gives
  `∀ᶠ r in atTop, |ε r / r| < θ` (`Metric.tendsto_nhds`), and `Filter.eventually_atTop` gives `R₀`; then
  `|ε r| = |ε r / r| * r` for `r > 0`.

### 5.1 Formalization record (implementation, branch `impl/im-corona`)

All 18 declarations of the scaffold are proved in `Corona.lean` (≈1000 lines, one file; no split was needed).
The frozen theorems depend only on `propext`, `Classical.choice`, `Quot.sound` and, through the upstream
statements still `sorry`'d in M02 (`massRadius_comparison`, `IsDoublingMeasure.massRadius_pos`,
`.measure_ball_two_pow_le`, `.measure_re_eq`, `.measure_im_eq`), `sorryAx`; `Corona.lean` itself contains no `sorry`
(`interval_decay`, the gauge/rectangle lemmas, `gaugeProj_*` are axiom-clean). Declarations were reordered so that
`lemma9_gauge` precedes `lemma9` and `lemma12_gauge` precedes `lemma12` (the disc versions are the case
`N = ‖·‖`, `c = 1`, via `isComparableGauge_norm` and `gaugeBall_norm`).

**Auxiliary declarations added** (all in `Corona.lean`, namespace `MMO`):
- §3.1: `IsComparableGauge.{pos_const, zero, nonneg, pos, smul_abs (N(tw) = |t|N(w)), abs_sub_le
  (|N a − N b| ≤ N(a − b)), lipschitzWith (LipschitzWith c.toNNReal N), continuous, measurable_sub,
  ball_subset_gaugeBall (D(z, t/c) ⊆ B_N(z,t)), gaugeBall_subset_ball (B_N(z,t) ⊆ D(z, ct)), exists_proj}`.
  `exists_proj`: for `x ≥ 0` every `ζ` has `ζ'` with `N(ζ' − z) = x` and `N(ζ − ζ') = |N(ζ − z) − x|` (radial projection;
  for `ζ = z` the point `z + x/N(1)`).
- §3.3: `gaugeProj_apply` (`ν(B) = μ{N(ζ − z) ∈ B}` for measurable `B`), `gaugeProj_ball`
  (`ν(ball x t) = μ{|N(ζ − z) − x| < t}`), and `gaugeProj_ball_two_mul_le` (Lemma 12 with the explicit constant
  `Cd^k` for any `k` with `6c² ≤ 2^k`; `lemma12` uses `k = 3`, so `K = Cd³` as announced, `lemma12_gauge` takes some
  `k` with `6 max(c,1)² < 2^k`).
- §3.4: `measure_ball_two_pow_le_of_doubling_nonneg` (iterated doubling at centres `x ≥ 0` for a measure on `ℝ`),
  `interval_decay_step` (`ν(I^h(R)) ≤ (1 − K⁻³) ν(I^{2h}(R))` for `0 < h`, `3h ≤ 2R`).
- §3.6: `gaugeBall_mono`, `measure_le_add_sdiff` (private: `μ s ≤ μ t + μ(s ∖ t)`), `exists_abs_le_of_tendsto`
  (`ε(r)/r → 0` gives `R₀ ≥ 1` with `|ε(r)| ≤ θr` for `r ≥ R₀`) and `gauge_ratio` (Lemma 11 for gauge balls at every
  scale: for `η > 0` there is `θ > 0`, depending only on `Cd, c, η`, with
  `μ(B_N(z,R+h)) ≤ (1+η)μ(B_N(z,R))` and `μ(B_N(z,R)) ≤ (1+η)μ(B_N(z,R−h))` whenever `|h| ≤ θR`, either sign of `h`).

**Deviations from §3.**
- **Lemma 12 (§3.3).** No maximal separated set, no compactness, no case distinction `x < 2r` / `x ≥ 2r`. The
  family `{D(w, ε₀) : N(w − z) = x}`, `ε₀ = r/(2c)`, is fed to the general Vitali lemma
  `Vitali.exists_disjoint_subfamily_covering_enlargement` (`τ = 2`): it returns a pairwise disjoint subfamily `u` such
  that every `D(w, ε₀)` meets some `D(b, ε₀)`, `b ∈ u`, i.e. `|w − b| < 2ε₀`. The subfamily is countable
  (`Set.PairwiseDisjoint.countable_of_isOpen`, `ℂ` separable), so finite sums become `tsum`s
  (`measure_biUnion_le`, `measure_biUnion`, `ENNReal.tsum_mul_left`). The projection `exists_proj` works also for
  `ζ = z` (then `|N(0) − x| = x < 2r`), which removes Case 1. Constant: `Cd^k` with `6c² ≤ 2^k`
  (`K = Cd³` for discs, as in the blueprint).
- **`interval_decay` (§3.4).** Constants `K' = max K 1`, `γ = K'^{−3}`, `θ = 2^{−γ}`, `A = K'² 8^γ`. The inequality
  `1 − K'^{−3} ≤ 2^{−γ}` is `1 − γ ≤ e^{−γ log 2}` (`Real.add_one_le_exp`, `log 2 < 1`). Instead of iterating
  `n = ⌊log₂(R/4h)⌋` times and estimating `θ^n`, the claim `ν(I^h(R)) ≤ A (h/R)^γ ν((0,R))` is proved by induction on
  `n` under the hypothesis `R ≤ 2^n·8h`: for `R ≤ 8h` it is the large-`h` case (two doublings at `R/2`); otherwise one
  step `ν(I^h(R)) ≤ θ ν(I^{2h}(R))` and the induction hypothesis for `2h` give `θ·A(2h/R)^γ = A(h/R)^γ`
  (`2^{−γ}2^γ = 1`). No logarithms or floors. The finiteness hypothesis is only used to subtract (passage to `toReal`).
- **`annular_decay_gauge` (§3.5).** Constant `A = (A₂ + Cd^{k₂} + 1)·2^γ`, `k₂` with `2c² < 2^{k₂}`; the case
  `h = 0` is `simp` (empty annuli). Finiteness of `ν` on balls with possibly negative centre:
  `{|N(ζ − z) − x| < t} ⊆ D(z, c(|x| + t))`.
- **Lemma 11, `lemma11_ratio`, Remark 4 (§3.6–3.7).** All three are derived from `gauge_ratio` (for `c = 1`, resp.
  `c = 2L`), which handles the sign of `h` (monotonicity when `h ≤ 0`) and does the inner-annulus subtraction in `ℝ`;
  `θ = min(1, (κ/A)^{1/γ})` with `κ = η/(1+η)`, so `A(h/R)^γ ≤ κ` and `(1 − κ)^{−1} = 1 + η`.
  `lemma11_ratio` therefore does not go through `lemma11_quant` (which is proved directly from `annular_decay`, as in
  §3.7). `remark4` rewrites with `measure_rhoRect_eq_open` (`simp only`, all four occurrences) and unfolds `rhoRectOpen`.
- **`measure_rhoRect_eq_open`.** As in §3.1: `rhoRectOpen ⊆ rhoRect ⊆ rhoRectOpen ∪ {re = x − t} ∪ {im = y − αt}`.

**Paper.** No new mistake or gap was found; the [NOTEBOOK] items of §1/§7 stand as recorded (the formal proofs confirm
B3, B18, B25, B26 and the inner-annulus gap of the proof of Lemma 11). The formal proof of Lemma 12 is a third proof
(Vitali covering) besides the printed (incorrect) sector argument and the blueprint's separated-set argument.
- **No unused hypotheses** in the frozen statements of M04.
- **Blueprint §4** (verbatim copy of `Corona.lean`) is now stale: `Corona.lean` is fully proved, so the sync script
  should list it in `PROVED` (statements only); left to the coordinator because the script is shared.

## 6. Interface

**Needed from other modules.** Exactly the resolved list in the header: M00 (`massRadius`, `rhoBall`, `qdist`,
`IsDoublingMeasure`), M02 (`IsDoublingMeasure.{massRadius_pos, measure_ball_two_pow_le, one_le_const, measure_re_eq,
measure_im_eq}`, `massRadius_comparison`) and the vendored `OC.rect`, `OC.rect_mem_iff`, `OC.measurableSet_rect`.

**Provided (exact names in §4).** `lemma9`, `lemma9_gauge`, `lemma11`, `lemma11_quant`, `lemma11_ratio`, `remark4`,
`annular_decay`, `annular_decay_gauge`, `lemma12`, `lemma12_gauge`, `interval_decay`, `IsComparableGauge`,
`isComparableGauge_norm`, `isComparableGauge_rectGauge`, `gaugeBall`, `gaugeBall_norm`, `rectGauge`, `rhoRect`,
`mem_rhoRect`, `measurableSet_rhoRect`, `rhoRectOpen`, `mem_rhoRectOpen`, `measure_rhoRect_eq_open`, `flowerF`, `flowerG`,
`radialProj`, `gaugeProj`.

Intended uses:
- *Theorem 14 (M08)*: `lemma11 Cd ε hε η hη` (`ε` explicit, any sign).
- *Lemma 26 (M12)*: `lemma11` with `ε ≡ 1` (`lemma11_quant` with `t = 1 ≤ r` would give the explicit
  `μ'(D^{r+1}) ≤ (1 + A r^{−γ}) μ'(D^r)`).
- *Lemma 37 (M14)*: `lemma11_ratio`.
- *Lemma 40 / Theorem 39 (M16), hence Theorem 44 (M18)*: `lemma11` with `ε(r) = A'(1+r)^{1−δ'}`.
- *Theorems 41, 43 (M17)*: the half-open quasi-squares `rhoRect μ z α r`; the cells of M05's partitions are
  `rhoRect μ c (H/W) (W/(2ρ(c)))` (`Box.toSet_eq_rhoRect`); `remark4` with ratios `α ∈ [L⁻¹, L]`, `1 ≤ L`. M17 proves the
  inclusions of its Theorem 43 directly, so `lemma9_gauge`, the paper's "similarly to Lemma 9" (p. 906), has no
  consumer.

## 7. NOTEBOOK items (summary)

| # | Page | Printed | Correct | Type |
|---|---|---|---|---|
| 1 | 873 | Lemma 9: `ε(s) = cr/s^{γ²}` | `ε(s) = c r s^{1−γ²}` (we use `A r (1+s)^{1−δ}`); as printed (a) is false (Lebesgue measure) | E (= B3) |
| 2 | 873 | Lemma 9: `s > r` | not needed | S |
| 3 | 874 | Lemma 12 proof: `k := [2π/4r]` sectors | angle `≈ 4r` is dimensionally wrong: at distance `x` the sectors have length `≈ x` times their width, so no uniform constant; need `k ≃ x/r` and a separate case `x ≲ r`; we use a covering by discs; constant `C_μ³` | G (= B18) |
| 4 | 874 | `ν_z(I^{2r})(x)` | `ν_z(I^{2r}(x))` | T (= B24) |
| 5 | 874 | Lemma 12: "`ν_z` is doubling" on `ℝ⁺` | as a measure on `ℝ`, `ν_z` is doubling only at centres `x ≥ 0` (fails for `x < 0`); this is the paper's setting (`x ∈ ℝ⁺`), not a gap | S |
| 6 | 875 | proof of Lemma 11: `ν_z((0,r))` | `ν_z((0, rρ(z)))` | T (= B25) |
| 7 | 875 | "It is enough to see [outer annulus]" | the inner annulus (second limit) is needed too; same proof | G |
| 8 | 875 | "corresponding version of Lemma 1 … in `ℝ⁺`" | not in [C] in this form (standard, but not citable); proved here as `interval_decay` | G (minor) |
| 9 | 875 | Remark 4: two identical limits | second with `R^{r−ε(r)}_α(z)` | T (= B26) |
| 10 | 875 | Remark 4 | rectangles are balls of a gauge comparable to `|·|`; Lemmas 9, 11, 12 hold verbatim for such gauges | S |
