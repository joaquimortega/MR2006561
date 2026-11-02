# M17 — Sufficient conditions for interpolation (§7: Lemma 42, (16), Theorem 43, Theorem 41)

**Lean files:**
- `MarcoMassanedaOrtega/InterpolationSufficiency.lean` (all statements of the module, proofs `sorry`);
- `MarcoMassanedaOrtega/Interface/InterpolationSufficiency.lean`: the provisional definition `rhoRectProv`
  (`-- PROVISIONAL: to be provided by M04`), needed to *state* Theorem 43.

**Paper:** §7, pp. 905–908 (Theorem 41, Lemma 42, (16), the quasi-squares `R^s_α(z)`, Theorem 43, proof of
Theorem 41 and "Construction of Σ and h"), and the sentence "Taking into account Lemma 38 …" (p. 905).

**Statements (Lean names):** `rhoBall_subset_rhoRect`, `rhoRect_subset_rhoBall`, `ball_subset_setOf_dist_lt`,
`setOf_dist_lt_subset_ball`, `le_and_le_of_dist_lt`, `lemma42_lipschitz`, `lemma42`, `eq16`, `theorem43`,
`encard_inter_rhoRect_le`, `theorem41`, `IsInterpolating.mono`, `interpolation_sufficiency`.

**Depends on:**
- M00 (`Defs.lean`, `Basic.lean`): `massRadius`, `rhoBall`, `rhoClosedBall`, `densityQuot`, `upperDensity`,
  `criticalDensity`, `seqNorm`, `IsInterpolating`, `MemFock`, `IsRhoSeparated`, `IsDoublingWeight`,
  `IsDoublingMeasure`, `IsRegularWeight`, `densityMeasure`, `qdist`.
- M02 (`Doubling/Basic.lean`, final): `IsDoublingWeight.isDoublingMeasure`, `IsDoublingWeight.exists_isDoublingMeasure`,
  `IsDoublingMeasure.{smul, massRadius_pos, measure_ball_pos, measure_ball_lt_top, measure_rhoBall_one,
  measure_ball_massRadius, measure_ball_lt_one_iff, lipschitzWith_massRadius, continuous_massRadius,
  isLocallyFiniteMeasure, sigmaFinite, measure_re_eq, measure_im_eq}`, `measure_rhoBall_bounds`,
  `massRadius_comparison`, `massRadius_smul_comparison`.
- M03 (`Integrals.lean`, final): `isRhoSeparated_iff`, `IsRhoSeparatedWith.{mono, countable}`.
- Other modules (see §6 "Interface"): M04 `remark4`; M05 `theorem8_partition`; M06 `exists_nodes_signed`,
  `isMultiplier_of_nodes`; M08 `upperDensity_smul`, `isRhoSeparated_smul_iff`, `IsDoublingWeight.const_mul`;
  M14 `lemma38_int` (alternatively, a regular-weight version together with M11 `IsRegularWeight.const_mul` and
  `densityMeasure_const_mul`).
- **Mathlib** (names checked with `grep` in `.lake/packages/mathlib/Mathlib`): `Complex.volume_ball`
  (`volume (ball a r) = ofReal r ^ 2 * NNReal.pi`), `MeasureTheory.lintegral_lintegral_swap` (needs `SFinite`),
  `MeasureTheory.lintegral_mono_set`, `MeasureTheory.setLIntegral_mono`, `MeasureTheory.setLIntegral_const`,
  `MeasureTheory.lintegral_indicator`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.Measure.count_apply`,
  `MeasureTheory.sigmaFinite_of_locallyFinite` (instance), `Set.Countable.measurableSet`, `IsOpen.measurableSet`,
  `Filter.eventually_lt_of_limsup_lt`, `ENNReal.div_lt_iff`, `ENNReal.mul_le_mul_left`, `ENNReal.ofReal_mul`,
  `ENNReal.ofReal_pow`, `ENNReal.ofReal_one`, `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.toReal_le_of_le_ofReal`,
  `ENNReal.rpow_zero`, `Real.tendsto_exp_div_pow_atTop`, `exists_between`, `tsum_subtype_eq_of_support_subset`,
  `MeasureTheory.lintegral_indicator_one`, `smul_smul`.

**Used by:** M19 (`interpolation_sufficiency` in `theoremB_regular`). `theorem43`/`encard_inter_rhoRect_le` may also be
used by M06/M08 if they need densities in quasi-squares.

---

## 1. The paper

**p. 905 (§7 opening).** "Taking into account Lemma 38, in order to prove the sufficiency part of Theorem B it is
enough to prove the following."

**Theorem 41 (p. 905).** "If `Λ` is `ρ`-separated and `D⁺_{Δφ}(Λ) < 1/2π` there exist `ε > 0` and a sequence `Σ`
such that `Λ ∪ Σ` is a `ρ`-separated net associated to `(1−ε)φ`."

"In the proof of this result we need to express the density condition in terms of the quasi-squares appearing in
Theorem 8. This will be done in Theorem 43; before we need some preliminaries. Denote `φ_r = e^{−r}φ`."

**Lemma 42 (p. 905).** "Let `I_r(ζ) = ∫_{|z−ζ|<ρ_{φ_r}(z)/r} r² dm(z)/(πρ²_{φ_r}(z))`. Then
`sup_{ζ∈ℂ} |I_r(ζ) − 1| < 1/r`."
*Proof (printed).* Change of variable `w = (z−ζ)/ρ_{φ_r}(z)`, "whose Jacobian is
`ρ^{−2}_{φ_r}(z)|1 − ⟨∇ρ_{φ_r}(z), z−ζ⟩/ρ_{φ_r}(z)|`. From (6) it follows that `|∇ρ_{φ_r}| ≤ 1`, hence the Jacobian is
bounded above by `ρ^{−2}_{φ_r}(z)(1+1/r)` and below by `ρ^{−2}_{φ_r}(z)(1−1/r)`. Then
`1 − (1/r)∫_{|w|≤1/r}(r²/π)(1−1/r)dm(w) ≤ I_r(ζ) ≤ ∫_{|w|≤1/r}(r²/π)(1+1/r)dm(w) = 1 + 1/r`."

**(16) (p. 905).** "Using (9) with `t = e^r` we have `lim_{r→∞} ρ_{φ_r}(z)/(rρ_φ(z)) = ∞` uniformly in `z ∈ ℂ`."

**Quasi-squares (p. 906).** "Let `R^s_α(z)` denote the rectangle with vertices `z+sρ(z)(1+iα)`, `z+sρ(z)(1−iα)`,
`z−sρ(z)(1+iα)` and `z−sρ(z)(1−iα)`, where `α ∈ [e^{−1}, e]` and `e` is the constant of Theorem 8(b)."

**Theorem 43 (p. 906).** "Let `μ = Δφ` and let `ν` be a positive measure such that
`ν(D^r_φ(z)) ≤ (1−ε)μ(D^r_φ(z))  ∀r ≥ r₀, ∀z ∈ ℂ` (17). There exists `s₀ > 0` such that for any `α ∈ [e^{−1}, e]`
`ν(R^s_α(z)) ≤ (1 − ε/2)μ(R^s_α(z))  ∀s ≥ s₀, ∀z ∈ ℂ`."
*Proof (printed, summary).* Fix `r` with `ρ_{φ_r}/r > r₀ρ_φ` and `(1+1/r)(1−ε) < (1−1/r)(1−3ε/4)`. Then
`ν(D^{1/r}_{φ_r}(z)) ≤ (1−ε)μ(D^{1/r}_{φ_r}(z))`; integrate against `r²dm(z)/(πρ²_{φ_r}(z))` over `z ∈ R^α_s(w)`.
With `Ω_r(ζ) = {z : |z−ζ| < ρ_{φ_r}(z)/r}`, `F_r(w,s) = {ζ : Ω_r(ζ) ⊂ R^s_α(w)}`, `G_r(w,s) = ⋃_{ζ∈R^s_α(w)} Ω_r(ζ)`,
"reversing the order of integration and using the previous lemma we deduce that
`ν(F_r(w,s)) ≤ (1−3ε/4)μ(G_r(w,s))`." Then `R^{s−ε(s)}_α(w) ⊂ F_r(w,s)`, `G_r(w,s) ⊂ R^{s+ε(s)}_α(w)` ("similar to
the proof of Lemma 9"), and by Remark 4 the ratio `μ(R^{s+ε(s)})/μ(R^{s−ε(s)}) → 1` "uniformly in `z`", whence
`ν(R^{s−ε(s)}_α(w)) ≤ (1−ε/2)μ(R^{s−ε(s)}_α(w))`.

**Proof of Theorem 41 (p. 907).** "Take an entire function `g` vanishing exactly on `Λ`. We will construct a sequence
`Σ` and an entire function `h` such that for some `ε > 0`, (i) `Λ ∪ Σ` is `ρ`-separated, (ii) `h` vanishes exactly on
`Σ`, (iii) for any `τ > 0`, `|log|h(z)| − (1−ε)φ(z) + log|g(z)|| ≤ C_τ` if `D^τ(z) ∩ (Λ∪Σ) = ∅`. Accepting this we
reach the result by taking `f = gh`. This is so because the separateness of `Λ ∪ Σ` and (iii) imply that `f` is a
multiplier for `(1−ε)φ`."

**Construction of Σ and h (pp. 907–908).** "To avoid the repetition of the factors `2π` and `1−ε`, denote here
`μ = (1−ε)Δφ/2π`. Let `μ̃ = μ − Σ_{λ∈Λ}δ_λ = (1/2π)Δ((1−ε)φ − log|g|)`. Following Theorem 8 and the remark thereafter,
given `n, M ∈ ℕ` we can take a system of quasi-squares `{R_k}_k` such that, denoting `μ_k = μ|R_k`, we have
`μ = Σ_k μ_k` and `μ_k(ℂ) = Mn`. Then `μ̃ = Σ_k μ̃_k`, being `μ̃_k = μ_k − Σ_{λ∈Λ∩R_k}δ_λ`. By hypothesis there exists
`ε > 0` such that `D_{Δφ}(Λ) < 1/2π − 4ε`. Therefore, there exists `r₀ > 0` such that `μ̃(D^r(z)) ≥ 3εμ(D^r(z))` for
all `z ∈ ℂ`, `r ≥ r₀`. Also, Theorem 43 implies that for `M ≥ m/(2ε)` and `n` large enough:
`Mn ≥ μ̃(R_k) ≥ 2εμ(R_k) = 2εMn ≥ mn`. Let `μ̃(R_k) = m_k n`, with `m ≤ m_k ≤ M`. Notice that `m_k ∈ ℕ`, since
`μ(R_k) ∈ ℕ`. Applying Lemma 15 we obtain a sequence `Σ` made of points `σ^k_1, …, σ^k_{m_k n} ∈ CR_k` so that the
first `m` moments of the measures `ν_k = μ̃_k − Σ_{j=1}^{m_k n} δ_{σ^k_j}` vanish. Furthermore, it is clear that we can
choose the `τ^k_j` in the proof of Lemma 15 so that `Λ ∪ Σ` is `ρ`-separated. Let
`ν = Σ_k ν_k = (1/2π)Δ((1−ε)φ − log|g|) − Σ_{σ∈Σ}δ_σ`. In order to prove (iii) consider `v = (1−ε)φ − log|g| − w`, where
`w(z) = ∫ log|z−ζ| dν(ζ)`. Since `Δv = 2πΣ_{σ∈Σ}δ_σ`, there exists `h` entire (vanishing exactly on `Σ`) such that
`log|h| = v`. We need to estimate `|w(z)|` when `|z − Λ∪Σ| ≥ τρ(z)`. Given `z`, let `k₀` be such that `z ∈ R_{k₀}`. By
Theorem 8(c), there exists `r₀ > 0` independent of `z` such that `R_{k₀} ⊂ D^{r₀}(z) ⊂ CR_{k₀}`. We have
`w(z) = ∫ log|z−ζ| dν_{k₀}(ζ) + Σ_{k≠k₀} ∫ log|z−ζ| dν_k(ζ)` … Since the first `m` moments of `ν_{k₀}` vanish,
`|∫ log|z−ζ| dν_{k₀}| = |∫ log(|z−ζ|/(r₀ρ(z))) dν_{k₀}| ≲ |∫_{CR_{k₀}} log(r₀ρ(z)/|z−ζ|) dμ(ζ)| + K|log τ|
≲ ∫_{D^{cr₀}(z)} log(cr₀ρ(z)/|z−ζ|) dμ(ζ) + K|log τ| ≤ C_τ`. The other integral is estimated using the moment
condition for each `ν_k`, as in the estimate of `I_1` in Theorem 14."

### NOTEBOOK items found in §7

- **[NOTEBOOK N17-1] Lemma 42, statement and proof (p. 905).** (a) The printed lower bound
  "`1 − (1/r)∫_{|w|≤1/r}(r²/π)(1−1/r)dm(w) ≤ I_r(ζ)`" misses an "`=`": it should read
  `1 − 1/r = ∫_{|w|≤1/r}(r²/π)(1−1/r)dm(w) ≤ I_r(ζ)` (coordinator's B47). (b) Even granting the change of variables,
  `dm(z) = dm(w)/|J|` gives `I_r = ∫_{|w|<1/r}(r²/π)|1−⟨∇ρ, z−ζ⟩/ρ|^{−1}dm(w) ∈ [1/(1+1/r), 1/(1−1/r)]`, so the argument
  proves `|I_r − 1| ≤ 1/(r−1)`, not the printed `< 1/r`. (c) The change of variables `w = (z−ζ)/ρ_{φ_r}(z)` needs
  `ρ_{φ_r}` differentiable and the map injective onto `{|w| < 1/r}`; `ρ` is only 1-Lipschitz (6) (a.e. differentiable,
  which would require the area formula). **Correction used here:** a sandwich argument with no change of variables:
  for an `η`-Lipschitz `τ > 0`, `D(ζ, τ(ζ)/(1+η)) ⊆ Ω(ζ) ⊆ D(ζ, τ(ζ)/(1−η))` and `τ(z) ∈ [τ(ζ)/(1+η), τ(ζ)/(1−η)]` on
  `Ω(ζ)`, whence `((1−η)/(1+η))² ≤ I ≤ ((1+η)/(1−η))²`, i.e. `|I_r − 1| ≤ 16/r` for `r ≥ 2`. Only `I_r → 1` uniformly is
  used in Theorem 43.
- **[NOTEBOOK N17-2] (16) (p. 905).** It quotes (9), which is stated inside the proof of Lemma 16 (§2.3) with the
  notation `ρ_r := ρ_{φ/r}`, which clashes with `φ_r = e^{−r}φ` here (so (9) with `t = e^r` means `ρ_{φ/t} = ρ_{φ_r}`).
  (9) is "immediate from (4)" without proof. We prove what is needed directly from Remark 1 (4):
  `ρ_{e^{−r}μ}(z) ≥ (e^r/(2A))^γ ρ_μ(z)` (`eq16`).
- **[NOTEBOOK N17-3] Proof of Theorem 43 (p. 906), typos.** `R^α_s(w)` (twice) should be `R^s_α(w)`; "uniformly in `z`"
  should be "uniformly in `w`" (coordinator's B48).
- **[NOTEBOOK N17-4] Proof of Theorem 43 (p. 906), the set `G_r`.** Reversing the order of integration in
  `∫_{z∈R} ν(D(z, τ(z))) dm(z)/(πτ(z)²)` produces `∫ (∫_{R∩Ω(ζ)} dm/(πτ²)) dν(ζ)`, which is controlled by
  `μ({ζ : Ω(ζ) ∩ R ≠ ∅})`, not by `μ(⋃_{ζ∈R}Ω(ζ))` as printed (`ζ ∈ D(z,τ(z)) ⇔ z ∈ Ω(ζ)`; the printed `G_r` puts the
  variable that carries `τ` on the wrong side). Both sets lie in `R^{s+ε(s)}_α`, so the argument survives. Also: the
  integrated inequality holds for every `s` ("if `s` is much larger than `r`" is not needed); `ε(s)` "similar to
  Lemma 9" is `ε(s) = C_r s^{1−δ}` (Lemma 2 / `massRadius_comparison`), cf. B3 for Lemma 9 itself; and the printed
  conclusion is for `R^{s−ε(s)}`, so one needs that `s − ε(s)` takes all large values — we instead enlarge the
  rectangle (`R̂ = R^{s+ε₁(s)}`) and get the bound for `R^s` directly. Finally `ν` must be locally finite for Fubini;
  this follows from (17).
- **[NOTEBOOK N17-5] Proof of Theorem 41 (p. 907), typos/notation.** "`D_{Δφ}(Λ) < 1/2π − 4ε`" should be
  `D⁺_{Δφ}(Λ) < 1/2π − 4ε` (coordinator's B49). The letter `μ` is redefined as `(1−ε)Δφ/2π`, and `ε` serves both as the
  density gap and as the weight factor `(1−ε)φ`; the disc `D^r(z)` is not specified (`ρ_φ` or `ρ_{(1−ε)φ}`). The claim
  "`μ̃(D^r(z)) ≥ 3εμ(D^r(z))`" is nevertheless correct: `#(Λ∩D^r) ≤ (1/2π − 3.5ε)Δφ(D^r)` eventually, so
  `μ̃(D^r) ≥ (3.5ε − ε/2π)Δφ(D^r) ≥ 3ε(1−ε)Δφ(D^r)/2π = 3εμ(D^r)`.
- **[NOTEBOOK N17-6] Proof of Theorem 41, the constant `2ε`.** Theorem 43 with (17) at level `1 − 3ε` gives
  `#(Λ∩R_k) ≤ (1 − 3ε/2)μ(R_k)`, i.e. `μ̃(R_k) ≥ (3ε/2)μ(R_k)`, not `2εμ(R_k)`; harmless (take `M ≥ 2m/(3ε)`). Also,
  Theorem 43 applies to `R_k = R^{s_k}_{α_k}(a_k)` only when `s_k ≥ s₀`, i.e. for cells of large mass (`Mn` large):
  implicit in "`n` large enough"; we prove it (Step 4 of §4.6).
- **[NOTEBOOK N17-7] Proof of Theorem 41, `m_k ∈ ℕ` (p. 907).** "Notice that `m_k ∈ ℕ`, since `μ(R_k) ∈ ℕ`" does not
  follow: `m_k = μ̃(R_k)/n = M − #(Λ∩R_k)/n` is an integer only if `n` divides `#(Λ∩R_k)` (coordinator's B17).
  **Fix:** solve the moment problem directly with the integer number of points `N − #(Λ∩R_k)` (no divisibility is
  needed: `OC.exists_multiset_psum` works for any number of points `≥ m`); see the interface `exists_nodes_signed`.
- **[NOTEBOOK N17-8] Proof of Theorem 41, Lemma 15 for signed measures and avoidance.** Lemma 15 is stated for positive
  measures `μ_p`; `μ̃_k` is signed. Its moment bounds are `|∫(z−c_k)^j dμ̃_k| ≤ |μ̃_k|(ℂ) r_k^j ≤ 2Mn r_k^j` against
  `m_k n ≥ (3ε/2)Mn` points, so the root bound of `exists_multiset_psum` inflates the dilation constant by `O(1/ε)`
  (fine, `ε` is fixed). "It is clear that we can choose the `τ^k_j` … so that `Λ ∪ Σ` is `ρ`-separated" needs an
  avoidance argument (the circles must avoid `Λ`, which has `≤ Mn` points per cell). Both are delegated to M06.
- **[NOTEBOOK N17-9] Proof of Theorem 41, near/far split.** Only the cell `R_{k₀}` containing `z` is treated as near;
  all `k ≠ k₀` are estimated "using the moment condition". But the points `σ^k_j` lie in the dilated `CR_k`, so nodes
  of neighbouring cells can be arbitrarily close to `z`, where the Taylor expansion of `log|z−ζ|` around the cell does
  not converge. "Near" must be `{k : CR_k ∩ D^{K₀}(z) ≠ ∅}` (boundedly many cells); the same issue is recorded in the
  companion OC M08 §0 ("near is defined by distance to the cell centre").
- **[NOTEBOOK N17-10] Proof of Theorem 41, (iii) ⇒ multiplier.** (iii) controls `log|f| − (1−ε)φ` only off
  `D^τ(Λ∪Σ)`; that `f` is a multiplier (`|f| ≃ e^{(1−ε)φ} d(z, Z)/ρ(z)` everywhere, Theorem 17(b)) needs an extra
  argument near the zeros. We estimate `log|f| − (1−ε)φ − log(d(z,Z)/ρ(z))` directly, exactly as in Theorem 17.
- **[NOTEBOOK N17-11] Simplification.** The auxiliary `g` vanishing exactly on `Λ` (a Weierstrass product, not in
  Mathlib) is unnecessary: `f = gh` satisfies `log|f| = (1−ε)φ − ∫ log|z−ζ| d(μ' − 2πΣ_{Λ∪Σ}δ)/2π` with `μ' = (1−ε)Δφ`,
  which is the multiplier of Theorem 17 for the weight `(1−ε)φ` with node set `Λ ∪ Σ`; build `f` directly with
  `OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus`.
- **[NOTEBOOK N17-12] §7 opening, bookkeeping.** "Taking into account Lemma 38": Lemma 38 gives
  `Int F^p_{(1+ε')(1−ε)φ}`; one takes `ε' = ε/(1−ε)` so that `(1+ε')(1−ε) = 1`, and uses that a subset of an
  interpolating sequence is interpolating (extend the data by `0`). Neither step is written.

## 2. Design decisions

1. **Quasi-squares.** `rhoRectProv μ z s α` is the half-open rectangle `[x−sρ, x+sρ) × [y−αsρ, y+αsρ)` (`z = x+iy`,
   `ρ = ρ_μ(z)`); it is definitionally `OC.rect (x−sρ) (x+sρ) (y−αsρ) (y+αsρ)`, so that cells of an exact partition
   (M05, built from `OC.rect`) are `rhoRectProv`s. Since lines are `μ`-null (`measure_re_eq`, `measure_im_eq`), the choice
   open/closed/half-open does not matter for `μ`; it matters for counting measures, and Theorem 43 is proved for the
   half-open rectangle itself. Provisional (M04 provides Remark 4 for these rectangles).
2. **Ratios** range over `Icc a a⁻¹` with a free parameter `a`, decoupled from the constant `e` of Theorem 8(b) (the
   paper's case is `a = e⁻¹`). No hypothesis on `a` is needed: for `a ≤ 0` or `a > 1` every admissible rectangle is
   empty.
3. **Theorem 43 is uniform**: `s₀ = s₀(Cd, a, ε, r₀)`, for all `μ` with `IsDoublingMeasure μ Cd` and all `ν`. No
   assumption on `ν`: (17) makes `ν` finite on balls, hence σ-finite, which Tonelli needs. No hypothesis `ε < 1`: for
   `ε ≥ 1`, (17) forces `ν = 0` on large discs and the conclusion is trivial.
4. **Lemma 42** is stated twice: `lemma42_lipschitz` (any positive `η`-Lipschitz `τ`, `η ≤ 1/2`, explicit bounds
   `1−4η ≤ I ≤ 1+16η` in `ℝ≥0∞`) and `lemma42` (the paper's `I_r` with `ρ_{φ_r} = massRadius (ofReal (exp (−r)) • μ)`,
   corrected bound `|I_r − 1| ≤ 16/r` for `r ≥ 2`, N17-1). The integrals are `lintegral`s (no integrability side
   conditions).
5. **Theorem 41** is stated for general doubling weights (its proof uses only §§2–3.3 tools). "Net associated to
   `(1−ε)φ`" is unfolded: `Λ ⊆ Z(g)` for an entire `g` with the properties of `theorem17` for the weight
   `((1−ε)φ, (1−ε)μ)` — zero set `ρ`-separated and `ρ`-dense, and `C⁻¹e^{(1−ε)φ}d(z,Z)/ρ ≤ |g| ≤ Ce^{(1−ε)φ}d(z,Z)/ρ` —
   where **`ρ` is the mass radius of the weight's own Laplacian `ofReal (1−ε) • μ`** (as in `theorem35/36`). The
   paper's `Σ` is `Z(g) ∖ Λ`. No provisional predicate is introduced.
6. **Sufficiency** (`interpolation_sufficiency`) is stated for regular weights, as all of §§3.4–8 (README §2.7); M19
   transfers it.
7. `encard_inter_rhoRect_le` packages "the density condition in terms of quasi-squares" (paper, p. 905): from
   `D⁺_μ(Λ) < θ` it gives `#(Λ ∩ R^s_α(z)) ≤ θ μ(R^s_α(z))` for large `s`, **with the same `θ`**.

## 3. Interface: needed from other modules

All statements below were type-checked against the current scaffold (scratch file, not committed). The names are
proposals; `MMOI.` prefixes were used only in the scratch file.

```lean
open Function in
/-- (M04, agent geom) **Remark 4** for the quasi-squares `rhoRectProv`, one-sided and uniform. -/
theorem remark4 (Cd : ℝ≥0) (a : ℝ) (E : ℝ → ℝ) (hE0 : ∀ s, 0 ≤ E s)
    (hE : Tendsto (fun s ↦ E s / s) atTop (𝓝 0)) {κ : ℝ} (hκ : 0 < κ) :
    ∃ s₁ : ℝ, 0 < s₁ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ s : ℝ, s₁ ≤ s →
      ∀ α ∈ Icc a a⁻¹, ∀ z : ℂ,
        μ (rhoRectProv μ z (s + E s) α) ≤ ENNReal.ofReal (1 + κ) * μ (rhoRectProv μ z s α)

/-- (M05, agent geom) **Theorem 8 + Remark 3**: an exact partition of `ℂ` into quasi-squares of mass `M`. -/
theorem theorem8_partition (Cd : ℝ≥0) :
    ∃ e : ℝ, 1 ≤ e ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ M : ℝ, 0 < M →
      ∃ (c : ℕ → ℂ) (s α : ℕ → ℝ), (∀ k, 0 < s k) ∧ (∀ k, α k ∈ Icc e⁻¹ e) ∧
        Pairwise (Disjoint on fun k ↦ rhoRectProv μ (c k) (s k) (α k)) ∧
        (⋃ k, rhoRectProv μ (c k) (s k) (α k)) = univ ∧
        ∀ k, μ (rhoRectProv μ (c k) (s k) (α k)) = ENNReal.ofReal M

/-- (M06, agent geom) **Signed Lemma 15 with avoidance** (fixes B17/N17-7, N17-8): in every cell of mass `2πN`
containing at most `θN` points of `Λ`, add `N − #(Λ ∩ R_k)` nodes so that the `2π`-normalised moments of order `< m`
match, keeping everything `ρ`-separated. -/
theorem exists_nodes_signed (Cd : ℝ≥0) (e : ℝ) (m : ℕ) {θ : ℝ} (hθ : θ < 1) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ (A δ' : ℝ), 0 < δ' ∧ ∀ μ : Measure ℂ,
      IsDoublingMeasure μ Cd → ∀ (c : ℕ → ℂ) (s α : ℕ → ℝ), (∀ k, α k ∈ Icc e⁻¹ e) →
      Pairwise (Disjoint on fun k ↦ rhoRectProv μ (c k) (s k) (α k)) →
      (⋃ k, rhoRectProv μ (c k) (s k) (α k)) = univ →
      (∀ k, μ (rhoRectProv μ (c k) (s k) (α k)) = ENNReal.ofReal (2 * Real.pi * N)) →
      ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ →
      (∀ k, ((Λ ∩ rhoRectProv μ (c k) (s k) (α k)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (θ * N)) →
      ∃ Z : ℕ → Finset ℂ, (∀ k, Λ ∩ rhoRectProv μ (c k) (s k) (α k) ⊆ ↑(Z k)) ∧
        (∀ k, ∀ z ∈ Z k, dist z (c k) ≤ A * massRadius μ (c k)) ∧
        Pairwise (Disjoint on fun k ↦ (Z k : Set ℂ)) ∧
        (∀ k, ∀ j < m, ∫ z in rhoRectProv μ (c k) (s k) (α k), z ^ j ∂μ =
          2 * Real.pi * ∑ z ∈ Z k, z ^ j) ∧
        IsRhoSeparatedWith μ δ' (⋃ k, (Z k : Set ℂ))

/-- (M06, agent geom; the core of Theorem 17 in M09) **The multiplier attached to a node system**: if the nodes
`Z_k` of the cells match the `2π`-normalised moments of order `< m` (with `m ≥ m₀(Cd)`) and are separated, the
log-modulus `v = φ − Σ_k [(2π)⁻¹∫_{R_k} log|z−ζ| dμ(ζ) − Σ_{ζ∈Z_k} log|z−ζ|]` is `log|g|` of a multiplier. -/
theorem isMultiplier_of_nodes (Cd : ℝ≥0) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (e A δ : ℝ), 0 < δ →
      ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ (c : ℕ → ℂ) (s α : ℕ → ℝ) (Z : ℕ → Finset ℂ),
        (∀ k, A⁻¹ ≤ s k ∧ s k ≤ A) → (∀ k, α k ∈ Icc e⁻¹ e) →
        Pairwise (Disjoint on fun k ↦ rhoRectProv μ (c k) (s k) (α k)) →
        (⋃ k, rhoRectProv μ (c k) (s k) (α k)) = univ →
        (∀ k, ∀ z ∈ Z k, dist z (c k) ≤ A * massRadius μ (c k)) →
        Pairwise (Disjoint on fun k ↦ (Z k : Set ℂ)) →
        IsRhoSeparatedWith μ δ (⋃ k, (Z k : Set ℂ)) →
        (∀ k, ∀ j < m, ∫ z in rhoRectProv μ (c k) (s k) (α k), z ^ j ∂μ =
          2 * Real.pi * ∑ z ∈ Z k, z ^ j) →
        ∃ (g : ℂ → ℂ) (R C : ℝ), Differentiable ℂ g ∧ {w | g w = 0} = ⋃ k, (Z k : Set ℂ) ∧
          0 < C ∧ (∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z) ∧
          ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖ ∧
            ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z))

/-- (M08, agent regular) Densities of `c • μ` (needs only `ρ_{cμ} ≃ ρ_μ`; see M19 §3 for the proof). -/
theorem upperDensity_smul {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {c : ℝ}
    (hc : 0 < c) (Λ : Set ℂ) :
    upperDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * upperDensity μ Λ

/-- (M08, agent regular) Separation does not depend on the scaling of the measure. -/
theorem isRhoSeparated_smul_iff {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {c : ℝ} (hc : 0 < c) (Λ : Set ℂ) :
    IsRhoSeparated (ENNReal.ofReal c • μ) Λ ↔ IsRhoSeparated μ Λ

/-- (M08, agent regular; scaling of weights) -/
theorem IsDoublingWeight.const_mul {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {c : ℝ} (hc : 0 < c) : IsDoublingWeight (fun z ↦ c * φ z) (ENNReal.ofReal c • μ)

/-- (M14, agent incl) **Lemma 38, interpolation part**, for a multiplier in the form of `theorem17`. -/
theorem lemma38_int {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    {R C : ℝ} (hg : Differentiable ℂ g) (hC : 0 < C) (hsep : IsRhoSeparated μ {w | g w = 0})
    (hdense : ∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z)
    (hbd : ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖ ∧
      ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)))
    {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsInterpolating (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p {w | g w = 0}
```

If M14 proves Lemma 38 only for regular weights, M17 also needs (M11 or M08, agent regular)
```lean
theorem IsRegularWeight.const_mul {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) {c : ℝ} (hc : 0 < c) :
    ∃ K' : ℝ, IsRegularWeight (fun z ↦ c * φ z) (fun z ↦ c * w z) Cd K'
theorem densityMeasure_const_mul (w : ℂ → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    densityMeasure (fun z ↦ c * w z) = ENNReal.ofReal c • densityMeasure w
```
and the sufficiency proof below goes through `((1−ε)φ, (1−ε)w)`.

**Notes for the providers.**
- `remark4`: the paper's projection `ν_z(I^r(x)) = μ(Q^{x+r}_α(z) ∖ Q^{x−r}_α(z))` is doubling on `ℝ⁺` with constant
  `≤ K·Cd` uniformly in `z` and `α ∈ [a, a⁻¹]`; Lemma 1 on `ℝ` gives
  `μ(R^{s+E}) − μ(R^s) ≤ K'(E/s)^γ μ(R^s)`. For `α ∉ (0, ∞)` both sides are `0`.
- `exists_nodes_signed`: in cell `k` with `R_k ⊆ D(c_k, r_k)`, `F_k := Λ ∩ R_k`, `n_k := N − #F_k ≥ (1−θ)N`; prescribe
  the power sums `q_j := (2π)⁻¹∫_{R_k}(z−c_k)^j dμ − Σ_{λ∈F_k}(λ−c_k)^j` (`|q_j| ≤ 2N r_k^j`) for `1 ≤ j < m`;
  write `n_k = m b_k + t_k` (`0 ≤ t_k < m`), place `t_k` free separated points in `R_k` away from `Λ`, find `b_k`
  base points with `OC.exists_multiset_psum` for the corrected power sums (divided by `m`), and replace each by `m`
  points on a circle (`OC.sum_shift_rootsOfUnity_pow`), choosing radius and rotation to avoid `Λ` and the nodes
  already placed (Besicovitch colouring as in Lemma 15, or a greedy argument with the bounded overlap
  `encard_setOf_mem_rhoBall_le`). `N₀` must make `b_k ≥ m`.
- `isMultiplier_of_nodes`: as Theorem 17 / OC M08: convergence and moment cancellation for the cells with
  `|z − c_k| ≥ K₀ρ(c_k)` (Taylor remainder of order `m`, `lemma5b'`), near cells (`|z − c_k| < K₀ρ(c_k)`, boundedly
  many, N17-9) by `lemma5a`/`lemma5a_offCenter` and the finite node sum using separation, then `IsWeakLogModulus`
  and `OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus` (M01 §6). `m₀` must depend on `Cd` only (Theorem 41
  chooses `N` after `m`, and the cell size `A` depends on `N`).

## 4. Detailed proofs

Notation: `ρ = ρ_μ = massRadius μ`, `D^r(z) = rhoBall μ z r = D(z, rρ(z))`, `R^s_α(z) = rhoRectProv μ z s α`,
`x = Re`, `y = Im`. `ρ ≥ 0` always (an `sInf` of positive reals, or `sInf ∅ = 0`), and `ρ > 0` for doubling `μ`
(`massRadius_pos`). Constants from M02 for a fixed `Cd`:
- `measure_rhoBall_bounds`: `γ ∈ (0,1]`, `A₁ > 0`; for `s ≥ 1`, `A₁⁻¹s^γ ≤ μ(D^s(z)) ≤ A₁s^{1/γ}` (for `s ≥ 1` and
  `γ ≤ 1`, `min = s^γ`, `max = s^{1/γ}`);
- `massRadius_comparison`: `A₂ > 0`, `δ₂ ∈ (0,1)`: `ρ(ζ) ≤ A₂ρ(z)(1 + qdist μ z ζ)^{1−δ₂}`.

### 4.1 `rhoBall_subset_rhoRect`, `rhoRect_subset_rhoBall`

*Inner disc* (`0 ≤ a ≤ 1`, `a ≤ α`). Let `w ∈ ball z (asρ)` and `d = |w − z| < asρ`. Since `d ≥ 0`, `asρ > 0`; with
`a ≥ 0`, `ρ ≥ 0` this forces `a, s, ρ > 0`. Then `|x(w) − x(z)| ≤ d < asρ ≤ sρ` (`a ≤ 1`) and
`|y(w) − y(z)| ≤ d < asρ ≤ αsρ` (`a ≤ α`, `sρ > 0`): `w` lies in the open, hence in the half-open, rectangle.

*Outer disc* (`0 < a ≤ 1`, `α ≤ a⁻¹`). Let `w ∈ R^s_α(z)`. The `x`-interval `[x−sρ, x+sρ)` is nonempty, so `sρ > 0`;
`|x(w)−x(z)| ≤ sρ`, `|y(w)−y(z)| ≤ αsρ ≤ sρ/a`. Hence `|w − z| ≤ sρ√(1 + a⁻²) < 2sρ/a`, because
`1 + a⁻² < 4a⁻² ⇔ a² < 3`. So `w ∈ ball z ((2s/a)ρ)`.

Consequences used below (with `0 < a ≤ 1`, `α ∈ [a, a⁻¹]`, `s > 0`): `D^{as}(z) ⊆ R^s_α(z) ⊆ D^{2s/a}(z)`;
`R^s_α(z) ⊆ R^{s'}_α(z)` for `s ≤ s'`, `α > 0`; `R^s_α(z)` is measurable (preimage of `Ico × Ico` under
`(re, im)`) and, being nonempty with `α > 0`, has `μ(R^s_α(z)) ≥ μ(D^{min(1,α)s}(z)) > 0`.

### 4.2 Lemma 42

Let `τ : ℂ → ℝ` with `|τ(z) − τ(ζ)| ≤ η|z − ζ|`; so `τ` is continuous and `Ω(ζ) := {z : |z−ζ| < τ(z)}` is open.

**`ball_subset_setOf_dist_lt`** (`η ≥ 0`). If `d := |z−ζ| < τ(ζ)/(1+η)` then
`τ(z) ≥ τ(ζ) − ηd ≥ τ(ζ) − ητ(ζ)/(1+η) = τ(ζ)/(1+η) > d`.

**`setOf_dist_lt_subset_ball`** (`η < 1`). If `d < τ(z)` then `d < τ(z) ≤ τ(ζ) + ηd`, so `(1−η)d < τ(ζ)` and
`d < τ(ζ)/(1−η)`.

**`le_and_le_of_dist_lt`** (`0 ≤ η < 1`, `d < τ(z)`). Lower: `τ(ζ) ≤ τ(z) + ηd ≤ τ(z) + ητ(z)`, so
`τ(ζ)/(1+η) ≤ τ(z)`. Upper: `τ(z) ≤ τ(ζ) + ηd ≤ τ(ζ) + ητ(z)`, so `τ(z) ≤ τ(ζ)/(1−η)`.

**`lemma42_lipschitz`** (`0 ≤ η ≤ 1/2`, `τ > 0`). Put `f(z) = ofReal((πτ(z)²)⁻¹)` (continuous, hence measurable),
`I = ∫⁻_{Ω(ζ)} f`, `t = τ(ζ) > 0`.
- *Lower bound.* `B := ball ζ (t/(1+η)) ⊆ Ω(ζ)` (first lemma), and on `B ⊆ Ω(ζ)`, `τ(z) ≤ t/(1−η)` (third lemma),
  so `f(z) ≥ ofReal((1−η)²/(πt²))`. By `lintegral_mono_set`, `setLIntegral_mono` and `setLIntegral_const`,
  `I ≥ ofReal((1−η)²/(πt²)) · vol(B)`, and `vol(B) = ofReal(t/(1+η))² · π` (`Complex.volume_ball`). Hence
  `I ≥ ofReal(((1−η)/(1+η))²)`. Since `(1−2η)(1+η) = 1 − η − 2η² ≤ 1 − η`, `(1−η)/(1+η) ≥ 1 − 2η ≥ 0`, and
  `(1−2η)² = 1 − 4η + 4η² ≥ 1 − 4η`. So `I ≥ ofReal(1 − 4η)`.
- *Upper bound.* `Ω(ζ) ⊆ B' := ball ζ (t/(1−η))` (second lemma) and on `Ω(ζ)`, `τ(z) ≥ t/(1+η)`, so
  `f ≤ ofReal((1+η)²/(πt²))`. Then `I ≤ ofReal((1+η)²/(πt²)) vol(Ω(ζ)) ≤ ofReal((1+η)²/(πt²)) vol(B') =
  ofReal(((1+η)/(1−η))²)`. Now `(1+η)/(1−η) = 1 + 2η/(1−η) ≤ 1 + 4η` (`1−η ≥ 1/2`) and
  `(1+4η)² = 1 + 8η + 16η² ≤ 1 + 16η` (`16η² ≤ 8η`). So `I ≤ ofReal(1 + 16η)`.

**`lemma42`** (`r ≥ 2`). `μ_r := ofReal(e^{−r}) • μ` is doubling with the same `Cd`
(`IsDoublingMeasure.smul`, `ofReal(e^{−r}) ≠ 0, ≠ ∞`), so `ρ_r := massRadius μ_r > 0` (`massRadius_pos`) and is
1-Lipschitz (`lipschitzWith_massRadius`). Put `τ := ρ_r/r > 0`; then `|τ(z)−τ(ζ)| ≤ (1/r)|z−ζ|`, `η := 1/r ≤ 1/2`,
`{z : |z−ζ| < ρ_r(z)/r} = Ω(ζ)` and `r²/(πρ_r(z)²) = (πτ(z)²)⁻¹`. By `lemma42_lipschitz`,
`ofReal(1 − 4/r) ≤ I_r(ζ) ≤ ofReal(1 + 16/r) < ∞`, so `t := I_r(ζ).toReal ∈ [1 − 4/r, 1 + 16/r]`
(`ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.toReal_le_of_le_ofReal`; if `1 − 4/r < 0` the lower bound is trivial),
and `|t − 1| ≤ 16/r`.

### 4.3 (16): `eq16`

Fix `Cd`, `T`; `γ, A₁` as above. Let `μ` be doubling with `Cd`, `r > 0`, `z ∈ ℂ`, `ρ_r := massRadius(ofReal(e^{−r}) • μ)`
and `s_r := (e^r/(2A₁))^γ > 0`.

*Claim:* `s_r ρ(z) < ρ_r(z)`. By `measure_ball_lt_one_iff` for the doubling measure `μ_r = ofReal(e^{−r}) • μ`, it
suffices that `μ_r(ball z (s_rρ(z))) = ofReal(e^{−r}) · μ(D^{s_r}(z)) < 1`.
- If `s_r ≥ 1`: `μ(D^{s_r}(z)) ≤ ofReal(A₁ s_r^{1/γ}) = ofReal(A₁ e^r/(2A₁)) = ofReal(e^r/2)` (`Real.rpow_mul`
  style: `((e^r/(2A₁))^γ)^{1/γ} = e^r/(2A₁)`), so `μ_r(…) ≤ ofReal(1/2) < 1`.
- If `s_r < 1`: `D^{s_r}(z) ⊆ D^1(z)` and `μ(D^1(z)) = 1` (`measure_rhoBall_one`), so `μ_r(…) ≤ ofReal(e^{−r}) < 1`.

Hence `ρ_r(z) ≥ (2A₁)^{−γ} e^{γr} ρ(z)`. If `T ≤ 0` the conclusion `Trρ(z) ≤ ρ_r(z)` is trivial for `r > 0`
(`ρ_r > 0`). If `T > 0`: `e^x ≥ x²/2` for `x ≥ 0` gives `e^{γr} ≥ γ²r²/2 ≥ (2A₁)^γ T r` as soon as
`r ≥ 2(2A₁)^γ T/γ²`. Take `r₁ := max(1, 2(2A₁)^γ |T|/γ²)`; it depends only on `Cd` and `T`.

### 4.4 Theorem 43

Fix `Cd`, `a`, `ε > 0`, `r₀`.

*Degenerate cases.* (i) If `a ≤ 0` then every `α ∈ [a, a⁻¹]` is `≤ 0` (`a⁻¹ ≤ 0`), and if `a > 1` the interval is
empty; for `α ≤ 0` and `s > 0`, `R^s_α(z) = ∅` (the `y`-interval is empty). Take `s₀ = 1`. (ii) If `ε ≥ 1`,
`ofReal(1−ε) = 0` and (17) gives `ν(D^r(z)) = 0` for `r ≥ r₀`. For `0 < a ≤ 1`, `s > 0`:
`R^s_α(z) ⊆ D^{2s/a}(z) ⊆ D^{max(2s/a, r₀)}(z)`, so `ν(R^s_α(z)) = 0`. Take `s₀ = 1`.

*Main case `0 < a ≤ 1`, `0 < ε < 1`.* Constants, in the order they are fixed:
1. `A₂, δ₂` (`massRadius_comparison`).
2. `r := max(2, 200/ε, r₁)` with `r₁` from `eq16 Cd r₀` (so `r₀ r ρ(z) ≤ ρ_r(z)` for all `z`). Put `η := 1/r`; then
   `η ≤ 1/2` and `η ≤ ε/200`.
3. `B_r ≥ 1` from `massRadius_smul_comparison Cd (e^{−r})`: `ρ_r ≤ B_r ρ`.
4. `T(t) := (B_r A₂/r)(1 + 2t/a)^{1−δ₂}` (`t ≥ 0`), `E₁(s) := 2a⁻¹T(2s)`, `E(s) := 2E₁(s) ≥ 0`. Since `δ₂ > 0`,
   `E(s)/s → 0` (`T(2s) ≤ C s^{1−δ₂}` for `s ≥ 1`).
5. `κ := ε/8`; `s₁` from `remark4 Cd a E κ`.
6. `s₂ ≥ 1` with `E₁(s) ≤ s` for `s ≥ s₂` (from `E₁(s)/s → 0`).
7. `s₀ := max(1, s₁, s₂)`; it depends on `Cd, a, ε, r₀` only.

Now fix `μ` (doubling, `Cd`), `ν` with (17), `s ≥ s₀`, `α ∈ [a, a⁻¹]`, `z₀`; write `ρ₀ = ρ(z₀)`,
`R(t) := R^t_α(z₀)`, `R̂ := R(s + E₁(s))`.

*Step 1 (the radius function).* `τ(z) := ρ_r(z)/r` is positive and `η`-Lipschitz (as in 4.2). Let `t(z) := τ(z)/ρ(z)`;
by step 2, `t(z) ≥ r₀`, and `ball z τ(z) = D^{t(z)}(z)`. Hence by (17):
`ν(ball z τ(z)) ≤ ofReal(1−ε) μ(ball z τ(z))` for every `z`. (★)

*Step 2 (size of `τ` on rectangles).* For `t > 0` and `ζ ∈ R(t)`: `ζ ∈ D^{2t/a}(z₀)` (4.1), i.e.
`qdist μ z₀ ζ < 2t/a`, so `ρ(ζ) ≤ A₂ρ₀(1 + 2t/a)^{1−δ₂}` and `τ(ζ) ≤ B_rρ(ζ)/r ≤ T(t)ρ₀`.

*Step 3 (inclusions).* (i) If `ζ ∈ R(s)` then `Ω(ζ) ⊆ R̂`. Indeed `Ω(ζ) ⊆ ball ζ (τ(ζ)/(1−η)) ⊆ ball ζ (2τ(ζ))`, and
`ζ ∈ R(s) ⊆ R(2s)` gives `2τ(ζ) ≤ 2T(2s)ρ₀ = aE₁(s)ρ₀`. For `z ∈ ball ζ (aE₁ρ₀)`:
`x(z) ∈ (x(ζ) − aE₁ρ₀, x(ζ) + aE₁ρ₀) ⊆ (x₀ − (s+E₁)ρ₀, x₀ + (s+E₁)ρ₀)` (`a ≤ 1`, `x(ζ) ∈ [x₀−sρ₀, x₀+sρ₀)`), and
`y(z) ∈ (y₀ − α(s+E₁)ρ₀, y₀ + α(s+E₁)ρ₀)` (`aE₁ ≤ αE₁`). So `z ∈ R̂`.
(ii) If `Ω(ζ) ∩ R̂ ≠ ∅` then `ζ ∈ R(s + 2E₁(s))`. Take `z ∈ R̂` with `|z−ζ| < τ(z)`. As `E₁ ≤ s`, `R̂ ⊆ R(2s)`, so
`τ(z) ≤ T(2s)ρ₀ = (a/2)E₁ρ₀`; thus `|x(ζ)−x(z)|, |y(ζ)−y(z)| < (a/2)E₁ρ₀ ≤ min(1, α)E₁ρ₀`, and
`ζ ∈ R(s + 2E₁)` (strict inequalities land in the half-open intervals).

*Step 4 (Fubini).* `μ` is σ-finite (`IsDoublingMeasure.sigmaFinite`). `ν` is finite on every `D^{max(r₀,1)}(z)`
by (17) and `measure_ball_lt_top`, so every point has a neighbourhood of finite `ν`-measure: `ν` is locally finite,
hence σ-finite (`sigmaFinite_of_locallyFinite`), hence s-finite. Let `w(z) := ofReal((πτ(z)²)⁻¹)` and
`U := {(z, ζ) : |z − ζ| < τ(z)}` (open in `ℂ × ℂ`). For a measure `λ ∈ {μ, ν}` put
`J_λ := ∫⁻_{z∈R̂} w(z) λ(ball z τ(z)) dm(z)`. Since `λ(ball z τ(z)) = ∫⁻ 1_U(z, ζ) dλ(ζ)`
(`lintegral_indicator_one`, `ζ ∈ ball z τ(z) ⇔ |z−ζ| < τ(z)`), `lintegral_lintegral_swap` gives
`J_λ = ∫⁻ H(ζ) dλ(ζ)` with `H(ζ) := ∫⁻_{R̂ ∩ Ω(ζ)} w dm`. By `lemma42_lipschitz`:
- for `ζ ∈ R(s)`: `R̂ ∩ Ω(ζ) = Ω(ζ)` (Step 3(i)), so `H(ζ) = I(ζ) ≥ ofReal(1 − 4η)`;
- for all `ζ`: `H(ζ) ≤ I(ζ) ≤ ofReal(1 + 16η)`, and `H(ζ) = 0` unless `ζ ∈ R(s + 2E₁)` (Step 3(ii)).
By (★) and `lintegral_mono`, `J_ν ≤ ofReal(1−ε) J_μ`. Therefore
`ofReal(1−4η) ν(R(s)) ≤ J_ν ≤ ofReal(1−ε) J_μ ≤ ofReal(1−ε) ofReal(1+16η) μ(R(s + E(s)))`.

*Step 5 (Remark 4).* `s ≥ s₁` gives `μ(R(s + E(s))) ≤ ofReal(1 + ε/8) μ(R(s))`.

*Step 6 (numerics).* For `0 < ε < 1`, `0 ≤ η ≤ ε/200`:
`(1−ε)(1+16η)(1+ε/8) ≤ (1 − 7ε/8)(1 + 16η) ≤ 1 − 7ε/8 + 16η ≤ 1 − 0.795ε`
(using `(1−ε)(1+ε/8) = 1 − 7ε/8 − ε²/8`), and `(1−ε/2)(1−4η) ≥ 1 − ε/2 − 4η ≥ 1 − 0.52ε`. Hence
`ofReal(1−4η) ν(R(s)) ≤ ofReal(1−4η) ofReal(1−ε/2) μ(R(s))`, and cancelling `ofReal(1−4η) ∈ (0, ∞)`
(`ENNReal.mul_le_mul_left`) gives `ν(R^s_α(z₀)) ≤ ofReal(1 − ε/2) μ(R^s_α(z₀))`. ∎

### 4.5 `encard_inter_rhoRect_le`

Let `d := upperDensity μ Λ < θ`.

*Case `θ = ∞`.* `s₀ := 1`. For `s ≥ 1`: if `α ≤ 0` the rectangle is empty and the left side is `0`; if `α > 0`, the
rectangle contains `ball z (min(1,α)sρ(z))` (4.1 with `a := min(1, α)`), so `μ(R) > 0` (`measure_ball_pos`) and the
right side is `∞`.

*Case `θ < ∞`.* Choose `θ₁` with `d < θ₁ < θ` (`exists_between`); `0 < θ₁ < ∞`, `0 < θ`.
1. By `Filter.eventually_lt_of_limsup_lt` there is `r₀ ≥ 1` with `⨆_z densityQuot μ Λ r z < θ₁` for `r ≥ r₀`. For such
   `r` and every `z`, `μ(D^r(z)) ∈ (0, ∞)`, so `ENNReal.div_lt_iff` gives `#(Λ ∩ D̄^r(z)) < θ₁ μ(D^r(z))`. In particular
   `Λ` meets every disc in a finite set, so `Λ = ⋃_n (Λ ∩ D̄^{r₀+n}(0))` is countable and measurable
   (`Set.Countable.measurableSet`).
2. `ν := θ⁻¹ • Measure.count.restrict Λ`. For measurable `B`, `ν(B) = θ⁻¹ #(B ∩ Λ)` (`Measure.restrict_apply`,
   `Measure.count_apply`). Put `ε := 1 − (θ₁/θ).toReal ∈ (0, 1)`. For `r ≥ r₀`:
   `ν(D^r(z)) ≤ θ⁻¹ #(Λ ∩ D̄^r(z)) ≤ θ⁻¹θ₁ μ(D^r(z)) = ofReal(1−ε) μ(D^r(z))`, i.e. (17).
3. `theorem43 Cd a ε r₀` gives `s₀`; for `s ≥ s₀`, `α ∈ [a, a⁻¹]`, `R := R^s_α(z)` (measurable):
   `θ⁻¹ #(Λ ∩ R) = ν(R) ≤ ofReal(1 − ε/2) μ(R) ≤ μ(R)`, and multiplying by `θ ∈ (0,∞)`:
   `#(Λ ∩ R) ≤ θ μ(R)`. ∎

### 4.6 Theorem 41

Let `(φ, μ)` be a doubling weight, `hμ : IsDoublingMeasure μ Cd` (`IsDoublingWeight.exists_isDoublingMeasure`),
`Λ` `ρ`-separated, `d := upperDensity μ Λ < criticalDensity = ofReal(1/2π)`. Then `d < ∞`; put
`c := 2π d.toReal ∈ [0, 1)`.

*Step 1 (the parameters `ε`, `θ`).* `ε := (1 − c)/3 ∈ (0, 1/3]`, so `1 − ε = (2 + c)/3` and
`c/(1−ε) = 3c/(2+c) < 1`. `θ := (1 + c/(1−ε))/2 ∈ [1/2, 1)`; `c/(1−ε) < θ`.
`μ' := ofReal(1−ε) • μ` (doubling, `Cd`, by `smul`); `φ' := (1−ε)φ`; `(φ', μ')` is a doubling weight
(`IsDoublingWeight.const_mul`, M08).

*Step 2 (data w.r.t. `μ'`).* By `upperDensity_smul` (M08),
`upperDensity μ' Λ = ofReal(1−ε)⁻¹ d = ofReal(c/(2π(1−ε))) < ofReal(θ/(2π))`. By `isRhoSeparated_smul_iff` (M08) and
`isRhoSeparated_iff`, `Λ` is `δ_Λ`-separated w.r.t. `μ'` for some `δ_Λ > 0`.

*Step 3 (constants).* In this order:
1. `e ≥ 1` from `theorem8_partition Cd`; `a := e⁻¹ ∈ (0, 1]`.
2. `s₀` from `encard_inter_rhoRect_le` (for `μ'`, `θ/(2π)`, `a`).
3. `m := m₀` from `isMultiplier_of_nodes Cd`.
4. `N₀` from `exists_nodes_signed Cd e m θ δ_Λ`.
5. `γ, A₁` from `measure_rhoBall_bounds Cd`. Choose `N ∈ ℕ` with `N ≥ max(N₀, 1)` and
   `(2πN/A₁)^γ/(2e) ≥ s₀`.
6. `A, δ'` from `exists_nodes_signed` at this `N`.

*Step 4 (cells and their size).* `theorem8_partition` for `μ'` and `M := 2πN` gives `c_k, s_k, α_k` with
`α_k ∈ [e⁻¹, e]`, the cells `R_k := rhoRectProv μ' c_k s_k α_k` pairwise disjoint with union `ℂ`, and
`μ'(R_k) = ofReal(2πN)`. Size: by 4.1 (`a = e⁻¹`), `D^{s_k/e}_{μ'}(c_k) ⊆ R_k ⊆ D^{2es_k}_{μ'}(c_k)`.
- If `2es_k ≤ 1`: `μ'(R_k) ≤ μ'(D^1_{μ'}(c_k)) = 1 < 2πN`, impossible. So `2es_k > 1` and
  `2πN ≤ μ'(D^{2es_k}(c_k)) ≤ A₁(2es_k)^{1/γ}`, whence `s_k ≥ (2πN/A₁)^γ/(2e) ≥ s₀`.
- If `s_k/e ≥ 1`: `A₁⁻¹(s_k/e)^γ ≤ μ'(D^{s_k/e}(c_k)) ≤ 2πN`, so `s_k ≤ e(2πNA₁)^{1/γ}`; otherwise `s_k < e`.
So `A_N⁻¹ ≤ s_k ≤ A_N` with `A_N := max(e(2πNA₁)^{1/γ}, e, 2e(A₁/(2πN))^γ)`.

*Step 5 (count per cell).* `s_k ≥ s₀`, `α_k ∈ [a, a⁻¹]`, so `#(Λ ∩ R_k) ≤ ofReal(θ/2π) μ'(R_k) =
ofReal(θ/2π) ofReal(2πN) = ofReal(θN)` (`ENNReal.ofReal_mul`, which uses `θ/2π ≥ 0`: here `θ ≥ 1/2`).

*Step 6 (nodes).* `exists_nodes_signed` (hypotheses: Steps 4–5 and `δ_Λ`) gives `Z_k` (finite) with
`Λ ∩ R_k ⊆ Z_k`, `|z − c_k| ≤ Aρ'(c_k)` on `Z_k`, the `Z_k` pairwise disjoint,
`∫_{R_k} z^j dμ' = 2π Σ_{z∈Z_k} z^j` (`j < m`), and `⋃ Z_k` `δ'`-separated w.r.t. `μ'`.

*Step 7 (multiplier).* `isMultiplier_of_nodes` with `m`, `e`, `A' := max(A, A_N)`, `δ'`, the weight `(φ', μ')`
(`IsDoublingWith μ' Cd` from `hμ.smul`), the cells of Step 4 and the nodes of Step 6 gives `g`, `R`, `C` with
`Z(g) = ⋃ Z_k`, density with `R`, and the two-sided bound with `e^{φ'(z)} = e^{(1−ε)φ(z)}` and `ρ' = massRadius μ'`.

*Step 8.* `Λ = ⋃_k (Λ ∩ R_k) ⊆ ⋃_k Z_k = Z(g)` (cover); `IsRhoSeparated μ' Z(g)` from `δ'` (`isRhoSeparated_iff`);
`0 < ε < 1`. All conjuncts of `theorem41` hold. ∎

(How the cell potential realises the paper's construction: with `μ'_k := μ'|R_k`, the paper's `ν_k` is
`(μ'_k − 2πΣ_{Z_k}δ)/2π`, whose moments of order `< m` vanish by Step 6, and `log|g| = φ' − ∫ log|z−ζ| dΣ_kν_k`; the
paper's `g·h` is our `g`, N17-11.)

### 4.7 `IsInterpolating.mono`

Let `Λ ⊆ Λ'`, `Λ'` interpolating, and `v` with `seqNorm φ p Λ v < ∞`. Put `v' := Λ.indicator v` (i.e. `v` on `Λ`, `0`
elsewhere). Then `seqNorm φ p Λ' v' < ∞`:
- `p = ∞`: `⨆_{a∈Λ'} ofReal(|v'(a)|e^{−φ(a)}) = ⨆_{a∈Λ} ofReal(|v(a)|e^{−φ(a)})` (terms off `Λ` are `ofReal 0 = 0`);
- `p ≠ ∞`, `q := p.toReal > 0`: the terms of `Λ' ∖ Λ` are `0^q = 0`, so the `tsum` over `Λ'` equals the one over `Λ`
  (`tsum_subtype_eq_of_support_subset`), and the norms agree;
- `p = 0` (`q = 0`): `seqNorm φ 0 Λ' v' = (…)^{1/0} = (…)^0 = 1 < ∞` (`ENNReal.rpow_zero`).
`Λ'` gives `f ∈ F^p_φ` with `f = v'` on `Λ'`, hence `f = v` on `Λ`. ∎

### 4.8 `interpolation_sufficiency`

`μ := densityMeasure w`, `hφ.doublingWeight : IsDoublingWeight φ μ`. `theorem41` gives `ε ∈ (0,1)`, `g`, `R`, `C`
with `Λ ⊆ Z := Z(g)` and the multiplier properties for `(φ', μ') = ((1−ε)φ, ofReal(1−ε)•μ)`. Put
`ε' := ε/(1−ε) > 0`. `lemma38_int` (weight `(φ', μ')`, doubling by `IsDoublingWeight.const_mul`; `ε'`, `p`) gives
`IsInterpolating (fun z ↦ (1+ε') * ((1−ε) * φ z)) (ofReal(1+ε') • ofReal(1−ε) • μ) p Z`. Since
`(1+ε')(1−ε) = 1 − ε + ε = 1`: the weight is `φ` (`funext`, `ring`), and
`ofReal(1+ε') • ofReal(1−ε) • μ = ofReal((1+ε')(1−ε)) • μ = μ` (`smul_smul`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_one`,
`one_smul`). So `Z ∈ Int F^p_φ` and `IsInterpolating.mono` gives `Λ ∈ Int F^p_φ`. ∎

(If `lemma38_int` is available only for regular weights: `IsRegularWeight.const_mul` gives
`IsRegularWeight ((1−ε)φ) ((1−ε)w) Cd K'`, and `densityMeasure_const_mul` identifies its measure with `μ'`.)

## 5. Lean statements (verbatim from the scaffold)

```lean
-- MarcoMassanedaOrtega/Interface/InterpolationSufficiency.lean
-- PROVISIONAL: to be provided by M04 (Remark 4, quasi-squares; unify with the cells of M05).
def rhoRectProv (μ : Measure ℂ) (z : ℂ) (s α : ℝ) : Set ℂ :=
  {w : ℂ | w.re ∈ Ico (z.re - s * massRadius μ z) (z.re + s * massRadius μ z) ∧
    w.im ∈ Ico (z.im - α * s * massRadius μ z) (z.im + α * s * massRadius μ z)}

-- MarcoMassanedaOrtega/InterpolationSufficiency.lean
theorem rhoBall_subset_rhoRect {μ : Measure ℂ} {z : ℂ} {s α a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hα : a ≤ α) : rhoBall μ z (a * s) ⊆ rhoRectProv μ z s α := sorry

theorem rhoRect_subset_rhoBall {μ : Measure ℂ} {z : ℂ} {s α a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hα : α ≤ a⁻¹) : rhoRectProv μ z s α ⊆ rhoBall μ z (2 * s / a) := sorry

theorem ball_subset_setOf_dist_lt {τ : ℂ → ℝ} {η : ℝ}
    (hlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (hη : 0 ≤ η) (ζ : ℂ) :
    ball ζ (τ ζ / (1 + η)) ⊆ {z | dist z ζ < τ z} := sorry

theorem setOf_dist_lt_subset_ball {τ : ℂ → ℝ} {η : ℝ}
    (hlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (hη1 : η < 1) (ζ : ℂ) :
    {z | dist z ζ < τ z} ⊆ ball ζ (τ ζ / (1 - η)) := sorry

theorem le_and_le_of_dist_lt {τ : ℂ → ℝ} {η : ℝ}
    (hlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (hη : 0 ≤ η) (hη1 : η < 1) {z ζ : ℂ}
    (hz : dist z ζ < τ z) : τ ζ / (1 + η) ≤ τ z ∧ τ z ≤ τ ζ / (1 - η) := sorry

theorem lemma42_lipschitz {τ : ℂ → ℝ} {η : ℝ} (hη : 0 ≤ η) (hη2 : η ≤ 1 / 2)
    (hτ : ∀ z, 0 < τ z) (hlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (ζ : ℂ) :
    ENNReal.ofReal (1 - 4 * η) ≤
        ∫⁻ z in {z | dist z ζ < τ z}, ENNReal.ofReal ((Real.pi * τ z ^ 2)⁻¹) ∧
      ∫⁻ z in {z | dist z ζ < τ z}, ENNReal.ofReal ((Real.pi * τ z ^ 2)⁻¹) ≤
        ENNReal.ofReal (1 + 16 * η) := sorry

theorem lemma42 {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {r : ℝ} (hr : 2 ≤ r)
    (ζ : ℂ) :
    |(∫⁻ z in {z | dist z ζ < massRadius (ENNReal.ofReal (Real.exp (-r)) • μ) z / r},
        ENNReal.ofReal
          (r ^ 2 / (Real.pi * massRadius (ENNReal.ofReal (Real.exp (-r)) • μ) z ^ 2))).toReal - 1|
      ≤ 16 / r := sorry

theorem eq16 (Cd : ℝ≥0) (T : ℝ) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ r : ℝ, r₁ ≤ r → ∀ z : ℂ,
      T * r * massRadius μ z ≤ massRadius (ENNReal.ofReal (Real.exp (-r)) • μ) z := sorry

theorem theorem43 (Cd : ℝ≥0) (a : ℝ) {ε : ℝ} (hε : 0 < ε) (r₀ : ℝ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ μ ν : Measure ℂ, IsDoublingMeasure μ Cd →
      (∀ r : ℝ, r₀ ≤ r → ∀ z : ℂ, ν (rhoBall μ z r) ≤ ENNReal.ofReal (1 - ε) * μ (rhoBall μ z r)) →
      ∀ s : ℝ, s₀ ≤ s → ∀ α ∈ Icc a a⁻¹, ∀ z : ℂ,
        ν (rhoRectProv μ z s α) ≤ ENNReal.ofReal (1 - ε / 2) * μ (rhoRectProv μ z s α) := sorry

theorem encard_inter_rhoRect_le {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} {θ : ℝ≥0∞} (hD : upperDensity μ Λ < θ) (a : ℝ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∀ α ∈ Icc a a⁻¹, ∀ z : ℂ,
      ((Λ ∩ rhoRectProv μ z s α).encard : ℝ≥0∞) ≤ θ * μ (rhoRectProv μ z s α) := sorry

theorem theorem41 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hsep : IsRhoSeparated μ Λ) (hD : upperDensity μ Λ < criticalDensity) :
    ∃ (ε : ℝ) (g : ℂ → ℂ) (R C : ℝ), 0 < ε ∧ ε < 1 ∧ Differentiable ℂ g ∧
      Λ ⊆ {w | g w = 0} ∧ 0 < C ∧
      IsRhoSeparated (ENNReal.ofReal (1 - ε) • μ) {w | g w = 0} ∧
      (∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius (ENNReal.ofReal (1 - ε) • μ) z) ∧
      ∀ z, C⁻¹ * (Real.exp ((1 - ε) * φ z) *
            (infDist z {w | g w = 0} / massRadius (ENNReal.ofReal (1 - ε) • μ) z)) ≤ ‖g z‖ ∧
        ‖g z‖ ≤ C * (Real.exp ((1 - ε) * φ z) *
            (infDist z {w | g w = 0} / massRadius (ENNReal.ofReal (1 - ε) • μ) z)) := sorry

theorem IsInterpolating.mono {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ}
    (h : IsInterpolating φ μ p Λ') (hsub : Λ ⊆ Λ') : IsInterpolating φ μ p Λ := sorry

theorem interpolation_sufficiency {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) {Λ : Set ℂ} (hsep : IsRhoSeparated (densityMeasure w) Λ)
    (hD : upperDensity (densityMeasure w) Λ < criticalDensity) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    IsInterpolating φ (densityMeasure w) p Λ := sorry
```

## 6. Implementation notes

- **Hypotheses are minimal** and each is used by the proof above: in `rhoBall_subset_rhoRect`, `ha` excludes
  `a < 0, s < 0`; in `theorem43`, `hε` is needed (for `ε = 0` the statement fails) and no `ε < 1`, `0 < a` hypothesis
  is assumed (degenerate cases are handled in the proof); `lemma42_lipschitz` needs `hτ` (for `τ(ζ) ≤ 0`, `Ω(ζ) = ∅`).
- **`theorem43`, Fubini.** Write `J_λ = ∫⁻ z, ∫⁻ ζ, F z ζ ∂λ ∂volume` with
  `F z ζ = R̂.indicator w z * U.indicator 1 (z, ζ)` and swap with `lintegral_lintegral_swap` (measurability: `U` is
  open; `w` continuous). The `s`-finiteness of `ν` is obtained inside the proof (Step 4); do **not** add an instance
  argument to the statement.
- **`theorem43`, constants.** Keep `E₁(s) = 2a⁻¹T(2s)` explicit; `E(s)/s → 0` follows from
  `T(2s) ≤ (B_rA₂/r)(1+4/a)^{1−δ₂} s^{1−δ₂}` for `s ≥ 1` and `s^{−δ₂} → 0`.
- **`encard_inter_rhoRect_le`.** `ν := θ⁻¹ • (Measure.count.restrict Λ)`; prove `Λ.Countable` first (Step 1), so that
  `B ∩ Λ` is measurable and `Measure.count_apply` applies.
- **`theorem41`.** The constants must be fixed in the order of Step 3 (`m` before `N`, `N` before `A`). The reals
  `2πN` appear as `ENNReal.ofReal (2 * Real.pi * N)` in the interfaces. The cell-size lemma of Step 4 can be a local
  `have`.
- **Reconciliation.** When M04/M05/M06/M08/M14 land: delete `rhoRectProv` from the Interface file if M04 provides an
  equivalent definition (rewrite with a `rfl`/`ext` lemma), and rewrite the proofs against the providers' names.
