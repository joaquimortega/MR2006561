# M17 — Sufficient conditions for interpolation (§7: Lemma 42, (16), Theorem 43, Theorem 41)

**Lean file:** `MarcoMassanedaOrtega/InterpolationSufficiency.lean` (all statements of the module, proofs `sorry`).
The quasi-squares are M04's (half-open) `rhoRect μ z α s`.

**Paper:** §7, pp. 905–908 (Theorem 41, Lemma 42, (16), the quasi-squares `R^s_α(z)`, Theorem 43, proof of
Theorem 41 and "Construction of Σ and h"), and the sentence "Taking into account Lemma 38 …" (p. 905).

**Statements (Lean names):** `rhoBall_subset_rhoRect`, `rhoRect_subset_rhoBall`, `ball_subset_setOf_dist_lt`,
`setOf_dist_lt_subset_ball`, `le_and_le_of_dist_lt`, `lemma42_lipschitz`, `lemma42`, `eq16`, `theorem43`,
`encard_inter_rhoRect_le`, `theorem41`, `IsInterpolating.mono`, `interpolation_sufficiency`.

**Revision after rv3 and rv5 (2026-11-04).**
- Rectangles: the quasi-squares are M04's `rhoRect μ z α s` (argument order `α, s`), the **half-open** rectangle
  `[x − sρ, x + sρ) × [y − αsρ, y + αsρ)` (`z = x + iy`, `ρ = ρ(z)`), `rfl`-equal to `OC.rect …`; the open rectangle
  is M04's `rhoRectOpen`. The ratio range is `α ∈ [L⁻¹, L]` with `1 ≤ L`, as in M04's `remark4`.
- Theorem 41: Steps 3–10 follow M06 §5.3 / M09 §4.1 (rv5 MAJOR finding 1, fix (a)): the partition is M05's uniform
  `remark3` at the scale `ρ_ν`, `ν = N⁻¹μ_p`, whose centres are `a(Cd)`-separated, so the moment order `m` depends on
  `Cd` only; then M06's `lemma15`, `isBalancedCells_of_partition` and `multiplier_of_balancedCells`.
- `interpolation_sufficiency` is stated for general doubling weights (rv3 finding 7).

**Depends on** (exact statements in §3):
- **M00** (`Defs.lean`, `Basic.lean`): `massRadius`, `rhoBall`, `densityQuot`, `upperDensity`, `criticalDensity`,
  `seqNorm`, `IsInterpolating`, `MemFock`, `IsRhoSeparated`, `IsDoublingWeight`, `IsDoublingMeasure` (and its field
  `measure_ball_lt_top`, §4.4), `qdist`.
- **M02** (`Doubling/Basic.lean`): uses `IsDoublingWeight.const_mul` (§4.6, §4.8),
  `IsDoublingWeight.exists_isDoublingMeasure` (§4.6), `IsDoublingMeasure.smul` (§4.2, §4.3, §4.6),
  `IsDoublingMeasure.massRadius_pos` (§4), `IsDoublingMeasure.lipschitzWith_massRadius` (§4.2, §4.4),
  `IsDoublingMeasure.continuous_massRadius` (§4.4), `IsDoublingMeasure.measure_ball_pos` (§4.5),
  `IsDoublingMeasure.measure_rhoBall_one` (§4.3), `IsDoublingMeasure.measure_ball_lt_one_iff` (§4.3),
  `IsDoublingMeasure.isLocallyFiniteMeasure` (§4.6 Step 9), `IsDoublingMeasure.sigmaFinite` (§4.4),
  `IsDoublingMeasure.measure_re_eq`, `IsDoublingMeasure.measure_im_eq` (§2.1), `measure_rhoBall_bounds` (§4.3),
  `massRadius_comparison` (§4.4), `massRadius_smul_comparison` (§4.4, §4.6).
- **M03** (`Integrals.lean`): uses `IsRhoSeparatedWith`, `isRhoSeparated_iff` (§4.6), `IsRhoSeparatedWith.mono`
  (§4.6 Step 7).
- **M04** (`Corona.lean`): uses `rhoRect` (throughout), `remark4` (§4.4 Step 5).
- **M05** (`Partition.lean`): uses `Box` (`toSet`, `centre`, `width`, `height`, `IsRatioLE`,
  `IsRatioLE.height_div_width_mem`), `Box.toSet_eq_rhoRect` (§4.6 Step 5), `remark3` (§4.6 Steps 3–4),
  `massRadius_inv_smul_ge` (§4.6 Steps 3, 5), `IsQuasiSquarePartition` (fields `ratio`, `pairwise_disjoint`,
  `iUnion_eq`, `measure_eq`, `ball_subset`, `subset_closedBall`) with `IsQuasiSquarePartition.separated` (§4.6
  Step 7) and `IsQuasiSquarePartition.sum_restrict` (§4.6 Step 9).
- **M06** (`Discretization.lean`, `CellPotentials.lean`): uses `lemma15` (§4.6 Steps 3, 7),
  `isBalancedCells_of_partition` (§4.6 Steps 3, 8), `IsBalancedCells`, `atomSet`, `multiplier_of_balancedCells`
  (§4.6 Steps 3, 9).
- **M08** (`Transfer.lean`): uses `upperDensity_smul` (§4.6 Step 2), `isRhoSeparatedWith_of_massRadius_le` (§4.6
  Steps 7, 10).
- **M14** (`Nets.lean`): uses `lemma38_int` (§4.8).
- **OC** (vendored): `OC.rect` (`rhoRect` and `Box.toSet` unfold to it, §2.1).
- **Mathlib:** `Complex.volume_ball`, `MeasureTheory.lintegral_lintegral_swap` (needs `SFinite`),
  `MeasureTheory.lintegral_mono_set`, `MeasureTheory.setLIntegral_mono`, `MeasureTheory.setLIntegral_const`,
  `MeasureTheory.lintegral_indicator`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.count_apply`,
  `MeasureTheory.sigmaFinite_of_locallyFinite` (instance), `MeasureTheory.integral_sum_measure`,
  `MeasureTheory.integral_smul_measure`, `Set.Countable.measurableSet`, `IsOpen.measurableSet`,
  `Set.finite_of_encard_le_coe`, `Filter.eventually_lt_of_limsup_lt`, `ENNReal.div_lt_iff`,
  `ENNReal.mul_le_mul_iff_right` (`a ≠ 0 → a ≠ ∞ → (a * b ≤ a * c ↔ b ≤ c)`), `ENNReal.ofReal_mul`,
  `ENNReal.ofReal_pow`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_ne_top`,
  `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.toReal_le_of_le_ofReal`, `ENNReal.rpow_zero`,
  `Real.tendsto_exp_div_pow_atTop`, `exists_between`, `tsum_subtype_eq_of_support_subset`,
  `MeasureTheory.lintegral_indicator_one`, `smul_smul`.

**Used by:** M19 (`interpolation_sufficiency` in `theoremB`).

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
  implicit in "`n` large enough"; we prove it (Step 5 of §4.6).
- **[NOTEBOOK N17-7] Proof of Theorem 41, `m_k ∈ ℕ` (p. 907).** "Notice that `m_k ∈ ℕ`, since `μ(R_k) ∈ ℕ`" does not
  follow: `m_k = μ̃(R_k)/n = M − #(Λ∩R_k)/n` is an integer only if `n` divides `#(Λ∩R_k)` (coordinator's B17).
  **Fix:** solve the moment problem directly with the integer number of points `N − #(Λ∩R_k)`; no divisibility is
  needed: M06's `lemma15` (signed form) takes any number of points `≥ N₀(m)`.
- **[NOTEBOOK N17-8] Proof of Theorem 41, Lemma 15 for signed measures and avoidance.** Lemma 15 is stated for positive
  measures `μ_p`; `μ̃_k` is signed. Its moment bounds are `|∫(z−c_k)^j dμ̃_k| ≤ |μ̃_k|(ℂ) r_k^j ≤ 2Mn r_k^j` against
  `m_k n ≥ (3ε/2)Mn` points, so the root bound of `OC.exists_multiset_psum` inflates the dilation constant by `O(1/ε)`
  (fine, `ε` is fixed). "It is clear that we can choose the `τ^k_j` … so that `Λ ∪ Σ` is `ρ`-separated" needs an
  avoidance argument (the circles must avoid `Λ`, which has `≤ Mn` points per cell). Both are provided by M06's
  `lemma15` (prescribed atoms `Λ'_k = Λ ∩ R_k`, avoided set `Γ = Λ`).
- **[NOTEBOOK N17-9] Proof of Theorem 41, near/far split.** Only the cell `R_{k₀}` containing `z` is treated as near;
  all `k ≠ k₀` are estimated "using the moment condition". But the points `σ^k_j` lie in the dilated `CR_k`, so nodes
  of neighbouring cells can be arbitrarily close to `z`, where the Taylor expansion of `log|z−ζ|` around the cell does
  not converge. "Near" must be `{k : CR_k ∩ D^{K₀}(z) ≠ ∅}` (boundedly many cells); M06's `balancedCells_nearField`
  does this (near = centre within `L₀ρ(z)`), and the same issue is recorded in the companion OC M08 §0.
- **[NOTEBOOK N17-10] Proof of Theorem 41, (iii) ⇒ multiplier.** (iii) controls `log|f| − (1−ε)φ` only off
  `D^τ(Λ∪Σ)`; that `f` is a multiplier (`|f| ≃ e^{(1−ε)φ} d(z, Z)/ρ(z)` everywhere, Theorem 17(b)) needs an extra
  argument near the zeros. We estimate `log|f| − (1−ε)φ − log(d(z,Z)/ρ(z))` directly, exactly as in Theorem 17 (M06
  `multiplier_of_balancedCells`, the near-field argument of M09 §4.1).
- **[NOTEBOOK N17-11] Simplification.** The auxiliary `g` vanishing exactly on `Λ` (a Weierstrass product, not in
  Mathlib) is unnecessary: `f = gh` satisfies `log|f| = (1−ε)φ − ∫ log|z−ζ| d(μ' − 2πΣ_{Λ∪Σ}δ)/2π` with `μ' = (1−ε)Δφ`,
  which is the multiplier of Theorem 17 for the weight `(1−ε)φ` with node set `Λ ∪ Σ`; it is built directly from the
  balanced cells (M06), whose atoms in cell `k` are `(Λ ∩ R_k) ∪ Σ_k`.
- **[NOTEBOOK N17-12] §7 opening, bookkeeping.** "Taking into account Lemma 38": Lemma 38 gives
  `Int F^p_{(1+ε')(1−ε)φ}`; one takes `ε' = ε/(1−ε)` so that `(1+ε')(1−ε) = 1`, and uses that a subset of an
  interpolating sequence is interpolating (extend the data by `0`). Neither step is written.

## 2. Design decisions

1. **Quasi-squares.** `rhoRect μ z α s` (M04) is the half-open rectangle `[x−sρ, x+sρ) × [y−αsρ, y+αsρ)`
   (`z = x+iy`, `ρ = ρ_μ(z)`), the paper's `R^s_α(z)`; it is `rfl`-equal to `OC.rect (x−sρ) (x+sρ) (y−αsρ) (y+αsρ)`,
   so the cells of M05's exact partition are `rhoRect`s (`Box.toSet_eq_rhoRect`). Lines are `μ`-null
   (`measure_re_eq`, `measure_im_eq`), so open/closed/half-open does not matter for `μ`; it matters for counting
   measures, and Theorem 43 and `encard_inter_rhoRect_le` are proved for the half-open rectangle itself. (The proofs in
   §4 work verbatim for the open rectangle `rhoRectOpen` too, except `rhoRect_subset_rhoBall`, which for the open
   gauge ball with `α ≤ 0`, a strip, would need `0 < α`.)
2. **Ratios** range over `[L⁻¹, L]` with `1 ≤ L`, the convention of M04's `remark4` (the paper's case is `L = e`;
   M05's partitions have ratios in `[L⁻¹, L]` by `IsRatioLE L`).
3. **Theorem 43 is uniform**: `s₀ = s₀(Cd, L, ε, r₀)`, for all `μ` with `IsDoublingMeasure μ Cd` and all `ν`. No
   assumption on `ν`: (17) makes `ν` finite on balls, hence σ-finite, which Tonelli needs. No hypothesis `ε < 1`: for
   `ε ≥ 1`, (17) forces `ν = 0` on large discs and the conclusion is trivial. `hL : 1 ≤ L` is used to call
   `remark4` (for `L < 1` the statement is vacuous or concerns empty rectangles).
4. **Lemma 42** is stated twice: `lemma42_lipschitz` (any positive `η`-Lipschitz `τ`, `η ≤ 1/2`, explicit bounds
   `1−4η ≤ I ≤ 1+16η` in `ℝ≥0∞`) and `lemma42` (the paper's `I_r` with `ρ_{φ_r} = massRadius (ofReal (exp (−r)) • μ)`,
   corrected bound `|I_r − 1| ≤ 16/r` for `r ≥ 2`, N17-1). The integrals are `lintegral`s (no integrability side
   conditions).
5. **Theorem 41** is stated for general doubling weights (its proof uses only §§2–3.3 tools). "Net associated to
   `(1−ε)φ`" is unfolded: `Λ ⊆ Z(g)` for an entire `g` with the properties of `theorem17` for the weight
   `((1−ε)φ, (1−ε)μ)` — zero set `ρ`-separated and `ρ`-dense, and `C⁻¹e^{(1−ε)φ}d(z,Z)/ρ ≤ |g| ≤ Ce^{(1−ε)φ}d(z,Z)/ρ` —
   where **`ρ` is the mass radius of the weight's own Laplacian `ofReal (1−ε) • μ`** (as in `theorem35/36`). The
   paper's `Σ` is `Z(g) ∖ Λ`. The construction is M06 §5.3: cells of a uniform quasi-square partition (`remark3`),
   so that the moment order depends only on `Cd` (rv5 finding 1).
6. **Sufficiency** (`interpolation_sufficiency`) is stated for general doubling weights: `theorem41` and `lemma38_int`
   are general, so the regular class is not needed (rv3 finding 7).
7. `encard_inter_rhoRect_le` packages "the density condition in terms of quasi-squares" (paper, p. 905): from
   `D⁺_μ(Λ) < θ` it gives `#(Λ ∩ R^s_α(z)) ≤ θ μ(R^s_α(z))` for large `s`, **with the same `θ`**.

## 3. Interface: needed from other modules

The resolved list (provider, file, sections of use) is in the header ("Depends on"). Exact statements of the main
cross-module results used, identical to the scaffold:

```lean
-- M04 `Corona.lean`.
theorem remark4 (Cd : ℝ≥0) (L : ℝ) (hL : 1 ≤ L) (ε : ℝ → ℝ)
    (hε : Tendsto (fun r ↦ ε r / r) atTop (𝓝 0)) (η : ℝ) (hη : 0 < η) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (α r : ℝ),
      L⁻¹ ≤ α → α ≤ L → R₀ ≤ r →
        μ (rhoRect μ z α (r + ε r)) ≤ ENNReal.ofReal (1 + η) * μ (rhoRect μ z α r) ∧
          μ (rhoRect μ z α r) ≤ ENNReal.ofReal (1 + η) * μ (rhoRect μ z α (r - ε r))

-- M05 `Partition.lean`: the glue between M05's boxes and the quasi-squares.
theorem Box.toSet_eq_rhoRect {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd) (b : Box) :
    b.toSet = rhoRect μ b.centre (b.height / b.width) (b.width / (2 * massRadius μ b.centre))

-- M05 `Partition.lean`.
theorem remark3 (Cd : ℝ≥0) :
    ∃ L a A : ℝ, 1 ≤ L ∧ 0 < a ∧ 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ s : ℝ, 0 < s → ∃ R : ℕ → Box, IsQuasiSquarePartition μ (ENNReal.ofReal s⁻¹ • μ) s L a A R
theorem massRadius_inv_smul_ge (Cd : ℝ≥0) :
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ t : ℝ, 1 ≤ t →
      ∀ z : ℂ, c * t ^ γ * massRadius μ z ≤ massRadius (ENNReal.ofReal t⁻¹ • μ) z
-- (in `namespace IsQuasiSquarePartition`, `variable {μ ν : Measure ℂ} {s L a A : ℝ} {R : ℕ → Box}`)
theorem IsQuasiSquarePartition.sum_restrict (hP : IsQuasiSquarePartition μ ν s L a A R) :
    Measure.sum (fun k ↦ μ.restrict (R k).toSet) = μ

-- M06 `Discretization.lean`, `CellPotentials.lean`.
theorem lemma15 (Cd : ℝ≥0) (m : ℕ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ A K : ℝ, ∃ B : ℝ, 0 < B ∧ ∀ (δ : ℝ) (N₁ : ℕ), 0 < δ →
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (c : ℕ → ℂ) (α : ℕ → Measure ℂ) (Λ' : ℕ → Finset ℂ) (N : ℕ → ℕ) (Γ : Set ℂ),
        (∀ k l, k ≠ l → δ * max (massRadius μ (c k)) (massRadius μ (c l)) ≤ dist (c k) (c l)) →
        (∀ k, α k (closedBall (c k) (A * massRadius μ (c k)))ᶜ = 0) →
        (∀ k, α k univ = ((N k + (Λ' k).card : ℕ) : ℝ≥0∞)) →
        (∀ k, N₀ ≤ N k ∧ N k ≤ N₁) → (∀ k, ((Λ' k).card : ℝ) ≤ K * N k) →
        (∀ k, ∀ w ∈ Λ' k, dist w (c k) ≤ A * massRadius μ (c k)) → IsRhoSeparatedWith μ δ Γ →
        ∃ Z : ℕ → Finset ℂ, (∀ k, (Z k).card = N k) ∧
          (∀ k, ∀ w ∈ Z k, dist w (c k) ≤ B * massRadius μ (c k)) ∧
          (∀ k, ∀ j < m, ∑ w ∈ Z k, w ^ j = ∫ ζ, ζ ^ j ∂(α k) - ∑ w ∈ Λ' k, w ^ j) ∧
          Pairwise (Function.onFun Disjoint Z) ∧ (∀ k, Disjoint (Z k : Set ℂ) Γ) ∧
          IsRhoSeparatedWith μ c₀ (Γ ∪ ⋃ k, (Z k : Set ℂ))
theorem isBalancedCells_of_partition (Cd : ℝ≥0) (K : ℝ) :
    ∃ E : ℝ, ∀ (μ ν : Measure ℂ), IsDoublingMeasure ν Cd → μ ≤ ENNReal.ofReal K • ν →
      ∀ (s L a A B : ℝ) (R : ℕ → Box), IsQuasiSquarePartition μ ν s L a A R → A ≤ B →
      ∀ (m : ℕ) (Λ : ℕ → Finset ℂ), 1 ≤ m →
        (∀ k, ∀ w ∈ Λ k, dist w (R k).centre ≤ B * massRadius ν (R k).centre) →
        Pairwise (Function.onFun Disjoint Λ) →
        (∀ k, ∀ j < m, ∫ ζ in (R k).toSet, ζ ^ j ∂μ = ∑ w ∈ Λ k, w ^ j) →
        IsBalancedCells ν a B (max s 0) E m (fun k ↦ (R k).centre)
          (fun k ↦ μ.restrict (R k).toSet) 0 Λ

-- M06 `CellPotentials.lean`: the multiplier with the two-sided bound.
theorem multiplier_of_balancedCells (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (A M E c₁ D : ℝ), 0 < c₁ → ∃ C R : ℝ, 0 < C ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (φ : ℂ → ℝ) (ν : Measure ℂ),
      IsSubharmonicWeight univ φ ν → ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ),
      IsBalancedCells μ δ A M E m c α β Λ →
      (∀ z, ∃ k, dist z (c k) ≤ D * massRadius μ (c k)) → (∀ k, (Λ k).Nonempty) →
      IsRhoSeparatedWith μ c₁ (atomSet Λ) →
      (∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        ∫ ζ, χ ζ ∂ν = 2 * Real.pi * ∑' k, (∫ ζ, χ ζ ∂(α k) - ∫ ζ, χ ζ ∂(β k))) →
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ {w | g w = 0} = atomSet Λ ∧
        (∀ z, ∃ w ∈ atomSet Λ, dist z w ≤ R * massRadius μ z) ∧
        ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z (atomSet Λ) / massRadius μ z)) ≤ ‖g z‖ ∧
          ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z (atomSet Λ) / massRadius μ z))

-- M08 `Transfer.lean`.
theorem upperDensity_smul {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {c : ℝ}
    (hc : 0 < c) (Λ : Set ℂ) :
    upperDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * upperDensity μ Λ
theorem isRhoSeparatedWith_of_massRadius_le {μ ν : Measure ℂ} {C δ : ℝ} (hC : 0 < C)
    (h : ∀ z, massRadius ν z ≤ C * massRadius μ z) {Λ : Set ℂ} (hΛ : IsRhoSeparatedWith μ δ Λ) :
    IsRhoSeparatedWith ν (δ / C) Λ

-- M14 `Nets.lean`: Lemma 38, interpolation part, for a multiplier given by its unbundled `theorem17`
-- properties (the conjuncts of `theorem41`).
theorem lemma38_int {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    {R C : ℝ} (hg : Differentiable ℂ g) (hC : 0 < C) (hsep : IsRhoSeparated μ {w | g w = 0})
    (hdense : ∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z)
    (hbd : ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖ ∧
      ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)))
    {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsInterpolating (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p {w | g w = 0}
```

## 4. Detailed proofs

Notation: `ρ = ρ_μ = massRadius μ`, `D^r(z) = rhoBall μ z r = D(z, rρ(z))`, `R^s_α(z) = rhoRect μ z α s`
(half-open), `x = Re`, `y = Im`. `ρ ≥ 0` always (an `sInf` of positive reals, or `sInf ∅ = 0`), and `ρ > 0` for
doubling `μ` (`massRadius_pos`). Constants from M02 for a fixed `Cd`:
- `measure_rhoBall_bounds`: `γ ∈ (0,1]`, `A₁ > 0`; for `s ≥ 1`, `A₁⁻¹s^γ ≤ μ(D^s(z)) ≤ A₁s^{1/γ}`;
- `massRadius_comparison`: `A₂ ≥ 1`, `δ₂ ∈ (0,1)`: `ρ(ζ) ≤ A₂ρ(z)(1 + qdist μ z ζ)^{1−δ₂}`.

### 4.1 `rhoBall_subset_rhoRect`, `rhoRect_subset_rhoBall`

*Inner disc* (`1 ≤ L`, `L⁻¹ ≤ α`). Let `w ∈ ball z (L⁻¹sρ)` and `d = |w − z| < L⁻¹sρ`. Since `d ≥ 0` and `L⁻¹ > 0`,
`sρ > 0`. Then `|x(w) − x(z)| ≤ d < L⁻¹sρ ≤ sρ` (`L⁻¹ ≤ 1`) and `|y(w) − y(z)| ≤ d < L⁻¹sρ ≤ αsρ` (`L⁻¹ ≤ α`,
`sρ > 0`): `w` lies in the open, hence in the half-open, rectangle. (`hL` is needed: for `0 < L < 1` the disc of
radius `L⁻¹sρ` sticks out of the rectangle of half-width `sρ`.)

*Outer disc* (`1 ≤ L`, `α ≤ L`). Let `w ∈ R^s_α(z)`. The `x`-interval `[x−sρ, x+sρ)` and the `y`-interval
`[y−αsρ, y+αsρ)` are nonempty, so `sρ > 0` and `α > 0`; `|x(w)−x(z)| ≤ sρ`, `|y(w)−y(z)| ≤ αsρ ≤ Lsρ`. Hence
`|w − z| ≤ sρ√(1 + L²) < 2Lsρ`, because `1 + L² < 4L² ⇔ 3L² > 1`. So `w ∈ ball z ((2Ls)ρ)`. (For the open
gauge-ball rectangle `rhoRectOpen` and `α ≤ 0` the rectangle is a strip and this fails; see §2.1.)

Consequences used below (with `1 ≤ L`, `α ∈ [L⁻¹, L]`, `s > 0`): `D^{s/L}(z) ⊆ R^s_α(z) ⊆ D^{2Ls}(z)`;
`R^s_α(z) ⊆ R^{s'}_α(z)` for `s ≤ s'`, `α > 0`; `R^s_α(z)` is measurable (preimage of `Ico × Ico` under
`(re, im)`) and has `μ(R^s_α(z)) ≥ μ(D^{s/L}(z)) > 0`.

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

Fix `Cd`, `L ≥ 1`, `ε > 0`, `r₀`; put `a := L⁻¹ ∈ (0, 1]`, so the admissible ratios are `α ∈ [a, a⁻¹]`.

*Degenerate case `ε ≥ 1`.* `ofReal(1−ε) = 0` and (17) gives `ν(D^r(z)) = 0` for `r ≥ r₀`. For `s > 0`:
`R^s_α(z) ⊆ D^{2Ls}(z) ⊆ D^{max(2Ls, r₀)}(z)` (4.1), so `ν(R^s_α(z)) = 0`. Take `s₀ = 1`.

*Main case `0 < ε < 1`.* Constants, in the order they are fixed:
1. `A₂, δ₂` (`massRadius_comparison`).
2. `r := max(2, 200/ε, r₁)` with `r₁` from `eq16 Cd r₀` (so `r₀ r ρ(z) ≤ ρ_r(z)` for all `z`). Put `η := 1/r`; then
   `η ≤ 1/2` and `η ≤ ε/200`.
3. `B_r ≥ 1` from `massRadius_smul_comparison Cd (e^{−r})`: `ρ_r ≤ B_r ρ`.
4. `T(t) := (B_r A₂/r)(1 + 2t/a)^{1−δ₂}` (`t ≥ 0`), `E₁(s) := 2a⁻¹T(2s)`, `E(s) := 2E₁(s) ≥ 0`. Since `δ₂ > 0`,
   `E(s)/s → 0` (`T(2s) ≤ C s^{1−δ₂}` for `s ≥ 1`).
5. `κ := ε/8`; `s₁` from M04's `remark4 Cd L hL E _ κ _` (first conjunct).
6. `s₂ ≥ 1` with `E₁(s) ≤ s` for `s ≥ s₂` (from `E₁(s)/s → 0`).
7. `s₀ := max(1, s₁, s₂)`; it depends on `Cd, L, ε, r₀` only.

Now fix `μ` (doubling, `Cd`), `ν` with (17), `s ≥ s₀`, `α ∈ [a, a⁻¹]`, `z₀`; write `ρ₀ = ρ(z₀)`,
`R(t) := R^t_α(z₀)`, `R̂ := R(s + E₁(s))`.

*Step 1 (the radius function).* `τ(z) := ρ_r(z)/r` is positive and `η`-Lipschitz (as in 4.2). Let `t(z) := τ(z)/ρ(z)`;
by step 2 of the constants, `t(z) ≥ r₀`, and `ball z τ(z) = D^{t(z)}(z)`. Hence by (17):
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

*Step 5 (Remark 4).* `s ≥ s₁` and `α ∈ [L⁻¹, L]` give `μ(R(s + E(s))) ≤ ofReal(1 + ε/8) μ(R(s))` (M04 `remark4`).

*Step 6 (numerics).* For `0 < ε < 1`, `0 ≤ η ≤ ε/200`:
`(1−ε)(1+16η)(1+ε/8) ≤ (1 − 7ε/8)(1 + 16η) ≤ 1 − 7ε/8 + 16η ≤ 1 − 0.795ε`
(using `(1−ε)(1+ε/8) = 1 − 7ε/8 − ε²/8`), and `(1−ε/2)(1−4η) ≥ 1 − ε/2 − 4η ≥ 1 − 0.52ε`. Hence
`ofReal(1−4η) ν(R(s)) ≤ ofReal(1−4η) ofReal(1−ε/2) μ(R(s))`, and cancelling `ofReal(1−4η) ∈ (0, ∞)`
(`ENNReal.mul_le_mul_iff_right`) gives `ν(R^s_α(z₀)) ≤ ofReal(1 − ε/2) μ(R^s_α(z₀))`. ∎

### 4.5 `encard_inter_rhoRect_le`

Let `d := upperDensity μ Λ < θ`.

*Case `θ = ∞`.* `s₀ := 1`. For `s ≥ 1` and `α ≥ L⁻¹ > 0` the rectangle contains `D^{s/L}(z)` (4.1), so `μ(R) > 0`
(`measure_ball_pos`) and the right side is `∞`.

*Case `θ < ∞`.* Choose `θ₁` with `d < θ₁ < θ` (`exists_between`); `0 < θ₁ < ∞`, `0 < θ`.
1. By `Filter.eventually_lt_of_limsup_lt` there is `r₀ ≥ 1` with `⨆_z densityQuot μ Λ r z < θ₁` for `r ≥ r₀`. For such
   `r` and every `z`, `μ(D^r(z)) ∈ (0, ∞)`, so `ENNReal.div_lt_iff` gives `#(Λ ∩ D̄^r(z)) < θ₁ μ(D^r(z))`. In particular
   `Λ` meets every disc in a finite set, so `Λ = ⋃_n (Λ ∩ D̄^{r₀+n}(0))` is countable and measurable
   (`Set.Countable.measurableSet`).
2. `ν := θ⁻¹ • Measure.count.restrict Λ`. For measurable `B`, `ν(B) = θ⁻¹ #(B ∩ Λ)` (`Measure.restrict_apply`,
   `Measure.count_apply`). Put `ε := 1 − (θ₁/θ).toReal ∈ (0, 1)`. For `r ≥ r₀`:
   `ν(D^r(z)) ≤ θ⁻¹ #(Λ ∩ D̄^r(z)) ≤ θ⁻¹θ₁ μ(D^r(z)) = ofReal(1−ε) μ(D^r(z))`, i.e. (17).
3. `theorem43 Cd L hL hε r₀` (`hε : 0 < ε`) gives `s₀`; for `s ≥ s₀`, `α ∈ [L⁻¹, L]`, `R := R^s_α(z)` (measurable):
   `θ⁻¹ #(Λ ∩ R) = ν(R) ≤ ofReal(1 − ε/2) μ(R) ≤ μ(R)`, and multiplying by `θ ∈ (0,∞)`:
   `#(Λ ∩ R) ≤ θ μ(R)`. ∎

### 4.6 Theorem 41

Let `(φ, μ)` be a doubling weight, `hμ : IsDoublingMeasure μ Cd` (`IsDoublingWeight.exists_isDoublingMeasure`),
`Λ` `ρ_μ`-separated (`δ_Λ > 0` from `isRhoSeparated_iff`), `d := upperDensity μ Λ < criticalDensity = ofReal(1/2π)`.
Then `d < ∞`; put `c := 2π d.toReal ∈ [0, 1)`, so `d = ofReal(c/2π)`.

*Step 1 (the parameters `ε`, `θ`).* `ε := (1 − c)/3 ∈ (0, 1/3]`, so `1 − ε = (2 + c)/3` and
`c/(1−ε) = 3c/(2+c) < 1`. `θ := (1 + c/(1−ε))/2 ∈ [1/2, 1)`; `c/(1−ε) < θ`.

*Step 2 (the three measures).* All are positive multiples `ofReal t • μ` (`t > 0`) of `μ`, hence doubling with `Cd`
(`IsDoublingMeasure.smul`, side conditions `ofReal t ≠ 0` by `ENNReal.ofReal_pos`, `ofReal t ≠ ∞` by
`ENNReal.ofReal_ne_top`):
- `μ₁ := ofReal(1−ε) • μ`, the Laplacian of `φ₁ := (1−ε)φ`; `(φ₁, μ₁)` is a doubling weight
  (`IsDoublingWeight.const_mul`); `ρ₁ := massRadius μ₁` is the radius of the conclusion of `theorem41`;
- `μ_p := ofReal((1−ε)/(2π)) • μ`, the measure that is partitioned (mass `1` per atom, the paper's
  "`μ = (1−ε)Δφ/2π`"); `μ₁ = ofReal(2π) • μ_p` (`smul_smul`, `ENNReal.ofReal_mul`);
- `ν := ofReal(N⁻¹) • μ_p` for the integer `N` of Step 3, the scale of the partition (`remark3`).
By `upperDensity_smul hμ h₁ Λ` (`h₁ : 0 < (1−ε)/(2π)`): `upperDensity μ_p Λ = ofReal(2π/(1−ε)) · ofReal(c/2π) =
ofReal(c/(1−ε)) < ofReal θ` (`ENNReal.ofReal_inv_of_pos`, `ENNReal.ofReal_mul`).

*Step 3 (constants, in this order).*
1. `(L, a, A) := remark3 Cd` (`1 ≤ L`, `0 < a`, `0 < A`; depend on `Cd` only).
2. `s₀ := encard_inter_rhoRect_le (hμ.smul …) (D⁺_{μ_p}(Λ) < ofReal θ) hL` (for `μ_p`, level `θ`, ratio bound `L`).
3. `m := max(m₀, 1)` with `m₀` from `multiplier_of_balancedCells Cd a ha` (so `m = m(Cd)`: the separation of the
   cell centres of a `remark3` partition is `a(Cd)`, whatever the mass).
4. `N₀ ≥ 1` from `lemma15 Cd m`.
5. `B > 0` from `lemma15`'s `∀ A K, ∃ B` with the support radius `A` (Step 3.1) and `K := θ/(1−θ)`.
6. `(c₁, γ₁) := massRadius_inv_smul_ge Cd`. Choose `N ∈ ℕ` with `N ≥ 1`, `(1−θ)N ≥ N₀` and `a c₁ N^{γ₁} ≥ s₀`.
7. `A_N ≥ 1` from `massRadius_smul_comparison Cd ((1−ε)/(2πN))`: `ρ_ν ≤ A_N ρ_μ` (and `≥ A_N⁻¹ρ_μ`), since
   `ν = ofReal((1−ε)/(2πN)) • μ`; `δ := min(a, δ_Λ/A_N) > 0`; `N₁ := N`; `c₀ > 0` from `lemma15` at `(δ, N₁)`.
8. `E` from `isBalancedCells_of_partition Cd N` (`K := N`); `B' := max(A, B)`.
9. `C, R` from `multiplier_of_balancedCells` (at `m`) with `A := B'`, `M := max N 0` (`= N`), `E`, `c₁ := c₀`,
   `D := A`.
10. `A'_N ≥ 1` from `massRadius_smul_comparison Cd (1/(2πN))`: `A'_N⁻¹ρ₁ ≤ ρ_ν ≤ A'_Nρ₁`, since
    `ν = ofReal(1/(2πN)) • μ₁`.

All constants may depend on `N`, `φ`, `Λ`; only `m` must not depend on `N`, and it does not.

*Step 4 (the partition).* `remark3` for `μ_p` and `s := N` gives `R : ℕ → Box` with
`hP : IsQuasiSquarePartition μ_p ν N L a A R` (`ν = ofReal(N⁻¹) • μ_p`): the boxes are pairwise disjoint, cover `ℂ`,
`μ_p(R_k) = ofReal N = N`, `IsRatioLE L (R k)`, and with `c_k := (R k).centre`:
`ball c_k (aρ_ν(c_k)) ⊆ R_k ⊆ closedBall c_k (Aρ_ν(c_k))`; the centres are `a`-separated at the scale `ρ_ν`
(`hP.separated`).

*Step 5 (every cell is a large quasi-square).* Let `w_k, h_k` be the sides of `R_k`; `w_k, h_k > 0` and
`α_k := h_k/w_k ∈ [L⁻¹, L]` (`hP.ratio k : IsRatioLE L (R k)`: `w_k ≤ Lh_k`, `h_k ≤ Lw_k`;
`Box.IsRatioLE.height_div_width_mem`). By `Box.toSet_eq_rhoRect` for `μ_p`:
`R_k = rhoRect μ_p c_k α_k t_k` with `t_k := w_k/(2ρ_{μ_p}(c_k))`. Since `ball c_k (aρ_ν(c_k)) ⊆ R_k`, the half-width
satisfies `w_k/2 ≥ aρ_ν(c_k)` (otherwise the point `c_k + w_k/2`, of real part `x₂`, would lie in the ball but not in
`[x₁, x₂) × [y₁, y₂)`). With `massRadius_inv_smul_ge` (`t := N ≥ 1`): `ρ_ν(c_k) ≥ c₁N^{γ₁}ρ_{μ_p}(c_k)`, so
`t_k ≥ aρ_ν(c_k)/ρ_{μ_p}(c_k) ≥ a c₁ N^{γ₁} ≥ s₀`.

*Step 6 (count per cell).* By Step 3.2 and Step 5: `#(Λ ∩ R_k) ≤ ofReal θ · μ_p(R_k) = ofReal(θN)`. Hence
`Λ ∩ R_k` is finite (`Set.finite_of_encard_le_coe`); `Λ'_k := (Λ ∩ R_k).toFinset`, `#Λ'_k ≤ θN ≤ N`;
`N_k := N − #Λ'_k ∈ ℕ` with `N_k ≥ (1−θ)N ≥ N₀` and `N_k ≤ N = N₁`, and `#Λ'_k ≤ θN = K(1−θ)N ≤ K N_k`.

*Step 7 (nodes, `lemma15`).* Apply `lemma15` (the constants of Step 3.4–3.7) with reference measure `ν`, centres
`c_k`, `α_k := μ_p.restrict R_k`, prescribed atoms `Λ'_k`, numbers `N_k`, and `Γ := Λ`:
- centres `δ`-separated at `ρ_ν`: `a`-separated and `δ ≤ a` (`hP.separated`);
- `α_k` carried by `closedBall c_k (Aρ_ν(c_k))`: `R_k ⊆` that disc (`hP.subset_closedBall`, `Measure.restrict_apply`);
- `α_k(ℂ) = μ_p(R_k) = N = N_k + #Λ'_k` (`hP.measure_eq`, `ENNReal.ofReal_natCast`);
- `N₀ ≤ N_k ≤ N₁`, `#Λ'_k ≤ K N_k` (Step 6); `Λ'_k ⊆ R_k ⊆ closedBall c_k (Aρ_ν(c_k))`;
- `Λ` is `δ`-separated at `ρ_ν`: `δ_Λ`-separated at `ρ_μ` and `ρ_ν ≤ A_Nρ_μ`, so `δ_Λ/A_N`-separated at `ρ_ν`
  (`isRhoSeparatedWith_of_massRadius_le`), and `δ ≤ δ_Λ/A_N` (`IsRhoSeparatedWith.mono`).
It gives `Z_k` (`#Z_k = N_k ≥ 1`) in `closedBall c_k (Bρ_ν(c_k))`, with `Σ_{Z_k} w^j = ∫_{R_k} ζ^j dμ_p − Σ_{Λ'_k} w^j`
(`j < m`), the `Z_k` pairwise disjoint and disjoint from `Λ`, and `Λ ∪ ⋃_k Z_k` `c₀`-separated at `ρ_ν`.

*Step 8 (balanced cells).* Atoms `Λ_k := Λ'_k ∪ Z_k` (a disjoint union, `Z_k ∩ Λ = ∅`). They are pairwise disjoint
(`Λ'_k ⊆ R_k` disjoint cells, `Z` pairwise disjoint, `Z_k ∩ Λ'_l ⊆ Z_k ∩ Λ = ∅`), lie in
`closedBall c_k (B'ρ_ν(c_k))`, and `∫_{R_k} ζ^j dμ_p = Σ_{Λ_k} w^j` for `j < m`. `μ_p ≤ ofReal N • ν` (equality:
`ofReal N • ofReal N⁻¹ • μ_p = μ_p`). `isBalancedCells_of_partition` (with `μ := μ_p`, `ν`, `s := N`, `B := B'`,
`A ≤ B'`, `1 ≤ m`) gives `IsBalancedCells ν a B' (max N 0) E m c (fun k ↦ μ_p.restrict R_k) 0 Λ_·`. Moreover
`atomSet Λ_· = (⋃_k Λ'_k) ∪ ⋃_k Z_k = Λ ∪ Σ` with `Σ := ⋃_k Z_k` (the `R_k` cover `ℂ`).

*Step 9 (the multiplier).* `multiplier_of_balancedCells` (constants of Step 3.9) with reference measure `ν`
(doubling `Cd`), the weight `(φ₁, μ₁)` (`IsSubharmonicWeight univ φ₁ μ₁` from `IsDoublingWeight.const_mul`):
- density of the centres with `D := A`: every `z` lies in some `R_k ⊆ closedBall c_k (Aρ_ν(c_k))`;
- `Λ_k ⊇ Z_k ≠ ∅`;
- `atomSet Λ_· = Λ ∪ Σ` is `c₀`-separated at `ρ_ν` (Step 7);
- the Laplacian identity: for a test function `χ`, `∫χ dμ₁ = 2π ∫χ dμ_p` (`integral_smul_measure`,
  `(ofReal 2π).toReal = 2π`) and `∫χ dμ_p = Σ'_k ∫_{R_k} χ dμ_p` (`hP.sum_restrict`, `integral_sum_measure`; `χ` is
  continuous with compact support and `μ_p` is locally finite), so
  `∫χ dμ₁ = 2π Σ'_k (∫χ d(μ_p|R_k) − ∫χ d0)`.
It gives `g` entire with `Z(g) = Λ ∪ Σ`, `∀ z ∃ w ∈ Z(g), |z − w| ≤ Rρ_ν(z)`, and
`C⁻¹e^{φ₁(z)} d(z, Z(g))/ρ_ν(z) ≤ |g(z)| ≤ Ce^{φ₁(z)} d(z, Z(g))/ρ_ν(z)`.

*Step 10 (back to `ρ₁`).* With `A'_N⁻¹ρ₁ ≤ ρ_ν ≤ A'_Nρ₁` (Step 3.10):
- `Λ ⊆ Z(g)`;
- `Z(g)` is `c₀`-separated at `ρ_ν`, hence `c₀/A'_N`-separated at `ρ₁` (`isRhoSeparatedWith_of_massRadius_le` with
  `ρ₁ ≤ A'_Nρ_ν`), so `IsRhoSeparated μ₁ Z(g)` (`isRhoSeparated_iff`);
- density: `|z − w| ≤ Rρ_ν(z) ≤ RA'_Nρ₁(z)`; take `R' := RA'_N`;
- bounds: `d/ρ_ν ∈ [A'_N⁻¹ d/ρ₁, A'_N d/ρ₁]`, so `(CA'_N)⁻¹e^{(1−ε)φ}d/ρ₁ ≤ |g| ≤ CA'_N e^{(1−ε)φ}d/ρ₁`; take
  `C' := CA'_N > 0`.
With `0 < ε < 1`, all conjuncts of `theorem41` hold. ∎

(How this realises the paper's construction: the paper's `ν_k` is `μ_p|R_k − Σ_{Λ_k}δ`, whose moments of order `< m`
vanish by Step 7, and `log|g| = (1−ε)φ − Σ_k ∫ log|z−ζ| dν_k`; the paper's `g·h` is our `g` (N17-11), its `Σ` is ours,
and its `m_k n` is our `N_k`, an arbitrary integer `≥ N₀(m)` (N17-7).)

### 4.7 `IsInterpolating.mono`

Let `Λ ⊆ Λ'`, `Λ'` interpolating, and `v` with `seqNorm φ p Λ v < ∞`. Put `v' := Λ.indicator v` (i.e. `v` on `Λ`, `0`
elsewhere). Then `seqNorm φ p Λ' v' < ∞`:
- `p = ∞`: `⨆_{a∈Λ'} ofReal(|v'(a)|e^{−φ(a)}) = ⨆_{a∈Λ} ofReal(|v(a)|e^{−φ(a)})` (terms off `Λ` are `ofReal 0 = 0`);
- `p ≠ ∞`, `q := p.toReal > 0`: the terms of `Λ' ∖ Λ` are `0^q = 0`, so the `tsum` over `Λ'` equals the one over `Λ`
  (`tsum_subtype_eq_of_support_subset`), and the norms agree;
- `p = 0` (`q = 0`): `seqNorm φ 0 Λ' v' = (…)^{1/0} = (…)^0 = 1 < ∞` (`ENNReal.rpow_zero`).
`Λ'` gives `f ∈ F^p_φ` with `f = v'` on `Λ'`, hence `f = v` on `Λ`. ∎

### 4.8 `interpolation_sufficiency` (general doubling weights)

`theorem41 hφ hsep hD` gives `ε ∈ (0,1)`, `g`, `R`, `C` with `Λ ⊆ Z := Z(g)` and the multiplier properties for
`(φ₁, μ₁) = ((1−ε)φ, ofReal(1−ε)•μ)`. Put `ε' := ε/(1−ε) > 0`. `lemma38_int` (weight `(φ₁, μ₁)`, doubling by
`IsDoublingWeight.const_mul`; the conjuncts of `theorem41` are its hypotheses `hg`, `hC`, `hsep`, `hdense`, `hbd`, with
`Real.exp ((fun z ↦ (1 − ε) * φ z) z)` reducing to `Real.exp ((1 − ε) * φ z)`; `ε'`, `p`) gives
`IsInterpolating (fun z ↦ (1+ε') * ((1−ε) * φ z)) (ofReal(1+ε') • ofReal(1−ε) • μ) p Z`. Since
`(1+ε')(1−ε) = 1 − ε + ε = 1`: the weight is `φ` (`funext`, `ring`), and
`ofReal(1+ε') • ofReal(1−ε) • μ = ofReal((1+ε')(1−ε)) • μ = μ` (`smul_smul`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_one`,
`one_smul`). So `Z ∈ Int F^p_φ` and `IsInterpolating.mono` gives `Λ ∈ Int F^p_φ`. ∎

## 5. Lean statements (verbatim copy of `MarcoMassanedaOrtega/InterpolationSufficiency.lean`, proofs omitted)

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Discretization
import MarcoMassanedaOrtega.Transfer
import MarcoMassanedaOrtega.Nets

/-!
# M17 — Sufficient conditions for interpolation (paper, §7, pp. 905–908)

Blueprint: `blueprint/M17_InterpolationSufficiency.md`.

* Lemma 42 (`lemma42_lipschitz`, `lemma42`), proved by a sandwich argument instead of the paper's
  change of variables (which needs `ρ` differentiable; `ρ` is only Lipschitz).
* (16) (`eq16`): `ρ_{e^{-r}μ}/(r ρ_μ) → ∞` uniformly, directly from Remark 1, (4).
* Theorem 43 (`theorem43`): densities in discs control densities in the quasi-squares
  `R^s_α(z) = rhoRect μ z α s` of M04 (ratios `α ∈ [L⁻¹, L]`); `encard_inter_rhoRect_le` is the
  form used for Theorem 41 (applied to the `Box` cells of M05's partition).
* Theorem 41 (`theorem41`): `Λ` extends to the zero set of a multiplier for `(1-ε)φ`.  The
  conclusion lists the multiplier properties of `theorem17` for the weight `((1-ε)φ, (1-ε)μ)`.
  The proof follows M06 §5.3 (uniform partition `remark3`, `lemma15`, balanced cells).
* `interpolation_sufficiency`: the sufficiency part of Theorem B, for general doubling weights.

The rectangles `rhoRect μ z α s` are the half-open quasi-squares
`[x - sρ, x + sρ) × [y - αsρ, y + αsρ)` (`z = x + iy`, `ρ = ρ(z)`) of M04.

All statements are proved here (deviations from the blueprint proofs: blueprint §6.1).
`theorem41` and `interpolation_sufficiency` use M06 (`lemma15`, `isBalancedCells_of_partition`,
`multiplier_of_balancedCells`) and M14 (`lemma38_int`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Quasi-squares: elementary geometry -/

/-- A quasi-square of ratio `α ≥ L⁻¹` (`L ≥ 1`) contains the disc `D^{s/L}(z)`. -/
theorem rhoBall_subset_rhoRect {μ : Measure ℂ} {z : ℂ} {L α s : ℝ} (hL : 1 ≤ L) (hα : L⁻¹ ≤ α) :
    rhoBall μ z (L⁻¹ * s) ⊆ rhoRect μ z α s := by
  …

/-- A quasi-square of ratio `α ≤ L` (`L ≥ 1`) is contained in the disc `D^{2Ls}(z)`.  (For the
half-open `rhoRect` no lower bound on `α` is needed: for `α ≤ 0` the rectangle is empty.) -/
theorem rhoRect_subset_rhoBall {μ : Measure ℂ} {z : ℂ} {L α s : ℝ} (hL : 1 ≤ L) (hα : α ≤ L) :
    rhoRect μ z α s ⊆ rhoBall μ z (2 * L * s) := by
  …

/-! ## Lemma 42 -/

/-- **Lemma 42, geometry (inner disc).**  If `τ` is `η`-Lipschitz, the region
`Ω(ζ) = {z : |z - ζ| < τ(z)}` contains `D(ζ, τ(ζ)/(1+η))`. -/
theorem ball_subset_setOf_dist_lt {τ : ℂ → ℝ} {η : ℝ}
    (hlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (hη : 0 ≤ η) (ζ : ℂ) :
    ball ζ (τ ζ / (1 + η)) ⊆ {z | dist z ζ < τ z} := by
  …

/-- **Lemma 42, geometry (outer disc).**  If `τ` is `η`-Lipschitz with `η < 1`, then
`Ω(ζ) ⊆ D(ζ, τ(ζ)/(1-η))`. -/
theorem setOf_dist_lt_subset_ball {τ : ℂ → ℝ} {η : ℝ}
    (hlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (hη1 : η < 1) (ζ : ℂ) :
    {z | dist z ζ < τ z} ⊆ ball ζ (τ ζ / (1 - η)) := by
  …

/-- **Lemma 42, geometry (values of `τ`).**  On `Ω(ζ)`,
`τ(ζ)/(1+η) ≤ τ(z) ≤ τ(ζ)/(1-η)`. -/
theorem le_and_le_of_dist_lt {τ : ℂ → ℝ} {η : ℝ}
    (hlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (hη : 0 ≤ η) (hη1 : η < 1) {z ζ : ℂ}
    (hz : dist z ζ < τ z) : τ ζ / (1 + η) ≤ τ z ∧ τ z ≤ τ ζ / (1 - η) := by
  …

/-- **Lemma 42, abstract form** (no change of variables).  For a positive `η`-Lipschitz `τ` with
`η ≤ 1/2`, `I(ζ) = ∫_{|z-ζ|<τ(z)} dm(z)/(π τ(z)²)` satisfies `1 - 4η ≤ I(ζ) ≤ 1 + 16η`. -/
theorem lemma42_lipschitz {τ : ℂ → ℝ} {η : ℝ} (hη : 0 ≤ η) (hη2 : η ≤ 1 / 2)
    (hτ : ∀ z, 0 < τ z) (hlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (ζ : ℂ) :
    ENNReal.ofReal (1 - 4 * η) ≤
        ∫⁻ z in {z | dist z ζ < τ z}, ENNReal.ofReal ((Real.pi * τ z ^ 2)⁻¹) ∧
      ∫⁻ z in {z | dist z ζ < τ z}, ENNReal.ofReal ((Real.pi * τ z ^ 2)⁻¹) ≤
        ENNReal.ofReal (1 + 16 * η) := by
  …

/-- **Lemma 42** (p. 905), corrected (NOTEBOOK: the printed bound `< 1/r` is not what the printed
argument gives; any `o(1)` suffices).  With `φ_r = e^{-r}φ`, i.e. `ρ_r = ρ_{e^{-r}μ}`,
`I_r(ζ) = ∫_{|z-ζ| < ρ_r(z)/r} r² dm(z) / (π ρ_r(z)²)` satisfies `|I_r(ζ) - 1| ≤ 16/r`
for `r ≥ 2`. -/
theorem lemma42 {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {r : ℝ} (hr : 2 ≤ r)
    (ζ : ℂ) :
    |(∫⁻ z in {z | dist z ζ < massRadius (ENNReal.ofReal (Real.exp (-r)) • μ) z / r},
        ENNReal.ofReal
          (r ^ 2 / (Real.pi * massRadius (ENNReal.ofReal (Real.exp (-r)) • μ) z ^ 2))).toReal - 1|
      ≤ 16 / r := by
  …

/-- **(16)** (p. 905): `lim_{r→∞} ρ_{φ_r}(z)/(r ρ_φ(z)) = ∞` uniformly in `z`, with
`ρ_{φ_r} = ρ_{e^{-r}μ}`; uniform also in the measure (constants depend only on `Cd`). -/
theorem eq16 (Cd : ℝ≥0) (T : ℝ) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ r : ℝ, r₁ ≤ r → ∀ z : ℂ,
      T * r * massRadius μ z ≤ massRadius (ENNReal.ofReal (Real.exp (-r)) • μ) z := by
  …

/-! ## Theorem 43 -/

/-- Monotonicity of the quasi-squares in the size. -/
private theorem rhoRect_mono_size {μ : Measure ℂ} {z : ℂ} {α t t' : ℝ} (hα : 0 ≤ α)
    (h : t ≤ t') : rhoRect μ z α t ⊆ rhoRect μ z α t' := by
  …

/-- A point at distance `< L⁻¹ e ρ(z)` from the quasi-square `R^t_α(z)` (`α ≥ L⁻¹`, `L ≥ 1`)
lies in `R^{t+e}_α(z)`. -/
private theorem mem_rhoRect_add_of_dist_lt {μ : Measure ℂ} {z w w' : ℂ} {L α t e : ℝ}
    (hL : 1 ≤ L) (hα : L⁻¹ ≤ α) (hw : w ∈ rhoRect μ z α t)
    (hd : dist w' w < L⁻¹ * (e * massRadius μ z)) : w' ∈ rhoRect μ z α (t + e) := by
  …

/-- The error function `E(s) = 2 E₁(s)` of Theorem 43 is sublinear. -/
private lemma theorem43_E_tendsto {L K δ₂ : ℝ} (hL : 1 ≤ L) (hK : 0 ≤ K) (hδ₂ : 0 < δ₂)
    (hδ₂1 : δ₂ ≤ 1) :
    Tendsto (fun s : ℝ ↦ 2 * (2 * L * K * (1 + 4 * L * s) ^ (1 - δ₂)) / s) atTop (𝓝 0) := by
  …

/-- Step 1 of Theorem 43: the radius function `τ = ρ_{e^{-r}μ} / r` is `1/r`-Lipschitz, and (17)
gives `ν(D(z, τ(z))) ≤ (1 - ε) μ(D(z, τ(z)))` (★). -/
private lemma theorem43_tau {Cd : ℝ≥0} {μ ν : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    {ε r r₀ : ℝ} (hr0 : 0 < r)
    (h16 : ∀ z, r₀ * r * massRadius μ z ≤ massRadius (ENNReal.ofReal (Real.exp (-r)) • μ) z)
    (h17 : ∀ r' : ℝ, r₀ ≤ r' → ∀ z : ℂ,
      ν (rhoBall μ z r') ≤ ENNReal.ofReal (1 - ε) * μ (rhoBall μ z r')) :
    ∃ τ : ℂ → ℝ, (∀ z, τ z = massRadius (ENNReal.ofReal (Real.exp (-r)) • μ) z / r) ∧
      (∀ z, 0 < τ z) ∧ (∀ z ζ, |τ z - τ ζ| ≤ 1 / r * dist z ζ) ∧ Continuous τ ∧
      ∀ z, ν (ball z (τ z)) ≤ ENNReal.ofReal (1 - ε) * μ (ball z (τ z)) := by
  …

/-- Steps 2–3 of Theorem 43 (inclusions): if `τ ≤ L⁻¹ (e/2) ρ(z₀)` on `R^{2s}_α(z₀)`, then the
discs `D(ζ, τ)` through points of `R^s` stay in `R^{s+e}`, and those through points of `R^{s+e}`
stay in `R^{s+2e}`. -/
private lemma theorem43_incl {μ : Measure ℂ} {z₀ : ℂ} {L α s e η : ℝ} {τ : ℂ → ℝ} (hL : 1 ≤ L)
    (hα1 : L⁻¹ ≤ α) (hα0 : 0 < α) (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) (hτpos : ∀ z, 0 < τ z)
    (hτlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (hs0 : 0 < s) (hes : e ≤ s)
    (hT : ∀ ζ ∈ rhoRect μ z₀ α (2 * s), τ ζ ≤ L⁻¹ * (e / 2 * massRadius μ z₀)) :
    (∀ ζ ∈ rhoRect μ z₀ α s, {z | dist z ζ < τ z} ⊆ rhoRect μ z₀ α (s + e)) ∧
      ∀ z ζ, z ∈ rhoRect μ z₀ α (s + e) → dist z ζ < τ z →
        ζ ∈ rhoRect μ z₀ α (s + 2 * e) := by
  …

/-- The weight `(π τ²)⁻¹` of the Fubini argument in Theorem 43. -/
private noncomputable def t43w (τ : ℂ → ℝ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.pi * τ z ^ 2)⁻¹)

/-- The set `{(z, ζ) : |z - ζ| < τ(z)}`. -/
private def t43U (τ : ℂ → ℝ) : Set (ℂ × ℂ) := {p | dist p.1 p.2 < τ p.1}

/-- The integrand `1_{Rh}(z) w(z) 1_{|z-ζ|<τ(z)}` of the Fubini argument in Theorem 43. -/
private noncomputable def t43F (τ : ℂ → ℝ) (Rh : Set ℂ) (z ζ : ℂ) : ℝ≥0∞ :=
  Rh.indicator (t43w τ) z * (t43U τ).indicator 1 (z, ζ)

/-- Lemma 42 for the integrand `t43F`: lower bound on `R^s`, upper bound `1 + 16 η` on the
quasi-square `Re` containing all the relevant `ζ`. -/
private lemma theorem43_pt_bounds {τ : ℂ → ℝ} {η : ℝ} (hη0 : 0 < η) (hη2 : η ≤ 1 / 2)
    (hτpos : ∀ z, 0 < τ z) (hτlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (hτc : Continuous τ)
    {Rs Rh Re : Set ℂ} (hincl1 : ∀ ζ ∈ Rs, {z | dist z ζ < τ z} ⊆ Rh)
    (hincl2 : ∀ z ζ, z ∈ Rh → dist z ζ < τ z → ζ ∈ Re) :
    (∀ ζ ∈ Rs, ENNReal.ofReal (1 - 4 * η) ≤ ∫⁻ z, t43F τ Rh z ζ) ∧
      ∀ ζ, ∫⁻ z, t43F τ Rh z ζ ≤
        Re.indicator (fun _ ↦ ENNReal.ofReal (1 + 16 * η)) ζ := by
  …

/-- The Fubini argument of Theorem 43: `(★)` for the discs `D(z, τ(z))` transfers to the
quasi-squares. -/
private lemma theorem43_fubini {μ ν : Measure ℂ} [IsLocallyFiniteMeasure ν] [SigmaFinite μ]
    {τ : ℂ → ℝ} {η ε : ℝ} (hη0 : 0 < η) (hη2 : η ≤ 1 / 2) (hτpos : ∀ z, 0 < τ z)
    (hτlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (hτc : Continuous τ)
    (hstar : ∀ z, ν (ball z (τ z)) ≤ ENNReal.ofReal (1 - ε) * μ (ball z (τ z)))
    {Rs Rh Re : Set ℂ} (hRsm : MeasurableSet Rs) (hRhm : MeasurableSet Rh)
    (hRem : MeasurableSet Re) (hincl1 : ∀ ζ ∈ Rs, {z | dist z ζ < τ z} ⊆ Rh)
    (hincl2 : ∀ z ζ, z ∈ Rh → dist z ζ < τ z → ζ ∈ Re) :
    ENNReal.ofReal (1 - 4 * η) * ν Rs ≤
      ENNReal.ofReal (1 - ε) * (ENNReal.ofReal (1 + 16 * η) * μ Re) := by
  …

/-- The numerics at the end of Theorem 43. -/
private lemma theorem43_conclude {μ ν : Measure ℂ} {ε η : ℝ} {Rs Re : Set ℂ} (hε : 0 < ε)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) (hηε : η ≤ ε / 200)
    (hmain : ENNReal.ofReal (1 - 4 * η) * ν Rs ≤
      ENNReal.ofReal (1 - ε) * (ENNReal.ofReal (1 + 16 * η) * μ Re))
    (hR4s : μ Re ≤ ENNReal.ofReal (1 + ε / 8) * μ Rs) :
    ν Rs ≤ ENNReal.ofReal (1 - ε / 2) * μ Rs := by
  …

/-- **Theorem 43** (p. 906).  Let `μ` be doubling and `ν` a positive measure with
`ν(D^r(z)) ≤ (1-ε) μ(D^r(z))` for all `r ≥ r₀` and all `z` (17).  There is `s₀` such that
`ν(R^s_α(z)) ≤ (1 - ε/2) μ(R^s_α(z))` for all `s ≥ s₀`, all ratios `α ∈ [L⁻¹, L]` and all `z`.
(`s₀` depends only on `Cd`, `L`, `ε`, `r₀`.  The paper takes `L = e`, `e` from Theorem 8(b).) -/
theorem theorem43 (Cd : ℝ≥0) (L : ℝ) (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) (r₀ : ℝ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ μ ν : Measure ℂ, IsDoublingMeasure μ Cd →
      (∀ r : ℝ, r₀ ≤ r → ∀ z : ℂ, ν (rhoBall μ z r) ≤ ENNReal.ofReal (1 - ε) * μ (rhoBall μ z r)) →
      ∀ s : ℝ, s₀ ≤ s → ∀ α : ℝ, L⁻¹ ≤ α → α ≤ L → ∀ z : ℂ,
        ν (rhoRect μ z α s) ≤ ENNReal.ofReal (1 - ε / 2) * μ (rhoRect μ z α s) := by
  …

/-- **The upper density in quasi-squares** (Theorem 43 for the counting measure of `Λ`): if
`D⁺_μ(Λ) < θ`, then `#(Λ ∩ R^s_α(z)) ≤ θ μ(R^s_α(z))` for all large `s`, all `α ∈ [L⁻¹, L]`
and all `z`. -/
theorem encard_inter_rhoRect_le {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} {θ : ℝ≥0∞} (hD : upperDensity μ Λ < θ) {L : ℝ} (hL : 1 ≤ L) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∀ α : ℝ, L⁻¹ ≤ α → α ≤ L → ∀ z : ℂ,
      ((Λ ∩ rhoRect μ z α s).encard : ℝ≥0∞) ≤ θ * μ (rhoRect μ z α s) := by
  …

/-! ## Theorem 41 -/

/-- Step 1 of Theorem 41: the parameter `ε` with `D⁺(Λ) < (1 - ε)` for the measure
`((1 - ε)/2π) μ`. -/
private lemma theorem41_eps {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} (hD : upperDensity μ Λ < criticalDensity) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      upperDensity (ENNReal.ofReal (1 / (2 * Real.pi)) • ENNReal.ofReal (1 - ε) • μ) Λ <
        ENNReal.ofReal (1 - ε) := by
  …

/-- Steps 5–6 of Theorem 41: every cell of the partition is a large quasi-square, so it
contains at most `(1 - ε) N` points of `Λ`. -/
private lemma theorem41_cell_bound {Cd : ℝ≥0} {μp : Measure ℂ} (hμp : IsDoublingMeasure μp Cd)
    {Λ : Set ℂ} {ε a A c₁ γ₁ s₀ L : ℝ} {N : ℕ} {R : ℕ → Box}
    (hR : IsQuasiSquarePartition μp (ENNReal.ofReal (N : ℝ)⁻¹ • μp) (N : ℝ) L a A R)
    (hcnt : ∀ s : ℝ, s₀ ≤ s → ∀ α : ℝ, L⁻¹ ≤ α → α ≤ L → ∀ z : ℂ,
      ((Λ ∩ rhoRect μp z α s).encard : ℝ≥0∞) ≤ ENNReal.ofReal (1 - ε) * μp (rhoRect μp z α s))
    (hgrow : ∀ z, c₁ * (N : ℝ) ^ γ₁ * massRadius μp z ≤
      massRadius (ENNReal.ofReal (N : ℝ)⁻¹ • μp) z)
    (ha : 0 < a) (hNs₀ : s₀ ≤ a * c₁ * (N : ℝ) ^ γ₁) (h1ε : 0 < 1 - ε) (k : ℕ) :
    ((Λ ∩ (R k).toSet).encard : ℝ≥0∞) ≤ ENNReal.ofReal ((1 - ε) * N) := by
  …

/-- The finite sets of atoms `Λ ∩ S k`. -/
private lemma theorem41_atoms {Λ : Set ℂ} {S : ℕ → Set ℂ} {x : ℝ} (hx : 0 ≤ x)
    (hcell : ∀ k, ((Λ ∩ S k).encard : ℝ≥0∞) ≤ ENNReal.ofReal x) :
    ∃ Λ' : ℕ → Finset ℂ, (∀ k w, w ∈ Λ' k ↔ w ∈ Λ ∧ w ∈ S k) ∧ ∀ k, ((Λ' k).card : ℝ) ≤ x := by
  …

/-- The numbers `N_k = N - #Λ'_k` of new points per cell. -/
private lemma theorem41_counts {ε : ℝ} {N N₀ : ℕ} {Λ' : ℕ → Finset ℂ} (hε : 0 < ε) (hε1 : ε < 1)
    (hNN₀ : (N₀ : ℝ) ≤ ε * N) (hΛ'card : ∀ k, ((Λ' k).card : ℝ) ≤ (1 - ε) * N) :
    ∃ Nk : ℕ → ℕ, (∀ k, N₀ ≤ Nk k ∧ Nk k ≤ N) ∧ (∀ k, Nk k + (Λ' k).card = N) ∧
      ∀ k, ((Λ' k).card : ℝ) ≤ (1 - ε) / ε * Nk k := by
  …

/-- The Laplacian identity for `μ₁` in terms of the cells of the partition of `μp`. -/
private lemma theorem41_hlap {μ₁ μp ν : Measure ℂ} [IsLocallyFiniteMeasure μp] {s L a A : ℝ}
    {R : ℕ → Box} (hR : IsQuasiSquarePartition μp ν s L a A R)
    (hμp_def : μp = ENNReal.ofReal (1 / (2 * Real.pi)) • μ₁) (h2π : 0 < 1 / (2 * Real.pi)) :
    ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      ∫ ζ, χ ζ ∂μ₁ = 2 * Real.pi * ∑' k, (∫ ζ, χ ζ ∂((fun k ↦ μp.restrict (R k).toSet) k) -
        ∫ ζ, χ ζ ∂((0 : ℕ → Measure ℂ) k)) := by
  …

/-- The atoms `Λ'_k ∪ Z_k` lie in `Λ ∪ ⋃ Z_k` and exhaust `Λ`. -/
private lemma theorem41_atom_sets {Λ : Set ℂ} {R : ℕ → Box} {Λ' Z : ℕ → Finset ℂ}
    (hΛ'mem : ∀ k w, w ∈ Λ' k ↔ w ∈ Λ ∧ w ∈ (R k).toSet) (hcover : ⋃ k, (R k).toSet = univ) :
    atomSet (fun k ↦ Λ' k ∪ Z k) ⊆ Λ ∪ ⋃ k, (Z k : Set ℂ) ∧
      Λ ⊆ atomSet (fun k ↦ Λ' k ∪ Z k) := by
  …

/-- Step 10 of Theorem 41: from the scale `ρ_ν` back to the scale `ρ_{μ₁}`. -/
private lemma theorem41_rescale {Cd : ℝ≥0} {μ₁ ν : Measure ℂ} (hμ₁ : IsDoublingMeasure μ₁ Cd)
    {A₀ Cg Rg : ℝ} {S : Set ℂ} {g : ℂ → ℂ} {P : ℂ → ℝ} (hA₀0 : 0 < A₀) (hCg : 0 < Cg)
    (hP : ∀ z, 0 < P z)
    (hρν : ∀ z, A₀⁻¹ * massRadius μ₁ z ≤ massRadius ν z ∧ massRadius ν z ≤ A₀ * massRadius μ₁ z)
    (hν0 : ∀ z, 0 < massRadius ν z) (hZset : {w | g w = 0} = S)
    (hgdense : ∀ z, ∃ w ∈ S, dist z w ≤ Rg * massRadius ν z)
    (hgb : ∀ z, Cg⁻¹ * (P z * (infDist z S / massRadius ν z)) ≤ ‖g z‖ ∧
      ‖g z‖ ≤ Cg * (P z * (infDist z S / massRadius ν z))) :
    (∀ z, ∃ w, g w = 0 ∧ dist z w ≤ (max Rg 0 * A₀ + 1) * massRadius μ₁ z) ∧
      ∀ z, (Cg * A₀)⁻¹ * (P z * (infDist z {w | g w = 0} / massRadius μ₁ z)) ≤ ‖g z‖ ∧
        ‖g z‖ ≤ Cg * A₀ * (P z * (infDist z {w | g w = 0} / massRadius μ₁ z)) := by
  …

/-- Step 8 of Theorem 41: the atoms `Λ'_k ∪ Z_k` of the cells are disjoint, carry the moments of
`μp|R_k`, and lie in `D̄(c_k, B' ρ_ν(c_k))`. -/
private lemma theorem41_cell_facts {μp ν : Measure ℂ} {Λ : Set ℂ} {s L a A B B' : ℝ} {m : ℕ}
    {R : ℕ → Box} {Λ' Z : ℕ → Finset ℂ} (hR : IsQuasiSquarePartition μp ν s L a A R)
    (hΛ'mem : ∀ k w, w ∈ Λ' k ↔ w ∈ Λ ∧ w ∈ (R k).toSet) (hZΛ : ∀ k, Disjoint (Z k : Set ℂ) Λ)
    (hZdisj : Pairwise (Function.onFun Disjoint Z))
    (hZmom : ∀ k, ∀ j < m, ∑ w ∈ Z k, w ^ j =
      ∫ ζ, ζ ^ j ∂(μp.restrict (R k).toSet) - ∑ w ∈ Λ' k, w ^ j)
    (hZdist : ∀ k, ∀ w ∈ Z k, dist w (R k).centre ≤ B * massRadius ν (R k).centre)
    (hAB : A ≤ B') (hBB : B ≤ B') :
    Pairwise (Function.onFun Disjoint fun k ↦ Λ' k ∪ Z k) ∧
      (∀ k, ∀ j < m, ∫ ζ in (R k).toSet, ζ ^ j ∂μp = ∑ w ∈ Λ' k ∪ Z k, w ^ j) ∧
      ∀ k, ∀ w ∈ Λ' k ∪ Z k, dist w (R k).centre ≤ B' * massRadius ν (R k).centre := by
  …

/-- The mass radius of `ofReal N⁻¹ • μp` and the partition cells (the cells are dense). -/
private lemma theorem41_dense {μp ν : Measure ℂ} {s L a A : ℝ} {R : ℕ → Box}
    (hR : IsQuasiSquarePartition μp ν s L a A R) :
    ∀ z, ∃ k, dist z (R k).centre ≤ A * massRadius ν (R k).centre := fun z ↦ by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hR.iUnion_eq.symm ▸ mem_univ z : z ∈ ⋃ k, (R k).toSet)
  exact ⟨k, hR.subset_closedBall k hk⟩

/-- A large `N` for Theorem 41. -/
private lemma theorem41_exists_N {ε a c₁ γ₁ s₀ : ℝ} {N₀ : ℕ} (hε : 0 < ε) (ha : 0 < a)
    (hc₁ : 0 < c₁) (hγ₁ : 0 < γ₁) :
    ∃ N : ℕ, 1 ≤ N ∧ (N₀ : ℝ) ≤ ε * N ∧ s₀ ≤ a * c₁ * (N : ℝ) ^ γ₁ := by
  …

/-- The comparison of the scales of `μ₁ = (1-ε) μ`, `μp = μ₁/2π` and `ν = μp/N`. -/
private lemma theorem41_scales (Cd : ℝ≥0) {ε : ℝ} (h1ε : 0 < 1 - ε) {N : ℕ} (hN : (0 : ℝ) < N) :
    ∃ A₀ A₃ : ℝ, 0 < A₀ ∧ 0 < A₃ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      (∀ z, A₀⁻¹ * massRadius (ENNReal.ofReal (1 - ε) • μ) z ≤
          massRadius (ENNReal.ofReal (N : ℝ)⁻¹ • ENNReal.ofReal (1 / (2 * Real.pi)) •
            ENNReal.ofReal (1 - ε) • μ) z ∧
        massRadius (ENNReal.ofReal (N : ℝ)⁻¹ • ENNReal.ofReal (1 / (2 * Real.pi)) •
            ENNReal.ofReal (1 - ε) • μ) z ≤ A₀ * massRadius (ENNReal.ofReal (1 - ε) • μ) z) ∧
      (∀ z, massRadius (ENNReal.ofReal (1 - ε) • μ) z ≤ A₀ * massRadius
          (ENNReal.ofReal (N : ℝ)⁻¹ • ENNReal.ofReal (1 / (2 * Real.pi)) •
            ENNReal.ofReal (1 - ε) • μ) z) ∧
      ∀ z, massRadius (ENNReal.ofReal (N : ℝ)⁻¹ • ENNReal.ofReal (1 / (2 * Real.pi)) •
            ENNReal.ofReal (1 - ε) • μ) z ≤ A₀ * A₃ * massRadius μ z := by
  …

/-- **Theorem 41** (p. 905).  If `Λ` is `ρ`-separated and `D⁺_{Δφ}(Λ) < 1/2π`, there are `ε > 0`
and a sequence `Σ` such that `Λ ∪ Σ` is a `ρ`-separated net associated to `(1-ε)φ`: here
`Λ ∪ Σ` is the zero set of an entire `g` which is a multiplier for the weight `(1-ε)φ`, whose
Laplacian is `(1-ε)μ` (the properties of `theorem17` for that weight, with its own `ρ`). -/
theorem theorem41 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hsep : IsRhoSeparated μ Λ) (hD : upperDensity μ Λ < criticalDensity) :
    ∃ (ε : ℝ) (g : ℂ → ℂ) (R C : ℝ), 0 < ε ∧ ε < 1 ∧ Differentiable ℂ g ∧
      Λ ⊆ {w | g w = 0} ∧ 0 < C ∧
      IsRhoSeparated (ENNReal.ofReal (1 - ε) • μ) {w | g w = 0} ∧
      (∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius (ENNReal.ofReal (1 - ε) • μ) z) ∧
      ∀ z, C⁻¹ * (Real.exp ((1 - ε) * φ z) *
            (infDist z {w | g w = 0} / massRadius (ENNReal.ofReal (1 - ε) • μ) z)) ≤ ‖g z‖ ∧
        ‖g z‖ ≤ C * (Real.exp ((1 - ε) * φ z) *
            (infDist z {w | g w = 0} / massRadius (ENNReal.ofReal (1 - ε) • μ) z)) := by
  …

/-! ## Sufficiency in Theorem B -/

/-- Subsets of interpolating sequences are interpolating (extend the data by `0`). -/
theorem IsInterpolating.mono {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ}
    (h : IsInterpolating φ μ p Λ') (hsub : Λ ⊆ Λ') : IsInterpolating φ μ p Λ := by
  …

/-- **Sufficiency in Theorem B** (p. 905: Theorem 41 and Lemma 38), for general doubling weights:
a `ρ`-separated `Λ` with `D⁺_{Δφ}(Λ) < 1/2π` is interpolating for `F^p_φ`, `1 ≤ p ≤ ∞`. -/
theorem interpolation_sufficiency {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) (hD : upperDensity μ Λ < criticalDensity)
    (p : ℝ≥0∞) (hp : 1 ≤ p) : IsInterpolating φ μ p Λ := by
  …

end MMO
```

## 6. Implementation notes

- **Hypotheses are minimal** and each is used by the proof above: `rhoBall_subset_rhoRect` needs `hL` (for
  `0 < L < 1` it fails) and `hα`; `rhoRect_subset_rhoBall` needs `hL` (for `L = 1/10`, `α = 1/20` it fails) and `hα`,
  and no lower bound on `α` for the half-open `rhoRect` (for `rhoRectOpen` it would also need `0 < α`); in
  `theorem43`, `hε` is needed (for `ε = 0` the statement fails) and no `ε < 1` hypothesis is assumed (degenerate case
  handled in the proof); `lemma42_lipschitz` needs `hτ` (for `τ(ζ) ≤ 0`, `Ω(ζ) = ∅`).
- **`theorem43`, Fubini.** Write `J_λ = ∫⁻ z, ∫⁻ ζ, F z ζ ∂λ ∂volume` with
  `F z ζ = R̂.indicator w z * U.indicator 1 (z, ζ)` and swap with `lintegral_lintegral_swap` (measurability: `U` is
  open; `w` continuous). The `s`-finiteness of `ν` is obtained inside the proof (Step 4); do **not** add an instance
  argument to the statement.
- **`theorem43`, constants.** Keep `E₁(s) = 2a⁻¹T(2s)` explicit; `E(s)/s → 0` follows from
  `T(2s) ≤ (B_rA₂/r)(1+4/a)^{1−δ₂} s^{1−δ₂}` for `s ≥ 1` and `s^{−δ₂} → 0`.
- **`encard_inter_rhoRect_le`.** `ν := θ⁻¹ • (Measure.count.restrict Λ)`; prove `Λ.Countable` first (Step 1), so that
  `B ∩ Λ` is measurable and `Measure.count_apply` applies.
- **`theorem41`.** The constants must be fixed in the order of Step 3 (`m` before `N`, `N` before `δ`, `c₀`, `E`, `C`).
  The cell-size argument (Step 5) and the count (Step 6) can be local `have`s. `Λ'_k` is
  `(Set.finite_of_encard_le_coe h).toFinset`; `N_k := N - (Λ' k).card` (natural subtraction, `#Λ'_k ≤ N`).

### 6.1 Formal proof (branch `impl/im-intsuff`)

All 13 statements are proved; the file contains no `sorry` and builds without warnings. `#print axioms`:
`propext`, `Classical.choice`, `Quot.sound` for everything except `theorem41` and `interpolation_sufficiency`, whose
`sorryAx` comes only from upstream declarations still being proved in parallel: M06 (`lemma15`,
`isBalancedCells_of_partition`, `multiplier_of_balancedCells`) and M14 (`lemma38_int`). No frozen statement has an
unused hypothesis.

**Auxiliary lemmas added** (both `private`, in `InterpolationSufficiency.lean`):
- `rhoRect_mono_size`: `R^t_α(z) ⊆ R^{t'}_α(z)` for `t ≤ t'`, `α ≥ 0`.
- `mem_rhoRect_add_of_dist_lt`: for `L ≥ 1`, `α ≥ L⁻¹`, a point at distance `< L⁻¹ e ρ(z)` from a point of
  `R^t_α(z)` lies in `R^{t+e}_α(z)`. This single lemma gives both inclusions of §4.4 Step 3.

**Deviations from §4.**
- `eq16` (§4.3): proved from M05's `massRadius_inv_smul_ge` (`ρ_{μ/t} ≥ c t^γ ρ_μ` for `t ≥ 1`) with `t = e^r`,
  instead of `measure_rhoBall_bounds` + `measure_ball_lt_one_iff` with a case split. Then
  `e^{γr} ≥ (1 + γr/2)² ≥ (γr/2)²`, so `r₁ = max(1, 4|T|/(cγ²))`.
- `theorem43` (§4.4):
  - **No case split on `ε ≥ 1`.** The main argument runs for every `ε > 0`; only the final numerical inequality
    distinguishes `ε < 1` (real inequality `(1−ε)(1+16η)(1+ε/8) ≤ (1−4η)(1−ε/2)`) from `ε ≥ 1`
    (`ofReal(1−ε) = 0`). Consequently `r := max(8, 200/ε, r₁)` (the bound `η = 1/r ≤ 1/8` keeps
    `1 − 4η > 0` for the cancellation also when `ε ≥ 1`).
  - Constants: `K = B_rA₂/r`, `E₁(s) = 2LK(1+4Ls)^{1−δ₂}` (the blueprint's `2a⁻¹T(2s)` with `a = L⁻¹`), `E = 2E₁`;
    on `R(2s)`, `τ ≤ L⁻¹(E₁(s)/2)ρ₀`. `E(s)/s → 0` from `(1+4Ls)^{1−δ₂} ≤ (5L)^{1−δ₂}s·s^{−δ₂}` for `s ≥ 1`.
  - Fubini: `F(z,ζ) = 1_{R̂}(z) w(z) 1_U(z,ζ)`, `U = {(z,ζ) : |z−ζ| < τ(z)}` open; `lintegral_lintegral_swap` is used
    twice (for `ν` and for `μ`). The inner `dm(z)` integrals are not computed as set integrals: for `ζ ∈ R(s)`,
    `F(·,ζ) = 1_{Ω(ζ)} w` (Step 3(i)); for every `ζ`, `F(·,ζ) ≤ 1_{Ω(ζ)} w`, and `F(·,ζ) = 0` if `ζ ∉ R(s+E(s))`
    (Step 3(ii)). Lean pitfall: `∫⁻ ζ, ∫⁻ z, F z ζ ∂ν` parses as `∫⁻ ζ, (∫⁻ z, F z ζ ∂ν)`; the outer measure must
    be written `∫⁻ ζ, (∫⁻ z, F z ζ) ∂ν`.
  - σ-finiteness of `ν`: `IsLocallyFiniteMeasure ν` from (17) at `r = max(r₀, 1)` and `measure_ball_lt_top`, then the
    instance `sigmaFinite_of_locallyFinite`.
- `encard_inter_rhoRect_le` (§4.5): instead of the case `θ = ∞` (which needs `μ(R) > 0`), the proof replaces `θ` by
  the finite level `θ' = min(θ, D⁺_μ(Λ) + 1)` and uses `θ' ≤ θ` at the end; `ν := θ'⁻¹ • count|_Λ`.
- `theorem41` (§4.6): the proof follows `theorem17_strong` (M09, `Multiplier.lean`) step by step, applied to the
  weight `((1−ε)φ, μ₁)` with prescribed atoms `Λ ∩ R_k`.
  - Parameters: a real `x` with `D⁺_μ(Λ) < x < 1/2π` (`ENNReal.lt_iff_exists_real_btwn`), `y = 2πx < 1`,
    `ε = (1−y)/3`, and the density level `θ = 1 − ε` (instead of `(1 + y/(1−ε))/2`): `y < (1−ε)²` because
    `(2+y)² − 9y = (1−y)(4−y) > 0`, hence `D⁺_{μ_p}(Λ) ≤ y/(1−ε) < 1 − ε`. Then `K = (1−ε)/ε` and `N_k ≥ εN`.
  - `μ_p := ofReal(1/2π) • μ₁` (equal to `ofReal((1−ε)/2π) • μ`, `hμp_eq`), so that the Laplacian identity is
    literally the one of `theorem17_strong` with `μ ↦ μ₁`.
  - Separation of `Λ` at the scale `ρ_ν`: two constants of `massRadius_smul_comparison`, `A₀` (`ν = ofReal(N⁻¹/2π) • μ₁`
    vs `μ₁`) and `A₃` (`μ₁` vs `μ`), `ρ_ν ≤ A₀A₃ρ_μ`, `δ = min(a, δ_Λ/(A₀A₃))`; `A₀` alone is used in Step 10.
  - Step 5 (cells are large): `w_k/2 ≥ aρ_ν(c_k)` because the point `c_k + w_k/2` has real part `x₂`, so it is not in
    `R_k ⊇ D(c_k, aρ_ν(c_k))`.
- `IsInterpolating.mono`, `interpolation_sufficiency`, the geometry lemmas and Lemma 42: as in §4.

**[NOTEBOOK] candidates.** No new problem in the paper was found; the formal proof confirms the corrections
N17-1 (Lemma 42 by the sandwich argument, bound `16/r`), N17-4 (in the reversed integral only the `ζ` with
`Ω(ζ) ∩ R̂ ≠ ∅` contribute; they lie in `R^{s+2E₁(s)}`), N17-6/N17-7 (level `1 − ε` per cell and any integer number
`N − #(Λ∩R_k) ≥ N₀` of new points; no divisibility), N17-11 (no auxiliary `g` vanishing on `Λ`) and N17-12
(`ε' = ε/(1−ε)`, subsets of interpolating sequences). Simplification (not an error): (16) is immediate from
Remark 3's growth `ρ_{μ/t} ≥ c t^γ ρ_μ` (M05 `massRadius_inv_smul_ge`), no need for (9).
