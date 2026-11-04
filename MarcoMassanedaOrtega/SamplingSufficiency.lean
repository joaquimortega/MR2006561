import MarcoMassanedaOrtega.Inclusions

/-!
# M15 — Sufficient conditions for sampling (paper, §5, p. 903)

Blueprint: `blueprint/M15_SamplingSufficiency.md`.

* The Riesz–Jensen formula for weights with continuous density
  (`circleAverage_sub_eq_integral_log`): `circleAverage φ c R - φ(c) =
  (1/2π) ∫_{D(c,R)} log(R/|c - ζ|) dΔφ(ζ)` (Weyl's lemma, the logarithmic kernel and Fubini).
* Jensen's inequality for `|f| ≤ M e^φ` (`sum_log_le_of_norm_le_mul_exp`, from Mathlib's
  `AnalyticOnNhd.circleAverage_log_norm`), via `sum_log_div_le_circleAverage`; finiteness of
  zero sets in discs (`finite_inter_closedBall_of_eq_zero`).  These two and
  `one_le_divisor_of_eq_zero` are copied, with proofs, from `../MR1682065` (commit `3ac0194`).
* Layer-cake identities for `∑ log(R/|c - u|)` and `∫ log(R/|c - ζ|) dμ`.
* Uniqueness: a set of lower density `> 1/2π` is a uniqueness set for `F^∞_φ`
  (`eq_zero_of_lowerDensity_gt`).
* Sufficiency for regular weights (`sampling_of_lowerDensity_gt_regular`: Lemma 26(b), Lemma 29,
  Theorem 36(c)) and for doubling weights (`sampling_of_lowerDensity_gt`, via M08).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## The Riesz–Jensen formula -/

/-- **Riesz–Jensen formula** (the "Green's identity" of p. 903) for a weight whose Laplacian has a
continuous density `w`:
`(1/2π) ∫_0^{2π} φ(c + R e^{iθ}) dθ - φ(c) = (1/2π) ∫_{D(c,R)} log(R/|c - ζ|) w(ζ) dm(ζ)`. -/
theorem circleAverage_sub_eq_integral_log {φ w : ℂ → ℝ}
    (hφ : IsSubharmonicWeight univ φ (densityMeasure w)) (hw : Continuous w) (c : ℂ) {R : ℝ}
    (hR : 0 < R) :
    Real.circleAverage φ c R - φ c =
      (2 * Real.pi)⁻¹ * ∫ ζ in ball c R, Real.log (R / dist c ζ) ∂(densityMeasure w) := sorry

/-! ## Jensen's inequality and layer cakes

The first three lemmas are copied, with their proofs, from the companion project
`../MR1682065` (Ortega-Cerdà–Seip 1999, commit `3ac0194`, namespace `OCS` → `MMO`). -/

/-- At a zero `u` of an entire function `f` with `f c ≠ 0`, the divisor of `f` on a closed ball
containing `u` is `≥ 1`.
(Copied from `../MR1682065/OrtegaCerdaSeip/Necessity/Density.lean`, commit `3ac0194`,
namespace `OCS` → `MMO`.) -/
theorem one_le_divisor_of_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c u : ℂ} (hfc : f c ≠ 0)
    (hfu : f u = 0) {U : Set ℂ} (hU : AnalyticOnNhd ℂ f U) (hu : u ∈ U) :
    1 ≤ MeromorphicOn.divisor f U u := by
  have han : AnalyticOnNhd ℂ f univ := fun z _ ↦ hf.analyticAt z
  have hc0 : analyticOrderAt f c ≠ ⊤ := by
    rw [(hf.analyticAt c).analyticOrderAt_eq_zero.mpr hfc]; simp
  have htop : analyticOrderAt f u ≠ ⊤ :=
    han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ c) (mem_univ u) hc0
  have hzero : analyticOrderAt f u ≠ 0 := by
    rw [Ne, analyticOrderAt_eq_zero]; simp [hf.analyticAt u, hfu]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hU hu, ← hn]
  rw [← hn] at hzero
  have : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (by exact_mod_cast hzero)
  simpa using this

/-- **Jensen's inequality for a finite set of zeros** (from Mathlib's
`AnalyticOnNhd.circleAverage_log_norm`; each zero has divisor `≥ 1`, all terms are `≥ 0`).
(Copied from `../MR1682065/OrtegaCerdaSeip/Necessity/Density.lean`, commit `3ac0194`,
namespace `OCS` → `MMO`.) -/
theorem sum_log_div_le_circleAverage {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ}
    (hfc : f c ≠ 0) {A : ℝ} (hA : 0 < A) (Z : Finset ℂ) (hZ : ∀ u ∈ Z, f u = 0 ∧ ‖c - u‖ ≤ A) :
    ∑ u ∈ Z, Real.log (A / ‖c - u‖) ≤
      Real.circleAverage (fun z ↦ Real.log ‖f z‖) c A - Real.log ‖f c‖ := by
  have hfa : AnalyticOnNhd ℂ f (closedBall c |A|) := fun z _ ↦ hf.analyticAt z
  rw [hfa.circleAverage_log_norm hA.ne' hfc, add_sub_cancel_right]
  set d := MeromorphicOn.divisor f (closedBall c |A|)
  set g : ℂ → ℝ := fun u ↦ (d u : ℝ) * Real.log (A * ‖c - u‖⁻¹) with hg
  have hfin : (Function.support d).Finite := d.finiteSupport (isCompact_closedBall c |A|)
  have hsupp : Function.support g ⊆ ↑(Z ∪ hfin.toFinset) := by
    intro u hu
    simp only [Finset.coe_union, Set.Finite.coe_toFinset]
    right
    intro hdu
    exact hu (by simp [g, hdu])
  rw [finsum_eq_sum_of_support_subset g hsupp]
  have hg0 : ∀ u, 0 ≤ g u := by
    intro u
    by_cases hu : u ∈ closedBall c |A|
    · refine mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa u) ?_
      rcases eq_or_ne u c with rfl | huc
      · simp
      · rw [mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub, abs_of_pos hA] at hu
        have hpos : 0 < ‖c - u‖ := norm_pos_iff.2 (sub_ne_zero.2 huc.symm)
        apply Real.log_nonneg
        rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
        exact hu
    · simp [g, d, hu]
  calc ∑ u ∈ Z, Real.log (A / ‖c - u‖) ≤ ∑ u ∈ Z, g u := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        obtain ⟨hfu, hcu⟩ := hZ u hu
        have huc : u ≠ c := fun h ↦ hfc (h ▸ hfu)
        have hpos : 0 < ‖c - u‖ := norm_pos_iff.2 (sub_ne_zero.2 huc.symm)
        have hlog : 0 ≤ Real.log (A / ‖c - u‖) :=
          Real.log_nonneg (by rw [le_div_iff₀ hpos, one_mul]; exact hcu)
        have hmem : u ∈ closedBall c |A| := by
          rw [mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub, abs_of_pos hA]; exact hcu
        have hd : (1 : ℝ) ≤ d u := by
          exact_mod_cast one_le_divisor_of_eq_zero hf hfc hfu hfa hmem
        simp only [g, ← div_eq_mul_inv]
        nlinarith
    _ ≤ ∑ u ∈ Z ∪ hfin.toFinset, g u :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun u _ _ ↦ hg0 u

/-- The zeros of an entire function `f ≢ 0` in a closed disc form a finite set.
(Copied from `../MR1682065/OrtegaCerdaSeip/Sampling/Sufficiency.lean`, commit `3ac0194`,
namespace `OCS` → `MMO`.) -/
theorem finite_inter_closedBall_of_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ}
    (hfc : f c ≠ 0) {Λ₀ : Set ℂ} (h0 : ∀ w ∈ Λ₀, f w = 0) (z : ℂ) (R : ℝ) :
    (Λ₀ ∩ closedBall z R).Finite := by
  have hfa : AnalyticOnNhd ℂ f (closedBall z R) := fun w _ ↦ hf.analyticAt w
  refine ((MeromorphicOn.divisor f (closedBall z R)).finiteSupport
    (isCompact_closedBall z R)).subset fun w hw ↦ ?_
  have h1 := one_le_divisor_of_eq_zero hf hfc (h0 w hw.1) hfa hw.2
  rw [Function.mem_support]
  intro h
  rw [h] at h1
  exact absurd h1 (by norm_num)

/-- **Jensen's inequality** for `|f| ≤ M e^{φ}`: for a finite set `Z` of zeros of `f` in
`D̄(c, R)`, `∑_{u ∈ Z} log(R/|c - u|) ≤ log M + circleAverage φ c R - log |f(c)|`. -/
theorem sum_log_le_of_norm_le_mul_exp {φ : ℂ → ℝ} (hφ : Continuous φ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {M : ℝ} (hM : ∀ z, ‖f z‖ ≤ M * Real.exp (φ z)) {c : ℂ}
    (hfc : f c ≠ 0) {R : ℝ} (hR : 0 < R) (Z : Finset ℂ) (hZ : ∀ u ∈ Z, f u = 0 ∧ dist c u ≤ R) :
    ∑ u ∈ Z, Real.log (R / dist c u) ≤
      Real.log M + Real.circleAverage φ c R - Real.log ‖f c‖ := sorry

/-- **Layer cake for a finite set**: if `Z ⊆ D̄(c, R) ∖ {c}`, then
`∑_{u ∈ Z} log(R/|c - u|) = ∫_0^R #(Z ∩ D̄(c, t)) dt/t`. -/
theorem sum_log_eq_integral_card {c : ℂ} {R : ℝ} (Z : Finset ℂ)
    (hZ : ∀ u ∈ Z, u ≠ c ∧ dist c u ≤ R) :
    ∑ u ∈ Z, Real.log (R / dist c u) =
      ∫ t in (0 : ℝ)..R, ((Z.filter fun u ↦ dist c u ≤ t).card : ℝ) / t := sorry

/-- **Layer cake for a measure without atoms at `c`**:
`∫_{D̄(c,R)} log(R/|c - ζ|) dμ(ζ) = ∫_0^R μ(D̄(c, t)) dt/t` (in `ℝ≥0∞`). -/
theorem lintegral_log_eq_lintegral_measure {μ : Measure ℂ} [SFinite μ] {c : ℂ}
    (hc : μ {c} = 0) (R : ℝ) :
    ∫⁻ ζ in closedBall c R, ENNReal.ofReal (Real.log (R / dist c ζ)) ∂μ =
      ∫⁻ t in Ioc 0 R, μ (closedBall c t) / ENNReal.ofReal t := sorry

/-! ## Uniqueness and sufficiency -/

/-- **Uniqueness** (paper, p. 903): if the Laplacian of `φ` has a continuous density and
`D⁻_{Δφ}(Λ) > 1/2π`, then every `f ∈ F^∞_φ` vanishing on `Λ` is `0`. -/
theorem eq_zero_of_lowerDensity_gt {φ w : ℂ → ℝ} (hφ : IsDoublingWeight φ (densityMeasure w))
    (hw : Continuous w) {Λ : Set ℂ}
    (hΛ : criticalDensity < lowerDensity (densityMeasure w) Λ) {f : ℂ → ℂ}
    (hf : MemFock φ (densityMeasure w) ∞ f) (hfΛ : ∀ a ∈ Λ, f a = 0) : f = 0 := sorry

/-- **Sufficiency for sampling, regular weights** (paper, §5, p. 903): a `ρ`-separated `Λ` with
`D⁻_{Δφ}(Λ) > 1/2π` is in `Samp F^p_φ` for every `p ∈ [1, ∞]`. -/
theorem sampling_of_lowerDensity_gt_regular {Cd : ℝ≥0} {K : ℝ} {φ w : ℂ → ℝ}
    (hφ : IsRegularWeight φ w Cd K) {Λ : Set ℂ} (hsep : IsRhoSeparated (densityMeasure w) Λ)
    (hΛ : criticalDensity < lowerDensity (densityMeasure w) Λ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsSampling φ (densityMeasure w) p Λ := sorry

/-- **Sufficiency for sampling** (paper, §5, p. 903), doubling weights: a `ρ`-separated `Λ` with
`D⁻_{Δφ}(Λ) > 1/2π` is in `Samp F^p_φ` for every `p ∈ [1, ∞]`. -/
theorem sampling_of_lowerDensity_gt {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) (hΛ : criticalDensity < lowerDensity μ Λ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : IsSampling φ μ p Λ := sorry

end MMO
