import MarcoMassanedaOrtega.Inclusions

/-!
# M15 — Sufficient conditions for sampling (paper, §5, p. 903)

Blueprint: `blueprint/M15_SamplingSufficiency.md`.

* The Riesz–Jensen formula for weights with continuous density
  (`circleAverage_sub_eq_integral_log`): `circleAverage φ c R - φ(c) =
  (1/2π) ∫_{D(c,R)} log(R/|c - ζ|) dΔφ(ζ)` (Weyl's lemma, the logarithmic kernel and Fubini).
* Jensen's inequality for `|f| ≤ M e^φ` (`sum_log_le_of_norm_le_mul_exp`, from Mathlib's
  `AnalyticOnNhd.circleAverage_log_norm`).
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

/-! ## Jensen's inequality and layer cakes -/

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
