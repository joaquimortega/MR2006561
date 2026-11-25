/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.WeightedSpaces
import MarcoMassanedaOrtega.Local
import MarcoMassanedaOrtega.Examples.Calculus
import MarcoMassanedaOrtega.Examples.Measure

/-!
# M23 — The examples of the introduction (paper, pp. 862–863, 866)

Blueprint: `blueprint/M23_Examples.md`.

The introduction names three families of weights and spaces covered by the theorems.  This file
checks the claims made about them, and gives concrete instances of the standing hypothesis
`IsDoublingWeight` (none of the other files contains one).

* `isSubharmonicWeight_of_contDiffOn_compl`: the distributional Laplacian of a continuous function
  that is `C²` off one point is its pointwise Laplacian (tool).
* `isDoublingMeasure_of_rpow_comparable`: densities comparable to `|z|^γ`, `γ > -2`, are doubling,
  with `ρ(z) ≃ (1 + |z|)^{-γ/2}` (tool).
* `example_rpow`: the canonical examples `φ(z) = |z|^β`, `β > 0` (p. 863).
* `example_bounded_density`: `Δφ` bounded above and below ([BOC95], [OCS98]; abstract and p. 866):
  `ρ` is bounded above and below.
* `example_homogeneous`, `example_homogeneous_sqrt`: `φ(z) = |z| k(arg z)` with `k`
  trigonometrically
  strictly convex (abstract, pp. 863 and 866, [LS94], [Lyu88]); `ρ(z) ≃ √|z|` for `|z| ≥ 1`
  (NOTEBOOK
  N-171).
* `example_FG`: the space `𝓕_G` of the introduction is an `F²_ψ` (p. 863).
* `alpha_neg_two_le`, `alpha_neg_two_ge`, `alpha_neg_two_regular`: the case `α = -2` (p. 863,
  NOTEBOOK N-06).
* `appendix_lemma2_step_false`: the inequality used in the Appendix to bound `P_η` fails for
  `φ = |z|^{12}` (NOTEBOOK N-168).

Not formalized (NOTEBOOK N-160): Lyubarskiĭ's Paley–Wiener theorem `E²(G) ≅ 𝓕_G` (a cited
result) and the Lutsenko–Yulmukhametov remark (stated by the paper as plausible, not claimed).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Tools -/

/-- A continuous function that is `C²` off one point `a`, with nonnegative and locally integrable
pointwise Laplacian there, is a subharmonic weight whose Riesz measure is `Δφ dm`. -/
theorem isSubharmonicWeight_of_contDiffOn_compl {φ : ℂ → ℝ} {a : ℂ} (hφ : Continuous φ)
    (h2 : ContDiffOn ℝ 2 φ {a}ᶜ) (hΔ : ∀ z, z ≠ a → 0 ≤ Laplacian.laplacian φ z)
    (hloc : LocallyIntegrable (fun z ↦ Laplacian.laplacian φ z)) :
    IsSubharmonicWeight univ φ
      (volume.withDensity fun z ↦ ENNReal.ofReal (Laplacian.laplacian φ z)) := by
  have hm : AEMeasurable (fun z ↦ ENNReal.ofReal (Laplacian.laplacian φ z)) :=
    hloc.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hae : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ a := by simp [ae_iff, measure_singleton]
  refine ⟨hφ.continuousOn, fun K _ hK ↦ ?_, by simp, fun χ hχ hc _ ↦ ?_⟩
  · rw [withDensity_apply _ hK.measurableSet]
    calc ∫⁻ z in K, ENNReal.ofReal (Laplacian.laplacian φ z)
        ≤ ∫⁻ z in K, ‖Laplacian.laplacian φ z‖ₑ := lintegral_mono fun z ↦ by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ < ⊤ := (hloc.integrableOn_isCompact hK).2
  · have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
    rw [integral_withDensity_eq_integral_toReal_smul₀ hm
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      Calc.integral_mul_laplacian_of_contDiffOn_compl hφ h2 hloc hχ2 hc]
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [ENNReal.toReal_ofReal (hΔ z hz), smul_eq_mul]

/-- A density comparable to `|z|^γ`, `γ > -2`, defines a doubling measure with
`ρ(z) ≃ (1 + |z|)^{-γ/2}`. -/
theorem isDoublingMeasure_of_rpow_comparable {W : ℂ → ℝ} {γ c C : ℝ} (hγ : -2 < γ) (hc : 0 < c)
    (hW : Measurable W) (hWb : ∀ z : ℂ, z ≠ 0 → c * ‖z‖ ^ γ ≤ W z ∧ W z ≤ C * ‖z‖ ^ γ) :
    ∃ (Cd : ℝ≥0) (A : ℝ),
      IsDoublingMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (W z)) Cd ∧ 0 < A ∧
      ∀ z : ℂ, A⁻¹ * (1 + ‖z‖) ^ (-γ / 2) ≤
          massRadius (volume.withDensity fun z ↦ ENNReal.ofReal (W z)) z ∧
        massRadius (volume.withDensity fun z ↦ ENNReal.ofReal (W z)) z ≤
          A * (1 + ‖z‖) ^ (-γ / 2) :=
  ExMeasure.isDoublingMeasure_of_rpow_bounds hγ hc hW hWb

/-! ## `Δφ` bounded above and below (abstract, p. 866) -/

/-- **Bounded Laplacian** ([BOC95], [OCS98]; p. 866: "In these cases the function `ρ` is bounded
above and below"): a density `w` with `ε ≤ w ≤ M`, `ε > 0`, is doubling and `ρ ≃ 1`. -/
theorem example_bounded_density {w : ℂ → ℝ} {ε M : ℝ} (hε : 0 < ε) (hw : Measurable w)
    (hwb : ∀ z, ε ≤ w z ∧ w z ≤ M) :
    ∃ (Cd : ℝ≥0) (A : ℝ), IsDoublingMeasure (densityMeasure w) Cd ∧ 0 < A ∧
      ∀ z : ℂ, A⁻¹ ≤ massRadius (densityMeasure w) z ∧ massRadius (densityMeasure w) z ≤ A := by
  obtain ⟨Cd, A, hμ, hA, hρ⟩ := isDoublingMeasure_of_rpow_comparable (W := w) (γ := 0) (c := ε)
    (C := M) (by norm_num) hε hw fun z _ ↦ by simpa only [Real.rpow_zero, mul_one] using hwb z
  refine ⟨Cd, A, hμ, hA, fun z ↦ ?_⟩
  have h := hρ z
  simp only [neg_zero, zero_div, Real.rpow_zero, mul_one] at h
  exact h

/-! ## `φ(z) = |z|^β` (p. 863) -/

/-- The Riesz measure `Δ|z|^β = β² |z|^{β-2} dm`. -/
def rpowDensity (β : ℝ) : Measure ℂ :=
  volume.withDensity fun z ↦ ENNReal.ofReal (β ^ 2 * ‖z‖ ^ (β - 2))

/-- **The canonical examples** (p. 863): for `β > 0`, `φ(z) = |z|^β` is a doubling weight, with
`Δφ = β²|z|^{β-2} dm` and `ρ(z) ≃ (1 + |z|)^{1-β/2}`. -/
theorem example_rpow {β : ℝ} (hβ : 0 < β) :
    IsDoublingWeight (fun z ↦ ‖z‖ ^ β) (rpowDensity β) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, A⁻¹ * (1 + ‖z‖) ^ (1 - β / 2) ≤ massRadius (rpowDensity β) z ∧
        massRadius (rpowDensity β) z ≤ A * (1 + ‖z‖) ^ (1 - β / 2) := by
  let W : ℂ → ℝ := fun z ↦ β ^ 2 * ‖z‖ ^ (β - 2)
  have hnp : Measurable (fun z : ℂ ↦ ‖z‖ ^ (β - 2)) := continuous_norm.measurable.pow_const _
  have hWm : Measurable W := measurable_const.mul hnp
  have hW0 : ∀ z, 0 ≤ W z := fun z ↦ by positivity
  obtain ⟨Cd, A, hd, hA, hρ⟩ := isDoublingMeasure_of_rpow_comparable (W := W) (γ := β - 2)
    (c := β ^ 2) (C := β ^ 2) (by linarith) (by positivity) hWm fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  have hΔ : ∀ z : ℂ, z ≠ 0 → Laplacian.laplacian (fun z : ℂ ↦ ‖z‖ ^ β) z = W z :=
    fun _ hz ↦ Calc.laplacian_norm_rpow β hz
  have hae : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0 := by simp [ae_iff, measure_singleton]
  have hloc : LocallyIntegrable (fun z ↦ Laplacian.laplacian (fun z : ℂ ↦ ‖z‖ ^ β) z) :=
    (Calc.locallyIntegrable_of_withDensity_ball_lt_top hWm hW0 hd.measure_ball_lt_top).congr
      (by filter_upwards [hae] with z hz using (hΔ z hz).symm)
  have hsw := isSubharmonicWeight_of_contDiffOn_compl (a := 0)
    (continuous_norm.rpow_const fun _ ↦ Or.inr hβ.le)
    (fun z hz ↦ (Calc.contDiffAt_norm_rpow β (mem_compl_singleton_iff.1 hz)).contDiffWithinAt)
    (fun z hz ↦ by rw [hΔ z hz]; exact hW0 z) hloc
  have hμ : (volume.withDensity fun z ↦
      ENNReal.ofReal (Laplacian.laplacian (fun z : ℂ ↦ ‖z‖ ^ β) z)) = rpowDensity β := by
    refine withDensity_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hΔ z hz]
  rw [hμ] at hsw
  have e : -(β - 2) / 2 = 1 - β / 2 := by ring
  refine ⟨⟨hsw, ⟨Cd, hd.doublingWith⟩, hd.ne_zero⟩, A, hA, fun z ↦ ?_⟩
  rw [← e]
  exact hρ z

/-! ## `φ(z) = |z| k(arg z)` (p. 863) -/

/-- The `1`-homogeneous weight `φ(z) = |z| k(arg z)`. -/
def homogeneousWeight (k : ℝ → ℝ) (z : ℂ) : ℝ :=
  ‖z‖ * k (arg z)

/-- Its Riesz measure `Δφ = (k + k'')(arg z) |z|^{-1} dm`. -/
def homogeneousDensity (k : ℝ → ℝ) : Measure ℂ :=
  volume.withDensity fun z ↦ ENNReal.ofReal ((k (arg z) + deriv (deriv k) (arg z)) / ‖z‖)

/-- **The weights of [LS94]** (p. 863): if `k` is `C²`, `2π`-periodic and `0 < a ≤ k + k'' ≤ b`
(i.e. `k` is trigonometrically strictly convex, as the paper says on pp. 862 and 866; for the
support
function `k` of a convex `G`, `k + k''` is the radius of curvature of `∂G`, so this is "the
curvature
of `∂G` is bounded above and below", NOTEBOOK N-172), then `φ(z) = |z| k(arg z)` is a doubling
weight with `Δφ = (k + k'')(arg z) |z|^{-1} dm` and `ρ(z) ≃ (1 + |z|)^{1/2}`. -/
theorem example_homogeneous {k : ℝ → ℝ} (hk : ContDiff ℝ 2 k) (hper : Function.Periodic k (2 *
    Real.pi))
    {a b : ℝ} (ha : 0 < a) (hab : ∀ θ, a ≤ k θ + deriv (deriv k) θ ∧ k θ + deriv (deriv k) θ ≤ b) :
    IsDoublingWeight (homogeneousWeight k) (homogeneousDensity k) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ,
        A⁻¹ * (1 + ‖z‖) ^ (1 / 2 : ℝ) ≤ massRadius (homogeneousDensity k) z ∧
          massRadius (homogeneousDensity k) z ≤ A * (1 + ‖z‖) ^ (1 / 2 : ℝ) := by
  let W : ℂ → ℝ := fun z ↦ (k (arg z) + deriv (deriv k) (arg z)) / ‖z‖
  have hk2 : Continuous (deriv (deriv k)) :=
    (contDiff_succ_iff_deriv.1 hk).2.2.continuous_deriv le_rfl
  have hWm : Measurable W :=
    ((hk.continuous.measurable.comp measurable_arg).add
      (hk2.measurable.comp measurable_arg)).div continuous_norm.measurable
  have hW0 : ∀ z, 0 ≤ W z := fun z ↦ div_nonneg (ha.le.trans (hab (arg z)).1) (norm_nonneg z)
  have hWb : ∀ z : ℂ, z ≠ 0 → a * ‖z‖ ^ (-1 : ℝ) ≤ W z ∧ W z ≤ b * ‖z‖ ^ (-1 : ℝ) := by
    intro z hz
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, ← div_eq_mul_inv]
    exact ⟨div_le_div_of_nonneg_right (hab _).1 hn.le, div_le_div_of_nonneg_right (hab _).2 hn.le⟩
  obtain ⟨Cd, A, hd, hA, hρ⟩ := isDoublingMeasure_of_rpow_comparable (W := W) (γ := -1)
    (c := a) (C := b) (by norm_num) ha hWm hWb
  have hΔ : ∀ z : ℂ, z ≠ 0 → Laplacian.laplacian (homogeneousWeight k) z = W z :=
    fun _ hz ↦ (Calc.contDiffAt_laplacian_homogeneous hk hper hz).2
  have hae : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0 := by simp [ae_iff, measure_singleton]
  have hloc : LocallyIntegrable (fun z ↦ Laplacian.laplacian (homogeneousWeight k) z) :=
    (Calc.locallyIntegrable_of_withDensity_ball_lt_top hWm hW0 hd.measure_ball_lt_top).congr
      (by filter_upwards [hae] with z hz using (hΔ z hz).symm)
  have hsw := isSubharmonicWeight_of_contDiffOn_compl (φ := homogeneousWeight k) (a := 0)
    (Calc.continuous_homogeneous hk hper)
    (fun z hz ↦ (Calc.contDiffAt_laplacian_homogeneous hk hper
      (mem_compl_singleton_iff.1 hz)).1.contDiffWithinAt)
    (fun z hz ↦ by rw [hΔ z hz]; exact hW0 z) hloc
  have hμ : (volume.withDensity fun z ↦
      ENNReal.ofReal (Laplacian.laplacian (homogeneousWeight k) z)) = homogeneousDensity k := by
    refine withDensity_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hΔ z hz]
  rw [hμ] at hsw
  have e : -(-1 : ℝ) / 2 = 1 / 2 := by norm_num
  refine ⟨⟨hsw, ⟨Cd, hd.doublingWith⟩, hd.ne_zero⟩, A, hA, fun z ↦ ?_⟩
  rw [← e]
  exact hρ z

/-- **`ρ(z) ≃ √|z|`** (p. 863), for `|z| ≥ 1` (NOTEBOOK N-171: not near `0`, where `ρ(0) > 0`). -/
theorem example_homogeneous_sqrt {k : ℝ → ℝ} (hk : ContDiff ℝ 2 k)
    (hper : Function.Periodic k (2 * Real.pi)) {a b : ℝ} (ha : 0 < a)
    (hab : ∀ θ, a ≤ k θ + deriv (deriv k) θ ∧ k θ + deriv (deriv k) θ ≤ b) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, 1 ≤ ‖z‖ →
      A⁻¹ * Real.sqrt ‖z‖ ≤ massRadius (homogeneousDensity k) z ∧
        massRadius (homogeneousDensity k) z ≤ A * Real.sqrt ‖z‖ := by
  obtain ⟨-, A, hA, hρ⟩ := example_homogeneous hk hper ha hab
  refine ⟨A * Real.sqrt 2, by positivity, fun z hz ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hρ z
  rw [← Real.sqrt_eq_rpow] at h1 h2
  have l1 : Real.sqrt ‖z‖ ≤ Real.sqrt (1 + ‖z‖) := Real.sqrt_le_sqrt (by linarith)
  have l2 : Real.sqrt (1 + ‖z‖) ≤ Real.sqrt 2 * Real.sqrt ‖z‖ := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs2 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  constructor
  · calc (A * Real.sqrt 2)⁻¹ * Real.sqrt ‖z‖ ≤ A⁻¹ * Real.sqrt ‖z‖ := by
          gcongr
          exact le_mul_of_one_le_right hA.le hs2
      _ ≤ A⁻¹ * Real.sqrt (1 + ‖z‖) := by gcongr
      _ ≤ _ := h1
  · calc _ ≤ A * Real.sqrt (1 + ‖z‖) := h2
      _ ≤ A * (Real.sqrt 2 * Real.sqrt ‖z‖) := by gcongr
      _ = A * Real.sqrt 2 * Real.sqrt ‖z‖ := by ring

/-- The squared norm of the space `𝓕_G` of the introduction:
`∫ |f|² e^{-2k(arg z)|z|} |z|^{-1/2} dm`. -/
def normSqFG (k : ℝ → ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * homogeneousWeight k z) * ‖z‖ ^ (-(1 / 2 : ℝ)))

/-- **`𝓕_G` is one of our spaces** (p. 863): there is a doubling weight `ψ` such that the norm of
`𝓕_G` is equivalent to that of `F²_ψ` on entire functions. -/
theorem example_FG {k : ℝ → ℝ} (hk : ContDiff ℝ 2 k) (hper : Function.Periodic k (2 * Real.pi))
    {a b : ℝ} (ha : 0 < a) (hab : ∀ θ, a ≤ k θ + deriv (deriv k) θ ∧ k θ + deriv (deriv k) θ ≤ b) :
    ∃ (ψ : ℂ → ℝ) (ν : Measure ℂ) (C : ℝ), 0 < C ∧ IsDoublingWeight ψ ν ∧
      ∀ f : ℂ → ℂ, Differentiable ℂ f →
        ENNReal.ofReal C⁻¹ * normSqFG k f ≤ fockNorm ψ ν 2 f ^ 2 ∧
          fockNorm ψ ν 2 f ^ 2 ≤ ENNReal.ofReal C * normSqFG k f := by
  obtain ⟨hφ, A, hA, hρ⟩ := example_homogeneous hk hper ha hab
  exact ExMeasure.fockNorm_two_equiv_FG hφ hA hρ

/-! ## The case `α = -2` (p. 863, NOTEBOOK N-06) -/

/-- **`α = -2`, one inclusion** (p. 863): for every doubling weight,
`∫ |f|^p e^{-pφ} dΔφ ≲ ‖f‖^p_{F^p_φ}` for entire `f`. -/
theorem alpha_neg_two_le (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ)
    (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ, Differentiable ℂ f →
      ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) ∂μ ≤
        ENNReal.ofReal C * fockNorm φ μ (ENNReal.ofReal p) f ^ p :=
  ExMeasure.alpha_neg_two_le_aux φ μ hφ p hp

/-- **`α = -2`, the other inclusion when `Δφ ≳ ρ^{-2} dm`** (p. 863, N-06): if `ρ^{-2} dm ≤ K Δφ`,
then `‖f‖^p_{F^p_φ} ≤ K ∫ |f|^p e^{-pφ} dΔφ` (for continuous `φ`, `f`: the `eLpNorm` of a function
that is not a.e. strongly measurable is `∞`). -/
theorem alpha_neg_two_ge {φ : ℂ → ℝ} (hφ : Continuous φ) (μ : Measure ℂ) {K : ℝ}
    (hσ : sigmaMeasure μ ≤ ENNReal.ofReal K • μ) (p : ℝ) (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : Continuous f) :
    fockNorm φ μ (ENNReal.ofReal p) f ^ p ≤
      ENNReal.ofReal K * ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) ∂μ := by
  rw [ExMeasure.fockNorm_rpow_eq hφ μ (one_pos.trans_le hp) hf]
  calc ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) ∂(sigmaMeasure μ)
      ≤ ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) ∂(ENNReal.ofReal K • μ) :=
        lintegral_mono' hσ le_rfl
    _ = ENNReal.ofReal K * ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) ∂μ := by
        rw [lintegral_smul_measure, smul_eq_mul]

/-- **`α = -2` for regular weights** (p. 863, N-06; e.g. the regularised weights of Theorem 14):
`‖f‖^p_{F^p_φ} ≲ ∫ |f|^p e^{-pφ} dΔφ`. -/
theorem alpha_neg_two_regular {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ, Differentiable ℂ f →
      fockNorm φ (densityMeasure w) (ENNReal.ofReal p) f ^ p ≤
        ENNReal.ofReal C *
          ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) ∂(densityMeasure w) :=
  ⟨K, one_pos.trans_le hφ.one_le, fun _ hf ↦
    alpha_neg_two_ge (continuousOn_univ.1 hφ.doublingWeight.weight.continuousOn) _
      (ExMeasure.sigmaMeasure_le_of_isRegularWeight hφ) p hp hf.continuous⟩

/-! ## A counterexample for the Appendix (NOTEBOOK N-168) -/

/-- The Appendix (p. 911) bounds `P_η = f_η/(z - η)` using
`ρ(η)/ρ(z) ≲ (|z - η|/ρ(η))^{1-δ}` for `z ∉ D(η)`, attributed to Lemma 2.  This fails for
`φ = |z|^{12}` and `η = 0`, where `ρ(z) ≃ |z|^{-5}` at infinity. -/
theorem appendix_lemma2_step_false :
    ¬ ∃ C δ : ℝ, 0 < δ ∧ ∀ z : ℂ, massRadius (rpowDensity 12) 0 ≤ ‖z‖ →
      massRadius (rpowDensity 12) 0 / massRadius (rpowDensity 12) z ≤
        C * (‖z‖ / massRadius (rpowDensity 12) 0) ^ (1 - δ) := by
  obtain ⟨-, A, hA, hρ⟩ := example_rpow (β := 12) (by norm_num)
  exact ExMeasure.not_exists_ratio_le_rpow hA (by norm_num) hρ

end MMO
