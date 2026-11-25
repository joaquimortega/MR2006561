/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.SampInt.Basic

/-!
# M13, the smooth radial cut-off and the product rule for `∂̄`

Blueprint: `blueprint/M13_SampInt.md`, §4.9.

The cut-off is `X(z) = smoothTransition((R₂² - |z|²)/(R₂² - R₁²))`, which is globally smooth
(the blueprint's `smoothTransition((R₂ - |z|)/(R₂ - R₁))` is smooth only away from `0`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

namespace SampIntAux

/-- `smoothTransition` has a bounded derivative, which vanishes on `(-∞, 0)`. -/
theorem exists_abs_deriv_smoothTransition_le :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ t, |deriv Real.smoothTransition t| ≤ M) ∧
      ∀ t, t < 0 → deriv Real.smoothTransition t = 0 := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hneg : ∀ t, t < 0 → deriv Real.smoothTransition t = 0 := by
    intro t ht
    have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦
        Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
    rw [h.deriv_eq, deriv_const]
  have hpos : ∀ t, 1 < t → deriv Real.smoothTransition t = 0 := by
    intro t ht
    have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
        Real.smoothTransition.one_of_one_le (le_of_lt hs)
    rw [h.deriv_eq, deriv_const]
  refine ⟨max M₀ 0, le_max_right _ _, fun t ↦ ?_, hneg⟩
  rcases lt_or_ge t 0 with h0 | h0
  · rw [hneg t h0, abs_zero]; exact le_max_right _ _
  rcases le_or_gt t 1 with h1 | h1
  · exact (hM₀ t ⟨h0, h1⟩).trans (le_max_left _ _)
  · rw [hpos t h1, abs_zero]; exact le_max_right _ _

/-- `|∂̄ g| ≤ ‖Dg‖`. -/
theorem norm_dbar_le {g : ℂ → ℂ} {z : ℂ} : ‖dbar g z‖ ≤ ‖fderiv ℝ g z‖ := by
  unfold dbar
  have h1 := (fderiv ℝ g z).le_opNorm 1
  have h2 := (fderiv ℝ g z).le_opNorm I
  rw [norm_one, mul_one] at h1
  rw [Complex.norm_I, mul_one] at h2
  calc ‖(1 / 2 : ℂ) * (fderiv ℝ g z 1 + I * fderiv ℝ g z I)‖
      ≤ 1 / 2 * (‖fderiv ℝ g z 1‖ + ‖fderiv ℝ g z I‖) := by
        rw [norm_mul]
        gcongr
        · simp
        · refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ 1 / 2 * (‖fderiv ℝ g z‖ + ‖fderiv ℝ g z‖) := by gcongr
    _ = ‖fderiv ℝ g z‖ := by ring

/-- The smooth radial cut-off (statement of `MMO.exists_cutoff`). -/
theorem exists_cutoff_aux : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ R₁ R₂ : ℝ, 0 < R₁ → R₁ < R₂ →
    ∃ X : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) X ∧ (∀ z, 0 ≤ X z ∧ X z ≤ 1) ∧
      (∀ z, ‖z‖ ≤ R₁ → X z = 1) ∧ (∀ z, R₂ ≤ ‖z‖ → X z = 0) ∧
      ∀ z, ‖dbar (fun ζ ↦ (X ζ : ℂ)) z‖ ≤ C₀ / (R₂ - R₁) := by
  obtain ⟨M, hM0, hM, hneg⟩ := exists_abs_deriv_smoothTransition_le
  refine ⟨2 * M + 1, by positivity, fun R₁ R₂ hR₁ hR₁₂ ↦ ?_⟩
  set D : ℝ := R₂ ^ 2 - R₁ ^ 2 with hD
  have hD0 : 0 < D := by rw [hD]; nlinarith
  set h : ℂ → ℝ := fun z ↦ D⁻¹ * (R₂ ^ 2 - ‖z‖ ^ 2)
  set X : ℂ → ℝ := fun z ↦ Real.smoothTransition (h z)
  have hhd : ContDiff ℝ (⊤ : ℕ∞) h :=
    contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))
  refine ⟨X, (Real.smoothTransition.contDiff (n := ⊤)).comp hhd, fun z ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun z hz ↦ ?_,
    fun z hz ↦ ?_, fun z ↦ ?_⟩
  · refine Real.smoothTransition.one_of_one_le ?_
    change 1 ≤ D⁻¹ * (R₂ ^ 2 - ‖z‖ ^ 2)
    rw [inv_mul_eq_div, le_div_iff₀ hD0, one_mul, hD]
    nlinarith [norm_nonneg z]
  · refine Real.smoothTransition.zero_of_nonpos ?_
    change D⁻¹ * (R₂ ^ 2 - ‖z‖ ^ 2) ≤ 0
    rw [inv_mul_eq_div]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hD0.le
    nlinarith
  -- the derivative
  set A : ℂ →L[ℝ] ℝ := (innerSL ℝ z).comp (ContinuousLinearMap.id ℝ ℂ)
  have hhz : HasFDerivAt h (D⁻¹ • -((2 : ℕ) • A)) z :=
    (((hasFDerivAt_id z).norm_sq).const_sub (R₂ ^ 2)).const_mul D⁻¹
  have hnorm_h' : ‖D⁻¹ • -((2 : ℕ) • A)‖ ≤ D⁻¹ * (2 * ‖z‖) := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_pos.2 hD0).le]
    gcongr
    refine norm_nsmul_le.trans ?_
    rw [Nat.cast_ofNat]
    gcongr
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    calc ‖z‖ * ‖ContinuousLinearMap.id ℝ ℂ‖ ≤ ‖z‖ * 1 := by
          gcongr; exact ContinuousLinearMap.norm_id_le
      _ = ‖z‖ := mul_one _
  have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (h z)) (h z) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hXz := hst.comp_hasFDerivAt z hhz
  have hgz := (Complex.ofRealCLM.hasFDerivAt (x := X z)).comp z hXz
  refine norm_dbar_le.trans ?_
  have hfd : fderiv ℝ (fun ζ ↦ (X ζ : ℂ)) z =
      Complex.ofRealCLM.comp (deriv Real.smoothTransition (h z) • (D⁻¹ • -((2 : ℕ) • A))) :=
    hgz.fderiv
  rw [hfd]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hof : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have hR : 0 < R₂ - R₁ := by linarith
  rcases le_or_gt ‖z‖ R₂ with hz | hz
  · have h1 : ‖deriv Real.smoothTransition (h z) • (D⁻¹ • -((2 : ℕ) • A))‖ ≤
        M * (D⁻¹ * (2 * R₂)) := by
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
      · exact hM _
      · exact hnorm_h'.trans (by gcongr)
    have h2 : M * (D⁻¹ * (2 * R₂)) = 2 * M * (R₂ / (R₂ + R₁)) / (R₂ - R₁) := by
      rw [hD, show R₂ ^ 2 - R₁ ^ 2 = (R₂ - R₁) * (R₂ + R₁) by ring]
      field_simp
    have h3 : R₂ / (R₂ + R₁) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc ‖Complex.ofRealCLM‖ * ‖deriv Real.smoothTransition (h z) • (D⁻¹ • -((2 : ℕ) • A))‖
        ≤ 1 * (M * (D⁻¹ * (2 * R₂))) := by gcongr
      _ = 2 * M * (R₂ / (R₂ + R₁)) / (R₂ - R₁) := by rw [one_mul, h2]
      _ ≤ 2 * M * 1 / (R₂ - R₁) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) hR.le
      _ ≤ (2 * M + 1) / (R₂ - R₁) := div_le_div_of_nonneg_right (by linarith) hR.le
  · have hneg' : h z < 0 := by
      change D⁻¹ * (R₂ ^ 2 - ‖z‖ ^ 2) < 0
      rw [inv_mul_eq_div]
      refine div_neg_of_neg_of_pos ?_ hD0
      nlinarith
    rw [hneg _ hneg', zero_smul, norm_zero, mul_zero]
    exact div_nonneg (by positivity) hR.le

/-- The product rule `∂̄(f X) = f ∂̄X` (statement of `MMO.isWeakDbarSol_mul_smooth`). -/
theorem isWeakDbarSol_mul_smooth_aux {f : ℂ → ℂ} (hf : Differentiable ℂ f) {X : ℂ → ℝ}
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) :
    IsWeakDbarSol univ (fun z ↦ f z * (X z : ℂ)) (fun z ↦ f z * dbar (fun ζ ↦ (X ζ : ℂ)) z) := by
  have hf1 : ContDiff ℝ 1 f := (hf.contDiff (n := 1)).restrict_scalars ℝ
  have hX1 : ContDiff ℝ 1 (fun ζ ↦ (X ζ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hX.of_le (by exact_mod_cast le_top))
  have hu : ContDiff ℝ 1 (fun z ↦ f z * (X z : ℂ)) := hf1.mul hX1
  have h := OC.isWeakDbarSol_of_contDiffOn isOpen_univ hu.contDiffOn
  refine OC.IsWeakDbarSol.congr isOpen_univ h fun z _ ↦ ?_
  change OC.dbar (fun w ↦ f w * (X w : ℂ)) z = f z * OC.dbar (fun ζ ↦ (X ζ : ℂ)) z
  rw [OC.dbar_mul (hf1.differentiable one_ne_zero z) (hX1.differentiable one_ne_zero z),
    OC.dbar_eq_zero_of_differentiableAt (hf z), zero_mul, zero_add]

end SampIntAux

end MMO
