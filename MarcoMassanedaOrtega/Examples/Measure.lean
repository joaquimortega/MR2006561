/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.WeightedSpaces
import MarcoMassanedaOrtega.Local

/-!
# M23 — auxiliary lemmas for the measure-theoretic examples (blueprint §2.2, §2.5–§2.7)

Blueprint: `blueprint/M23_Examples.md`.

* §2.2: a density comparable to `|z|^γ`, `γ > -2`, gives `μ(D(z,r)) ≃ V(z,r) = r² max(|z|,r)^γ`
  (`ExMeasure.measure_ball_rpow_bounds`), from which `isDoublingMeasure_of_rpow_comparable`
  follows (`ExMeasure.isDoublingMeasure_of_rpow_bounds`).
* §2.6: `‖f‖^p_{F^p_φ} = ∫ |f|^p e^{-pφ} dσ` (`ExMeasure.fockNorm_rpow_eq`); the Tonelli argument
  for `α = -2` (`ExMeasure.alpha_neg_two_le_aux`); `σ ≤ K · w dm` for regular weights
  (`ExMeasure.sigmaMeasure_le_of_isRegularWeight`).
* §2.7: `ρ(z) ≃ (1 + |z|)^e`, `e ≤ -2`, refutes the inequality used in the Appendix
  (`ExMeasure.not_exists_ratio_le_rpow`).
* §2.5: `|z|^{-1/2}` and `(1 + |z|)^{-1/2}` give equivalent norms on entire functions
  (`ExMeasure.lintegral_FG_le`, `ExMeasure.lintegral_FG_ge`), and the comparison with the `F²_ψ`
  of `weightedSpace` (`ExMeasure.fockNorm_two_equiv_FG`).

These lemmas do not use the statements of `Examples.lean`; the two that need `example_rpow` and
`example_homogeneous` take their conclusions as hypotheses.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO.ExMeasure

/-! ## Real-variable inequalities -/

/-- If `a ≤ x ≤ a⁻¹` (`0 < a`), then `a^{|γ|} ≤ x^γ ≤ (a⁻¹)^{|γ|}`. -/
theorem rpow_mem_of_mem_Icc {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxa : x ≤ a⁻¹) (γ : ℝ) :
    a ^ |γ| ≤ x ^ γ ∧ x ^ γ ≤ a⁻¹ ^ |γ| := by
  have hx : 0 < x := ha.trans_le hax
  have h1 : |Real.log x| ≤ -Real.log a := by
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [Real.log_le_log ha hax]
    · have := Real.log_le_log hx hxa
      rwa [Real.log_inv] at this
  have h2 : |Real.log x * γ| ≤ -Real.log a * |γ| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have h3 := abs_le.1 h2
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos (inv_pos.2 ha),
    Real.log_inv]
  constructor
  · exact Real.exp_le_exp.2 (by linarith)
  · exact Real.exp_le_exp.2 (by linarith)

/-- If `y/4 ≤ x ≤ 4y`, then `4^{-|γ|} y^γ ≤ x^γ ≤ 4^{|γ|} y^γ`. -/
theorem rpow_comparable {x y : ℝ} (hy : 0 < y) (h1 : y / 4 ≤ x) (h2 : x ≤ 4 * y) (γ : ℝ) :
    (1 / 4) ^ |γ| * y ^ γ ≤ x ^ γ ∧ x ^ γ ≤ 4 ^ |γ| * y ^ γ := by
  have hx : 0 < x := (by positivity : 0 < y / 4).trans_le h1
  have hq1 : 1 / 4 ≤ x / y := by rw [le_div_iff₀ hy]; linarith
  have hq2 : x / y ≤ (1 / 4)⁻¹ := by rw [div_le_iff₀ hy]; norm_num; linarith
  obtain ⟨l, u⟩ := rpow_mem_of_mem_Icc (by norm_num) hq1 hq2 γ
  have hxy : x ^ γ = (x / y) ^ γ * y ^ γ := by
    rw [← Real.mul_rpow (div_pos hx hy).le hy.le, div_mul_cancel₀ _ hy.ne']
  have hyγ : 0 < y ^ γ := Real.rpow_pos_of_pos hy γ
  norm_num at u
  rw [hxy]
  exact ⟨mul_le_mul_of_nonneg_right l hyγ.le, mul_le_mul_of_nonneg_right u hyγ.le⟩

/-! ## The comparison volume `V(z, r) = r² max(|z|, r)^γ` -/

/-- `V(z, r) = r² max(|z|, r)^γ`, the size of `μ(D(z, r))` for a density `≃ |ζ|^γ`. -/
def rpowVol (γ : ℝ) (z : ℂ) (r : ℝ) : ℝ :=
  r ^ 2 * max ‖z‖ r ^ γ

theorem rpowVol_pos (γ : ℝ) (z : ℂ) {r : ℝ} (hr : 0 < r) : 0 < rpowVol γ z r :=
  mul_pos (pow_pos hr 2) (Real.rpow_pos_of_pos (lt_max_of_lt_right hr) γ)

/-- Doubling of `V`: `V(z, 2r) ≤ 4 · 4^{|γ|} V(z, r)`. -/
theorem rpowVol_two_mul_le (γ : ℝ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    rpowVol γ z (2 * r) ≤ 4 * 4 ^ |γ| * rpowVol γ z r := by
  have hM : 0 < max ‖z‖ r := lt_max_of_lt_right hr
  have h1 : max ‖z‖ r / 4 ≤ max ‖z‖ (2 * r) := by
    have : max ‖z‖ r ≤ max ‖z‖ (2 * r) := max_le_max le_rfl (by linarith)
    linarith
  have h2 : max ‖z‖ (2 * r) ≤ 4 * max ‖z‖ r := by
    refine max_le ?_ ?_
    · linarith [le_max_left ‖z‖ r]
    · linarith [le_max_right ‖z‖ r]
  have := (rpow_comparable hM h1 h2 γ).2
  unfold rpowVol
  calc (2 * r) ^ 2 * max ‖z‖ (2 * r) ^ γ = 4 * r ^ 2 * max ‖z‖ (2 * r) ^ γ := by ring
    _ ≤ 4 * r ^ 2 * (4 ^ |γ| * max ‖z‖ r ^ γ) := by gcongr
    _ = 4 * 4 ^ |γ| * (r ^ 2 * max ‖z‖ r ^ γ) := by ring

/-- Growth of `V`: `V(z, L r) ≥ L^m V(z, r)` for `L ≥ 1`, with `m = 2 + min(γ, 0) > 0`. -/
theorem rpowVol_mul_ge (γ : ℝ) (z : ℂ) {r L : ℝ} (hr : 0 < r) (hL : 1 ≤ L) :
    L ^ (2 + min γ 0) * rpowVol γ z r ≤ rpowVol γ z (L * r) := by
  have hL0 : 0 < L := one_pos.trans_le hL
  set M₁ := max ‖z‖ r with hM₁
  set M₂ := max ‖z‖ (L * r) with hM₂
  have hM₁0 : 0 < M₁ := lt_max_of_lt_right hr
  have hr' : r ≤ L * r := le_mul_of_one_le_left hr.le hL
  have h12 : M₁ ≤ M₂ := max_le_max le_rfl hr'
  have h21 : M₂ ≤ L * M₁ := by
    refine max_le ?_ ?_
    · exact (le_max_left ‖z‖ r).trans (le_mul_of_one_le_left hM₁0.le hL)
    · exact mul_le_mul_of_nonneg_left (le_max_right ‖z‖ r) hL0.le
  set q := M₂ / M₁ with hq
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ hM₁0]; linarith
  have hqL : q ≤ L := by rw [hq, div_le_iff₀ hM₁0]; linarith
  have hM₂q : M₂ = q * M₁ := by rw [hq, div_mul_cancel₀ _ hM₁0.ne']
  have hqγ : L ^ min γ 0 ≤ q ^ γ :=
    (Real.rpow_le_rpow_of_nonpos (by linarith) hqL (min_le_right _ _)).trans
      (Real.rpow_le_rpow_of_exponent_le hq1 (min_le_left _ _))
  unfold rpowVol
  rw [← hM₁, ← hM₂, hM₂q, Real.mul_rpow (by linarith) hM₁0.le, Real.rpow_add hL0,
    Real.rpow_two]
  calc L ^ 2 * L ^ min γ 0 * (r ^ 2 * M₁ ^ γ) = L ^ 2 * r ^ 2 * (L ^ min γ 0 * M₁ ^ γ) := by
        ring
    _ ≤ L ^ 2 * r ^ 2 * (q ^ γ * M₁ ^ γ) := by gcongr
    _ = (L * r) ^ 2 * (q ^ γ * M₁ ^ γ) := by ring

/-- At the scale `r₀ = (1 + |z|)^{-γ/2}`, `V(z, r₀) ≃ 1` (for `γ > -2`). -/
theorem rpowVol_scale_bounds {γ : ℝ} (hγ : -2 < γ) :
    ∃ k₁ k₂ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧ ∀ z : ℂ,
      k₁ ≤ rpowVol γ z ((1 + ‖z‖) ^ (-γ / 2)) ∧ rpowVol γ z ((1 + ‖z‖) ^ (-γ / 2)) ≤ k₂ := by
  set q₀ : ℝ := min (1 / 2) ((2 : ℝ) ^ (-γ / 2 - 1))
  have hq₀0 : 0 < q₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hq₀1 : q₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  refine ⟨q₀ ^ |γ|, q₀⁻¹ ^ |γ|, Real.rpow_pos_of_pos hq₀0 _,
    Real.rpow_pos_of_pos (inv_pos.2 hq₀0) _, fun z ↦ ?_⟩
  set t := 1 + ‖z‖
  have ht1 : 1 ≤ t := by linarith [norm_nonneg z]
  have ht0 : 0 < t := by linarith
  set r₀ := t ^ (-γ / 2) with hr₀
  have hr₀0 : 0 < r₀ := Real.rpow_pos_of_pos ht0 _
  set M := max ‖z‖ r₀ with hM
  have hM0 : 0 < M := lt_max_of_lt_right hr₀0
  -- `V(z, r₀) = (M / t)^γ`
  have hV : rpowVol γ z r₀ = (M / t) ^ γ := by
    unfold rpowVol
    rw [← hM, Real.div_rpow hM0.le ht0.le, ← Real.rpow_natCast, hr₀, ← Real.rpow_mul ht0.le]
    rw [show -γ / 2 * ((2 : ℕ) : ℝ) = -γ by push_cast; ring, Real.rpow_neg ht0.le]
    ring
  -- `q₀ t ≤ M ≤ t`
  have hMt : M ≤ t := by
    refine max_le (by linarith) ?_
    calc r₀ ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
      _ = t := Real.rpow_one t
  have hMq : q₀ * t ≤ M := by
    rcases le_or_gt 1 ‖z‖ with hz | hz
    · calc q₀ * t ≤ 1 / 2 * t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht0.le
        _ ≤ ‖z‖ := by linarith
        _ ≤ M := le_max_left _ _
    · have ht2 : t ≤ 2 := by linarith
      have h1 : (2 : ℝ) ^ (-γ / 2 - 1) ≤ t ^ (-γ / 2 - 1) :=
        Real.rpow_le_rpow_of_nonpos ht0 ht2 (by linarith)
      have h2 : t ^ (-γ / 2 - 1) * t = r₀ := by
        rw [Real.rpow_sub ht0, Real.rpow_one, div_mul_cancel₀ _ ht0.ne']
      calc q₀ * t ≤ (2 : ℝ) ^ (-γ / 2 - 1) * t :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) ht0.le
        _ ≤ t ^ (-γ / 2 - 1) * t := mul_le_mul_of_nonneg_right h1 ht0.le
        _ = r₀ := h2
        _ ≤ M := le_max_right _ _
  have hlo : q₀ ≤ M / t := by rw [le_div_iff₀ ht0]; exact hMq
  have hhi : M / t ≤ q₀⁻¹ := by
    rw [div_le_iff₀ ht0]
    calc M ≤ t := hMt
      _ ≤ q₀⁻¹ * t := le_mul_of_one_le_left ht0.le (one_le_inv₀ hq₀0 |>.2 hq₀1)
  rw [hV]
  exact rpow_mem_of_mem_Icc hq₀0 hlo hhi γ

/-! ## Polar coordinates -/

/-- `∫_{D(0,R)} |ζ|^γ dm = 2π R^{γ+2}/(γ+2)` for `γ > -2`. -/
theorem lintegral_ball_zero_norm_rpow {γ : ℝ} (hγ : -2 < γ) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal (‖z‖ ^ γ) =
      ENNReal.ofReal (2 * Real.pi * (R ^ (γ + 2) / (γ + 2))) := by
  have hF : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ γ) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const γ)
  have h := OC.lintegral_ball_comp_norm_sub 0 R hF
  simp only [sub_zero] at h
  rw [h]
  have h1 : ∫⁻ s in Ioo (0 : ℝ) R, ENNReal.ofReal s * ENNReal.ofReal (s ^ γ) =
      ∫⁻ s in Ioo (0 : ℝ) R, ENNReal.ofReal (s ^ (γ + 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [← ENNReal.ofReal_mul hs.1.le, Real.rpow_add hs.1, Real.rpow_one, mul_comm]
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ (γ + 1)) (Ioo 0 R) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (by linarith)).1).mono_set
      Ioo_subset_Ioc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) R)] fun s : ℝ ↦ s ^ (γ + 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact Real.rpow_nonneg hs.1.le _
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), sub_zero, ← ENNReal.ofReal_mul Real.two_pi_pos.le]
  congr 2
  ring_nf

/-! ## `μ(D(z, r)) ≃ V(z, r)` -/

/-- For `2 r < |z|`, the disc `D(z, r)` misses `D(0, max(|z|, r)/4)`. -/
private theorem ball_inter_small_eq_empty {z : ℂ} {r : ℝ} (hr : 0 < r) (h2r : 2 * r < ‖z‖) :
    ball z r ∩ ball (0 : ℂ) (max ‖z‖ r / 4) = ∅ := by
  have hMz : max ‖z‖ r = ‖z‖ := max_eq_left (by linarith)
  refine eq_empty_of_forall_notMem fun ζ hζ ↦ ?_
  have h1 := hζ.1
  have h2 := hζ.2
  rw [mem_ball, dist_eq_norm] at h1
  rw [mem_ball, dist_zero_right, hMz] at h2
  have := norm_le_norm_add_norm_sub' z ζ
  rw [norm_sub_rev] at this
  linarith

/-- The volume of `D(z, r) ∩ D(0, max(|z|, r)/4)` is at most `π r² / 4`. -/
private theorem volume_ball_inter_le {z : ℂ} {r : ℝ} (hr : 0 < r) :
    volume (ball z r ∩ ball (0 : ℂ) (max ‖z‖ r / 4)) ≤ ENNReal.ofReal (Real.pi * r ^ 2 / 4) := by
  have hM : 0 < max ‖z‖ r := lt_max_of_lt_right hr
  rcases lt_or_ge (2 * r) ‖z‖ with h2r | h2r
  · rw [ball_inter_small_eq_empty hr h2r, measure_empty]
    positivity
  · have hM2 : max ‖z‖ r ≤ 2 * r := max_le h2r (by linarith)
    calc volume (ball z r ∩ ball (0 : ℂ) (max ‖z‖ r / 4))
        ≤ volume (ball (0 : ℂ) (max ‖z‖ r / 4)) := measure_mono inter_subset_right
      _ = ENNReal.ofReal (Real.pi * (max ‖z‖ r / 4) ^ 2) :=
          OC.volume_ball_complex 0 (by positivity)
      _ ≤ ENNReal.ofReal (Real.pi * r ^ 2 / 4) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : (max ‖z‖ r / 4) ^ 2 ≤ r ^ 2 / 4 := by nlinarith
          nlinarith [Real.pi_pos]

/-- The volume of `D(z, r) ∖ D(0, max(|z|, r)/4)` is at least `3π r² / 4`. -/
private theorem volume_ball_sdiff_ge {z : ℂ} {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (3 / 4 * Real.pi * r ^ 2) ≤
      volume (ball z r \ ball (0 : ℂ) (max ‖z‖ r / 4)) := by
  have hvolball : volume (ball z r) = ENNReal.ofReal (Real.pi * r ^ 2) :=
    OC.volume_ball_complex z hr.le
  have hsplit := measure_inter_add_sdiff (μ := volume) (ball z r)
    (measurableSet_ball (x := (0 : ℂ)) (ε := max ‖z‖ r / 4))
  rw [hvolball] at hsplit
  refine ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (Real.pi * r ^ 2 / 4))
    ENNReal.ofReal_ne_top ?_
  calc ENNReal.ofReal (3 / 4 * Real.pi * r ^ 2) + ENNReal.ofReal (Real.pi * r ^ 2 / 4)
      = ENNReal.ofReal (Real.pi * r ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
    _ = volume (ball z r ∩ ball (0 : ℂ) (max ‖z‖ r / 4)) +
          volume (ball z r \ ball (0 : ℂ) (max ‖z‖ r / 4)) := hsplit.symm
    _ ≤ ENNReal.ofReal (Real.pi * r ^ 2 / 4) +
          volume (ball z r \ ball (0 : ℂ) (max ‖z‖ r / 4)) := by
        gcongr
        exact volume_ball_inter_le hr
    _ = volume (ball z r \ ball (0 : ℂ) (max ‖z‖ r / 4)) +
          ENNReal.ofReal (Real.pi * r ^ 2 / 4) := add_comm _ _

/-- The contribution of the small disc `D(0, max(|z|, r)/4)` to `μ(D(z, r))` (upper bound). -/
private theorem lintegral_inter_small_le {W : ℂ → ℝ} {γ C : ℝ} (hγ : -2 < γ) (hC : 0 < C)
    (hWb : ∀ z : ℂ, z ≠ 0 → W z ≤ C * ‖z‖ ^ γ) {z : ℂ} {r : ℝ} (hr : 0 < r) :
    ∫⁻ ζ in ball z r ∩ ball (0 : ℂ) (max ‖z‖ r / 4), ENNReal.ofReal (W ζ) ≤
      ENNReal.ofReal (C * (4 : ℝ) ^ |γ| * (Real.pi / (2 * (γ + 2))) * rpowVol γ z r) := by
  have hM : 0 < max ‖z‖ r := lt_max_of_lt_right hr
  set M := max ‖z‖ r with hMdef
  set B : Set ℂ := ball (0 : ℂ) (M / 4)
  set b₄ : ℝ := (4 : ℝ) ^ |γ|
  have hb₄0 : 0 < b₄ := by positivity
  have hsmall : 2 * r < ‖z‖ → ball z r ∩ B = ∅ := ball_inter_small_eq_empty hr
  have hγ2 : 0 < γ + 2 := by linarith
  rcases lt_or_ge (2 * r) ‖z‖ with h2r | h2r
  · rw [hsmall h2r, Measure.restrict_empty, lintegral_zero_measure]
    positivity
  have hM2 : M ≤ 2 * r := max_le h2r (by linarith)
  have hne : ∀ᵐ ζ : ℂ ∂volume, ζ ≠ 0 := by
    have : volume ({0} : Set ℂ) = 0 := measure_singleton 0
    exact measure_eq_zero_iff_ae_notMem.1 this
  have hpow : (M / 4) ^ (γ + 2) ≤ b₄ * M ^ γ * (r ^ 2 / 4) := by
    rw [Real.rpow_add (by positivity), Real.rpow_two]
    have h1 := (rpow_comparable hM (by linarith) (by linarith) γ (x := M / 4)).2
    have h2 : (M / 4) ^ 2 ≤ r ^ 2 / 4 := by nlinarith
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  calc ∫⁻ ζ in ball z r ∩ ball (0 : ℂ) (max ‖z‖ r / 4), ENNReal.ofReal (W ζ)
      ≤ ∫⁻ ζ in B, ENNReal.ofReal (W ζ) := lintegral_mono_set inter_subset_right
    _ ≤ ∫⁻ ζ in B, ENNReal.ofReal C * ENNReal.ofReal (‖ζ‖ ^ γ) := by
        refine setLIntegral_mono_ae (by fun_prop) ?_
        filter_upwards [hne] with ζ hζ _
        rw [← ENNReal.ofReal_mul hC.le]
        exact ENNReal.ofReal_le_ofReal (hWb ζ hζ)
    _ = ENNReal.ofReal C * ∫⁻ ζ in B, ENNReal.ofReal (‖ζ‖ ^ γ) :=
        lintegral_const_mul _ (by fun_prop)
    _ = ENNReal.ofReal C * ENNReal.ofReal (2 * Real.pi * ((M / 4) ^ (γ + 2) / (γ + 2))) := by
        rw [lintegral_ball_zero_norm_rpow hγ (by positivity)]
    _ ≤ ENNReal.ofReal C *
          ENNReal.ofReal (2 * Real.pi * (b₄ * M ^ γ * (r ^ 2 / 4) / (γ + 2))) := by
        gcongr
    _ = ENNReal.ofReal (C * b₄ * (Real.pi / (2 * (γ + 2))) * rpowVol γ z r) := by
        rw [← ENNReal.ofReal_mul hC.le, rpowVol, ← hMdef]
        congr 1
        field_simp
        ring

/-- **Key estimate** (blueprint §2.2): for a density `W` with `c|ζ|^γ ≤ W(ζ) ≤ C|ζ|^γ`
(`ζ ≠ 0`, `γ > -2`), `μ(D(z, r)) ≃ r² max(|z|, r)^γ` for all `z` and `r > 0`. -/
theorem measure_ball_rpow_bounds {W : ℂ → ℝ} {γ c C : ℝ} (hγ : -2 < γ) (hc : 0 < c)
    (hW : Measurable W) (hWb : ∀ z : ℂ, z ≠ 0 → c * ‖z‖ ^ γ ≤ W z ∧ W z ≤ C * ‖z‖ ^ γ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (z : ℂ) (r : ℝ), 0 < r →
      ENNReal.ofReal (c₁ * rpowVol γ z r) ≤
          (volume.withDensity fun z ↦ ENNReal.ofReal (W z)) (ball z r) ∧
        (volume.withDensity fun z ↦ ENNReal.ofReal (W z)) (ball z r) ≤
          ENNReal.ofReal (c₂ * rpowVol γ z r) := by
  -- `C ≥ c > 0`
  have hcC : c ≤ C := by
    have := hWb 1 one_ne_zero
    simp only [norm_one, Real.one_rpow, mul_one] at this
    exact this.1.trans this.2
  have hC : 0 < C := hc.trans_le hcC
  have hγ2 : 0 < γ + 2 := by linarith
  set a₄ : ℝ := (1 / 4) ^ |γ|
  set b₄ : ℝ := (4 : ℝ) ^ |γ|
  refine ⟨c * a₄ * (3 / 4 * Real.pi), C * b₄ * Real.pi + C * b₄ * (Real.pi / (2 * (γ + 2))),
    by positivity, by positivity, fun z r hr ↦ ?_⟩
  have hWm : Measurable fun z ↦ ENNReal.ofReal (W z) := ENNReal.measurable_ofReal.comp hW
  rw [withDensity_apply _ measurableSet_ball]
  set M := max ‖z‖ r with hMdef
  have hM : 0 < M := lt_max_of_lt_right hr
  set B : Set ℂ := ball (0 : ℂ) (M / 4) with hB
  set S : Set ℂ := ball z r \ B with hS
  -- the density on `S`
  have hWS : ∀ ζ ∈ S, c * a₄ * M ^ γ ≤ W ζ ∧ W ζ ≤ C * b₄ * M ^ γ := by
    intro ζ hζ
    have h1 : M / 4 ≤ ‖ζ‖ := by
      have := hζ.2
      rwa [hB, mem_ball, dist_zero_right, not_lt] at this
    have h2 : ‖ζ‖ ≤ 4 * M := by
      have h := hζ.1
      rw [mem_ball, dist_eq_norm] at h
      have := norm_le_norm_add_norm_sub' ζ z
      linarith [le_max_left ‖z‖ r, le_max_right ‖z‖ r]
    have hζ0 : ζ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h1
      linarith
    obtain ⟨l, u⟩ := rpow_comparable hM h1 h2 γ
    obtain ⟨w1, w2⟩ := hWb ζ hζ0
    constructor
    · calc c * a₄ * M ^ γ = c * (a₄ * M ^ γ) := by ring
        _ ≤ c * ‖ζ‖ ^ γ := mul_le_mul_of_nonneg_left l hc.le
        _ ≤ W ζ := w1
    · calc W ζ ≤ C * ‖ζ‖ ^ γ := w2
        _ ≤ C * (b₄ * M ^ γ) := mul_le_mul_of_nonneg_left u hC.le
        _ = C * b₄ * M ^ γ := by ring
  -- the volume of `D(z, r) ∩ B` and of `S`
  have hvolball : volume (ball z r) = ENNReal.ofReal (Real.pi * r ^ 2) :=
    OC.volume_ball_complex z hr.le
  have hvolS : ENNReal.ofReal (3 / 4 * Real.pi * r ^ 2) ≤ volume S := volume_ball_sdiff_ge hr
  constructor
  · -- lower bound
    calc ENNReal.ofReal (c * a₄ * (3 / 4 * Real.pi) * rpowVol γ z r)
        = ENNReal.ofReal (c * a₄ * M ^ γ) * ENNReal.ofReal (3 / 4 * Real.pi * r ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), rpowVol, ← hMdef]
          ring_nf
      _ ≤ ENNReal.ofReal (c * a₄ * M ^ γ) * volume S := by gcongr
      _ = ∫⁻ _ in S, ENNReal.ofReal (c * a₄ * M ^ γ) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ ζ in S, ENNReal.ofReal (W ζ) :=
          setLIntegral_mono hWm fun ζ hζ ↦ ENNReal.ofReal_le_ofReal (hWS ζ hζ).1
      _ ≤ ∫⁻ ζ in ball z r, ENNReal.ofReal (W ζ) := lintegral_mono_set sdiff_subset
  · -- upper bound
    rw [← lintegral_inter_add_sdiff _ (ball z r) (measurableSet_ball (x := (0 : ℂ)) (ε := M / 4))]
    rw [← hB, ← hS]
    have hup1 : ∫⁻ ζ in S, ENNReal.ofReal (W ζ) ≤
        ENNReal.ofReal (C * b₄ * Real.pi * rpowVol γ z r) := by
      calc ∫⁻ ζ in S, ENNReal.ofReal (W ζ) ≤ ∫⁻ _ in S, ENNReal.ofReal (C * b₄ * M ^ γ) :=
            setLIntegral_mono measurable_const fun ζ hζ ↦ ENNReal.ofReal_le_ofReal (hWS ζ hζ).2
        _ = ENNReal.ofReal (C * b₄ * M ^ γ) * volume S := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (C * b₄ * M ^ γ) * volume (ball z r) := by
            gcongr
            exact sdiff_subset
        _ = ENNReal.ofReal (C * b₄ * Real.pi * rpowVol γ z r) := by
            rw [hvolball, ← ENNReal.ofReal_mul (by positivity), rpowVol, ← hMdef]
            ring_nf
    have hup2 := lintegral_inter_small_le hγ hC (fun ζ hζ ↦ (hWb ζ hζ).2) (z := z) hr
    calc (∫⁻ ζ in ball z r ∩ B, ENNReal.ofReal (W ζ)) + ∫⁻ ζ in S, ENNReal.ofReal (W ζ)
        ≤ ENNReal.ofReal (C * b₄ * (Real.pi / (2 * (γ + 2))) * rpowVol γ z r) +
            ENNReal.ofReal (C * b₄ * Real.pi * rpowVol γ z r) := add_le_add hup2 hup1
      _ = ENNReal.ofReal ((C * b₄ * Real.pi + C * b₄ * (Real.pi / (2 * (γ + 2)))) *
            rpowVol γ z r) := by
          have := rpowVol_pos γ z hr
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf

/-! ## Doubling and `ρ(z) ≃ (1 + |z|)^{-γ/2}` -/

/-- **Blueprint §2.2** (the statement of `MMO.isDoublingMeasure_of_rpow_comparable`): a density
comparable to `|z|^γ`, `γ > -2`, is doubling with `ρ(z) ≃ (1 + |z|)^{-γ/2}`. -/
theorem isDoublingMeasure_of_rpow_bounds {W : ℂ → ℝ} {γ c C : ℝ} (hγ : -2 < γ) (hc : 0 < c)
    (hW : Measurable W) (hWb : ∀ z : ℂ, z ≠ 0 → c * ‖z‖ ^ γ ≤ W z ∧ W z ≤ C * ‖z‖ ^ γ) :
    ∃ (Cd : ℝ≥0) (A : ℝ),
      IsDoublingMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (W z)) Cd ∧ 0 < A ∧
      ∀ z : ℂ, A⁻¹ * (1 + ‖z‖) ^ (-γ / 2) ≤
          massRadius (volume.withDensity fun z ↦ ENNReal.ofReal (W z)) z ∧
        massRadius (volume.withDensity fun z ↦ ENNReal.ofReal (W z)) z ≤
          A * (1 + ‖z‖) ^ (-γ / 2) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hb⟩ := measure_ball_rpow_bounds hγ hc hW hWb
  obtain ⟨k₁, k₂, hk₁, hk₂, hk⟩ := rpowVol_scale_bounds hγ
  set μ := volume.withDensity fun z ↦ ENNReal.ofReal (W z)
  -- doubling
  set Cd : ℝ≥0 := Real.toNNReal (c₂ * (4 * 4 ^ |γ|) / c₁)
  have hCd' : (Cd : ℝ≥0∞) = ENNReal.ofReal (c₂ * (4 * 4 ^ |γ|) / c₁) := rfl
  have hdw : IsDoublingWith μ Cd := by
    intro z r hr
    have hV := rpowVol_two_mul_le γ z hr
    calc μ (ball z (2 * r)) ≤ ENNReal.ofReal (c₂ * rpowVol γ z (2 * r)) :=
          (hb z (2 * r) (by positivity)).2
      _ ≤ ENNReal.ofReal (c₂ * (4 * 4 ^ |γ|) / c₁ * (c₁ * rpowVol γ z r)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_mul_eq_mul_div, mul_comm c₁, ← mul_assoc, mul_div_assoc, div_self hc₁.ne',
            mul_one]
          calc c₂ * rpowVol γ z (2 * r) ≤ c₂ * (4 * 4 ^ |γ| * rpowVol γ z r) := by gcongr
            _ = c₂ * (4 * 4 ^ |γ|) * rpowVol γ z r := by ring
      _ = Cd * ENNReal.ofReal (c₁ * rpowVol γ z r) := by
          rw [hCd', ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ Cd * μ (ball z r) := by gcongr; exact (hb z r hr).1
  have hne : μ ≠ 0 := by
    intro h0
    have h1 := (hb 0 1 one_pos).1
    rw [h0, FunLike.coe_zero, Pi.zero_apply, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
    have := rpowVol_pos γ 0 one_pos
    nlinarith
  have hfin : ∀ (z : ℂ) (r : ℝ), μ (ball z r) < ∞ := by
    intro z r
    rcases le_or_gt r 0 with hr | hr
    · rw [ball_eq_empty.2 hr, measure_empty]
      exact ENNReal.zero_lt_top
    · exact (hb z r hr).2.trans_lt ENNReal.ofReal_lt_top
  have hμ : IsDoublingMeasure μ Cd := ⟨hdw, hne, hfin⟩
  -- the scale `L`
  set m : ℝ := 2 + min γ 0 with hm
  have hm0 : 0 < m := by
    rcases le_total γ 0 with h | h
    · rw [hm, min_eq_left h]; linarith
    · rw [hm, min_eq_right h]; norm_num
  set N : ℝ := max 1 (max (1 / (c₁ * k₁)) (2 * c₂ * k₂))
  have hN1 : 1 ≤ N := le_max_left _ _
  set L : ℝ := N ^ (1 / m) with hL
  have hL1 : 1 ≤ L := Real.one_le_rpow hN1 (by positivity)
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hLm : L ^ m = N := by
    rw [hL, ← Real.rpow_mul (by linarith), one_div_mul_cancel hm0.ne', Real.rpow_one]
  refine ⟨Cd, L, hμ, hL0, fun z ↦ ?_⟩
  set r₀ := (1 + ‖z‖) ^ (-γ / 2)
  have hr₀0 : 0 < r₀ := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨hk1, hk2⟩ := hk z
  constructor
  · -- `L⁻¹ r₀ < ρ(z)`: `μ(D(z, r₀/L)) < 1`
    refine le_of_lt ((hμ.measure_ball_lt_one_iff z).1 ?_)
    have hr' : 0 < L⁻¹ * r₀ := by positivity
    have hg := rpowVol_mul_ge γ z hr' hL1
    rw [← mul_assoc, mul_inv_cancel₀ hL0.ne', one_mul] at hg
    have hV0 := rpowVol_pos γ z hr'
    refine (hb z _ hr').2.trans_lt (ENNReal.ofReal_lt_one.2 ?_)
    have h2 : 2 * c₂ * k₂ ≤ L ^ m := by
      rw [hLm]; exact (le_max_right _ _).trans (le_max_right _ _)
    have h3 : L ^ m * rpowVol γ z (L⁻¹ * r₀) ≤ k₂ := hg.trans hk2
    -- `c₂ V(r₀/L) ≤ c₂ k₂ / L^m ≤ 1/2`
    have h5 : 2 * c₂ * k₂ * rpowVol γ z (L⁻¹ * r₀) ≤ k₂ := by
      calc 2 * c₂ * k₂ * rpowVol γ z (L⁻¹ * r₀) ≤ L ^ m * rpowVol γ z (L⁻¹ * r₀) := by gcongr
        _ ≤ k₂ := h3
    nlinarith
  · -- `ρ(z) ≤ L r₀`: `1 ≤ μ(D(z, L r₀))`
    refine (hμ.one_le_measure_ball_iff z).1 ?_
    have hg := rpowVol_mul_ge γ z hr₀0 hL1
    have h2 : 1 / (c₁ * k₁) ≤ L ^ m := by
      rw [hLm]; exact (le_max_left _ _).trans (le_max_right _ _)
    have h3 : 1 ≤ c₁ * rpowVol γ z (L * r₀) := by
      have h4 : 1 ≤ c₁ * (L ^ m * k₁) := by
        rw [div_le_iff₀ (by positivity)] at h2
        nlinarith
      calc (1 : ℝ) ≤ c₁ * (L ^ m * k₁) := h4
        _ ≤ c₁ * (L ^ m * rpowVol γ z r₀) := by gcongr
        _ ≤ c₁ * rpowVol γ z (L * r₀) := by gcongr
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (c₁ * rpowVol γ z (L * r₀)) := ENNReal.ofReal_le_ofReal h3
      _ ≤ μ (ball z (L * r₀)) := (hb z _ (by positivity)).1

/-! ## The case `α = -2` (blueprint §2.6) -/

/-- `‖f(z) e^{-φ(z)}‖^p = |f(z)|^p e^{-pφ(z)}`. -/
theorem enorm_mul_exp_rpow (f : ℂ → ℂ) (φ : ℂ → ℝ) {p : ℝ} (hp : 0 ≤ p) (z : ℂ) :
    ‖f z * (Real.exp (-φ z) : ℂ)‖ₑ ^ p = ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) := by
  rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp, Real.mul_rpow (norm_nonneg _)
      (Real.exp_pos _).le, ← Real.exp_mul]
  congr 3
  ring

/-- `‖f‖^p_{F^p_φ} = ∫ |f|^p e^{-pφ} dσ` for continuous `f`, `φ` and `0 < p < ∞`. -/
theorem fockNorm_rpow_eq {φ : ℂ → ℝ} (hφ : Continuous φ) (μ : Measure ℂ) {p : ℝ} (hp : 0 < p)
    {f : ℂ → ℂ} (hf : Continuous f) :
    fockNorm φ μ (ENNReal.ofReal p) f ^ p =
      ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) ∂(sigmaMeasure μ) := by
  have hm : AEStronglyMeasurable (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) (sigmaMeasure μ) :=
    (hf.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφ.neg))).aestronglyMeasurable
  rw [fockNorm_of_ne_top ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp]) ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hp.le, one_div, ENNReal.rpow_inv_rpow hp.ne']
  exact lintegral_congr fun z ↦ enorm_mul_exp_rpow f φ hp.le z

/-- **`α = -2`, `∫ |f|^p e^{-pφ} dΔφ ≲ ‖f‖^p`** (blueprint §2.6): Lemma 19(a) at every point,
integrated in `dμ`, and Tonelli; the set `{z : |z - ζ| < ρ(z)}` lies in `D(ζ, Aρ(ζ))`, whose
`μ`-mass is bounded. -/
theorem alpha_neg_two_le_aux (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ)
    (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ, Differentiable ℂ f →
      ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) ∂μ ≤
        ENNReal.ofReal C * fockNorm φ μ (ENNReal.ofReal p) f ^ p := by
  have hp0 : 0 < p := one_pos.trans_le hp
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ : IsDoublingMeasure μ Cd := hφ.isDoublingMeasure hd
  have : SigmaFinite μ := hμ.sigmaFinite
  have : SFinite (sigmaMeasure μ) := by rw [sigmaMeasure]; infer_instance
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  obtain ⟨C₁, hC₁, h19⟩ := lemma19a_pow Cd 1 one_pos p hp
  obtain ⟨A, δ, η, hA, -, -, hη, hcomp⟩ := massRadius_comparison Cd
  obtain ⟨γ', A', -, -, hA', hbounds⟩ := measure_rhoBall_bounds Cd
  set R : ℝ := A * 2 ^ η with hR
  have hR0 : 0 < R := by positivity
  set C₂ : ℝ := A' * max (R ^ γ') (R ^ (1 / γ'))
  have hC₂0 : 0 < C₂ := mul_pos hA' (lt_max_of_lt_left (Real.rpow_pos_of_pos hR0 _))
  -- the `μ`-mass of `{z : |z - ζ| < ρ(z)}`
  have hset : ∀ ζ : ℂ, μ {z | dist ζ z < massRadius μ z} ≤ ENNReal.ofReal C₂ := by
    intro ζ
    refine (measure_mono (s := {z | dist ζ z < massRadius μ z}) fun z (hz : dist ζ z < massRadius μ
        z) ↦ ?_).trans
      (hbounds μ hμ ζ R hR0).2
    have hρz := hμ.massRadius_pos z
    have hq : qdist μ z ζ < 1 := by
      rw [qdist, div_lt_one hρz, dist_comm]
      exact hz
    have hq0 : 0 ≤ qdist μ z ζ := div_nonneg dist_nonneg hρz.le
    have h1 := (hcomp μ hμ z ζ).2
    have h2 : (1 + qdist μ z ζ) ^ η ≤ 2 ^ η :=
      Real.rpow_le_rpow (by linarith) (by linarith) hη.le
    have h3 : massRadius μ z ≤ R * massRadius μ ζ := by
      calc massRadius μ z ≤ A * massRadius μ ζ * (1 + qdist μ z ζ) ^ η := h1
        _ ≤ A * massRadius μ ζ * 2 ^ η := by
            gcongr
            · exact mul_nonneg (by linarith) (massRadius_nonneg μ ζ)
        _ = R * massRadius μ ζ := by rw [hR]; ring
    rw [rhoBall, mem_ball, dist_comm]
    exact hz.trans_le h3
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂0, fun f hf ↦ ?_⟩
  have hfc : Continuous f := hf.continuous
  set g : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-p * φ z)) with hg
  have hgm : Measurable g := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (hfc.norm.measurable.pow_const _).mul
      (Real.continuous_exp.comp (continuous_const.mul hφc)).measurable
  have hgeq : ∀ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ^ p = g z := by
    intro z
    rw [hg, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 3
    ring
  -- the kernel
  set E : Set (ℂ × ℂ) := {q | dist q.2 q.1 < massRadius μ q.1} with hE
  have hEm : MeasurableSet E :=
    measurableSet_lt (measurable_snd.dist measurable_fst)
      ((continuous_massRadius_any μ).measurable.comp measurable_fst)
  set k : ℂ → ℂ → ℝ≥0∞ := fun z ζ ↦ E.indicator (fun q ↦ g q.2) (z, ζ) with hk
  have hkm : Measurable (Function.uncurry k) := (hgm.comp measurable_snd).indicator hEm
  have hpt : ∀ z, g z ≤ ENNReal.ofReal C₁ * ∫⁻ ζ, k z ζ ∂(sigmaMeasure μ) := by
    intro z
    have h := h19 φ μ hφ hd f z hf.differentiableOn
    simp only [hgeq] at h
    refine h.trans_eq ?_
    congr 1
    rw [rhoBall, ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun ζ ↦ ?_
    simp only [hk, indicator, hE, mem_ofPred_eq, mem_ball, one_mul]
  calc ∫⁻ z, g z ∂μ ≤ ∫⁻ z, ENNReal.ofReal C₁ * ∫⁻ ζ, k z ζ ∂(sigmaMeasure μ) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal C₁ * ∫⁻ ζ, ∫⁻ z, k z ζ ∂μ ∂(sigmaMeasure μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap hkm.aemeasurable]
    _ ≤ ENNReal.ofReal C₁ * ∫⁻ ζ, g ζ * ENNReal.ofReal C₂ ∂(sigmaMeasure μ) := by
        gcongr with ζ
        have hk' : ∀ z, k z ζ = {z | dist ζ z < massRadius μ z}.indicator (fun _ ↦ g ζ) z := by
          intro z
          simp only [hk, indicator, hE, mem_ofPred_eq]
        simp_rw [hk']
        have hmeas : MeasurableSet {z | dist ζ z < massRadius μ z} :=
          measurableSet_lt (measurable_const.dist measurable_id)
            (continuous_massRadius_any μ).measurable
        rw [lintegral_indicator_const hmeas]
        gcongr
        exact hset ζ
    _ = ENNReal.ofReal (C₁ * C₂) * fockNorm φ μ (ENNReal.ofReal p) f ^ p := by
        rw [fockNorm_rpow_eq hφc μ hp0 hfc, lintegral_mul_const _ hgm,
          ENNReal.ofReal_mul hC₁.le]
        ring

/-- For a regular weight, `σ = ρ^{-2} dm ≤ K · w dm` (`IsRegularWeight.le_density`). -/
theorem sigmaMeasure_le_of_isRegularWeight {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) :
    sigmaMeasure (densityMeasure w) ≤ ENNReal.ofReal K • densityMeasure w := by
  have hK : 0 < K := one_pos.trans_le hφ.one_le
  rw [sigmaMeasure, densityMeasure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_mono (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul hK.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := hφ.le_density z
  calc (massRadius (densityMeasure w) z ^ 2)⁻¹
      = K * (K⁻¹ / massRadius (densityMeasure w) z ^ 2) := by
        field_simp
    _ ≤ K * w z := mul_le_mul_of_nonneg_left h hK.le

/-! ## The counterexample for the Appendix (blueprint §2.7) -/

/-- If `ρ(z) ≃ (1 + |z|)^e` with `e ≤ -2`, then `ρ(0)/ρ(z) ≲ (|z|/ρ(0))^{1-δ}` fails for every
`C` and `δ > 0`: the left side grows at least like `(1 + |z|)^2`, the right side at most
linearly. -/
theorem not_exists_ratio_le_rpow {μ : Measure ℂ} {A e : ℝ} (hA : 0 < A) (he : e ≤ -2)
    (hρ : ∀ z : ℂ, A⁻¹ * (1 + ‖z‖) ^ e ≤ massRadius μ z ∧ massRadius μ z ≤ A * (1 + ‖z‖) ^ e) :
    ¬ ∃ C δ : ℝ, 0 < δ ∧ ∀ z : ℂ, massRadius μ 0 ≤ ‖z‖ →
      massRadius μ 0 / massRadius μ z ≤ C * (‖z‖ / massRadius μ 0) ^ (1 - δ) := by
  rintro ⟨C, δ, hδ, h⟩
  set ρ₀ := massRadius μ 0
  have hρ₀A : A⁻¹ ≤ ρ₀ := by
    have := (hρ 0).1
    rwa [norm_zero, add_zero, Real.one_rpow, mul_one] at this
  have hρ₀0 : 0 < ρ₀ := (inv_pos.2 hA).trans_le hρ₀A
  set x : ℝ := max ρ₀ (|C| * A ^ 3)
  have hxρ : ρ₀ ≤ x := le_max_left _ _
  have hxC : |C| * A ^ 3 ≤ x := le_max_right _ _
  have hx0 : 0 < x := hρ₀0.trans_le hxρ
  set z : ℂ := (x : ℂ) with hz
  have hzx : ‖z‖ = x := by rw [hz, Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have h1 := h z (by rw [hzx]; exact hxρ)
  rw [hzx] at h1
  obtain ⟨hlo, hhi⟩ := hρ z
  rw [hzx] at hlo hhi
  set y : ℝ := (1 + x) ^ e with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos (by linarith) e
  have hρz : 0 < massRadius μ z := (mul_pos (inv_pos.2 hA) hy0).trans_le hlo
  -- the right side is at most `|C| A x`
  have hq1 : 1 ≤ x / ρ₀ := by rw [le_div_iff₀ hρ₀0]; linarith
  have h2 : C * (x / ρ₀) ^ (1 - δ) ≤ |C| * (A * x) := by
    calc C * (x / ρ₀) ^ (1 - δ) ≤ |C| * (x / ρ₀) ^ (1 - δ) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (by positivity) _)
      _ ≤ |C| * (x / ρ₀) ^ (1 : ℝ) := by
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)) (abs_nonneg C)
      _ = |C| * (x / ρ₀) := by rw [Real.rpow_one]
      _ ≤ |C| * (A * x) := by
          gcongr
          rw [div_le_iff₀ hρ₀0]
          calc x = x * 1 := (mul_one x).symm
            _ ≤ x * (A * ρ₀) := by
                gcongr
                rw [← inv_mul_le_iff₀ hA, mul_one]
                exact hρ₀A
            _ = A * x * ρ₀ := by ring
  -- hence `A⁻¹ ≤ |C| A² x y`
  have h3 : A⁻¹ ≤ |C| * A ^ 2 * x * y := by
    have h4 : ρ₀ ≤ |C| * (A * x) * massRadius μ z := by
      rw [← div_le_iff₀ hρz]
      exact h1.trans h2
    calc A⁻¹ ≤ ρ₀ := hρ₀A
      _ ≤ |C| * (A * x) * massRadius μ z := h4
      _ ≤ |C| * (A * x) * (A * y) := by gcongr
      _ = |C| * A ^ 2 * x * y := by ring
  -- and `(1 + x)^2 ≤ y⁻¹`
  have h5 : (1 + x) ^ 2 ≤ y⁻¹ := by
    rw [hy, ← Real.rpow_neg (by linarith), ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h6 : (1 + x) ^ 2 ≤ |C| * A ^ 3 * x := by
    calc (1 + x) ^ 2 ≤ y⁻¹ := h5
      _ = A * A⁻¹ * y⁻¹ := by rw [mul_inv_cancel₀ hA.ne', one_mul]
      _ ≤ A * (|C| * A ^ 2 * x * y) * y⁻¹ := by gcongr
      _ = |C| * A ^ 3 * x := by field_simp
  nlinarith [abs_nonneg C, pow_pos hA 3]

/-! ## The space `𝓕_G` (blueprint §2.5) -/

/-- Pointwise bound of `|f(w)|² e^{-2φ(w)}` on `D(0,1)` by the sub-mean value property on
`D(w, 1) ⊆ D(0, 2)`. -/
private theorem FG_ball_bound {φ : ℂ → ℝ} {m : ℝ} (hm : ∀ z ∈ closedBall (0 : ℂ) 2, ‖φ z‖ ≤ m)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ENNReal.ofReal (‖f w‖ ^ 2 * Real.exp (-2 * φ w)) ≤
      ENNReal.ofReal (Real.exp (2 * m) / Real.pi * (Real.exp (2 * m) / (1 / 4) ^ |-(1 / 2 : ℝ)|)) *
        ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z) * (1 + ‖z‖) ^ (-(1 / 2 : ℝ))) := by
  set e : ℝ := -(1 / 2 : ℝ)
  set a₀ : ℝ := (1 / 4) ^ |e|
  have ha₀0 : 0 < a₀ := by positivity
  set K₂ : ℝ := Real.exp (2 * m) / Real.pi * (Real.exp (2 * m) / a₀)
  set G : ℂ → ℝ := fun z ↦ ‖f z‖ ^ 2 * Real.exp (-2 * φ z) with hG
  have hG0 : ∀ z, 0 ≤ G z := fun z ↦ by positivity
  set I := ∫⁻ z, ENNReal.ofReal (G z * (1 + ‖z‖) ^ e)
  -- `|f(ζ)|² ≲ G(ζ)(1 + |ζ|)^{-1/2}` on `D(0,2)`
  have hball2 : ∀ ζ ∈ ball (0 : ℂ) 2,
      ‖f ζ‖ ^ 2 ≤ Real.exp (2 * m) / a₀ * (G ζ * (1 + ‖ζ‖) ^ e) := by
    intro ζ hζ
    have hζ' : ‖ζ‖ < 2 := by rwa [mem_ball, dist_zero_right] at hζ
    have hφζ : |φ ζ| ≤ m := by
      have := hm ζ (ball_subset_closedBall hζ)
      rwa [Real.norm_eq_abs] at this
    have hu : a₀ ≤ (1 + ‖ζ‖) ^ e := by
      have := (rpow_comparable one_pos (x := 1 + ‖ζ‖) (by linarith [norm_nonneg ζ])
        (by linarith) e).1
      rwa [Real.one_rpow, mul_one] at this
    have hexp : Real.exp (-2 * φ ζ) * Real.exp (2 * m) ≥ 1 := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith [le_abs_self (φ ζ)])
    have hf2 : 0 ≤ ‖f ζ‖ ^ 2 := by positivity
    calc ‖f ζ‖ ^ 2 ≤ ‖f ζ‖ ^ 2 * (Real.exp (-2 * φ ζ) * Real.exp (2 * m)) :=
          le_mul_of_one_le_right hf2 hexp
      _ = Real.exp (2 * m) * G ζ * 1 := by rw [hG]; ring
      _ ≤ Real.exp (2 * m) * G ζ * ((1 + ‖ζ‖) ^ e / a₀) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le (hG0 ζ))
          rw [le_div_iff₀ ha₀0, one_mul]
          exact hu
      _ = Real.exp (2 * m) / a₀ * (G ζ * (1 + ‖ζ‖) ^ e) := by ring
  -- pointwise bound of `G` on `D(0,1)`
  have hball1 : ∀ w ∈ ball (0 : ℂ) 1, ENNReal.ofReal (G w) ≤ ENNReal.ofReal K₂ * I := by
    intro w hw
    have hw' : ‖w‖ < 1 := by rwa [mem_ball, dist_zero_right] at hw
    have hφw : |φ w| ≤ m := by
      have := hm w (ball_subset_closedBall (ball_subset_ball (by norm_num) hw))
      rwa [Real.norm_eq_abs] at this
    have hsub : ball w 1 ⊆ ball (0 : ℂ) 2 := by
      intro ζ hζ
      rw [mem_ball, dist_zero_right]
      rw [mem_ball, dist_eq_norm] at hζ
      have := norm_le_norm_add_norm_sub' ζ w
      linarith
    have hmv := OC.norm_sq_le_lintegral_ball one_pos (a := w) hf.differentiableOn
    have h1 : ∫⁻ ζ in ball w 1, ENNReal.ofReal (‖f ζ‖ ^ 2) ≤
        ENNReal.ofReal (Real.exp (2 * m) / a₀) * I := by
      calc ∫⁻ ζ in ball w 1, ENNReal.ofReal (‖f ζ‖ ^ 2)
          ≤ ∫⁻ ζ in ball (0 : ℂ) 2, ENNReal.ofReal (‖f ζ‖ ^ 2) := lintegral_mono_set hsub
        _ ≤ ∫⁻ ζ in ball (0 : ℂ) 2,
              ENNReal.ofReal (Real.exp (2 * m) / a₀) * ENNReal.ofReal (G ζ * (1 + ‖ζ‖) ^ e) := by
            refine setLIntegral_mono' measurableSet_ball fun ζ hζ ↦ ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (hball2 ζ hζ)
        _ ≤ ∫⁻ ζ, ENNReal.ofReal (Real.exp (2 * m) / a₀) * ENNReal.ofReal (G ζ * (1 + ‖ζ‖) ^ e) :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (Real.exp (2 * m) / a₀) * I :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have h2 : G w ≤ Real.exp (2 * m) / Real.pi * (Real.pi * 1 ^ 2 * ‖f w‖ ^ 2) := by
      have hexp : Real.exp (-2 * φ w) ≤ Real.exp (2 * m) :=
        Real.exp_le_exp.2 (by linarith [neg_abs_le (φ w), le_abs_self (φ w)])
      have hf2 : 0 ≤ ‖f w‖ ^ 2 := by positivity
      calc G w = ‖f w‖ ^ 2 * Real.exp (-2 * φ w) := rfl
        _ ≤ ‖f w‖ ^ 2 * Real.exp (2 * m) := mul_le_mul_of_nonneg_left hexp hf2
        _ = Real.exp (2 * m) / Real.pi * (Real.pi * 1 ^ 2 * ‖f w‖ ^ 2) := by
            field_simp
    calc ENNReal.ofReal (G w)
        ≤ ENNReal.ofReal (Real.exp (2 * m) / Real.pi) *
            ENNReal.ofReal (Real.pi * 1 ^ 2 * ‖f w‖ ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal h2
      _ ≤ ENNReal.ofReal (Real.exp (2 * m) / Real.pi) *
            (ENNReal.ofReal (Real.exp (2 * m) / a₀) * I) := by
          gcongr
          exact hmv.trans h1
      _ = ENNReal.ofReal K₂ * I := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  exact hball1 w hw

/-- Outside `D(0,1)`, `|z|^{-1/2} ≲ (1 + |z|)^{-1/2}`. -/
private theorem FG_outside_bound {G : ℂ → ℝ} (hG0 : ∀ z, 0 ≤ G z) :
    ∫⁻ z in (ball (0 : ℂ) 1)ᶜ, ENNReal.ofReal (G z * ‖z‖ ^ (-(1 / 2 : ℝ))) ≤
      ENNReal.ofReal (4 ^ |-(1 / 2 : ℝ)|) *
        ∫⁻ z, ENNReal.ofReal (G z * (1 + ‖z‖) ^ (-(1 / 2 : ℝ))) := by
  set e : ℝ := -(1 / 2 : ℝ)
  set K₁ : ℝ := 4 ^ |e|
  have hK₁0 : 0 < K₁ := by positivity
  set I := ∫⁻ z, ENNReal.ofReal (G z * (1 + ‖z‖) ^ e)
  calc ∫⁻ z in (ball (0 : ℂ) 1)ᶜ, ENNReal.ofReal (G z * ‖z‖ ^ e)
      ≤ ∫⁻ z in (ball (0 : ℂ) 1)ᶜ, ENNReal.ofReal K₁ * ENNReal.ofReal (G z * (1 + ‖z‖) ^ e) := by
        refine setLIntegral_mono' measurableSet_ball.compl fun z hz ↦ ?_
        have hz1 : 1 ≤ ‖z‖ := by
          rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hz
          exact hz
        have hcmp := (rpow_comparable (y := 1 + ‖z‖) (x := ‖z‖) (by positivity) (by linarith)
          (by linarith) e).2
        rw [← ENNReal.ofReal_mul hK₁0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc G z * ‖z‖ ^ e ≤ G z * (K₁ * (1 + ‖z‖) ^ e) :=
              mul_le_mul_of_nonneg_left hcmp (hG0 z)
          _ = K₁ * (G z * (1 + ‖z‖) ^ e) := by ring
    _ ≤ ∫⁻ z, ENNReal.ofReal K₁ * ENNReal.ofReal (G z * (1 + ‖z‖) ^ e) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal K₁ * I := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- `|z|^{-1/2}` and `(1 + |z|)^{-1/2}` are equivalent on entire functions:
`∫ |f|² e^{-2φ} |z|^{-1/2} ≲ ∫ |f|² e^{-2φ} (1 + |z|)^{-1/2}` for continuous `φ` (the reverse
inequality is pointwise off `0`).  Off `D(0,1)` the weights are comparable; on `D(0,1)` the
sub-mean value property of `|f|²` on the discs `D(w,1) ⊆ D(0,2)` bounds `|f|²` by the integral. -/
theorem lintegral_FG_le {φ : ℂ → ℝ} (hφ : Continuous φ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ f : ℂ → ℂ, Differentiable ℂ f →
      ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z) * ‖z‖ ^ (-(1 / 2 : ℝ))) ≤
        ENNReal.ofReal K *
          ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z) * (1 + ‖z‖) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨m, hm⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn hφ.continuousOn
  set e : ℝ := -(1 / 2 : ℝ) with he
  set K₁ : ℝ := 4 ^ |e|
  set a₀ : ℝ := (1 / 4) ^ |e|
  have hK₁0 : 0 < K₁ := by positivity
  set K₂ : ℝ := Real.exp (2 * m) / Real.pi * (Real.exp (2 * m) / a₀)
  have hK₂0 : 0 < K₂ := by positivity
  set V : ℝ := 2 * Real.pi * ((1 : ℝ) ^ (e + 2) / (e + 2)) with hV
  have hV0 : 0 < V := by rw [hV, he]; positivity
  refine ⟨K₂ * V + K₁ + 1, by linarith [mul_pos hK₂0 hV0], fun f hf ↦ ?_⟩
  set G : ℂ → ℝ := fun z ↦ ‖f z‖ ^ 2 * Real.exp (-2 * φ z)
  have hG0 : ∀ z, 0 ≤ G z := fun z ↦ by positivity
  set I := ∫⁻ z, ENNReal.ofReal (G z * (1 + ‖z‖) ^ e)
  have hball1 : ∀ w ∈ ball (0 : ℂ) 1, ENNReal.ofReal (G w) ≤ ENNReal.ofReal K₂ * I :=
    fun w hw ↦ FG_ball_bound hm hf hw
  -- split at the unit disc
  rw [← lintegral_add_compl _ (measurableSet_ball (x := (0 : ℂ)) (ε := 1))]
  have hin : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (G z * ‖z‖ ^ e) ≤
      ENNReal.ofReal (K₂ * V) * I := by
    calc ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (G z * ‖z‖ ^ e)
        ≤ ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal K₂ * I * ENNReal.ofReal (‖z‖ ^ e) := by
          refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
          rw [ENNReal.ofReal_mul (hG0 z)]
          gcongr
          exact hball1 z hz
      _ = ENNReal.ofReal K₂ * I * ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖z‖ ^ e) :=
          lintegral_const_mul _ (by fun_prop)
      _ = ENNReal.ofReal K₂ * I * ENNReal.ofReal V := by
          rw [lintegral_ball_zero_norm_rpow (by rw [he]; norm_num) zero_le_one]
      _ = ENNReal.ofReal (K₂ * V) * I := by
          rw [ENNReal.ofReal_mul hK₂0.le]
          ring
  have hout : ∫⁻ z in (ball (0 : ℂ) 1)ᶜ, ENNReal.ofReal (G z * ‖z‖ ^ e) ≤
      ENNReal.ofReal K₁ * I := FG_outside_bound hG0
  calc (∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (G z * ‖z‖ ^ e)) +
        ∫⁻ z in (ball (0 : ℂ) 1)ᶜ, ENNReal.ofReal (G z * ‖z‖ ^ e)
      ≤ ENNReal.ofReal (K₂ * V) * I + ENNReal.ofReal K₁ * I := add_le_add hin hout
    _ = ENNReal.ofReal (K₂ * V + K₁) * I := by
        rw [← add_mul, ENNReal.ofReal_add (by positivity) hK₁0.le]
    _ ≤ ENNReal.ofReal (K₂ * V + K₁ + 1) * I :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

/-- The pointwise reverse inequality: `(1 + |z|)^{-1/2} ≤ |z|^{-1/2}` off `0`, so
`∫ |f|² e^{-2φ} (1 + |z|)^{-1/2} ≤ ∫ |f|² e^{-2φ} |z|^{-1/2}`. -/
theorem lintegral_FG_ge (φ : ℂ → ℝ) (f : ℂ → ℂ) :
    ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z) * (1 + ‖z‖) ^ (-(1 / 2 : ℝ))) ≤
      ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z) * ‖z‖ ^ (-(1 / 2 : ℝ))) := by
  have hne : ∀ᵐ z : ℂ ∂volume, z ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℂ))
  refine lintegral_mono_ae ?_
  filter_upwards [hne] with z hz
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hz) (by linarith) (by norm_num)

/-- `‖f‖²_{F²_ψ} = ∫ |f|² e^{-2ψ} ρ_ν^{-2} dm` for continuous `f`, `ψ`. -/
theorem fockNorm_two_sq {ψ : ℂ → ℝ} (hψ : Continuous ψ) (ν : Measure ℂ) {f : ℂ → ℂ}
    (hf : Continuous f) :
    fockNorm ψ ν 2 f ^ 2 =
      ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * ψ z) * (massRadius ν z ^ 2)⁻¹) := by
  have hm : Measurable fun z ↦ f z * (Real.exp (-ψ z) : ℂ) :=
    (hf.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hψ.neg))).measurable
  rw [fockNorm_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top hm, ENNReal.toReal_ofNat,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  refine lintegral_congr fun z ↦ ?_
  congr 2
  rw [mul_pow, ← Real.exp_natCast_mul]
  push_cast
  ring_nf

/-- **Blueprint §2.5** (`example_FG` from `example_homogeneous`): if `(φ, μ)` is a doubling
weight with `ρ(z) ≃ (1 + |z|)^{1/2}`, the `F²_ψ` of `weightedSpace φ μ (-1) 2` has a norm
equivalent to `(∫ |f|² e^{-2φ} |z|^{-1/2} dm)^{1/2}` on entire functions. -/
theorem fockNorm_two_equiv_FG {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {A : ℝ}
    (hA : 0 < A)
    (hρ : ∀ z : ℂ, A⁻¹ * (1 + ‖z‖) ^ (1 / 2 : ℝ) ≤ massRadius μ z ∧
      massRadius μ z ≤ A * (1 + ‖z‖) ^ (1 / 2 : ℝ)) :
    ∃ (ψ : ℂ → ℝ) (ν : Measure ℂ) (C : ℝ), 0 < C ∧ IsDoublingWeight ψ ν ∧
      ∀ f : ℂ → ℂ, Differentiable ℂ f →
        ENNReal.ofReal C⁻¹ *
            ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z) * ‖z‖ ^ (-(1 / 2 : ℝ))) ≤
          fockNorm ψ ν 2 f ^ 2 ∧
        fockNorm ψ ν 2 f ^ 2 ≤ ENNReal.ofReal C *
            ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z) * ‖z‖ ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨ψ, ν, C₀, hC₀, hψ, -, hpt⟩ := weightedSpace φ μ hφ (-1) 2 (by norm_num)
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hψc : Continuous ψ := continuousOn_univ.1 hψ.weight.continuousOn
  obtain ⟨K, hK1, hK⟩ := lintegral_FG_le hφc
  set D : ℝ := C₀ * A with hD
  have hD0 : 0 < D := mul_pos hC₀ hA
  -- `ρ_μ^{-1} ≃ (1 + |z|)^{-1/2}`
  have hρu : ∀ z : ℂ, A⁻¹ * (1 + ‖z‖) ^ (-(1 / 2 : ℝ)) ≤ massRadius μ z ^ (-1 : ℝ) ∧
      massRadius μ z ^ (-1 : ℝ) ≤ A * (1 + ‖z‖) ^ (-(1 / 2 : ℝ)) := by
    intro z
    have ht : 0 < (1 + ‖z‖) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    obtain ⟨h1, h2⟩ := hρ z
    have hρ0 : 0 < massRadius μ z := (mul_pos (inv_pos.2 hA) ht).trans_le h1
    rw [Real.rpow_neg_one, Real.rpow_neg (by positivity)]
    constructor
    · calc A⁻¹ * ((1 + ‖z‖) ^ (1 / 2 : ℝ))⁻¹ = (A * (1 + ‖z‖) ^ (1 / 2 : ℝ))⁻¹ := by
            rw [mul_inv]
        _ ≤ (massRadius μ z)⁻¹ := inv_anti₀ hρ0 h2
    · calc (massRadius μ z)⁻¹ ≤ (A⁻¹ * (1 + ‖z‖) ^ (1 / 2 : ℝ))⁻¹ :=
            inv_anti₀ (mul_pos (inv_pos.2 hA) ht) h1
        _ = A * ((1 + ‖z‖) ^ (1 / 2 : ℝ))⁻¹ := by rw [mul_inv, inv_inv]
  have hKD0 : 0 < K * D := mul_pos (by linarith) hD0
  refine ⟨ψ, ν, K * D, hKD0, hψ, fun f hf ↦ ?_⟩
  have hfc : Continuous f := hf.continuous
  rw [fockNorm_two_sq hψc ν hfc]
  set F := ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * ψ z) * (massRadius ν z ^ 2)⁻¹)
    with hF
  set I := ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z) * (1 + ‖z‖) ^ (-(1 / 2 : ℝ)))
    with hI
  set FG := ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z) * ‖z‖ ^ (-(1 / 2 : ℝ)))
  have hFI : F ≤ ENNReal.ofReal D * I := by
    rw [hF, hI, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z ↦ ?_
    rw [← ENNReal.ofReal_mul hD0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hf2 : 0 ≤ ‖f z‖ ^ 2 := by positivity
    calc ‖f z‖ ^ 2 * Real.exp (-2 * ψ z) * (massRadius ν z ^ 2)⁻¹
        = ‖f z‖ ^ 2 * (Real.exp (-2 * ψ z) * (massRadius ν z ^ 2)⁻¹) := by ring
      _ ≤ ‖f z‖ ^ 2 * (C₀ * (Real.exp (-2 * φ z) * massRadius μ z ^ (-1 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hpt z).2 hf2
      _ ≤ ‖f z‖ ^ 2 * (C₀ * (Real.exp (-2 * φ z) * (A * (1 + ‖z‖) ^ (-(1 / 2 : ℝ))))) := by
          gcongr
          exact (hρu z).2
      _ = D * (‖f z‖ ^ 2 * Real.exp (-2 * φ z) * (1 + ‖z‖) ^ (-(1 / 2 : ℝ))) := by
          rw [hD]; ring
  have hIF : I ≤ ENNReal.ofReal D * F := by
    rw [hF, hI, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z ↦ ?_
    rw [← ENNReal.ofReal_mul hD0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : C₀⁻¹ * (Real.exp (-2 * φ z) * massRadius μ z ^ (-1 : ℝ)) ≤
        Real.exp (-2 * ψ z) * (massRadius ν z ^ 2)⁻¹ := (hpt z).1
    have h2 : Real.exp (-2 * φ z) * massRadius μ z ^ (-1 : ℝ) ≤
        C₀ * (Real.exp (-2 * ψ z) * (massRadius ν z ^ 2)⁻¹) := by
      rw [← inv_mul_le_iff₀ hC₀]
      exact h1
    calc ‖f z‖ ^ 2 * Real.exp (-2 * φ z) * (1 + ‖z‖) ^ (-(1 / 2 : ℝ))
        = ‖f z‖ ^ 2 * Real.exp (-2 * φ z) * (A * (A⁻¹ * (1 + ‖z‖) ^ (-(1 / 2 : ℝ)))) := by
          field_simp
      _ ≤ ‖f z‖ ^ 2 * Real.exp (-2 * φ z) * (A * massRadius μ z ^ (-1 : ℝ)) := by
          gcongr
          exact (hρu z).1
      _ = A * (‖f z‖ ^ 2 * (Real.exp (-2 * φ z) * massRadius μ z ^ (-1 : ℝ))) := by ring
      _ ≤ A * (‖f z‖ ^ 2 * (C₀ * (Real.exp (-2 * ψ z) * (massRadius ν z ^ 2)⁻¹))) := by
          gcongr
      _ = D * (‖f z‖ ^ 2 * Real.exp (-2 * ψ z) * (massRadius ν z ^ 2)⁻¹) := by
          rw [hD]; ring
  have hIG : I ≤ FG := lintegral_FG_ge φ f
  have hGI : FG ≤ ENNReal.ofReal K * I := hK f hf
  have hKD : ENNReal.ofReal K * ENNReal.ofReal D = ENNReal.ofReal (K * D) :=
    (ENNReal.ofReal_mul (by linarith)).symm
  constructor
  · have h1 : FG ≤ ENNReal.ofReal (K * D) * F := by
      calc FG ≤ ENNReal.ofReal K * I := hGI
        _ ≤ ENNReal.ofReal K * (ENNReal.ofReal D * F) := by gcongr
        _ = ENNReal.ofReal (K * D) * F := by rw [← mul_assoc, hKD]
    calc ENNReal.ofReal (K * D)⁻¹ * FG
        ≤ ENNReal.ofReal (K * D)⁻¹ * (ENNReal.ofReal (K * D) * F) := by
          gcongr
      _ = F := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hKD0).le,
            inv_mul_cancel₀ hKD0.ne', ENNReal.ofReal_one, one_mul]
  · calc F ≤ ENNReal.ofReal D * I := hFI
      _ ≤ ENNReal.ofReal D * FG := by gcongr
      _ ≤ ENNReal.ofReal (K * D) * FG := by
          gcongr
          nlinarith

end MMO.ExMeasure
