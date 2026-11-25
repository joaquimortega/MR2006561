/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import OrtegaCerdaMultipliers.Potential.Fundamental
import OrtegaCerdaMultipliers.Foundations.DiscGeometry

/-!
# M23 helpers: the pointwise Laplacians of the examples (blueprint `M23_Examples.md` §2.3, §2.4)

* `|z|^β = F(|z|²)` with `F(s) = s^{β/2}`: `Δ|z|^β = β²|z|^{β-2}` off `0` (`OC.lap_comp_normSq`).
* `|z| k(arg z) = u(log z)` with `u(w) = e^{Re w} k(Im w)` (the conformal chart of review rv10 F4):
  `Δu(w) = e^{Re w}(k + k'')(Im w)` and `OC.lap_comp_holomorphic` give
  `Δ(|z| k(arg z)) = (k + k'')(arg z)/|z|` off `0`.  On the negative real axis the chart is
  `z ↦ log(-z)` with `k(· + π)`, using the `2π`-periodicity of `k` and `k''`.
* A nonnegative measurable density whose measure is finite on balls is locally integrable.
-/

open MeasureTheory Metric Set Complex Filter Topology

noncomputable section

namespace MMO.Calc

/-! ### `φ(z) = |z|^β` -/

theorem norm_rpow_eq_comp_normSq (β : ℝ) :
    (fun z : ℂ ↦ ‖z‖ ^ β) = fun w ↦ (‖w‖ ^ 2) ^ (β / 2) := by
  funext w
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg w)]
  congr 1
  push_cast
  ring

theorem contDiffAt_norm_rpow (β : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ β) z := by
  have hs : ‖z‖ ^ 2 ≠ 0 := by positivity
  rw [norm_rpow_eq_comp_normSq]
  exact (Real.contDiffAt_rpow_const_of_ne hs).comp z (contDiff_norm_sq ℝ).contDiffAt

/-- `Δ|z|^β = β² |z|^{β-2}` for `z ≠ 0`. -/
theorem laplacian_norm_rpow (β : ℝ) {z : ℂ} (hz : z ≠ 0) :
    Laplacian.laplacian (fun w : ℂ ↦ ‖w‖ ^ β) z = β ^ 2 * ‖z‖ ^ (β - 2) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hs0 : 0 < ‖z‖ ^ 2 := by positivity
  rw [norm_rpow_eq_comp_normSq, OC.laplacian_eq_four_mul_lap,
    OC.lap_comp_normSq (Real.contDiffAt_rpow_const_of_ne hs0.ne')]
  have d1 : deriv (fun x : ℝ ↦ x ^ (β / 2)) (‖z‖ ^ 2) =
      β / 2 * (‖z‖ ^ 2) ^ (β / 2 - 1) := by
    simpa using Real.iter_deriv_rpow_const (β / 2) (‖z‖ ^ 2) 1
  have d2 : deriv (deriv fun x : ℝ ↦ x ^ (β / 2)) (‖z‖ ^ 2) =
      β / 2 * (β / 2 - 1) * (‖z‖ ^ 2) ^ (β / 2 - 2) := by
    have h := Real.iter_deriv_rpow_const (β / 2) (‖z‖ ^ 2) 2
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      Function.id_comp] at h
    rw [h]
    simp [descPochhammer_succ_right]
  rw [d1, d2]
  set s := ‖z‖ ^ 2 with hsdef
  have hsβ : s ^ (β / 2) = ‖z‖ ^ β := congrFun (norm_rpow_eq_comp_normSq β).symm z
  rw [Real.rpow_sub hs0, Real.rpow_sub hs0, Real.rpow_one, Real.rpow_two, hsβ,
    Real.rpow_sub hn, Real.rpow_two]
  rw [hsdef]
  field_simp
  ring

/-! ### The chart `u(w) = e^{Re w} g(Im w)` -/

theorem hasFDerivAt_exp_re_mul {g : ℝ → ℝ} {w : ℂ} (hg : DifferentiableAt ℝ g w.im) :
    HasFDerivAt (fun v : ℂ ↦ Real.exp v.re * g v.im)
      ((Real.exp w.re * g w.im) • reCLM + (Real.exp w.re * deriv g w.im) • imCLM) w := by
  have h1 : HasFDerivAt (fun v : ℂ ↦ Real.exp v.re) (Real.exp w.re • reCLM) w :=
    (Real.hasDerivAt_exp w.re).comp_hasFDerivAt w reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun v : ℂ ↦ g v.im) (deriv g w.im • imCLM) w :=
    hg.hasDerivAt.comp_hasFDerivAt w imCLM.hasFDerivAt
  convert h1.mul h2 using 1
  ext v
  simp only [add_apply, smul_apply, reCLM_apply,
    imCLM_apply, smul_eq_mul]
  ring

theorem contDiff_exp_re_mul {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (fun v : ℂ ↦ Real.exp v.re * g v.im) :=
  (Real.contDiff_exp.comp reCLM.contDiff).mul (hg.comp imCLM.contDiff)

/-- `Δ(e^{Re w} g(Im w)) = e^{Re w}(g + g'')(Im w)`. -/
theorem laplacian_exp_re_mul {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (w : ℂ) :
    Laplacian.laplacian (fun v : ℂ ↦ Real.exp v.re * g v.im) w =
      Real.exp w.re * (g w.im + deriv (deriv g) w.im) := by
  set u : ℂ → ℝ := fun v ↦ Real.exp v.re * g v.im with hu
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg' : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.1 hg).2.2
  have hgd' : Differentiable ℝ (deriv g) := hg'.differentiable one_ne_zero
  have hfd : ∀ v, fderiv ℝ u v =
      (Real.exp v.re * g v.im) • reCLM + (Real.exp v.re * deriv g v.im) • imCLM :=
    fun v ↦ (hasFDerivAt_exp_re_mul (hgd _)).fderiv
  have e1 : (fun v ↦ fderiv ℝ u v 1) = u := by
    funext v
    rw [hfd v]
    simp [hu]
  have e2 : (fun v ↦ fderiv ℝ u v I) = fun v ↦ Real.exp v.re * deriv g v.im := by
    funext v
    rw [hfd v]
    simp
  have hdd := OC.differentiableAt_fderiv_of_contDiffAt (contDiff_exp_re_mul hg).contDiffAt (z := w)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← OC.fderiv_fderiv_apply_const hdd 1 1, ← OC.fderiv_fderiv_apply_const hdd I I, e1, e2,
    hfd w, (hasFDerivAt_exp_re_mul (hgd' _)).fderiv]
  simp only [add_apply, smul_apply, reCLM_apply,
    imCLM_apply, smul_eq_mul, one_re, one_im, I_re, I_im]
  ring

/-- **Laplacian in a holomorphic chart**: if `φ = u ∘ F` near `z`, with `u(w) = e^{Re w} g(Im w)`
and `F` holomorphic, then `φ` is `C²` at `z` and `Δφ(z) = e^{Re F(z)}(g + g'')(Im F(z))|F'(z)|²`. -/
theorem contDiffAt_laplacian_of_chart {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {F : ℂ → ℂ} {z : ℂ}
    (hFd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ F w) (hF2 : ContDiffAt ℝ 2 F z) {φ : ℂ → ℝ}
    (hφ : φ =ᶠ[𝓝 z] fun w ↦ Real.exp (F w).re * g (F w).im) :
    ContDiffAt ℝ 2 φ z ∧ Laplacian.laplacian φ z =
      Real.exp (F z).re * (g (F z).im + deriv (deriv g) (F z).im) * ‖deriv F z‖ ^ 2 := by
  set u : ℂ → ℝ := fun v ↦ Real.exp v.re * g v.im
  have hu2 : ContDiff ℝ 2 u := contDiff_exp_re_mul hg
  have hφ' : φ =ᶠ[𝓝 z] u ∘ F := hφ
  refine ⟨(hu2.contDiffAt.comp z hF2).congr_of_eventuallyEq hφ', ?_⟩
  rw [OC.laplacian_eq_four_mul_lap, OC.lap_congr hφ',
    OC.lap_comp_holomorphic hFd hu2.contDiffAt hF2, OC.lap, laplacian_exp_re_mul hg]
  ring

/-! ### `φ(z) = |z| k(arg z)` -/

/-- The derivative of a periodic function is periodic. -/
theorem periodic_deriv {k : ℝ → ℝ} {c : ℝ} (hper : Function.Periodic k c) :
    Function.Periodic (deriv k) c := fun x ↦ by
  rw [← deriv_comp_add_const]
  congr 1
  funext t
  exact hper t

/-- `h(arg(-w) + π) = h(arg w)` for `2π`-periodic `h` and `w ≠ 0`. -/
theorem periodic_arg_neg_add_pi {h : ℝ → ℝ} (hper : Function.Periodic h (2 * Real.pi)) {w : ℂ}
    (hw : w ≠ 0) : h (arg (-w) + Real.pi) = h (arg w) := by
  have hang : ((arg (-w) + Real.pi : ℝ) : Real.Angle) = (arg w : Real.Angle) := by
    rw [Real.Angle.coe_add, arg_neg_coe_angle hw, add_assoc, Real.Angle.coe_pi_add_coe_pi,
      add_zero]
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  have : arg (-w) + Real.pi = arg w + m * (2 * Real.pi) := by linarith
  rw [this, (hper.int_mul m) (arg w)]

theorem deriv_deriv_comp_add_const (k : ℝ → ℝ) (c x : ℝ) :
    deriv (deriv fun t ↦ k (t + c)) x = deriv (deriv k) (x + c) := by
  have : deriv (fun t ↦ k (t + c)) = fun t ↦ deriv k (t + c) := by
    funext t
    exact deriv_comp_add_const k c t
  rw [this, deriv_comp_add_const]

/-- `|z| k(arg z)` is `C²` off `0`, with Laplacian `(k + k'')(arg z)/|z|`. -/
theorem contDiffAt_laplacian_homogeneous {k : ℝ → ℝ} (hk : ContDiff ℝ 2 k)
    (hper : Function.Periodic k (2 * Real.pi)) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ * k (arg w)) z ∧
      Laplacian.laplacian (fun w : ℂ ↦ ‖w‖ * k (arg w)) z =
        (k (arg z) + deriv (deriv k) (arg z)) / ‖z‖ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hne : ∀ᶠ w in 𝓝 z, w ≠ 0 := eventually_ne_nhds hz
  rcases mem_slitPlane_or_neg_mem_slitPlane hz with hs | hs
  · -- the chart `log`
    have hFd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ log w :=
      eventually_of_mem (isOpen_slitPlane.mem_nhds hs) fun w hw ↦ differentiableAt_log hw
    have hφ : (fun w : ℂ ↦ ‖w‖ * k (arg w)) =ᶠ[𝓝 z]
        fun w ↦ Real.exp (log w).re * k (log w).im := by
      filter_upwards [hne] with w hw
      rw [log_re, log_im, Real.exp_log (norm_pos_iff.2 hw)]
    obtain ⟨h1, h2⟩ := contDiffAt_laplacian_of_chart hk hFd
      ((contDiffAt_log hs).restrict_scalars ℝ) hφ
    refine ⟨h1, ?_⟩
    rw [h2, (hasDerivAt_log hs).deriv, log_re, log_im, Real.exp_log hn, norm_inv]
    field_simp
  · -- the chart `log (-·)`, with `k(· + π)`
    have hk' : ContDiff ℝ 2 (fun t ↦ k (t + Real.pi)) := hk.comp (contDiff_id.add contDiff_const)
    have hFd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (fun w ↦ log (-w)) w :=
      eventually_of_mem ((isOpen_slitPlane.preimage continuous_neg).mem_nhds hs) fun w hw ↦
        (differentiableAt_log hw).comp w differentiableAt_id.neg
    have hF2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ log (-w)) z :=
      ((contDiffAt_log hs).restrict_scalars ℝ).comp z contDiffAt_id.neg
    have hφ : (fun w : ℂ ↦ ‖w‖ * k (arg w)) =ᶠ[𝓝 z]
        fun w ↦ Real.exp (log (-w)).re * (fun t ↦ k (t + Real.pi)) (log (-w)).im := by
      filter_upwards [hne] with w hw
      rw [log_re, log_im, norm_neg, Real.exp_log (norm_pos_iff.2 hw),
        periodic_arg_neg_add_pi hper hw]
    obtain ⟨h1, h2⟩ := contDiffAt_laplacian_of_chart hk' hFd hF2 hφ
    refine ⟨h1, ?_⟩
    have hder : deriv (fun w : ℂ ↦ log (-w)) z = (-z)⁻¹ * -1 :=
      ((hasDerivAt_log hs).comp z (hasDerivAt_neg z)).deriv
    rw [h2, hder, deriv_deriv_comp_add_const, log_re, log_im, norm_neg, Real.exp_log hn,
      periodic_arg_neg_add_pi hper hz,
      periodic_arg_neg_add_pi (periodic_deriv (periodic_deriv hper)) hz, norm_mul, norm_inv,
      norm_neg, norm_neg, norm_one, mul_one]
    field_simp

/-- `|z| k(arg z)` is continuous (at `0`: `|k(arg z)| ≤ sup_{[-π, π]} |k|`). -/
theorem continuous_homogeneous {k : ℝ → ℝ} (hk : ContDiff ℝ 2 k)
    (hper : Function.Periodic k (2 * Real.pi)) :
    Continuous (fun w : ℂ ↦ ‖w‖ * k (arg w)) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-Real.pi) Real.pi) hk.continuous.continuousOn
    have hb : ∀ w : ℂ, ‖‖w‖ * k (arg w)‖ ≤ C * ‖w‖ := fun w ↦ by
      rw [norm_mul, norm_norm, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hC _ ⟨(neg_pi_lt_arg w).le, arg_le_pi w⟩) (norm_nonneg w)
    have ht : Tendsto (fun w : ℂ ↦ C * ‖w‖) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun w : ℂ ↦ C * ‖w‖ := continuous_const.mul continuous_norm
      have := h.tendsto (0 : ℂ)
      rwa [norm_zero, mul_zero] at this
    change Tendsto _ _ _
    simpa using squeeze_zero_norm hb ht
  · exact (contDiffAt_laplacian_homogeneous hk hper hz).1.continuousAt

/-! ### Local integrability from finiteness on balls -/

theorem locallyIntegrable_of_withDensity_ball_lt_top {W : ℂ → ℝ} (hW : Measurable W)
    (h0 : ∀ z, 0 ≤ W z)
    (hball : ∀ (z : ℂ) (r : ℝ), (volume.withDensity fun z ↦ ENNReal.ofReal (W z)) (ball z r) < ⊤) :
    LocallyIntegrable W := by
  intro x
  refine ⟨ball x 1, ball_mem_nhds x one_pos, hW.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)]
  have := hball x 1
  rwa [withDensity_apply _ measurableSet_ball] at this

end MMO.Calc
