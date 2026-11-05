import MarcoMassanedaOrtega.Appendix.Basic
import OrtegaCerdaMultipliers.Dbar.Hormander

/-!
# M22 — Appendix: the proof of Lemma 47 (auxiliary lemmas)

Blueprint: `blueprint/M22_Appendix.md` §2.4–§2.5.  Real inequalities, the bounds of the singular
weight `Ψ = appendixWeight`, and the steps of the proof of Lemma 47 (`appendix_lemma`): Hörmander's
theorem on `ℂ ∖ {η}`, the removable singularity at `η`, the weighted `L²` bound with decay and the
`L^∞` bound through Lemma 19(a) (`lemma19a_pow`).

This file must not import `MarcoMassanedaOrtega.Multiplier`, `Peak` or `TheoremC`
(`scripts/check_appendix_independence.py`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Real inequalities -/

/-- The decay comparison on `D(z, ρ(z))` (§2.4, step 2): if `ρ(z) ≤ A ρ(η) (1 + t(z))^{1-δ}` and
`|ζ - η| ≥ |z - η| - ρ(z)`, then `1 + t(ζ) ≥ (1 + t(z))/(2A)^{1/δ}`, with `t = |· - η|/ρ(η)`. -/
theorem appendix_one_add_ge {A δ ρη ρz d dz : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hρη : 0 < ρη) (hdz : 0 ≤ dz) (hd : 0 ≤ d)
    (hρz : ρz ≤ A * ρη * (1 + dz / ρη) ^ (1 - δ)) (hdd : dz - ρz ≤ d) :
    (1 + dz / ρη) / (2 * A) ^ (1 / δ) ≤ 1 + d / ρη := by
  set T := 1 + dz / ρη with hT
  have hT1 : 1 ≤ T := by have : 0 ≤ dz / ρη := div_nonneg hdz hρη.le; linarith
  have hc2 : 2 ≤ (2 * A) ^ (1 / δ) := by
    have h1 : (2 * A) ^ (1 : ℝ) ≤ (2 * A) ^ (1 / δ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [le_div_iff₀ hδ]; linarith)
    rw [Real.rpow_one] at h1
    linarith
  have hc0 : 0 < (2 * A) ^ (1 / δ) := by linarith
  have hd0 : 0 ≤ d / ρη := div_nonneg hd hρη.le
  rcases le_or_gt (2 * A) (T ^ δ) with hcase | hcase
  · have hTδ : 0 < T ^ δ := Real.rpow_pos_of_pos (by linarith) δ
    have h1 : T ^ (1 - δ) = T / T ^ δ := by
      rw [Real.rpow_sub (by linarith), Real.rpow_one]
    have h2 : A * T ^ (1 - δ) ≤ T / 2 := by
      rw [h1, mul_div_assoc', div_le_div_iff₀ hTδ two_pos]
      nlinarith
    have h3 : ρz / ρη ≤ A * T ^ (1 - δ) := by
      rw [div_le_iff₀ hρη]
      calc ρz ≤ A * ρη * T ^ (1 - δ) := hρz
        _ = A * T ^ (1 - δ) * ρη := by ring
    have h4 : (dz - ρz) / ρη ≤ d / ρη := div_le_div_of_nonneg_right hdd hρη.le
    have h5 : (dz - ρz) / ρη = dz / ρη - ρz / ρη := sub_div _ _ _
    have h6 : T / (2 * A) ^ (1 / δ) ≤ T / 2 :=
      div_le_div_of_nonneg_left (by linarith) two_pos hc2
    linarith
  · have h1 : T < (2 * A) ^ (1 / δ) := by
      have := Real.rpow_lt_rpow (by positivity) hcase (by positivity : (0 : ℝ) < 1 / δ)
      rwa [← Real.rpow_mul (by linarith), mul_one_div_cancel hδ.ne', Real.rpow_one] at this
    have h2 : T / (2 * A) ^ (1 / δ) < 1 := (div_lt_one hc0).2 h1
    linarith

/-- Comparable bases: if `y ≤ C x` and `x ≤ C y` (`C ≥ 1`, `y > 0`) then
`x^{-M} ≤ C^{|M|} y^{-M}` for every real `M`. -/
theorem rpow_neg_le_of_le_mul {x y C M : ℝ} (hC : 1 ≤ C) (hy : 0 < y) (h1 : y ≤ C * x)
    (h2 : x ≤ C * y) : x ^ (-M) ≤ C ^ |M| * y ^ (-M) := by
  have hC0 : 0 < C := by linarith
  have hx : 0 < x := by
    by_contra hx
    nlinarith [not_lt.1 hx]
  rcases le_or_gt 0 M with hM | hM
  · have hyx : y / C ≤ x := by rw [div_le_iff₀ hC0]; linarith
    calc x ^ (-M) ≤ (y / C) ^ (-M) := Real.rpow_le_rpow_of_nonpos (by positivity) hyx (by linarith)
      _ = C ^ |M| * y ^ (-M) := by
          rw [abs_of_nonneg hM, Real.div_rpow hy.le hC0.le, Real.rpow_neg hC0.le]
          field_simp
  · calc x ^ (-M) ≤ (C * y) ^ (-M) := Real.rpow_le_rpow hx.le h2 (by linarith)
      _ = C ^ |M| * y ^ (-M) := by rw [abs_of_neg hM, Real.mul_rpow hC0.le hy.le]

/-- `(1 + t)^{-N} ≤ (1 + t)^{-M}` for `t ≥ 0`, `M ≤ N`. -/
theorem one_add_rpow_neg_le {t M N : ℝ} (ht : 0 ≤ t) (hMN : M ≤ N) :
    (1 + t) ^ (-N) ≤ (1 + t) ^ (-M) :=
  Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- `(e^{-x})² = e^{-2x}`. -/
theorem exp_neg_sq (x : ℝ) : Real.exp (-x) ^ 2 = Real.exp (-2 * x) := by
  rw [← Real.exp_nat_mul]
  ring_nf

/-! ## The singular weight `Ψ` -/

section Weight

variable {φ : ℂ → ℝ} {ρη R N : ℝ} {η z : ℂ}

/-- `e^{-2φ} (1 + |z - η|/ρη)^{2N} ≤ (2R²)^N e^{-Ψ}` off `η` (the decay factor, §2.3). -/
theorem appendixWeight_lower_decay (hρ : 0 < ρη) (hR : 1 ≤ R) (hN : 0 ≤ N) (hz : z ≠ η) :
    Real.exp (-φ z) ^ 2 * (1 + dist z η / ρη) ^ (2 * N) ≤
      (2 * R ^ 2) ^ N * Real.exp (-appendixWeight φ ρη R N η z) := by
  rw [exp_neg_sq]
  have hR0 : 0 < R := by linarith
  set s := ‖z - η‖ / (R * ρη) with hs
  have hd : 0 < ‖z - η‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hs0 : 0 < s := by positivity
  have hlog : 2 * Real.log s ≤ Real.log (1 + s ^ 2) := by
    have := Real.log_pow s 2
    push_cast at this
    rw [← this]
    exact Real.log_le_log (by positivity) (by linarith)
  have e : -appendixWeight φ ρη R N η z = -2 * φ z + 2 * (Real.log (1 + s ^ 2) - 2 * Real.log s)
      + N * Real.log (1 + s ^ 2) := by
    simp only [appendixWeight, ← hs]
    ring
  have h1 : Real.exp (-2 * φ z) * (1 + s ^ 2) ^ N ≤ Real.exp (-appendixWeight φ ρη R N η z) := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, Real.exp_le_exp, e]
    nlinarith
  have ht : dist z η / ρη = R * s := by
    rw [hs, dist_eq_norm]
    field_simp
  have h2 : (1 + dist z η / ρη) ^ (2 * N) ≤ (2 * R ^ 2) ^ N * (1 + s ^ 2) ^ N := by
    rw [ht, Real.rpow_mul (by positivity), Real.rpow_two, ← Real.mul_rpow (by positivity)
      (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hN
    nlinarith [sq_nonneg (R * s - 1)]
  calc Real.exp (-2 * φ z) * (1 + dist z η / ρη) ^ (2 * N)
      ≤ Real.exp (-2 * φ z) * ((2 * R ^ 2) ^ N * (1 + s ^ 2) ^ N) := by gcongr
    _ = (2 * R ^ 2) ^ N * (Real.exp (-2 * φ z) * (1 + s ^ 2) ^ N) := by ring
    _ ≤ (2 * R ^ 2) ^ N * Real.exp (-appendixWeight φ ρη R N η z) := by gcongr

/-- `e^{-2φ} (Rρη)⁴/|z - η|⁴ ≤ e^{-Ψ}` off `η` (the singularity, §2.3). -/
theorem appendixWeight_lower_sing (hρ : 0 < ρη) (hR : 0 < R) (hN : 0 ≤ N) (hz : z ≠ η) :
    Real.exp (-φ z) ^ 2 * (R * ρη) ^ 4 / ‖z - η‖ ^ 4 ≤
      Real.exp (-appendixWeight φ ρη R N η z) := by
  rw [exp_neg_sq]
  set s := ‖z - η‖ / (R * ρη) with hs
  have hd : 0 < ‖z - η‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hs0 : 0 < s := by positivity
  have hl : 0 ≤ Real.log (1 + s ^ 2) := Real.log_nonneg (by nlinarith)
  have e4 : Real.exp (4 * Real.log s) = s ^ 4 := by
    have := Real.log_pow s 4
    push_cast at this
    rw [← this, Real.exp_log (by positivity)]
  have h1 : -2 * φ z - 4 * Real.log s ≤ -appendixWeight φ ρη R N η z := by
    simp only [appendixWeight, ← hs]
    nlinarith
  calc Real.exp (-2 * φ z) * (R * ρη) ^ 4 / ‖z - η‖ ^ 4
      = Real.exp (-2 * φ z - 4 * Real.log s) := by
        rw [Real.exp_sub, e4, hs, div_pow]
        field_simp
    _ ≤ Real.exp (-appendixWeight φ ρη R N η z) := Real.exp_le_exp.2 h1

/-- On the annulus `ρη ≤ |z - η| ≤ √2 ρη`: `e^{-Ψ} ≤ e^{-2φ} R⁴ 3^{2+N}` (§2.3). -/
theorem appendixWeight_upper (hρ : 0 < ρη) (hR : 1 ≤ R) (hN : 0 ≤ N) (h1 : ρη ≤ ‖z - η‖)
    (h2 : ‖z - η‖ ^ 2 ≤ 2 * ρη ^ 2) :
    Real.exp (-appendixWeight φ ρη R N η z) ≤
      Real.exp (-φ z) ^ 2 * Real.exp (4 * Real.log R + (2 + N) * Real.log 3) := by
  rw [exp_neg_sq]
  have hR0 : 0 < R := by linarith
  set s := ‖z - η‖ / (R * ρη) with hs
  have hd : 0 < ‖z - η‖ := lt_of_lt_of_le hρ h1
  have hs0 : 0 < s := by positivity
  have hs1 : R⁻¹ ≤ s := by
    rw [hs, le_div_iff₀ (by positivity)]
    calc R⁻¹ * (R * ρη) = ρη := by field_simp
      _ ≤ ‖z - η‖ := h1
  have hlogs : -Real.log R ≤ Real.log s := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by positivity) hs1
  have hs2 : s ^ 2 ≤ 2 := by
    rw [hs, div_pow, div_le_iff₀ (by positivity)]
    have : 1 ≤ R ^ 2 := one_le_pow₀ hR
    nlinarith
  have hlog3 : Real.log (1 + s ^ 2) ≤ Real.log 3 :=
    Real.log_le_log (by positivity) (by linarith)
  have h3 : (2 + N) * Real.log (1 + s ^ 2) ≤ (2 + N) * Real.log 3 :=
    mul_le_mul_of_nonneg_left hlog3 (by linarith)
  rw [← Real.exp_add, Real.exp_le_exp]
  simp only [appendixWeight, ← hs]
  linarith

end Weight

/-! ## The function `F` -/

section F

variable {μ : Measure ℂ} {H : ℂ → ℂ} {η : ℂ}

/-- `F(z) ≠ 0 ⇒ |z - η| < √2 ρ(η)`. -/
theorem norm_sub_lt_of_appendixF_ne_zero (hρ : 0 < massRadius μ η) {z : ℂ}
    (hz : appendixF μ H η z ≠ 0) : ‖z - η‖ < Real.sqrt 2 * massRadius μ η := by
  have h : ‖z - η‖ ^ 2 < 2 * massRadius μ η ^ 2 := by
    by_contra h
    exact hz (appendixF_eq_zero hρ (not_lt.1 h))
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rwa [mul_pow, Real.sq_sqrt (by norm_num)]

theorem sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  rw [Real.sqrt_lt' two_pos]
  norm_num

/-- `|F| e^{-φ} ≤ √2 e^A ρ(η) e^{-φ(η)}`, from `|φ - φ(η) - Re H| ≤ A` on `D(η, 2ρ(η))`. -/
theorem norm_appendixF_mul_exp_le {φ : ℂ → ℝ} {A : ℝ} (hρ : 0 < massRadius μ η)
    (hA : ∀ z ∈ ball η (2 * massRadius μ η), |φ z - φ η - (H z).re| ≤ A) (z : ℂ) :
    ‖appendixF μ H η z‖ * Real.exp (-φ z) ≤
      Real.sqrt 2 * Real.exp A * massRadius μ η * Real.exp (-φ η) := by
  by_cases hz : appendixF μ H η z = 0
  · rw [hz, norm_zero, zero_mul]
    positivity
  have hlt := norm_sub_lt_of_appendixF_ne_zero hρ hz
  have hzb : z ∈ ball η (2 * massRadius μ η) := by
    rw [mem_ball, dist_eq_norm]
    nlinarith [sqrt_two_lt_two]
  have hre : (H z).re ≤ φ z - φ η + A := by
    have := (abs_le.1 (hA z hzb)).1
    linarith
  have e : Real.exp (φ z - φ η + A) * Real.exp (-φ z) = Real.exp A * Real.exp (-φ η) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  calc ‖appendixF μ H η z‖ * Real.exp (-φ z)
      ≤ Real.sqrt 2 * massRadius μ η * Real.exp (H z).re * Real.exp (-φ z) := by
        gcongr
        exact norm_appendixF_le hρ z
    _ ≤ Real.sqrt 2 * massRadius μ η * Real.exp (φ z - φ η + A) * Real.exp (-φ z) := by
        gcongr
    _ = Real.sqrt 2 * massRadius μ η * (Real.exp (φ z - φ η + A) * Real.exp (-φ z)) := by ring
    _ = Real.sqrt 2 * Real.exp A * massRadius μ η * Real.exp (-φ η) := by rw [e]; ring

/-- The weighted `L²` norm of `F` with the decay weight `(1 + |z - η|/ρ(η))^{2N}`. -/
theorem lintegral_appendixF_le {φ : ℂ → ℝ} {A N : ℝ} (hρ : 0 < massRadius μ η) (hN : 0 ≤ N)
    (hA : ∀ z ∈ ball η (2 * massRadius μ η), |φ z - φ η - (H z).re| ≤ A) :
    ∫⁻ z, ENNReal.ofReal ((‖appendixF μ H η z‖ * Real.exp (-φ z)) ^ 2 *
        (1 + dist z η / massRadius μ η) ^ (2 * N)) ≤
      ENNReal.ofReal (8 * Real.pi * Real.exp A ^ 2 * 3 ^ (2 * N) *
        massRadius μ η ^ 4 * Real.exp (-φ η) ^ 2) := by
  set ρ := massRadius μ η with hρdef
  set c : ℝ := 2 * Real.exp A ^ 2 * 3 ^ (2 * N) * ρ ^ 2 * Real.exp (-φ η) ^ 2 with hc
  have hpt : ∀ z, ENNReal.ofReal ((‖appendixF μ H η z‖ * Real.exp (-φ z)) ^ 2 *
      (1 + dist z η / ρ) ^ (2 * N)) ≤ (ball η (2 * ρ)).indicator (fun _ ↦ ENNReal.ofReal c) z := by
    intro z
    by_cases hz : appendixF μ H η z = 0
    · simp [hz]
    have hlt := norm_sub_lt_of_appendixF_ne_zero hρ hz
    have hzb : z ∈ ball η (2 * ρ) := by
      rw [mem_ball, dist_eq_norm]
      nlinarith [sqrt_two_lt_two]
    rw [indicator_of_mem hzb]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := norm_appendixF_mul_exp_le hρ hA z
    have h0 : 0 ≤ ‖appendixF μ H η z‖ * Real.exp (-φ z) := by positivity
    have h2 : (‖appendixF μ H η z‖ * Real.exp (-φ z)) ^ 2 ≤
        (Real.sqrt 2 * Real.exp A * ρ * Real.exp (-φ η)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    have h3 : (1 + dist z η / ρ) ^ (2 * N) ≤ 3 ^ (2 * N) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [dist_eq_norm]
      have : ‖z - η‖ / ρ ≤ 2 := by rw [div_le_iff₀ hρ]; nlinarith [sqrt_two_lt_two]
      linarith
    have e : (Real.sqrt 2 * Real.exp A * ρ * Real.exp (-φ η)) ^ 2 =
        2 * Real.exp A ^ 2 * ρ ^ 2 * Real.exp (-φ η) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    rw [e] at h2
    calc (‖appendixF μ H η z‖ * Real.exp (-φ z)) ^ 2 * (1 + dist z η / ρ) ^ (2 * N)
        ≤ (2 * Real.exp A ^ 2 * ρ ^ 2 * Real.exp (-φ η) ^ 2) * 3 ^ (2 * N) := by gcongr
      _ = c := by rw [hc]; ring
  calc ∫⁻ z, ENNReal.ofReal ((‖appendixF μ H η z‖ * Real.exp (-φ z)) ^ 2 *
        (1 + dist z η / ρ) ^ (2 * N))
      ≤ ∫⁻ z, (ball η (2 * ρ)).indicator (fun _ ↦ ENNReal.ofReal c) z := lintegral_mono hpt
    _ = ENNReal.ofReal c * volume (ball η (2 * ρ)) := lintegral_indicator_const measurableSet_ball _
    _ = ENNReal.ofReal (8 * Real.pi * Real.exp A ^ 2 * 3 ^ (2 * N) * ρ ^ 4 *
          Real.exp (-φ η) ^ 2) := by
        rw [volume_ball_eq_ofReal _ (by positivity), ← ENNReal.ofReal_mul (by positivity), hc]
        congr 1
        ring

end F

/-! ## Hörmander's theorem on `ℂ ∖ {η}` (§2.5, step 2) -/

section Hormander

variable {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {H : ℂ → ℂ} {η : ℂ}

theorem IsRegularWeight.isDoublingMeasure (hφ : IsRegularWeight φ w Cd K) :
    IsDoublingMeasure (densityMeasure w) Cd :=
  hφ.doublingWeight.isDoublingMeasure hφ.doublingWith

theorem IsRegularWeight.density_pos (hφ : IsRegularWeight φ w Cd K) (z : ℂ) : 0 < w z := by
  have hρ := hφ.isDoublingMeasure.massRadius_pos z
  have hK : 0 < K := lt_of_lt_of_le one_pos hφ.one_le
  exact lt_of_lt_of_le (by positivity) (hφ.le_density z)

/-- `4/w(z) ≤ 4K ρ(z)²`. -/
theorem IsRegularWeight.inv_density_le (hφ : IsRegularWeight φ w Cd K) (z : ℂ) :
    (w z / 4)⁻¹ ≤ 4 * K * massRadius (densityMeasure w) z ^ 2 := by
  have hρ := hφ.isDoublingMeasure.massRadius_pos z
  have hK : 0 < K := lt_of_lt_of_le one_pos hφ.one_le
  have hw := hφ.density_pos z
  have h := hφ.le_density z
  rw [inv_div, div_le_iff₀ hw]
  rw [div_le_iff₀ (by positivity)] at h
  have : K * (K⁻¹ * 1) = 1 := by field_simp
  nlinarith

/-- The integrand of Hörmander's estimate is `≤ B ρ(η)² e^{-2φ(η)}` on `D(η, 2ρ(η))`, `0` outside. -/
theorem appendix_hormander_integrand (hφ : IsRegularWeight φ w Cd K) {A N R C₁ : ℝ}
    (hR : 1 ≤ R) (hN : 0 ≤ N)
    (hA : ∀ z ∈ ball η (2 * massRadius (densityMeasure w) η), |φ z - φ η - (H z).re| ≤ A)
    (hg : ∀ z, (dbar (appendixF (densityMeasure w) H η) z ≠ 0 →
        massRadius (densityMeasure w) η ≤ ‖z - η‖ ∧
          ‖z - η‖ ^ 2 ≤ 2 * massRadius (densityMeasure w) η ^ 2) ∧
        ‖dbar (appendixF (densityMeasure w) H η) z‖ ≤ C₁ * Real.exp (H z).re) (z : ℂ) :
    ENNReal.ofReal (‖dbar (appendixF (densityMeasure w) H η) z‖ ^ 2 *
        Real.exp (-appendixWeight φ (massRadius (densityMeasure w) η) R N η z) / (w z / 4)) ≤
      (ball η (2 * massRadius (densityMeasure w) η)).indicator (fun _ ↦ ENNReal.ofReal
        (36 * K * C₁ ^ 2 * Real.exp A ^ 2 * Real.exp (4 * Real.log R + (2 + N) * Real.log 3) *
          massRadius (densityMeasure w) η ^ 2 * Real.exp (-φ η) ^ 2)) z := by
  set ν := densityMeasure w
  set ρ := massRadius ν η with hρdef
  have hρ : 0 < ρ := hφ.isDoublingMeasure.massRadius_pos η
  set g := dbar (appendixF ν H η)
  by_cases hz : g z = 0
  · simp [hz]
  obtain ⟨h12, h3⟩ := hg z
  obtain ⟨h1, h2⟩ := h12 hz
  have hlt : ‖z - η‖ < 2 * ρ := by
    have : ‖z - η‖ ^ 2 < (2 * ρ) ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  have hzb : z ∈ ball η (2 * ρ) := by rwa [mem_ball, dist_eq_norm]
  rw [indicator_of_mem hzb]
  refine ENNReal.ofReal_le_ofReal ?_
  have hre : (H z).re ≤ φ z - φ η + A := by
    have := (abs_le.1 (hA z hzb)).1
    linarith
  set E := Real.exp (4 * Real.log R + (2 + N) * Real.log 3)
  have hW := appendixWeight_upper (φ := φ) hρ hR hN h1 h2
  have hg2 : ‖g z‖ ^ 2 ≤ (C₁ * Real.exp (φ z - φ η + A)) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) (h3.trans ?_) 2
    have hC₁ : 0 ≤ C₁ :=
      (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans h3)
    gcongr
  have hρz : massRadius ν z ≤ 3 * ρ := by
    have := massRadius_le_add_dist ν z η
    rw [dist_eq_norm] at this
    linarith
  have hinv : (w z / 4)⁻¹ ≤ 36 * K * ρ ^ 2 := by
    have := hφ.inv_density_le z
    have hK : 0 < K := lt_of_lt_of_le one_pos hφ.one_le
    have h0 := (hφ.isDoublingMeasure.massRadius_pos z).le
    calc (w z / 4)⁻¹ ≤ 4 * K * massRadius ν z ^ 2 := this
      _ ≤ 4 * K * (3 * ρ) ^ 2 := by gcongr
      _ = 36 * K * ρ ^ 2 := by ring
  have e : Real.exp (φ z - φ η + A) * Real.exp (-φ z) = Real.exp A * Real.exp (-φ η) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hw : 0 ≤ (w z / 4)⁻¹ := inv_nonneg.2 (by linarith [hφ.density_pos z])
  calc ‖g z‖ ^ 2 * Real.exp (-appendixWeight φ ρ R N η z) / (w z / 4)
      = ‖g z‖ ^ 2 * Real.exp (-appendixWeight φ ρ R N η z) * (w z / 4)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (C₁ * Real.exp (φ z - φ η + A)) ^ 2 * (Real.exp (-φ z) ^ 2 * E) *
          (36 * K * ρ ^ 2) := by gcongr
    _ = 36 * K * C₁ ^ 2 * (Real.exp (φ z - φ η + A) * Real.exp (-φ z)) ^ 2 * E * ρ ^ 2 := by
        ring
    _ = 36 * K * C₁ ^ 2 * Real.exp A ^ 2 * E * ρ ^ 2 * Real.exp (-φ η) ^ 2 := by rw [e]; ring

/-- **Hörmander's theorem** with the weight `e^{-Ψ}` on `ℂ ∖ {η}` (§2.5, step 2): a solution `U`
of `∂̄U = ∂̄F` with `∫ |U|² e^{-Ψ} ≤ B ρ(η)⁴ e^{-2φ(η)}`. -/
theorem appendix_hormander_step (hφ : IsRegularWeight φ w Cd K) (h2 : ContDiff ℝ 2 φ)
    {A N R C₁ : ℝ} (hR : 1 ≤ R) (hN : 0 ≤ N)
    (hRw : ∀ z, z ≠ η →
      w z / 4 ≤ OC.lap (appendixWeight φ (massRadius (densityMeasure w) η) R N η) z)
    (hH : DifferentiableOn ℂ H (ball η (2 * massRadius (densityMeasure w) η)))
    (hA : ∀ z ∈ ball η (2 * massRadius (densityMeasure w) η), |φ z - φ η - (H z).re| ≤ A)
    (hg : ∀ z, (dbar (appendixF (densityMeasure w) H η) z ≠ 0 →
        massRadius (densityMeasure w) η ≤ ‖z - η‖ ∧
          ‖z - η‖ ^ 2 ≤ 2 * massRadius (densityMeasure w) η ^ 2) ∧
        ‖dbar (appendixF (densityMeasure w) H η) z‖ ≤ C₁ * Real.exp (H z).re) :
    ∃ U : ℂ → ℂ, ∫⁻ z in {η}ᶜ, ENNReal.ofReal (‖U z‖ ^ 2 *
        Real.exp (-appendixWeight φ (massRadius (densityMeasure w) η) R N η z)) ≤
      ENNReal.ofReal (144 * Real.pi * K * C₁ ^ 2 * Real.exp A ^ 2 *
        Real.exp (4 * Real.log R + (2 + N) * Real.log 3) *
          massRadius (densityMeasure w) η ^ 4 * Real.exp (-φ η) ^ 2) ∧
      IsWeakDbarSol {η}ᶜ U (dbar (appendixF (densityMeasure w) H η)) := by
  set ν := densityMeasure w
  set ρ := massRadius ν η with hρdef
  have hρ : 0 < ρ := hφ.isDoublingMeasure.massRadius_pos η
  have hK : 0 < K := lt_of_lt_of_le one_pos hφ.one_le
  set g := dbar (appendixF ν H η) with hgdef
  set E := Real.exp (4 * Real.log R + (2 + N) * Real.log 3) with hE
  have hF := contDiff_appendixF hρ hH
  have hgc : Continuous g :=
    continuousOn_univ.1 (OC.continuousOn_dbar isOpen_univ
      (hF.of_le (by exact_mod_cast le_top)).contDiffOn)
  have hI : ∫⁻ z in {η}ᶜ, ENNReal.ofReal (‖g z‖ ^ 2 *
        Real.exp (-appendixWeight φ ρ R N η z) / (w z / 4)) ≤
      ENNReal.ofReal (144 * Real.pi * K * C₁ ^ 2 * Real.exp A ^ 2 * E * ρ ^ 4 *
        Real.exp (-φ η) ^ 2) := by
    calc ∫⁻ z in {η}ᶜ, ENNReal.ofReal (‖g z‖ ^ 2 *
          Real.exp (-appendixWeight φ ρ R N η z) / (w z / 4))
        ≤ ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 *
          Real.exp (-appendixWeight φ ρ R N η z) / (w z / 4)) := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ z, (ball η (2 * ρ)).indicator (fun _ ↦ ENNReal.ofReal
            (36 * K * C₁ ^ 2 * Real.exp A ^ 2 * E * ρ ^ 2 * Real.exp (-φ η) ^ 2)) z :=
          lintegral_mono (appendix_hormander_integrand hφ hR hN hA hg)
      _ = ENNReal.ofReal (36 * K * C₁ ^ 2 * Real.exp A ^ 2 * E * ρ ^ 2 * Real.exp (-φ η) ^ 2) *
            volume (ball η (2 * ρ)) := lintegral_indicator_const measurableSet_ball _
      _ = ENNReal.ofReal (144 * Real.pi * K * C₁ ^ 2 * Real.exp A ^ 2 * E * ρ ^ 4 *
            Real.exp (-φ η) ^ 2) := by
          rw [volume_ball_eq_ofReal _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  obtain ⟨U, hU1, hU2⟩ := OC.hormander isOpen_compl_singleton
    (contDiffOn_appendixWeight h2 hρ (by linarith) N η) (hφ.continuous.div_const 4).continuousOn
    (fun z _ ↦ by linarith [hφ.density_pos z]) (fun z hz ↦ hRw z hz) hgc.aestronglyMeasurable
    (hI.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨U, hU1.trans hI, hU2⟩

end Hormander

end MMO
