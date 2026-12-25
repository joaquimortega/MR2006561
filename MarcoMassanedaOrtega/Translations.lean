/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Integrals
import MarcoMassanedaOrtega.Bridge
import MarcoMassanedaOrtega.TranslationsPullback

/-!
# M11 — Scaled translations and invariance (paper, §3.4, pp. 886–888)

See `blueprint/M11_Translations.md`.

* `tau x s z = x + s z` is the scaled translation, for an **arbitrary** scale `s > 0` (the paper
  only uses `s = ρ_φ(x)`); `pullback μ x s = (τ_{x,s}⁻¹)_* μ` is the Laplacian of `φ ∘ τ_{x,s}`,
  and `pullbackDensity w x s = s² w ∘ τ_{x,s}` its density.  Identity (11) holds for every `s`:
  `ρ_{μ_{x,s}}(z) = ρ_μ(τ_{x,s} z)/s` (`massRadius_pullback`).
* `kappa q`, `potK q` are the kernel `κ` and the operator `K` of p. 886, with the sign of the
  Taylor polynomial corrected (NOTEBOOK, B7);
      `translatedWeight q w x s = K[w_{x,s}] - K[w_{x,s}](0)`
  is the paper's `φ_x` (for `s = ρ(x)`).
* Lemma 22 and Lemma 23 are stated for any weight `ψ` and any entire `H` with
  `Re H = φ ∘ τ_{x,s} - ψ`.  This covers both `φ_x` and `(1 + ε) φ_x` (with `(1 + ε) H`): §4
  (Lemma 29, Theorem 36(b)) must translate `(1 + ε) φ` with the scale `ρ_φ(x)` of `φ`, not with
  `ρ_{(1+ε)φ}(x)` (NOTEBOOK).

## Implementation notes

* `lemma22b` assumes `Measurable H` (approved change of the frozen statement, NOTEBOOK I-02: without
  it
  the statement is false for `p < ∞`, since `eLpNorm` of a non-measurable function is `∞`; take
  `H = iπ 1_N` with `N` non-measurable).  The paper's `H` is entire.
* `continuous_potK`: smooth cut-off `χ` (`ContDiffBump`); the near-field logarithmic part is a
  convolution of `χ f` with `log |·|` (`HasCompactSupport.continuous_convolution_left`), the rest is
  handled by dominated convergence (`kappaReg` is the part of the kernel regular on the diagonal).
* `exists_isRegularWeight_const_mul`: no chaining along segments is needed (for
  `ρ(z) < |z - ζ| ≤ Bρ(z)` the trivial bound `|w(z) - w(ζ)| ≤ w(z) + w(ζ) ≲ ρ(z)⁻²` suffices).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## The kernel `κ` and the operator `K` (p. 886) -/

/-- The kernel `κ_q` of p. 886, with the sign of the Taylor polynomial corrected (NOTEBOOK, B7):
for `|ζ| ≥ 1`, `κ_q(z, ζ) = (2π)⁻¹ (log |1 - z/ζ| - Re P_q(z/ζ))` where
`P_q(x) = -∑_{j=1}^q x^j/j` is the Taylor polynomial of degree `q` of `log (1 - x)`, written
`logTaylor (q+1) (-x)`; for `|ζ| < 1` we use `(2π)⁻¹ log |z - ζ|` (the paper's
`(2π)⁻¹ log |1 - z/ζ|` differs by a function of `ζ` alone, which cancels in `translatedWeight`). -/
def kappa (q : ℕ) (z ζ : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (if 1 ≤ ‖ζ‖ then Real.log ‖1 - z / ζ‖ - (logTaylor (q + 1) (-(z / ζ))).re
    else Real.log ‖z - ζ‖)

/-- The operator `K[f](z) = ∫ κ_q(z, ζ) f(ζ) dm(ζ)` (p. 886). -/
def potK (q : ℕ) (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∫ ζ, kappa q z ζ * f ζ

/-- Far-field bound of the kernel (the corrected form of the bound in the proof of Lemma 24,
NOTEBOOK B8): `|κ_q(z, ζ)| ≤ (|z|/|ζ|)^{q+1}` for `|ζ| ≥ max(1, 2|z|)`. -/
theorem abs_kappa_le (q : ℕ) {z ζ : ℂ} (hζ : 1 ≤ ‖ζ‖) (hz : 2 * ‖z‖ ≤ ‖ζ‖) :
    |kappa q z ζ| ≤ (‖z‖ / ‖ζ‖) ^ (q + 1) := by
  have hζ0 : 0 < ‖ζ‖ := lt_of_lt_of_le one_pos hζ
  set u : ℂ := -(z / ζ) with hu
  have hun : ‖u‖ = ‖z‖ / ‖ζ‖ := by rw [hu, norm_neg, norm_div]
  have hu2 : ‖u‖ ≤ 1 / 2 := by rw [hun, div_le_iff₀ hζ0]; linarith
  have hu1 : ‖u‖ < 1 := by linarith
  have hk : kappa q z ζ = (2 * Real.pi)⁻¹ * (Complex.log (1 + u) - logTaylor (q + 1) u).re := by
    rw [kappa, ite_eq_left hζ, Complex.sub_re, Complex.log_re, hu, ← sub_eq_add_neg]
  have hbound := Complex.norm_log_sub_logTaylor_le q hu1
  rw [hk, abs_mul, abs_of_pos (by positivity), ← hun]
  have h1 : ‖u‖ ^ (q + 1) * (1 - ‖u‖)⁻¹ / (q + 1) ≤ 2 * ‖u‖ ^ (q + 1) := by
    have h2 : (1 - ‖u‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    calc ‖u‖ ^ (q + 1) * (1 - ‖u‖)⁻¹ / (q + 1) ≤ ‖u‖ ^ (q + 1) * (1 - ‖u‖)⁻¹ :=
          div_le_self (by have := inv_pos.2 (by linarith : (0 : ℝ) < 1 - ‖u‖); positivity)
            (by have : (0 : ℝ) ≤ q := q.cast_nonneg; linarith)
      _ ≤ ‖u‖ ^ (q + 1) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * ‖u‖ ^ (q + 1) := by ring
  calc (2 * Real.pi)⁻¹ * |(Complex.log (1 + u) - logTaylor (q + 1) u).re|
      ≤ (2 * Real.pi)⁻¹ * (2 * ‖u‖ ^ (q + 1)) := by
        gcongr
        exact (Complex.abs_re_le_norm _).trans (hbound.trans h1)
    _ = ‖u‖ ^ (q + 1) / Real.pi := by field_simp
    _ ≤ ‖u‖ ^ (q + 1) := div_le_self (by positivity) (by linarith [Real.pi_gt_three])

/-! ### Auxiliary bounds for the kernel -/

theorem continuous_logTaylor (n : ℕ) : Continuous (logTaylor n) := by
  unfold logTaylor; fun_prop

theorem norm_logTaylor_le (n : ℕ) (w : ℂ) : ‖logTaylor n w‖ ≤ n * (1 + ‖w‖) ^ n := by
  unfold logTaylor
  calc ‖∑ j ∈ Finset.range n, (-1) ^ (j + 1) * w ^ j / (j : ℂ)‖
      ≤ ∑ j ∈ Finset.range n, ‖(-1) ^ (j + 1) * w ^ j / (j : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range n, (1 + ‖w‖) ^ n := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
          Complex.norm_natCast]
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simp only [pow_zero, CharP.cast_eq_zero, div_zero]
          positivity
        · calc ‖w‖ ^ j / j ≤ ‖w‖ ^ j := div_le_self (by positivity) (by exact_mod_cast hj0)
            _ ≤ (1 + ‖w‖) ^ j := pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
            _ ≤ (1 + ‖w‖) ^ n := pow_le_pow_right₀ (by linarith [norm_nonneg w])
                (Finset.mem_range.1 hj).le
    _ = n * (1 + ‖w‖) ^ n := by simp

theorem measurable_kappa (q : ℕ) : Measurable fun p : ℂ × ℂ ↦ kappa q p.1 p.2 := by
  unfold kappa
  refine Measurable.const_mul (Measurable.ite
    (measurableSet_le measurable_const measurable_snd.norm) ?_ ?_) _
  · exact (Real.measurable_log.comp (measurable_const.sub
      (measurable_fst.div measurable_snd)).norm).sub (Complex.measurable_re.comp
        ((continuous_logTaylor _).measurable.comp (measurable_fst.div measurable_snd).neg))
  · exact Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm

theorem measurable_kappa_left (q : ℕ) (z : ℂ) : Measurable (kappa q z) := by
  have h1 : Measurable (fun ζ : ℂ ↦ (z, ζ)) := measurable_const.prodMk measurable_id
  have h3 := (measurable_kappa q).comp h1
  exact h3

/-- Far field: `|κ_q(z, ζ)| ≤ (2R₀)^{q+1} (1 + |ζ|)^{-(q+1)}` for `|z| ≤ R₀`, `|ζ| ≥ max(1, 2R₀)`.
-/
theorem abs_kappa_le_far (q : ℕ) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {z ζ : ℂ} (hz : ‖z‖ ≤ R₀)
    (hζ1 : 1 ≤ ‖ζ‖) (hζ2 : 2 * R₀ ≤ ‖ζ‖) :
    |kappa q z ζ| ≤ (2 * R₀) ^ (q + 1) * (1 + ‖ζ‖) ^ (-((q : ℝ) + 1)) := by
  have hζ0 : 0 < ‖ζ‖ := by linarith
  refine (abs_kappa_le q hζ1 (by linarith)).trans ?_
  rw [Real.rpow_neg (by positivity), show ((q : ℝ) + 1) = ((q + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, ← div_eq_mul_inv, ← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ hζ0 (by positivity)]
  nlinarith [norm_nonneg z]

/-- Near field: `|κ_q(z, ζ)| ≤ (2π)⁻¹ (|log|z - ζ|| + C)` for `|z| ≤ R₀`, `|ζ| ≤ R`. -/
theorem abs_kappa_le_near (q : ℕ) {R₀ R : ℝ} {z ζ : ℂ} (hz : ‖z‖ ≤ R₀) (hζ : ‖ζ‖ ≤ R) :
    |kappa q z ζ| ≤
      (2 * Real.pi)⁻¹ * (|Real.log ‖z - ζ‖| + (R + (q + 1) * (1 + R₀) ^ (q + 1))) := by
  have hπ : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hR₀ : 0 ≤ R₀ := (norm_nonneg z).trans hz
  have hR : 0 ≤ R := (norm_nonneg ζ).trans hζ
  rw [kappa, abs_mul, abs_of_pos hπ]
  refine mul_le_mul_of_nonneg_left ?_ hπ.le
  have hC : 0 ≤ ((q : ℝ) + 1) * (1 + R₀) ^ (q + 1) := by positivity
  split_ifs with h1
  · have hζ0 : ζ ≠ 0 := by rintro rfl; norm_num at h1
    have hζn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
    have hlog : |Real.log ‖1 - z / ζ‖| ≤ |Real.log ‖z - ζ‖| + R := by
      by_cases hzζ : z = ζ
      · subst hzζ
        rw [div_self hζ0, sub_self, norm_zero, Real.log_zero, abs_zero]
        positivity
      · have h2 : 1 - z / ζ = (ζ - z) / ζ := by field_simp
        have hlogζ : |Real.log ‖ζ‖| ≤ R := by
          rw [abs_of_nonneg (Real.log_nonneg h1)]
          exact (Real.log_le_sub_one_of_pos hζn).trans (by linarith)
        rw [h2, norm_div, Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hzζ)))
          hζn.ne', norm_sub_rev]
        exact (abs_sub _ _).trans (by linarith)
    have hw : ‖-(z / ζ)‖ ≤ R₀ := by
      rw [norm_neg, norm_div]; exact (div_le_self (norm_nonneg _) h1).trans hz
    have hP : |(logTaylor (q + 1) (-(z / ζ))).re| ≤ ((q : ℝ) + 1) * (1 + R₀) ^ (q + 1) := by
      refine (Complex.abs_re_le_norm _).trans ((norm_logTaylor_le _ _).trans ?_)
      push_cast
      gcongr
    calc |Real.log ‖1 - z / ζ‖ - (logTaylor (q + 1) (-(z / ζ))).re|
        ≤ |Real.log ‖1 - z / ζ‖| + |(logTaylor (q + 1) (-(z / ζ))).re| := abs_sub _ _
      _ ≤ _ := by linarith
  · linarith [abs_nonneg (Real.log ‖z - ζ‖)]

/-- Uniform `L¹` bound of `κ_q(z, ·)` on a disc, for `z` in a disc. -/
theorem exists_integral_abs_kappa_near (q : ℕ) (R₀ R : ℝ) :
    ∃ M : ℝ, ∀ z : ℂ, ‖z‖ ≤ R₀ → IntegrableOn (kappa q z) (closedBall 0 R) ∧
      ∫ ζ in closedBall (0 : ℂ) R, |kappa q z ζ| ≤ M := by
  obtain ⟨M, hM⟩ := OC.integrableOn_log_norm_sub_uniform (isCompact_closedBall (0 : ℂ) R)
    (isCompact_closedBall (0 : ℂ) R₀)
  set C₁ : ℝ := R + (q + 1) * (1 + R₀) ^ (q + 1)
  refine ⟨(2 * Real.pi)⁻¹ * (M + volume.real (closedBall (0 : ℂ) R) * C₁), fun z hz ↦ ?_⟩
  have hz' : z ∈ closedBall (0 : ℂ) R₀ := by simpa using hz
  obtain ⟨hint, hle⟩ := hM z hz'
  have hint1 : IntegrableOn (fun ζ ↦ |Real.log ‖z - ζ‖|) (closedBall 0 R) := by
    simp_rw [norm_sub_rev z]; exact hint.abs
  have hint2 : IntegrableOn (fun ζ ↦ (2 * Real.pi)⁻¹ * (|Real.log ‖z - ζ‖| + C₁))
      (closedBall 0 R) :=
    (hint1.add (integrableOn_const measure_closedBall_lt_top.ne)).const_mul _
  have hbd : ∀ ζ ∈ closedBall (0 : ℂ) R,
      |kappa q z ζ| ≤ (2 * Real.pi)⁻¹ * (|Real.log ‖z - ζ‖| + C₁) := fun ζ hζ ↦
    abs_kappa_le_near q hz (by simpa using hζ)
  have hI : IntegrableOn (kappa q z) (closedBall 0 R) :=
    hint2.mono' (measurable_kappa_left q z).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_closedBall fun ζ hζ ↦ by
        rw [Real.norm_eq_abs]; exact hbd ζ hζ)
  refine ⟨hI, ?_⟩
  calc ∫ ζ in closedBall (0 : ℂ) R, |kappa q z ζ|
      ≤ ∫ ζ in closedBall (0 : ℂ) R, (2 * Real.pi)⁻¹ * (|Real.log ‖z - ζ‖| + C₁) :=
        setIntegral_mono_on hI.abs hint2 measurableSet_closedBall hbd
    _ = (2 * Real.pi)⁻¹ * ((∫ ζ in closedBall (0 : ℂ) R, |Real.log ‖ζ - z‖|) +
          volume.real (closedBall (0 : ℂ) R) * C₁) := by
        rw [integral_const_mul, integral_add hint1 (integrableOn_const
          measure_closedBall_lt_top.ne), setIntegral_const, smul_eq_mul]
        simp_rw [norm_sub_rev z]
    _ ≤ (2 * Real.pi)⁻¹ * (M + volume.real (closedBall (0 : ℂ) R) * C₁) := by
        gcongr

/-- The integrable majorant of the far field, `(1 + |ζ|)^{a - (q+1)}` (`a + 1 < q`). -/
theorem integrable_one_add_norm_rpow {a : ℝ} {q : ℕ} (hq : a + 1 < q) :
    Integrable fun ζ : ℂ ↦ (1 + ‖ζ‖) ^ (a - ((q : ℝ) + 1)) := by
  have h := integrable_one_add_norm (E := ℂ) (μ := volume) (r := (q : ℝ) + 1 - a)
    (by rw [Complex.finrank_real_complex]; push_cast; linarith)
  simpa only [neg_sub] using h

/-- Far-field bound of `κ_q(z, ζ) f(ζ)`. -/
theorem abs_kappa_mul_le_far (q : ℕ) {R₀ a B : ℝ} (hR₀ : 0 ≤ R₀) {f : ℂ → ℝ}
    (hfB : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ a) {z ζ : ℂ} (hz : ‖z‖ ≤ R₀)
    (hζ1 : 1 ≤ ‖ζ‖) (hζ2 : 2 * R₀ ≤ ‖ζ‖) :
    |kappa q z ζ * f ζ| ≤ (2 * R₀) ^ (q + 1) * B * (1 + ‖ζ‖) ^ (a - ((q : ℝ) + 1)) := by
  rw [abs_mul, sub_eq_add_neg, Real.rpow_add (by positivity)]
  calc |kappa q z ζ| * |f ζ|
      ≤ ((2 * R₀) ^ (q + 1) * (1 + ‖ζ‖) ^ (-((q : ℝ) + 1))) * (B * (1 + ‖ζ‖) ^ a) :=
        mul_le_mul (abs_kappa_le_far q hR₀ hz hζ1 hζ2) (hfB ζ) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem nonneg_of_growth {f : ℂ → ℝ} {a B : ℝ} (hfB : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ a) :
    0 ≤ B := by
  have h := hfB 0
  simp only [norm_zero, add_zero, Real.one_rpow, mul_one] at h
  exact (abs_nonneg _).trans h

/-- **Uniform `L¹` bound** of `κ_q(z, ·) f` for `|z| ≤ R₀` (`f` continuous with
`|f(ζ)| ≤ B(1 + |ζ|)^a`, `a + 1 < q`). -/
theorem exists_integral_abs_kappa_mul_le {q : ℕ} {f : ℂ → ℝ} {a B : ℝ} (hf : Continuous f)
    (hfB : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ a) (hq : a + 1 < q) (R₀ : ℝ) :
    ∃ M : ℝ, ∀ z : ℂ, ‖z‖ ≤ R₀ → Integrable (fun ζ ↦ kappa q z ζ * f ζ) ∧
      ∫ ζ, |kappa q z ζ * f ζ| ≤ M := by
  set R₁ := max R₀ 0
  set R : ℝ := max 1 (2 * R₁)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR2 : 2 * R₁ ≤ R := le_max_right _ _
  obtain ⟨Mn, hMn⟩ := exists_integral_abs_kappa_near q R₁ R
  obtain ⟨Mf, hMf⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hf.continuousOn
  have hB := nonneg_of_growth hfB
  set G : ℂ → ℝ := fun ζ ↦ (2 * R₁) ^ (q + 1) * B * (1 + ‖ζ‖) ^ (a - ((q : ℝ) + 1))
  have hG : Integrable G := (integrable_one_add_norm_rpow hq).const_mul _
  refine ⟨max Mf 0 * Mn + ∫ ζ, G ζ, fun z hz ↦ ?_⟩
  have hz' : ‖z‖ ≤ R₁ := hz.trans (le_max_left _ _)
  have hR₁ : 0 ≤ R₁ := le_max_right _ _
  obtain ⟨hIn, hInle⟩ := hMn z hz'
  have hmeas : AEStronglyMeasurable (fun ζ ↦ kappa q z ζ * f ζ) :=
    ((measurable_kappa_left q z).mul hf.measurable).aestronglyMeasurable
  have hnear : IntegrableOn (fun ζ ↦ kappa q z ζ * f ζ) (closedBall 0 R) :=
    hIn.mul_continuousOn hf.continuousOn (isCompact_closedBall _ _)
  have hfarb : ∀ ζ ∈ (closedBall (0 : ℂ) R)ᶜ, |kappa q z ζ * f ζ| ≤ G ζ := fun ζ hζ ↦ by
    have hζ' : R < ‖ζ‖ := by simpa using hζ
    exact abs_kappa_mul_le_far q hR₁ hfB hz' (by linarith) (by linarith)
  have hfar : IntegrableOn (fun ζ ↦ kappa q z ζ * f ζ) (closedBall 0 R)ᶜ :=
    hG.integrableOn.mono' hmeas.restrict (ae_restrict_of_forall_mem
      measurableSet_closedBall.compl fun ζ hζ ↦ by rw [Real.norm_eq_abs]; exact hfarb ζ hζ)
  have hI : Integrable (fun ζ ↦ kappa q z ζ * f ζ) := by
    rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : ℂ) R)]
    exact hnear.union hfar
  refine ⟨hI, ?_⟩
  rw [← integral_add_compl (measurableSet_closedBall (x := (0 : ℂ)) (ε := R)) hI.abs]
  refine add_le_add ?_ ?_
  · calc ∫ ζ in closedBall (0 : ℂ) R, |kappa q z ζ * f ζ|
        ≤ ∫ ζ in closedBall (0 : ℂ) R, max Mf 0 * |kappa q z ζ| :=
          setIntegral_mono_on hnear.abs (hIn.abs.const_mul _) measurableSet_closedBall
            fun ζ hζ ↦ by
              rw [abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (((Real.norm_eq_abs _).symm.trans_le
                (hMf ζ hζ)).trans (le_max_left _ _)) (abs_nonneg _)
      _ = max Mf 0 * ∫ ζ in closedBall (0 : ℂ) R, |kappa q z ζ| := integral_const_mul _ _
      _ ≤ max Mf 0 * Mn := mul_le_mul_of_nonneg_left hInle (le_max_right _ _)
  · calc ∫ ζ in (closedBall (0 : ℂ) R)ᶜ, |kappa q z ζ * f ζ|
        ≤ ∫ ζ in (closedBall (0 : ℂ) R)ᶜ, G ζ :=
          setIntegral_mono_on hfar.abs hG.integrableOn measurableSet_closedBall.compl hfarb
      _ ≤ ∫ ζ, G ζ := setIntegral_le_integral hG (Eventually.of_forall fun ζ ↦ by positivity)

theorem integrable_kappa_mul {q : ℕ} {f : ℂ → ℝ} {a B : ℝ} (hf : Continuous f)
    (hfB : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ a) (hq : a + 1 < q) (z : ℂ) :
    Integrable (fun ζ ↦ kappa q z ζ * f ζ) :=
  ((exists_integral_abs_kappa_mul_le hf hfB hq ‖z‖).choose_spec z le_rfl).1

/-- The part of `κ_q(z, ζ)` that is regular on the diagonal:
`κ_q(z, ζ) = (2π)⁻¹ log|z - ζ| + kappaReg q z ζ` for `ζ ≠ z` (`kappa_eq_log_add`). -/
def kappaReg (q : ℕ) (z ζ : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (if 1 ≤ ‖ζ‖ then -Real.log ‖ζ‖ - (logTaylor (q + 1) (-(z / ζ))).re else 0)

theorem kappa_eq_log_add (q : ℕ) {z ζ : ℂ} (h : ζ ≠ z) :
    kappa q z ζ = (2 * Real.pi)⁻¹ * Real.log ‖z - ζ‖ + kappaReg q z ζ := by
  unfold kappa kappaReg
  split_ifs with h1
  · have hζ0 : ζ ≠ 0 := by rintro rfl; norm_num at h1
    have h2 : 1 - z / ζ = (ζ - z) / ζ := by field_simp
    rw [h2, norm_div, Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 h))
      (norm_ne_zero_iff.2 hζ0), norm_sub_rev]
    ring
  · ring

theorem continuous_kappaReg_left (q : ℕ) (ζ : ℂ) : Continuous fun z ↦ kappaReg q z ζ := by
  unfold kappaReg
  split_ifs
  · exact continuous_const.mul (continuous_const.sub (Complex.continuous_re.comp
      ((continuous_logTaylor _).comp (continuous_id.div_const _).neg)))
  · exact continuous_const

theorem measurable_kappaReg_left (q : ℕ) (z : ℂ) : Measurable (kappaReg q z) := by
  unfold kappaReg
  refine Measurable.const_mul (Measurable.ite (measurableSet_le measurable_const measurable_norm)
    ?_ measurable_const) _
  exact (Real.measurable_log.comp measurable_norm).neg.sub (Complex.measurable_re.comp
    ((continuous_logTaylor _).measurable.comp (measurable_const.div measurable_id).neg))

theorem abs_kappaReg_le (q : ℕ) {R₀ R : ℝ} {z ζ : ℂ} (hz : ‖z‖ ≤ R₀) (hζ : ‖ζ‖ ≤ R) :
    |kappaReg q z ζ| ≤ (2 * Real.pi)⁻¹ * (R + (q + 1) * (1 + R₀) ^ (q + 1)) := by
  have hπ : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hR₀ : 0 ≤ R₀ := (norm_nonneg z).trans hz
  have hR : 0 ≤ R := (norm_nonneg ζ).trans hζ
  rw [kappaReg, abs_mul, abs_of_pos hπ]
  refine mul_le_mul_of_nonneg_left ?_ hπ.le
  split_ifs with h1
  · have hζn : 0 < ‖ζ‖ := by linarith
    have hlogζ : |Real.log ‖ζ‖| ≤ R := by
      rw [abs_of_nonneg (Real.log_nonneg h1)]
      exact (Real.log_le_sub_one_of_pos hζn).trans (by linarith)
    have hw : ‖-(z / ζ)‖ ≤ R₀ := by
      rw [norm_neg, norm_div]; exact (div_le_self (norm_nonneg _) h1).trans hz
    have hP : |(logTaylor (q + 1) (-(z / ζ))).re| ≤ ((q : ℝ) + 1) * (1 + R₀) ^ (q + 1) := by
      refine (Complex.abs_re_le_norm _).trans ((norm_logTaylor_le _ _).trans ?_)
      push_cast
      gcongr
    calc |-Real.log ‖ζ‖ - (logTaylor (q + 1) (-(z / ζ))).re|
        ≤ |-Real.log ‖ζ‖| + |(logTaylor (q + 1) (-(z / ζ))).re| := abs_sub _ _
      _ ≤ _ := by rw [abs_neg]; linarith
  · rw [abs_zero]; positivity

/-- `z ↦ κ_q(z, ζ)` is continuous at `z₀` when `|ζ| > max(1, |z₀|)`. -/
theorem continuousAt_kappa_far (q : ℕ) {z₀ ζ : ℂ} (hζ1 : 1 ≤ ‖ζ‖) (hζ : ‖z₀‖ < ‖ζ‖) :
    ContinuousAt (fun z ↦ kappa q z ζ) z₀ := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; norm_num at hζ1
  have hne : ‖1 - z₀ / ζ‖ ≠ 0 := by
    rw [norm_ne_zero_iff, sub_ne_zero]
    intro h
    have : ‖z₀ / ζ‖ = 1 := by rw [← h, norm_one]
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hζ0)] at this
    linarith
  simp only [kappa, ite_eq_left hζ1]
  refine continuousAt_const.mul (ContinuousAt.sub ?_ ?_)
  · exact ((continuous_const.sub (continuous_id.div_const ζ)).norm.continuousAt).log hne
  · exact (Complex.continuous_re.comp ((continuous_logTaylor _).comp
      (continuous_id.div_const ζ).neg)).continuousAt

/-- A smooth cut-off equal to `1` on `D̄(0, R)` and supported in `D(0, 2R)`, `0 ≤ χ ≤ 1`. -/
private theorem exists_cutoff_two_mul {R : ℝ} (hR : 0 < R) :
    ∃ χ : ℂ → ℝ, Continuous χ ∧ (∀ ζ, ‖ζ‖ ≤ R → χ ζ = 1) ∧ (∀ ζ, 0 ≤ χ ζ) ∧
      (∀ ζ, χ ζ ≤ 1) ∧ HasCompactSupport χ ∧ ∀ ζ, ¬ ‖ζ‖ ≤ 2 * R → χ ζ = 0 := by
  let c : ContDiffBump (0 : ℂ) := ⟨R, 2 * R, hR, by linarith⟩
  refine ⟨⇑c, c.continuous, fun ζ h ↦ c.one_of_mem_closedBall (by simpa using h),
    fun ζ ↦ c.nonneg, fun ζ ↦ c.le_one, c.hasCompactSupport, fun ζ h ↦ ?_⟩
  have : ζ ∉ Function.support (⇑c) := by
    rw [c.support_eq]
    simp only [mem_ball, dist_zero_right, not_lt]
    exact (not_le.1 h).le
  simpa using this

/-- Bound for the far part of the kernel integral in `continuous_potK`. -/
private theorem abs_kappa_cut_le {q : ℕ} {f : ℂ → ℝ} {a B R₀ R : ℝ} {χ : ℂ → ℝ}
    (hfB : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ a) (hR₀ : 0 ≤ R₀) (hR1 : 1 ≤ R) (hR2 : 2 * R₀ ≤ R)
    (hχ1 : ∀ ζ, ‖ζ‖ ≤ R → χ ζ = 1) (hχ0 : ∀ ζ, 0 ≤ χ ζ) (hχle : ∀ ζ, χ ζ ≤ 1) {z : ℂ}
    (hz : ‖z‖ ≤ R₀) (ζ : ℂ) :
    |kappa q z ζ * ((1 - χ ζ) * f ζ)| ≤
      (2 * R₀) ^ (q + 1) * B * (1 + ‖ζ‖) ^ (a - ((q : ℝ) + 1)) := by
  by_cases hζ : ‖ζ‖ ≤ R
  · rw [hχ1 ζ hζ, sub_self, zero_mul, mul_zero, abs_zero]
    positivity [nonneg_of_growth hfB]
  · rw [mul_left_comm, abs_mul, abs_of_nonneg (by linarith [hχle ζ])]
    calc (1 - χ ζ) * |kappa q z ζ * f ζ| ≤ 1 * |kappa q z ζ * f ζ| :=
          mul_le_mul_of_nonneg_right (by linarith [hχ0 ζ]) (abs_nonneg _)
      _ ≤ (2 * R₀) ^ (q + 1) * B * (1 + ‖ζ‖) ^ (a - ((q : ℝ) + 1)) := by
          rw [one_mul]; exact abs_kappa_mul_le_far q hR₀ hfB hz (by linarith) (by linarith)

theorem continuous_potK {q : ℕ} {f : ℂ → ℝ} {a B : ℝ} (hf : Continuous f)
    (hfB : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ a) (hq : a + 1 < q) : Continuous (potK q f) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  set R₀ : ℝ := ‖z₀‖ + 1
  have hR₀ : 0 ≤ R₀ := by positivity
  set R : ℝ := max 1 (2 * R₀)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR2 : 2 * R₀ ≤ R := le_max_right _ _
  -- a smooth cut-off `χ = 1` on `D̄(0, R)`, supported in `D(0, 2R)`
  obtain ⟨χ, hχc, hχ1, hχ0, hχle, hχs, hχsupp⟩ := exists_cutoff_two_mul (by linarith : 0 < R)
  set g : ℂ → ℝ := fun ζ ↦ χ ζ * f ζ with hg
  have hgc : Continuous g := hχc.mul hf
  have hgs : HasCompactSupport g := hχs.mul_right
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  have hnear : ∀ z ∈ ball z₀ 1, ‖z‖ ≤ R₀ := fun z hz ↦ by
    rw [mem_ball_iff_norm] at hz
    linarith [norm_sub_norm_le z z₀]
  set C₂ : ℝ := (2 * Real.pi)⁻¹ * (2 * R + (q + 1) * (1 + R₀) ^ (q + 1))
  set G : ℂ → ℝ := fun ζ ↦ (2 * R₀) ^ (q + 1) * B * (1 + ‖ζ‖) ^ (a - ((q : ℝ) + 1))
  have hGi : Integrable G := (integrable_one_add_norm_rpow hq).const_mul _
  have hbd2 : ∀ z, ‖z‖ ≤ R₀ → ∀ ζ, |kappaReg q z ζ * g ζ| ≤ C₂ * |g ζ| := fun z hz ζ ↦ by
    rw [abs_mul]
    by_cases hζ : ‖ζ‖ ≤ 2 * R
    · exact mul_le_mul_of_nonneg_right (abs_kappaReg_le q hz hζ) (abs_nonneg _)
    · simp [hg, hχsupp ζ hζ]
  have hbd3 : ∀ z, ‖z‖ ≤ R₀ → ∀ ζ, |kappa q z ζ * ((1 - χ ζ) * f ζ)| ≤ G ζ := fun z hz ζ ↦
    abs_kappa_cut_le hfB hR₀ hR1 hR2 hχ1 hχ0 hχle hz ζ
  have hm2 : ∀ z, AEStronglyMeasurable (fun ζ ↦ kappaReg q z ζ * g ζ) := fun z ↦
    ((measurable_kappaReg_left q z).mul hgc.measurable).aestronglyMeasurable
  have hm3 : ∀ z, AEStronglyMeasurable (fun ζ ↦ kappa q z ζ * ((1 - χ ζ) * f ζ)) := fun z ↦
    ((measurable_kappa_left q z).mul ((measurable_const.sub hχc.measurable).mul
      hf.measurable)).aestronglyMeasurable
  -- the three pieces
  have hP1 : Continuous fun z ↦ ∫ ζ, g ζ * Real.log ‖z - ζ‖ := by
    have hlog : LocallyIntegrable (fun u : ℂ ↦ Real.log ‖u‖) := by
      simpa using OC.locallyIntegrable_log_norm_sub (0 : ℂ)
    have := hgs.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hgc (μ := volume) hlog
    convert this using 1
    funext z
    simp [convolution_def]
  have hP2 : ContinuousAt (fun z ↦ ∫ ζ, kappaReg q z ζ * g ζ) z₀ := by
    refine continuousAt_of_dominated (bound := fun ζ ↦ C₂ * |g ζ|)
      (Eventually.of_forall hm2) ?_ (hgi.abs.const_mul _)
      (Eventually.of_forall fun ζ ↦ ((continuous_kappaReg_left q ζ).mul
        continuous_const).continuousAt)
    filter_upwards [ball_mem_nhds z₀ one_pos] with z hz
    exact Eventually.of_forall fun ζ ↦ by rw [Real.norm_eq_abs]; exact hbd2 z (hnear z hz) ζ
  have hP3 : ContinuousAt (fun z ↦ ∫ ζ, kappa q z ζ * ((1 - χ ζ) * f ζ)) z₀ := by
    refine continuousAt_of_dominated (bound := G) (Eventually.of_forall hm3) ?_ hGi
      (Eventually.of_forall fun ζ ↦ ?_)
    · filter_upwards [ball_mem_nhds z₀ one_pos] with z hz
      exact Eventually.of_forall fun ζ ↦ by rw [Real.norm_eq_abs]; exact hbd3 z (hnear z hz) ζ
    · by_cases hζ : ‖ζ‖ ≤ R
      · simp only [hχ1 ζ hζ, sub_self, zero_mul, mul_zero]
        exact continuousAt_const
      · exact (continuousAt_kappa_far q (by linarith) (by linarith)).mul continuousAt_const
  -- the decomposition near `z₀`
  have hdecomp : ∀ z, ‖z‖ ≤ R₀ → potK q f z = (2 * Real.pi)⁻¹ *
      (∫ ζ, g ζ * Real.log ‖z - ζ‖) + (∫ ζ, kappaReg q z ζ * g ζ) +
        ∫ ζ, kappa q z ζ * ((1 - χ ζ) * f ζ) := by
    intro z hz
    have hI2 : Integrable fun ζ ↦ kappaReg q z ζ * g ζ :=
      (hgi.abs.const_mul C₂).mono' (hm2 z) (Eventually.of_forall fun ζ ↦ by
        rw [Real.norm_eq_abs]; exact hbd2 z hz ζ)
    have hI3 : Integrable fun ζ ↦ kappa q z ζ * ((1 - χ ζ) * f ζ) :=
      hGi.mono' (hm3 z) (Eventually.of_forall fun ζ ↦ by
        rw [Real.norm_eq_abs]; exact hbd3 z hz ζ)
    have hIlog : Integrable fun ζ ↦ g ζ * Real.log ‖z - ζ‖ := by
      have := (OC.locallyIntegrable_log_norm_sub z).integrable_smul_right_of_hasCompactSupport
        hgc hgs
      refine this.congr (Eventually.of_forall fun ζ ↦ ?_)
      simp only [smul_eq_mul, norm_sub_rev ζ z, mul_comm]
    have hae : (fun ζ ↦ kappa q z ζ * g ζ) =ᵐ[volume]
        fun ζ ↦ (2 * Real.pi)⁻¹ * (g ζ * Real.log ‖z - ζ‖) + kappaReg q z ζ * g ζ := by
      filter_upwards [Measure.ae_ne volume z] with ζ hζ
      rw [kappa_eq_log_add q hζ]
      ring
    have hI1 : Integrable fun ζ ↦ kappa q z ζ * g ζ :=
      ((hIlog.const_mul _).add hI2).congr hae.symm
    calc potK q f z = ∫ ζ, (kappa q z ζ * g ζ + kappa q z ζ * ((1 - χ ζ) * f ζ)) := by
          rw [potK]; congr 1; funext ζ; simp only [hg]; ring
      _ = (∫ ζ, kappa q z ζ * g ζ) + ∫ ζ, kappa q z ζ * ((1 - χ ζ) * f ζ) :=
          integral_add hI1 hI3
      _ = _ := by
          rw [integral_congr_ae hae, integral_add (hIlog.const_mul _) hI2, integral_const_mul]
  have hcont : ContinuousAt (fun z ↦ (2 * Real.pi)⁻¹ * (∫ ζ, g ζ * Real.log ‖z - ζ‖) +
      (∫ ζ, kappaReg q z ζ * g ζ) + ∫ ζ, kappa q z ζ * ((1 - χ ζ) * f ζ)) z₀ :=
    ((continuousAt_const.mul hP1.continuousAt).add hP2).add hP3
  refine hcont.congr ?_
  filter_upwards [ball_mem_nhds z₀ one_pos] with z hz
  exact (hdecomp z (hnear z hz)).symm

/-- `z ↦ kappaReg q z ζ` is harmonic (a constant, or the real part of a polynomial). -/
theorem harmonicOnNhd_kappaReg (q : ℕ) (ζ : ℂ) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ kappaReg q z ζ) univ := by
  intro z _
  by_cases h1 : 1 ≤ ‖ζ‖
  · have hP : Differentiable ℂ (logTaylor (q + 1)) := fun w ↦
      (Complex.hasDerivAt_logTaylor q w).differentiableAt
    have hd : Differentiable ℂ fun w : ℂ ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        (-(Real.log ‖ζ‖ : ℂ) - logTaylor (q + 1) (-(w / ζ))) :=
      (differentiable_const _).mul ((differentiable_const _).sub
        (hP.comp (differentiable_id.div_const ζ).neg))
    have := (hd.analyticAt z).harmonicAt_re
    convert this using 1
    funext w
    simp only [kappaReg, ite_eq_left h1, Complex.re_ofReal_mul, Complex.sub_re, Complex.neg_re,
      Complex.ofReal_re]
  · simp only [kappaReg, ite_eq_right h1, mul_zero]
    exact InnerProductSpace.harmonicAt_const 0

/-- The kernel is a fundamental solution: `∫ κ_q(z, ζ) Δχ(z) dm(z) = χ(ζ)` for every `ζ`. -/
theorem integral_kappa_mul_laplacian (q : ℕ) {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hc : HasCompactSupport χ) (ζ : ℂ) :
    ∫ z, kappa q z ζ * Laplacian.laplacian χ z = χ ζ := by
  have hΔc := OC.continuous_laplacian hχ
  have hΔs := OC.hasCompactSupport_laplacian hc
  have hlogint : Integrable (fun z ↦ Real.log ‖z - ζ‖ * Laplacian.laplacian χ z) := by
    simpa [smul_eq_mul] using
      (OC.locallyIntegrable_log_norm_sub ζ).integrable_smul_right_of_hasCompactSupport hΔc hΔs
  have hregint : Integrable (fun z ↦ kappaReg q z ζ * Laplacian.laplacian χ z) :=
    ((continuous_kappaReg_left q ζ).mul hΔc).integrable_of_hasCompactSupport hΔs.mul_left
  have hreg : ∫ z, kappaReg q z ζ * Laplacian.laplacian χ z = 0 :=
    OC.integral_mul_laplacian_eq_zero_of_harmonicOnNhd isOpen_univ (harmonicOnNhd_kappaReg q ζ)
      hχ hc (subset_univ _)
  have hae : (fun z ↦ kappa q z ζ * Laplacian.laplacian χ z) =ᵐ[volume] fun z ↦
      (2 * Real.pi)⁻¹ * (Real.log ‖z - ζ‖ * Laplacian.laplacian χ z) +
        kappaReg q z ζ * Laplacian.laplacian χ z := by
    filter_upwards [Measure.ae_ne volume ζ] with z hz
    rw [kappa_eq_log_add q (Ne.symm hz)]
    ring
  rw [integral_congr_ae hae, integral_add (hlogint.const_mul _) hregint, integral_const_mul,
    OC.integral_log_norm_sub_mul_laplacian hχ hc ζ, hreg, add_zero]
  field_simp

/-- **`ΔK[f] = f`** in the sense of distributions (p. 887, "This operator solves the Poisson
equation"). -/
theorem integral_potK_mul_laplacian {q : ℕ} {f : ℂ → ℝ} {a B : ℝ} (hf : Continuous f)
    (hfB : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ a) (hq : a + 1 < q) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∫ z, potK q f z * Laplacian.laplacian χ z = ∫ z, χ z * f z := by
  have hΔc := OC.continuous_laplacian hχ
  have hΔs := OC.hasCompactSupport_laplacian hc
  obtain ⟨R₀, hR₀⟩ := hc.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := exists_integral_abs_kappa_mul_le hf hfB hq R₀
  set F : ℂ → ℂ → ℝ := fun z ζ ↦ kappa q z ζ * f ζ * Laplacian.laplacian χ z with hF
  have hFm : Measurable (Function.uncurry F) :=
    ((measurable_kappa q).mul (hf.measurable.comp measurable_snd)).mul
      (hΔc.measurable.comp measurable_fst)
  have hzero : ∀ z, z ∉ tsupport χ → Laplacian.laplacian χ z = 0 := fun z hz ↦
    OC.laplacian_eq_zero_of_notMem_tsupport hz
  have hmem : ∀ z, z ∈ tsupport χ → ‖z‖ ≤ R₀ := fun z hz ↦ by
    simpa using hR₀ hz
  have hint : Integrable (Function.uncurry F) (volume.prod volume) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    constructor
    · refine Eventually.of_forall fun z ↦ ?_
      by_cases hz : z ∈ tsupport χ
      · exact (hM z (hmem z hz)).1.mul_const (Laplacian.laplacian χ z)
      · simp [hF, hzero z hz]
    · refine ((hΔc.integrable_of_hasCompactSupport hΔs).norm.const_mul M).mono'
        (hFm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      have e : ∫ ζ, ‖Function.uncurry F (z, ζ)‖ =
          (∫ ζ, |kappa q z ζ * f ζ|) * ‖Laplacian.laplacian χ z‖ := by
        rw [← integral_mul_const]
        congr 1
        funext ζ
        simp only [Function.uncurry_apply_pair, hF, norm_mul, Real.norm_eq_abs, abs_mul]
      rw [e, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      by_cases hz : z ∈ tsupport χ
      · exact mul_le_mul_of_nonneg_right (hM z (hmem z hz)).2 (norm_nonneg _)
      · simp [hzero z hz]
  calc ∫ z, potK q f z * Laplacian.laplacian χ z = ∫ z, ∫ ζ, F z ζ := by
        congr 1; funext z; rw [potK, ← integral_mul_const]
    _ = ∫ ζ, ∫ z, F z ζ := integral_integral_swap hint
    _ = ∫ ζ, f ζ * ∫ z, kappa q z ζ * Laplacian.laplacian χ z := by
        congr 1; funext ζ; rw [← integral_const_mul]; congr 1; funext z; simp only [hF]; ring
    _ = ∫ z, χ z * f z := by
        simp_rw [integral_kappa_mul_laplacian q hχ hc, mul_comm]

theorem isSubharmonicWeight_potK {q : ℕ} {f : ℂ → ℝ} {a B : ℝ} (hf : Continuous f)
    (hfB : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ a) (hq : a + 1 < q) (hf0 : ∀ ζ, 0 ≤ f ζ) :
    IsSubharmonicWeight univ (potK q f) (densityMeasure f) := by
  refine ⟨(continuous_potK hf hfB hq).continuousOn, fun K _ hK ↦ ?_, by simp,
    fun χ hχ hc _ ↦ ?_⟩
  · obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    rw [densityMeasure, withDensity_apply _ hK.isClosed.measurableSet]
    calc ∫⁻ z in K, ENNReal.ofReal (f z) ≤ ∫⁻ _z in K, ENNReal.ofReal C :=
          setLIntegral_mono' hK.isClosed.measurableSet fun z hz ↦
            ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hC z hz))
      _ = ENNReal.ofReal C * volume K := setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top
  · rw [integral_potK_mul_laplacian hf hfB hq (hχ.of_le (WithTop.coe_le_coe.2 le_top)) hc,
      densityMeasure, integral_withDensity_eq_integral_toReal_smul
        (f := fun z ↦ ENNReal.ofReal (f z)) (ENNReal.measurable_ofReal.comp hf.measurable)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1
    funext z
    rw [ENNReal.toReal_ofReal (hf0 z), smul_eq_mul, mul_comm]

theorem potK_const_mul (q : ℕ) (c : ℝ) (f : ℂ → ℝ) :
    potK q (fun ζ ↦ c * f ζ) = fun z ↦ c * potK q f z := by
  funext z
  simp only [potK]
  rw [← integral_const_mul]
  congr 1
  funext ζ
  ring

/-- The tail integrals of an integrable function over `ℂ ∖ D̄(0, N)` tend to `0`. -/
private theorem exists_closedBall_tail_lt {G : ℂ → ℝ} (hGi : Integrable G) (ε' : ℝ)
    (hε' : 0 < ε') : ∃ N : ℕ, ∫ ζ in (closedBall (0 : ℂ) N)ᶜ, G ζ < ε' := by
  have hmono : Monotone fun n : ℕ ↦ closedBall (0 : ℂ) n := fun m n hmn ↦
    closedBall_subset_closedBall (Nat.cast_le.2 hmn)
  have hlimG := tendsto_setIntegral_of_monotone (μ := volume) (f := G)
    (fun n ↦ measurableSet_closedBall) hmono hGi.integrableOn
  rw [iUnion_closedBall_nat, Measure.restrict_univ] at hlimG
  obtain ⟨N, hN⟩ := (hlimG.eventually_const_lt
    (sub_lt_self (∫ ζ, G ζ) hε')).exists
  refine ⟨N, ?_⟩
  have := integral_add_compl (measurableSet_closedBall (x := (0 : ℂ)) (ε := (N : ℝ))) hGi
  linarith

/-- **Continuity of `K`** (used in Lemma 24, M12): locally uniform convergence of the densities,
with a uniform growth bound, gives locally uniform convergence of the potentials.  (The limit `f`
is then continuous with the same growth bound, unless `l = ⊥`, where the claim is trivial.) -/
theorem tendstoLocallyUniformly_potK {ι : Type*} {l : Filter ι} {q : ℕ} {F : ι → ℂ → ℝ}
    {f : ℂ → ℝ} {a B : ℝ} (hF : ∀ i, Continuous (F i))
    (hFB : ∀ i ζ, |F i ζ| ≤ B * (1 + ‖ζ‖) ^ a)
    (hq : a + 1 < q) (hlim : TendstoLocallyUniformly F f l) :
    TendstoLocallyUniformly (fun i ↦ potK q (F i)) (potK q f) l := by
  rcases l.eq_or_neBot with rfl | hl
  · exact fun _ _ _ ↦ ⟨univ, univ_mem, Filter.eventually_bot⟩
  -- the limit is continuous, with the same growth bound
  have hfc : Continuous f := hlim.continuous (Frequently.of_forall hF)
  have hfB : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ a := fun ζ ↦ by
    have ht := (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ ζ)
    exact le_of_tendsto' (continuous_abs.continuousAt.tendsto.comp ht) fun i ↦ hFB i ζ
  have hB := nonneg_of_growth hfB
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro Kc hKc
  obtain ⟨R₀', hR₀'⟩ := hKc.isBounded.subset_closedBall 0
  set R₀ : ℝ := max R₀' 0
  have hR₀ : 0 ≤ R₀ := le_max_right _ _
  have hzK : ∀ z ∈ Kc, ‖z‖ ≤ R₀ := fun z hz ↦ by
    have := hR₀' hz
    rw [mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set G : ℂ → ℝ := fun ζ ↦ (1 + ‖ζ‖) ^ (a - ((q : ℝ) + 1)) with hGdef
  have hGi : Integrable G := integrable_one_add_norm_rpow hq
  have hG0 : ∀ ζ, 0 ≤ G ζ := fun ζ ↦ by positivity
  set Cf : ℝ := (2 * R₀) ^ (q + 1) * (2 * B) with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  -- the tail of `G` outside a large disc
  obtain ⟨N, hN⟩ := exists_closedBall_tail_lt hGi (ε / (2 * (Cf + 1))) (by positivity)
  set R : ℝ := max N (max 1 (2 * R₀))
  have hR1 : 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR2 : 2 * R₀ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hRN : (N : ℝ) ≤ R := le_max_left _ _
  obtain ⟨Mn, hMn⟩ := exists_integral_abs_kappa_near q R₀ R
  set M : ℝ := max Mn 0
  set δ : ℝ := ε / (2 * (M + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hunif := tendstoLocallyUniformly_iff_forall_isCompact.1 hlim (closedBall 0 R)
    (isCompact_closedBall _ _)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif δ hδ0] with i hi z hz
  have hz' := hzK z hz
  obtain ⟨hIn, hInle⟩ := hMn z hz'
  have hIf := integrable_kappa_mul hfc hfB hq z
  have hIF := integrable_kappa_mul (hF i) (hFB i) hq z
  have hdiffB : ∀ ζ, |f ζ - F i ζ| ≤ 2 * B * (1 + ‖ζ‖) ^ a := fun ζ ↦ by
    have := abs_sub (f ζ) (F i ζ)
    linarith [hfB ζ, hFB i ζ]
  have hI : Integrable fun ζ ↦ |kappa q z ζ * f ζ - kappa q z ζ * F i ζ| := (hIf.sub hIF).abs
  rw [Real.dist_eq, potK, potK, ← integral_sub hIf hIF]
  refine (abs_integral_le_integral_abs).trans_lt ?_
  rw [← integral_add_compl (measurableSet_closedBall (x := (0 : ℂ)) (ε := R)) hI]
  have hnear : ∫ ζ in closedBall (0 : ℂ) R, |kappa q z ζ * f ζ - kappa q z ζ * F i ζ| ≤
      δ * M := by
    calc ∫ ζ in closedBall (0 : ℂ) R, |kappa q z ζ * f ζ - kappa q z ζ * F i ζ|
        ≤ ∫ ζ in closedBall (0 : ℂ) R, δ * |kappa q z ζ| :=
          setIntegral_mono_on hI.integrableOn (hIn.abs.const_mul _) measurableSet_closedBall
            fun ζ hζ ↦ by
              rw [← mul_sub, abs_mul, mul_comm]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              have := hi ζ hζ
              rw [Real.dist_eq] at this
              exact this.le
      _ = δ * ∫ ζ in closedBall (0 : ℂ) R, |kappa q z ζ| := integral_const_mul _ _
      _ ≤ δ * M := mul_le_mul_of_nonneg_left (hInle.trans (le_max_left _ _)) hδ0.le
  have hfar : ∫ ζ in (closedBall (0 : ℂ) R)ᶜ, |kappa q z ζ * f ζ - kappa q z ζ * F i ζ| ≤
      Cf * (ε / (2 * (Cf + 1))) := by
    have hb : ∀ ζ ∈ (closedBall (0 : ℂ) R)ᶜ,
        |kappa q z ζ * f ζ - kappa q z ζ * F i ζ| ≤ Cf * G ζ := fun ζ hζ ↦ by
      have hζ' : R < ‖ζ‖ := by simpa using hζ
      rw [← mul_sub]
      have := abs_kappa_mul_le_far q hR₀ hdiffB hz' (f := fun ζ ↦ f ζ - F i ζ) (ζ := ζ)
        (by linarith) (by linarith)
      simpa only [hCf, hGdef, mul_assoc] using this
    calc ∫ ζ in (closedBall (0 : ℂ) R)ᶜ, |kappa q z ζ * f ζ - kappa q z ζ * F i ζ|
        ≤ ∫ ζ in (closedBall (0 : ℂ) R)ᶜ, Cf * G ζ :=
          setIntegral_mono_on hI.integrableOn (hGi.const_mul _).integrableOn
            measurableSet_closedBall.compl hb
      _ = Cf * ∫ ζ in (closedBall (0 : ℂ) R)ᶜ, G ζ := integral_const_mul _ _
      _ ≤ Cf * ∫ ζ in (closedBall (0 : ℂ) N)ᶜ, G ζ := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hGi.integrableOn
            (Eventually.of_forall hG0) (Eventually.of_forall ?_)) hCf0
          exact compl_subset_compl.2 (closedBall_subset_closedBall hRN)
      _ ≤ Cf * (ε / (2 * (Cf + 1))) := mul_le_mul_of_nonneg_left hN.le hCf0
  have h1 : δ * M < ε / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h2 : Cf * (ε / (2 * (Cf + 1))) < ε / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

/-! ## The translated weights `φ_x` (p. 887) -/

/-- The translated weight `φ_{x,s} = K[w_{x,s}] - K[w_{x,s}](0)`, where `w_{x,s}` is the density of
`Δ(φ ∘ τ_{x,s})`.  For `s = ρ(x)` this is the paper's `φ_x` (p. 887). -/
def translatedWeight (q : ℕ) (w : ℂ → ℝ) (x : ℂ) (s : ℝ) (z : ℂ) : ℝ :=
  potK q (pullbackDensity w x s) z - potK q (pullbackDensity w x s) 0

theorem translatedWeight_zero (q : ℕ) (w : ℂ → ℝ) (x : ℂ) (s : ℝ) :
    translatedWeight q w x s 0 = 0 := sub_self _

/-- Linearity: the translated weight of `c φ` (density `c w`) is `c φ_{x,s}`.  This is how the
weights `(1 + ε) φ_x` of Lemma 29 and Theorem 36(b) arise. -/
theorem translatedWeight_const_mul (q : ℕ) (c : ℝ) (w : ℂ → ℝ) (x : ℂ) (s : ℝ) :
    translatedWeight q (fun z ↦ c * w z) x s = fun z ↦ c * translatedWeight q w x s z := by
  have : pullbackDensity (fun z ↦ c * w z) x s = fun z ↦ c * pullbackDensity w x s z := by
    funext z; simp only [pullbackDensity]; ring
  funext z
  simp only [translatedWeight, this, potK_const_mul]
  ring

/-- **Lemma 22(a)** (p. 887), for every scale `s > 0` and with the regular class: `φ_{x,s}` is a
regular weight with the same constants `Cd, K` and density `w_{x,s}`, `φ_{x,s}(0) = 0`,
`ρ_{φ_{x,s}}(0) = ρ_φ(x)/s` (`= 1` for `s = ρ(x)`), and `h_{x,s} = φ ∘ τ_{x,s} - φ_{x,s}` is
harmonic.  The degree `q₀` of the kernel depends only on `Cd`. -/
theorem lemma22a (Cd : ℝ≥0) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ (K : ℝ) (φ w : ℂ → ℝ) (x : ℂ) (s : ℝ),
      IsRegularWeight φ w Cd K → 0 < s →
        IsRegularWeight (translatedWeight q w x s) (pullbackDensity w x s) Cd K ∧
          translatedWeight q w x s 0 = 0 ∧
          massRadius (densityMeasure (pullbackDensity w x s)) 0 =
            massRadius (densityMeasure w) x / s ∧
          InnerProductSpace.HarmonicOnNhd
            (fun z ↦ φ (tau x s z) - translatedWeight q w x s z) univ := by
  obtain ⟨a, -, hgrowth⟩ := exists_density_growth Cd
  refine ⟨⌊a⌋₊ + 2, fun q hq K φ w x s h hs ↦ ?_⟩
  have hqa : a + 1 < q := by
    have h1 := Nat.lt_floor_add_one a
    have h2 : ((⌊a⌋₊ + 2 : ℕ) : ℝ) ≤ q := by exact_mod_cast hq
    push_cast at h2
    linarith
  have hreg' : IsRegularWeight (fun z ↦ φ (tau x s z)) (pullbackDensity w x s) Cd K :=
    h.comp_tau x hs
  have hK : 0 < K := lt_of_lt_of_le one_pos h.one_le
  have hμ := h.doublingWeight.isDoublingMeasure h.doublingWith
  have hρx := hμ.massRadius_pos x
  have hρ0 : massRadius (densityMeasure (pullbackDensity w x s)) 0 =
      massRadius (densityMeasure w) x / s := by
    rw [← pullback_densityMeasure w x hs, massRadius_pullback _ x hs, tau_zero]
  obtain ⟨B, -, hB'⟩ := hgrowth K (s / massRadius (densityMeasure w) x) (div_pos hs hρx)
  have hw0 : ∀ ζ, 0 ≤ pullbackDensity w x s ζ := fun ζ ↦
    (div_nonneg (inv_nonneg.2 hK.le) (sq_nonneg _)).trans (hreg'.le_density ζ)
  have hwB : ∀ ζ, |pullbackDensity w x s ζ| ≤ B * (1 + ‖ζ‖) ^ a := fun ζ ↦ by
    rw [abs_of_nonneg (hw0 ζ)]
    exact hB' _ _ hreg' (by rw [hρ0, inv_div]) ζ
  have hpot := isSubharmonicWeight_potK hreg'.continuous hwB hqa hw0
  have hT : IsSubharmonicWeight univ (translatedWeight q w x s)
      (densityMeasure (pullbackDensity w x s)) := by
    have := (isSubharmonicWeight_iff_oc.1 hpot).add_harmonic isOpen_univ
      (InnerProductSpace.harmonicOnNhd_const (-potK q (pullbackDensity w x s) 0))
    rw [isSubharmonicWeight_iff_oc]
    convert this using 1
    funext z
    simp [translatedWeight, sub_eq_add_neg]
  refine ⟨hreg'.of_isSubharmonicWeight hT, translatedWeight_zero q w x s, hρ0, ?_⟩
  exact OC.IsSubharmonicWeight.harmonicOnNhd_sub isOpen_univ
    (isSubharmonicWeight_iff_oc.1 hreg'.doublingWeight.weight) (isSubharmonicWeight_iff_oc.1 hT)

/-- **The kernel degree**: a degree `q` that works for every regular weight with doubling constant
`Cd` (`kernelDegree_spec`).  Downstream modules (M12–M18) use the standard translated weight
`stdTranslatedWeight Cd w x` with this degree. -/
def kernelDegree (Cd : ℝ≥0) : ℕ :=
  Classical.choose (lemma22a Cd)

theorem kernelDegree_spec (Cd : ℝ≥0) (K : ℝ) (φ w : ℂ → ℝ) (x : ℂ) (s : ℝ)
    (h : IsRegularWeight φ w Cd K) (hs : 0 < s) :
    IsRegularWeight (translatedWeight (kernelDegree Cd) w x s) (pullbackDensity w x s) Cd K ∧
      translatedWeight (kernelDegree Cd) w x s 0 = 0 ∧
      massRadius (densityMeasure (pullbackDensity w x s)) 0 =
        massRadius (densityMeasure w) x / s ∧
      InnerProductSpace.HarmonicOnNhd
        (fun z ↦ φ (tau x s z) - translatedWeight (kernelDegree Cd) w x s z) univ :=
  Classical.choose_spec (lemma22a Cd) _ le_rfl K φ w x s h hs

/-- The standard translated weight `φ_x` of p. 887: scale `s = ρ(x)` and degree `kernelDegree Cd`.
Its Laplacian has density `pullbackDensity w x (ρ(x))` and `ρ_{φ_x}(0) = 1`. -/
def stdTranslatedWeight (Cd : ℝ≥0) (w : ℂ → ℝ) (x : ℂ) : ℂ → ℝ :=
  translatedWeight (kernelDegree Cd) w x (massRadius (densityMeasure w) x)

/-- A harmonic function on `ℂ` is the real part of an entire function (the `H_x` of p. 887). -/
theorem exists_differentiable_re_eq {h : ℂ → ℝ} (hh : InnerProductSpace.HarmonicOnNhd h univ) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ z, (H z).re = h z := by
  obtain ⟨F, hF, hre⟩ := hh.exists_analyticOnNhd_univ_re_eq
  exact ⟨F, fun z ↦ (hF z (mem_univ z)).differentiableAt, fun z ↦ congrFun hre z⟩

/-! ## The translation operator `T_x` and Lemma 22(b) -/

/-- The scaled translation operator `T f = (f ∘ τ_{x,s}) e^{-H}` (p. 887). -/
def transOp (x : ℂ) (s : ℝ) (H : ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f (tau x s z) * Complex.exp (-H z)

/-- The inverse of `transOp`: `g ↦ (g ∘ τ_{x,s}⁻¹) e^{H ∘ τ_{x,s}⁻¹}`. -/
def transOpInv (x : ℂ) (s : ℝ) (H : ℂ → ℂ) (g : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  g (tauInv x s ζ) * Complex.exp (H (tauInv x s ζ))

theorem transOp_transOpInv (x : ℂ) {s : ℝ} (hs : s ≠ 0) (H g : ℂ → ℂ) :
    transOp x s H (transOpInv x s H g) = g := by
  funext z
  simp only [transOp, transOpInv, tauInv_tau x hs, mul_assoc, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, mul_one]

theorem transOpInv_transOp (x : ℂ) {s : ℝ} (hs : s ≠ 0) (H f : ℂ → ℂ) :
    transOpInv x s H (transOp x s H f) = f := by
  funext ζ
  simp only [transOp, transOpInv, tau_tauInv x hs, mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]

theorem differentiable_tau (x : ℂ) (s : ℝ) : Differentiable ℂ (tau x s) := by
  unfold tau; fun_prop

theorem differentiable_tauInv (x : ℂ) (s : ℝ) : Differentiable ℂ (tauInv x s) := by
  unfold tauInv; fun_prop

theorem differentiable_transOp (x : ℂ) (s : ℝ) {H f : ℂ → ℂ} (hH : Differentiable ℂ H)
    (hf : Differentiable ℂ f) : Differentiable ℂ (transOp x s H f) :=
  (hf.comp (differentiable_tau x s)).mul hH.neg.cexp

theorem differentiable_transOpInv (x : ℂ) (s : ℝ) {H g : ℂ → ℂ} (hH : Differentiable ℂ H)
    (hg : Differentiable ℂ g) : Differentiable ℂ (transOpInv x s H g) :=
  (hg.comp (differentiable_tauInv x s)).mul (hH.comp (differentiable_tauInv x s)).cexp

/-- The pointwise identity behind Lemma 22(b): `|T f| e^{-ψ} = |f ∘ τ| e^{-φ ∘ τ}`. -/
theorem norm_transOp_mul_exp {φ ψ : ℂ → ℝ} {x : ℂ} {s : ℝ} {H : ℂ → ℂ}
    (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z) (f : ℂ → ℂ) (z : ℂ) :
    ‖transOp x s H f z‖ * Real.exp (-ψ z) = ‖f (tau x s z)‖ * Real.exp (-φ (tau x s z)) := by
  rw [transOp, norm_mul, Complex.norm_exp, Complex.neg_re, hH, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The complex form: `(T f) e^{-ψ} = ((f e^{-φ}) ∘ τ) e^{-i Im H}`. -/
theorem transOp_mul_exp_eq {φ ψ : ℂ → ℝ} {x : ℂ} {s : ℝ} {H : ℂ → ℂ}
    (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z) (f : ℂ → ℂ) (z : ℂ) :
    transOp x s H f z * (Real.exp (-ψ z) : ℂ) =
      f (tau x s z) * (Real.exp (-φ (tau x s z)) : ℂ) * Complex.exp (-((H z).im * I)) := by
  rw [transOp, Complex.ofReal_exp, Complex.ofReal_exp, mul_assoc, mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 2
  apply Complex.ext
  · simp only [add_re, neg_re, ofReal_re, hH, mul_re, ofReal_im, I_re, I_im]
    ring
  · simp

/-- Multiplying by a measurable unimodular function does not change `eLpNorm` (also when the
function is not a.e. strongly measurable, where both sides are `∞`). -/
theorem eLpNorm_mul_of_norm_eq_one {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {F u : α → ℂ} (hu : Measurable u) (hu1 : ∀ z, ‖u z‖ = 1) (p : ℝ≥0∞) :
    eLpNorm (fun z ↦ F z * u z) p ν = eLpNorm F p ν := by
  by_cases hF : AEStronglyMeasurable F ν
  · exact eLpNorm_congr_norm_ae (hF.mul hu.aestronglyMeasurable) hF
      (Eventually.of_forall fun z ↦ by simp [hu1])
  · have hF' : ¬ AEStronglyMeasurable (fun z ↦ F z * u z) ν := by
      intro h
      apply hF
      have hu0 : ∀ z, u z ≠ 0 := fun z h0 ↦ by simpa [h0] using hu1 z
      have : F = fun z ↦ (F z * u z) * (u z)⁻¹ := by
        funext z; rw [mul_assoc, mul_inv_cancel₀ (hu0 z), mul_one]
      rw [this]
      exact h.mul hu.inv.aestronglyMeasurable
    rw [eLpNorm_of_not_aestronglyMeasurable hF, eLpNorm_of_not_aestronglyMeasurable hF']

/-- The measure `σ` of the pull-back is the pull-back of `σ` (by identity (11)). -/
theorem sigmaMeasure_pullback (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) :
    sigmaMeasure (pullback μ x s) = pullback (sigmaMeasure μ) x s := by
  have h1 : sigmaMeasure μ = densityMeasure (fun z ↦ (massRadius μ z ^ 2)⁻¹) := rfl
  rw [h1, pullback_densityMeasure _ x hs]
  unfold sigmaMeasure densityMeasure pullbackDensity
  congr 1
  funext z
  rw [massRadius_pullback μ x hs, div_pow, inv_div, div_eq_mul_inv]

theorem map_tau_sigmaMeasure_pullback (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) :
    Measure.map (tau x s) (sigmaMeasure (pullback μ x s)) = sigmaMeasure μ := by
  rw [sigmaMeasure_pullback μ x hs, pullback,
    Measure.map_map (continuous_tau x s).measurable (continuous_tauInv x s).measurable]
  have : tau x s ∘ tauInv x s = id := funext (tau_tauInv x hs.ne')
  rw [this, Measure.map_id]

/-- **Lemma 22(b) with a measurable `H`** (the form used in this file and downstream; the frozen
`lemma22b`, without any measurability of `H`, fails for `p < ∞`, see the implementation notes):
`T` is an isometry `F^p_φ → F^p_ψ` for every `p` and every scale. -/
theorem lemma22b_of_measurable {φ ψ : ℂ → ℝ} (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s)
    {H : ℂ → ℂ} (hHm : Measurable H) (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z) (p : ℝ≥0∞)
    (f : ℂ → ℂ) :
    fockNorm ψ (pullback μ x s) p (transOp x s H f) = fockNorm φ μ p f := by
  unfold fockNorm
  split_ifs with hp
  · rw [← (tau_surjective x hs.ne').iSup_comp fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))]
    simp_rw [norm_transOp_mul_exp hH]
  · have hu : Measurable fun z ↦ Complex.exp (-((H z).im * I)) := by fun_prop
    have hu1 : ∀ z, ‖Complex.exp (-((H z).im * I))‖ = 1 := fun z ↦ by
      rw [Complex.norm_exp]; simp
    rw [← map_tau_sigmaMeasure_pullback μ x hs,
      (measurableEmbedding_tau x hs.ne').eLpNorm_map_measure]
    simp_rw [transOp_mul_exp_eq hH]
    exact eLpNorm_mul_of_norm_eq_one hu hu1 p

/-- **Lemma 22(b)** (p. 887): `T_x` is an isometry `F^p_φ → F^p_ψ` for every `p ∈ [0, ∞]`, every
scale `s > 0` and every measurable `H` with `Re H = φ ∘ τ - ψ` (in the paper `H` is entire).  The
measurability of `H` is needed (NOTEBOOK I-02). -/
theorem lemma22b {φ ψ : ℂ → ℝ} (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) {H : ℂ → ℂ}
    (hHm : Measurable H) (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    fockNorm ψ (pullback μ x s) p (transOp x s H f) = fockNorm φ μ p f :=
  lemma22b_of_measurable μ x hs hHm hH p f

theorem lemma22b_memFock {φ ψ : ℂ → ℝ} (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s)
    {H : ℂ → ℂ} (hHd : Differentiable ℂ H) (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z)
    (p : ℝ≥0∞) (f : ℂ → ℂ) :
    MemFock ψ (pullback μ x s) p (transOp x s H f) ↔ MemFock φ μ p f := by
  unfold MemFock
  rw [lemma22b_of_measurable μ x hs hHd.continuous.measurable hH p f]
  constructor
  · rintro ⟨hd, hn⟩
    refine ⟨?_, hn⟩
    rw [← transOpInv_transOp x hs.ne' H f]
    exact differentiable_transOpInv x s hHd hd
  · rintro ⟨hd, hn⟩
    exact ⟨differentiable_transOp x s hHd hd, hn⟩

/-- The identity `‖f|Λ‖_{ℓ^p_φ(Λ)} = ‖T f|Λ_x‖_{ℓ^p_{φ_x}(Λ_x)}` (proof of Lemma 23(b)), with
`Λ_{x,s} = τ_{x,s}⁻¹(Λ)`. -/
theorem seqNorm_transOp {φ ψ : ℂ → ℝ} (x : ℂ) {s : ℝ} (hs : 0 < s) {H : ℂ → ℂ}
    (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z) (p : ℝ≥0∞) (Λ : Set ℂ) (v : ℂ → ℂ) :
    seqNorm ψ p (tau x s ⁻¹' Λ) (transOp x s H v) = seqNorm φ p Λ v := by
  unfold seqNorm
  simp_rw [norm_transOp_mul_exp hH]
  split_ifs with hp
  · conv_rhs => rw [← image_preimage_eq Λ (tau_surjective x hs.ne'), iSup_image]
  · congr 1
    let e : ↥(tau x s ⁻¹' Λ) ≃ ↥Λ :=
      { toFun := fun a ↦ ⟨tau x s a, a.property⟩
        invFun := fun b ↦ ⟨tauInv x s b, by simp [tau_tauInv x hs.ne', b.property]⟩
        left_inv := fun a ↦ Subtype.ext (tauInv_tau x hs.ne' a)
        right_inv := fun b ↦ Subtype.ext (tau_tauInv x hs.ne' b) }
    exact e.tsum_eq fun b : ↥Λ ↦ ENNReal.ofReal (‖v b‖ * Real.exp (-φ b)) ^ p.toReal

/-! ## Lemma 23 -/

/-- **Lemma 23(a)** (p. 888), with the same separation constant. -/
theorem lemma23a_with (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) (δ : ℝ) (Λ : Set ℂ) :
    IsRhoSeparatedWith (pullback μ x s) δ (tau x s ⁻¹' Λ) ↔ IsRhoSeparatedWith μ δ Λ := by
  have key : ∀ a b, δ * max (massRadius (pullback μ x s) a) (massRadius (pullback μ x s) b) ≤
      dist a b ↔ δ * max (massRadius μ (tau x s a)) (massRadius μ (tau x s b)) ≤
        dist (tau x s a) (tau x s b) := by
    intro a b
    rw [massRadius_pullback μ x hs, massRadius_pullback μ x hs, dist_tau x hs,
      max_div_div_right hs.le, mul_div_assoc', div_le_iff₀ hs, mul_comm (dist a b) s]
  constructor
  · intro h a ha b hb hab
    obtain ⟨a', rfl⟩ := tau_surjective x hs.ne' a
    obtain ⟨b', rfl⟩ := tau_surjective x hs.ne' b
    exact (key a' b').1 (h a' ha b' hb fun e ↦ hab (by rw [e]))
  · intro h a ha b hb hab
    exact (key a b).2 (h _ ha _ hb ((tau_injective x hs.ne').ne hab))

theorem lemma23a (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) (Λ : Set ℂ) :
    IsRhoSeparated (pullback μ x s) (tau x s ⁻¹' Λ) ↔ IsRhoSeparated μ Λ := by
  rw [isRhoSeparated_iff, isRhoSeparated_iff]
  simp_rw [lemma23a_with μ x hs]

theorem isFiniteUnionRhoSeparated_pullback_iff (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s)
    (Λ : Set ℂ) :
    IsFiniteUnionRhoSeparated (pullback μ x s) (tau x s ⁻¹' Λ) ↔
      IsFiniteUnionRhoSeparated μ Λ := by
  constructor
  · rintro ⟨n, Λs, hsep, hΛ⟩
    refine ⟨n, fun i ↦ tau x s '' Λs i, fun i ↦ ?_, ?_⟩
    · rw [← lemma23a μ x hs, preimage_image_eq _ (tau_injective x hs.ne')]
      exact hsep i
    · rw [← image_iUnion, ← hΛ, image_preimage_eq _ (tau_surjective x hs.ne')]
  · rintro ⟨n, Λs, hsep, hΛ⟩
    exact ⟨n, fun i ↦ tau x s ⁻¹' Λs i, fun i ↦ (lemma23a μ x hs _).2 (hsep i),
      by rw [hΛ, preimage_iUnion]⟩

/-- **Lemma 23(b), sampling, with the same constant** (p. 888). -/
theorem lemma23b_sampling_with {φ ψ : ℂ → ℝ} (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s)
    {H : ℂ → ℂ} (hHd : Differentiable ℂ H) (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z)
    (p : ℝ≥0∞) (Λ : Set ℂ) (C : ℝ≥0) :
    IsSamplingWith ψ (pullback μ x s) p (tau x s ⁻¹' Λ) C ↔ IsSamplingWith φ μ p Λ C := by
  have hHm := hHd.continuous.measurable
  constructor
  · intro h f hf
    have := h (transOp x s H f) ((lemma22b_memFock μ x hs hHd hH p f).2 hf)
    rwa [lemma22b_of_measurable μ x hs hHm hH, seqNorm_transOp x hs hH] at this
  · intro h g hg
    have hg' : MemFock φ μ p (transOpInv x s H g) := by
      rw [← lemma22b_memFock μ x hs hHd hH, transOp_transOpInv x hs.ne']
      exact hg
    have := h _ hg'
    rwa [← lemma22b_of_measurable μ x hs hHm hH, ← seqNorm_transOp x hs hH,
      transOp_transOpInv x hs.ne'] at this

theorem lemma23b_sampling {φ ψ : ℂ → ℝ} (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s)
    {H : ℂ → ℂ} (hHd : Differentiable ℂ H) (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z)
    (p : ℝ≥0∞) (Λ : Set ℂ) :
    IsSampling ψ (pullback μ x s) p (tau x s ⁻¹' Λ) ↔ IsSampling φ μ p Λ :=
  exists_congr fun C ↦ and_congr Iff.rfl (lemma23b_sampling_with μ x hs hHd hH p Λ C)

/-- **Lemma 23(b), interpolation, with the same constant `M`** (p. 888). -/
theorem lemma23b_interpolating_with {φ ψ : ℂ → ℝ} (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s)
    {H : ℂ → ℂ} (hHd : Differentiable ℂ H) (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z)
    (p : ℝ≥0∞) (Λ : Set ℂ) (M : ℝ≥0) :
    IsInterpolatingWith ψ (pullback μ x s) p (tau x s ⁻¹' Λ) M ↔
      IsInterpolatingWith φ μ p Λ M := by
  have hHm := hHd.continuous.measurable
  constructor
  · intro h v hv
    have hv' : seqNorm ψ p (tau x s ⁻¹' Λ) (transOp x s H v) < ∞ := by
      rwa [seqNorm_transOp x hs hH]
    obtain ⟨g, hg, hgv, hgn⟩ := h _ hv'
    refine ⟨transOpInv x s H g, ?_, fun a ha ↦ ?_, ?_⟩
    · rw [← lemma22b_memFock μ x hs hHd hH, transOp_transOpInv x hs.ne']
      exact hg
    · have hmem : tauInv x s a ∈ tau x s ⁻¹' Λ := by simp [tau_tauInv x hs.ne', ha]
      rw [transOpInv, hgv _ hmem, transOp, tau_tauInv x hs.ne', mul_assoc, ← Complex.exp_add,
        neg_add_cancel, Complex.exp_zero, mul_one]
    · rw [← lemma22b_of_measurable μ x hs hHm hH, transOp_transOpInv x hs.ne',
        ← seqNorm_transOp x hs hH]
      exact hgn
  · intro h v hv
    have hu : seqNorm φ p Λ (transOpInv x s H v) < ∞ := by
      rwa [← seqNorm_transOp x hs hH, transOp_transOpInv x hs.ne']
    obtain ⟨f, hf, hfv, hfn⟩ := h _ hu
    refine ⟨transOp x s H f, (lemma22b_memFock μ x hs hHd hH p f).2 hf, fun a ha ↦ ?_, ?_⟩
    · rw [transOp, hfv _ ha, transOpInv, tauInv_tau x hs.ne', mul_assoc, ← Complex.exp_add,
        add_neg_cancel, Complex.exp_zero, mul_one]
    · rw [lemma22b_of_measurable μ x hs hHm hH]
      calc fockNorm φ μ p f ≤ M * seqNorm φ p Λ (transOpInv x s H v) := hfn
        _ = M * seqNorm ψ p (tau x s ⁻¹' Λ) v := by
            rw [← seqNorm_transOp x hs hH, transOp_transOpInv x hs.ne']

theorem lemma23b_interpolating {φ ψ : ℂ → ℝ} (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s)
    {H : ℂ → ℂ} (hHd : Differentiable ℂ H) (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z)
    (p : ℝ≥0∞) (Λ : Set ℂ) :
    IsInterpolating ψ (pullback μ x s) p (tau x s ⁻¹' Λ) ↔ IsInterpolating φ μ p Λ := by
  constructor
  · intro h v hv
    have hv' : seqNorm ψ p (tau x s ⁻¹' Λ) (transOp x s H v) < ∞ := by
      rwa [seqNorm_transOp x hs hH]
    obtain ⟨g, hg, hgv⟩ := h _ hv'
    refine ⟨transOpInv x s H g, ?_, fun a ha ↦ ?_⟩
    · rw [← lemma22b_memFock μ x hs hHd hH, transOp_transOpInv x hs.ne']
      exact hg
    · have hmem : tauInv x s a ∈ tau x s ⁻¹' Λ := by simp [tau_tauInv x hs.ne', ha]
      rw [transOpInv, hgv _ hmem, transOp, tau_tauInv x hs.ne', mul_assoc, ← Complex.exp_add,
        neg_add_cancel, Complex.exp_zero, mul_one]
  · intro h v hv
    have hu : seqNorm φ p Λ (transOpInv x s H v) < ∞ := by
      rwa [← seqNorm_transOp x hs hH, transOp_transOpInv x hs.ne']
    obtain ⟨f, hf, hfv⟩ := h _ hu
    refine ⟨transOp x s H f, (lemma22b_memFock μ x hs hHd hH p f).2 hf, fun a ha ↦ ?_⟩
    rw [transOp, hfv _ ha, transOpInv, tauInv_tau x hs.ne', mul_assoc, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, mul_one]

/-- The identity `D_{Δφ}(z, r, Λ) = D_{Δφ_x}(τ_x⁻¹(z), r, Λ_x)` (proof of Lemma 23(c)), for every
scale. -/
theorem densityQuot_pullback (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) (Λ : Set ℂ) (r : ℝ)
    (z : ℂ) : densityQuot (pullback μ x s) (tau x s ⁻¹' Λ) r z = densityQuot μ Λ r (tau x s z) := by
  unfold densityQuot
  rw [massRadius_pullback μ x hs]
  have e : s * (r * (massRadius μ (tau x s z) / s)) = r * massRadius μ (tau x s z) := by
    field_simp
  rw [← preimage_tau_closedBall x hs z, e, ← preimage_inter,
    encard_preimage_of_injective_subset_range (tau_injective x hs.ne')
      (by rw [range_eq_univ.2 (tau_surjective x hs.ne')]; exact subset_univ _),
    pullback_ball μ x hs, e]

/-- **Lemma 23(c)** (p. 888): the densities are invariant. -/
theorem lemma23c (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) (Λ : Set ℂ) :
    upperDensity (pullback μ x s) (tau x s ⁻¹' Λ) = upperDensity μ Λ ∧
      lowerDensity (pullback μ x s) (tau x s ⁻¹' Λ) = lowerDensity μ Λ := by
  have h1 : ∀ r, ⨆ z, densityQuot (pullback μ x s) (tau x s ⁻¹' Λ) r z =
      ⨆ ζ, densityQuot μ Λ r ζ := fun r ↦ by
    simp_rw [densityQuot_pullback μ x hs]
    exact (tau_surjective x hs.ne').iSup_comp (densityQuot μ Λ r)
  have h2 : ∀ r, ⨅ z, densityQuot (pullback μ x s) (tau x s ⁻¹' Λ) r z =
      ⨅ ζ, densityQuot μ Λ r ζ := fun r ↦ by
    simp_rw [densityQuot_pullback μ x hs]
    exact (tau_surjective x hs.ne').iInf_comp (densityQuot μ Λ r)
  unfold upperDensity lowerDensity
  simp only [h1, h2, and_self]

end MMO
