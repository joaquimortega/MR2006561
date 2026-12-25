/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Integrals
import MarcoMassanedaOrtega.Foundations.NormalFamily
import MarcoMassanedaOrtega.Local.MeanValue
import MarcoMassanedaOrtega.Local.LogEstimates
import MarcoMassanedaOrtega.LocalPotential

/-!
# M07 — Local estimates for functions in `F^p_φ` (paper, §2.2 and §3.1, pp. 875, 883–884)

Blueprint: `blueprint/M07_Local.md`.

* **Lemma 13** (`lemma13`, `lemma13_holomorphic`, `lemma13_decomposition`): on `D^K(z)`,
  `φ = φ(z) + Re H_z + (p_z - p_z(z))` with `H_z` holomorphic, `H_z(z) = 0`, and `p_z` the
  logarithmic potential of `μ|D^K(z)` (`localPotential`), which is bounded and Hölder
  continuous at scale `ρ` with constants depending only on `Cd` (and `K`).
* **Lemma 19 (a), (c)** (`lemma19a`, `lemma19a_pow`, `lemma19c`), in root form, uniform in
  `p ∈ [1, ∞]` and in `Cd`.
* **Oscillation** (`oscillation`, `oscillation_small`): replaces the gradient estimate of
  Lemma 19(b); valid for every doubling weight.
* **Lemma 20** (`lemma20`, and `lemma20_radius` at any radius `s`).
* The weighted local maximum principle (`norm_mul_exp_le_of_sphere`).
* `F^p_φ ⊆ F^q_φ` for `p ≤ q` (`norm_le_fockNorm`, `fockNorm_top_le`, `fockNorm_le_of_le`,
  `MemFock.of_le`), domination (`MemFock.of_norm_le`), the Bessel inequality for `ρ`-separated
  sets (`bessel`, local form `bessel_local`, per-weight form `bessel_inequality`), completeness
  (`memFock_complete`), Fatou and normal families (`fockNorm_le_liminf`,
  `exists_subseq_tendsto_fock`).
* Basic API of `fockNorm` (`fockNorm_const_mul`, `fockNorm_add_le`, `fockNorm_top_eq_eLpNorm`) and
  of `seqNorm` (`seqNorm_mono`, `seqNorm_iUnion_le`, `seqNorm_union_le`, `ofReal_le_seqNorm`,
  `seqNorm_eq_zero_iff`, `seqNorm_const_mul`).

Every quantitative statement is uniform: the constants depend only on the doubling constant
`Cd` and the explicit parameters (README §2.6), so that §4 can apply them to the translated
weights `φ_x` and to `(1 + ε)φ`.

Auxiliary files: `Local/MeanValue.lean` (the mean value inequality on discs and annuli, Step 0 of
Lemma 19) and `Local/LogEstimates.lean` (logarithmic estimates for the local potential and the
measure `σ`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Lemma 19 (a), (c): pointwise estimates -/

/-- **Lemma 19(c)** (paper, p. 883), root form: for `r < s` (and `0 < s`),
`|f(z)| e^{-φ(z)} ≤ C ‖f e^{-φ}‖_{L^p(σ|D^s(z) \ D^r(z))}`. -/
theorem lemma19c (Cd : ℝ≥0) (r s : ℝ) (hs : 0 < s) (hrs : r < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z s) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
          ENNReal.ofReal C * eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ z s \ rhoBall μ z r)) := by
  obtain ⟨A, -, hAH⟩ := lemma13_holomorphic Cd s
  set rp := max r 0 with hrp
  have hrps : rp < s := max_lt hrs hs
  set k := (1 + s) ^ 2 / (Real.pi * (s ^ 2 - rp ^ 2)) with hk
  refine ⟨Real.exp A * max 1 k, by positivity, ?_⟩
  intro φ μ hφ hd p hp f z hf
  have hμ := hφ.isDoublingMeasure hd
  set ρ := massRadius μ z
  have hρ : 0 < ρ := hμ.massRadius_pos z
  obtain ⟨H, hH, hH0, hHb⟩ := hAH φ μ hφ hd z
  have hann : rhoBall μ z s \ rhoBall μ z r = ball z (s * ρ) \ ball z (rp * ρ) := by
    rcases le_total r 0 with hr | hr
    · have h1 : rhoBall μ z r = ∅ := ball_eq_empty.2 (mul_nonpos_of_nonpos_of_nonneg hr hρ.le)
      have h2 : rp = 0 := max_eq_right hr
      rw [h1, h2, zero_mul, ball_zero, sdiff_empty, sdiff_empty]; rfl
    · rw [hrp, max_eq_left hr]; rfl
  rw [hann]
  set Ann := ball z (s * ρ) \ ball z (rp * ρ) with hAnn
  have hAnnm : MeasurableSet Ann := measurableSet_ball.diff measurableSet_ball
  set G : ℂ → ℂ := fun w ↦ ((Real.exp (-φ z) : ℝ) : ℂ) * (f w * Complex.exp (-H w)) with hGdef
  have hG : DifferentiableOn ℂ G (ball z (s * ρ)) :=
    (differentiableOn_const _).mul (hf.mul hH.neg.cexp)
  have hGz : ‖G z‖ₑ = ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) := by
    rw [← ofReal_norm, hGdef]
    simp only [hH0, neg_zero, Complex.exp_zero, mul_one, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    ring_nf
  have hκ : 0 < (((1 + s) * ρ) ^ 2)⁻¹ := by positivity
  have core := enorm_le_eLpNorm_annulus_of_le (c := z) (r' := rp * ρ) (s := s * ρ)
    (by positivity) (by nlinarith) hG hp (ν := sigmaMeasure μ) hκ
    (fun B hB hBm ↦ ofReal_mul_volume_le_sigmaMeasure hμ z (hB.trans sdiff_subset) hBm)
  have hconst : 1 / ((((1 + s) * ρ) ^ 2)⁻¹ * (Real.pi * ((s * ρ) ^ 2 - (rp * ρ) ^ 2))) = k := by
    rw [hk]; field_simp
  rw [hconst, ← hAnn] at core
  have hGm : AEStronglyMeasurable G ((sigmaMeasure μ).restrict Ann) :=
    (hG.continuousOn.mono sdiff_subset).aestronglyMeasurable hAnnm
  have hGle : eLpNorm G p ((sigmaMeasure μ).restrict Ann) ≤ ENNReal.ofReal (Real.exp A) *
      eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p ((sigmaMeasure μ).restrict Ann) := by
    calc eLpNorm G p ((sigmaMeasure μ).restrict Ann)
        ≤ eLpNorm (((Real.exp A : ℝ) : ℂ) • fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict Ann) := by
          refine eLpNorm_mono_ae hGm ?_
          rw [ae_restrict_iff' hAnnm]
          refine Eventually.of_forall fun w hw ↦ ?_
          have hwD : w ∈ rhoBall μ z s := sdiff_subset hw
          have h1 := hHb w hwD
          simp only [hGdef, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_exp, Complex.neg_re]
          have h2 : Real.exp (-φ z) * Real.exp (-(H w).re) ≤ Real.exp A * Real.exp (-φ w) := by
            rw [← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.2 (by linarith [abs_le.1 h1])
          calc Real.exp (-φ z) * (‖f w‖ * Real.exp (-(H w).re))
              = ‖f w‖ * (Real.exp (-φ z) * Real.exp (-(H w).re)) := by ring
            _ ≤ ‖f w‖ * (Real.exp A * Real.exp (-φ w)) := by gcongr
            _ = Real.exp A * (‖f w‖ * Real.exp (-φ w)) := by ring
      _ = ENNReal.ofReal (Real.exp A) *
            eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p ((sigmaMeasure μ).restrict Ann) := by
          rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]
  rw [← hGz]
  calc ‖G z‖ₑ ≤ ENNReal.ofReal (max 1 k) * eLpNorm G p ((sigmaMeasure μ).restrict Ann) := core
    _ ≤ ENNReal.ofReal (max 1 k) * (ENNReal.ofReal (Real.exp A) *
          eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p ((sigmaMeasure μ).restrict Ann)) := by
        gcongr
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring

/-- **Lemma 19(a)** (paper, p. 883), root form, uniform in `p ∈ [1, ∞]` and `Cd`:
`|f(z)| e^{-φ(z)} ≤ C ‖f e^{-φ}‖_{L^p(σ|D^r(z))}` for `f` holomorphic on `D^r(z)`. -/
theorem lemma19a (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
          ENNReal.ofReal C * eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ z r)) := by
  obtain ⟨C, hC, h⟩ := lemma19c Cd 0 r hr hr
  refine ⟨C, hC, fun φ μ hφ hd p hp f z hf ↦ ?_⟩
  have h0 : rhoBall μ z 0 = ∅ := by rw [rhoBall, zero_mul, ball_zero]
  simpa [h0] using h φ μ hφ hd p hp f z hf

/-- **Lemma 19(a)** in the printed form, `1 ≤ p < ∞`:
`|f(z)|^p e^{-pφ(z)} ≤ C ∫_{D^r(z)} |f|^p e^{-pφ} dσ`. -/
theorem lemma19a_pow (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ^ p ≤
          ENNReal.ofReal C * ∫⁻ w in rhoBall μ z r,
            ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ^ p ∂(sigmaMeasure μ) := by
  obtain ⟨C, hC, h⟩ := lemma19a Cd r hr
  have hp0 : 0 < p := by linarith
  refine ⟨C ^ p, by positivity, fun φ μ hφ hd f z hf ↦ ?_⟩
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have h1 := h φ μ hφ hd (ENNReal.ofReal p) hp1 f z hf
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hFm : AEStronglyMeasurable (fun w ↦ f w * (Real.exp (-φ w) : ℂ))
      ((sigmaMeasure μ).restrict (rhoBall μ z r)) :=
    (hf.continuousOn.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp hφc.neg)).continuousOn).aestronglyMeasurable measurableSet_ball
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp0]) ENNReal.ofReal_ne_top hFm,
    ENNReal.toReal_ofReal hp0.le] at h1
  have hpt : ∀ w, ‖f w * (Real.exp (-φ w) : ℂ)‖ₑ = ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) :=
    fun w ↦ by
      rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp only [hpt] at h1
  calc ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ^ p
      ≤ (ENNReal.ofReal C * (∫⁻ w in rhoBall μ z r,
          ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ^ p ∂(sigmaMeasure μ)) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow h1 hp0.le
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_nonneg hC.le hp0.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

/-! ## The oscillation estimate (replaces Lemma 19(b)) -/

/-- `|e^x - 1| ≤ e^{|x|} |x|`. -/
theorem abs_exp_sub_one_le_exp_abs_mul (x : ℝ) : |Real.exp x - 1| ≤ Real.exp |x| * |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
    have h1 := Real.add_one_le_exp (-x)
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  · rw [abs_of_nonpos hx, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 hx])]
    have h1 := Real.add_one_le_exp x
    have h2 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

/-- Cauchy estimate and mean value theorem for a function holomorphic on `D(z, rρ)` and bounded
by `M` on `D̄(z, (r/2)ρ)`: `‖G w - G z‖ ≤ M / ((r/4)ρ) · |w - z|` when `|w - z| ≤ τ₀ ρ`,
`τ₀ ≤ r/4`. -/
private theorem oscillation_mvt {G : ℂ → ℂ} {z w : ℂ} {r ρ τ₀ M : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hτ₀0 : 0 < τ₀) (hτ1 : τ₀ ≤ r / 4) (hGd : DifferentiableOn ℂ G (ball z (r * ρ)))
    (hGbd : ∀ ζ, dist ζ z ≤ r / 2 * ρ → ‖G ζ‖ ≤ M) (hτ : dist w z ≤ τ₀ * ρ) :
    ‖G w - G z‖ ≤ M / (r / 4 * ρ) * dist w z := by
  have hτρ1 : τ₀ * ρ ≤ r / 4 * ρ := mul_le_mul_of_nonneg_right hτ1 hρ.le
  have hderiv : ∀ ζ ∈ closedBall z (τ₀ * ρ), ‖deriv G ζ‖ ≤ M / (r / 4 * ρ) := by
    intro ζ hζ
    rw [mem_closedBall] at hζ
    have hsub : closedBall ζ (r / 4 * ρ) ⊆ ball z (r * ρ) := by
      intro u hu
      rw [mem_closedBall] at hu
      change dist u z < r * ρ
      nlinarith [dist_triangle u ζ z]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      (hGd.diffContOnCl_ball hsub) fun u hu ↦ hGbd u ?_
    rw [mem_sphere] at hu
    nlinarith [dist_triangle u ζ z]
  have hmvt := (convex_closedBall z (τ₀ * ρ)).norm_image_sub_le_of_norm_deriv_le
    (fun ζ hζ ↦ hGd.differentiableAt (isOpen_ball.mem_nhds (by
      rw [mem_closedBall] at hζ; change dist ζ z < r * ρ; nlinarith))) hderiv
    (mem_closedBall_self (by positivity)) (by rw [mem_closedBall]; exact hτ)
  rw [dist_eq_norm]
  exact hmvt

/-- Near case of the oscillation estimate: the real-variable computation. -/
private theorem oscillation_near {G : ℂ → ℂ} {z w : ℂ} {r ρ τ₀ V Cb n C₂ mr t φz κ vw : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hτ₀0 : 0 < τ₀) (hτ1 : τ₀ ≤ r / 4) (hτ2 : τ₀ ≤ 1 / 4)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hCb : 0 < Cb)
    (hGd : DifferentiableOn ℂ G (ball z (r * ρ)))
    (hGbd : ∀ ζ, dist ζ z ≤ r / 2 * ρ → ‖G ζ‖ ≤ Real.exp φz * (Real.exp V * (Cb * n)))
    (hb : ‖G z‖ * Real.exp (-φz) ≤ Cb * n) (hb0 : 0 ≤ ‖G z‖ * Real.exp (-φz))
    (ht : dist w z = t) (hτ : t ≤ τ₀ * ρ)
    (hvw : |vw| ≤ C₂ * (1 + mr) * (t / ρ) ^ κ) (hvwV : |vw| ≤ V) (hn : 0 ≤ n) :
    |‖G w‖ * Real.exp (-φz) * Real.exp (-vw) - ‖G z‖ * Real.exp (-φz)| ≤
      (4 * Real.exp (2 * V) * Cb / r + Cb * Real.exp V * (C₂ * (1 + mr))) * (t / ρ) ^ κ * n := by
  have ht0 : 0 ≤ t := ht ▸ dist_nonneg
  have hτρ2 : τ₀ * ρ ≤ 1 / 4 * ρ := mul_le_mul_of_nonneg_right hτ2 hρ.le
  have hsρ : t / ρ ≤ 1 := by rw [div_le_one hρ]; linarith
  have hsκ : t / ρ ≤ (t / ρ) ^ κ := by
    calc t / ρ = (t / ρ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (t / ρ) ^ κ := Real.rpow_le_rpow_of_exponent_ge' (by positivity) hsρ hκ.le hκ1
  have hmvt' : ‖G w - G z‖ ≤ Real.exp φz * (Real.exp V * (Cb * n)) / (r / 4 * ρ) * t := by
    have := oscillation_mvt hr hρ hτ₀0 hτ1 hGd hGbd (ht ▸ hτ)
    rwa [ht] at this
  have hab : |‖G w‖ * Real.exp (-φz) - ‖G z‖ * Real.exp (-φz)| ≤
      4 * Real.exp V * Cb * n * (t / ρ) / r := by
    rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |‖G w‖ - ‖G z‖| * Real.exp (-φz) ≤ ‖G w - G z‖ * Real.exp (-φz) := by
          gcongr; exact abs_norm_sub_norm_le _ _
      _ ≤ (Real.exp φz * (Real.exp V * (Cb * n)) / (r / 4 * ρ) * t) *
            Real.exp (-φz) := by gcongr
      _ = 4 * Real.exp V * Cb * n * (t / ρ) / r := by
          rw [show Real.exp φz = (Real.exp (-φz))⁻¹ by rw [Real.exp_neg, inv_inv]]
          field_simp
  set a := ‖G w‖ * Real.exp (-φz)
  set b := ‖G z‖ * Real.exp (-φz)
  have hexp1 : |Real.exp (-vw) - 1| ≤ Real.exp V * |vw| := by
    refine (abs_exp_sub_one_le_exp_abs_mul _).trans ?_
    rw [abs_neg]
    gcongr
  have hexp2 : Real.exp (-vw) ≤ Real.exp V :=
    Real.exp_le_exp.2 (by linarith [neg_abs_le vw])
  calc |a * Real.exp (-vw) - b| = |(a - b) * Real.exp (-vw) + b * (Real.exp (-vw) - 1)| := by
        ring_nf
    _ ≤ |a - b| * Real.exp (-vw) + b * |Real.exp (-vw) - 1| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hb0]
    _ ≤ (4 * Real.exp V * Cb * n * (t / ρ) / r) * Real.exp V +
          (Cb * n) * (Real.exp V * (C₂ * (1 + mr) * (t / ρ) ^ κ)) := by
        gcongr
        · exact hexp1.trans (by gcongr)
    _ = (4 * Real.exp (2 * V) * Cb / r) * (t / ρ) * n +
          Cb * Real.exp V * (C₂ * (1 + mr)) * (t / ρ) ^ κ * n := by
        rw [show 2 * V = V + V by ring, Real.exp_add]; ring
    _ ≤ (4 * Real.exp (2 * V) * Cb / r) * (t / ρ) ^ κ * n +
          Cb * Real.exp V * (C₂ * (1 + mr)) * (t / ρ) ^ κ * n := by gcongr
    _ = _ := by ring


/-- The norm of `G = f e^{-H}` in terms of that of `f e^{-φ}` and the potential `v`. -/
private theorem oscillation_Gnorm {f H : ℂ → ℂ} {φ v : ℂ → ℝ} {z : ℂ} {D : Set ℂ}
    (hdec : ∀ ζ ∈ D, φ ζ = φ z + (H ζ).re + v ζ) {ζ : ℂ} (hζ : ζ ∈ D) :
    ‖f ζ * Complex.exp (-H ζ)‖ * Real.exp (-φ z) =
      ‖f ζ‖ * Real.exp (-φ ζ) * Real.exp (v ζ) := by
  have h := hdec ζ hζ
  simp only [norm_mul, Complex.norm_exp, Complex.neg_re]
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  linarith

/-- The sup bound for `G = f e^{-H}` near the centre. -/
private theorem oscillation_Gbd {G f : ℂ → ℂ} {φ v : ℂ → ℝ} {z : ℂ} {D : Set ℂ}
    {V Cb n ρ r : ℝ}
    (hGnorm : ∀ ζ ∈ D, ‖G ζ‖ * Real.exp (-φ z) = ‖f ζ‖ * Real.exp (-φ ζ) * Real.exp (v ζ))
    (hvV : ∀ ζ ∈ D, |v ζ| ≤ V)
    (hsup : ∀ ξ, dist ξ z ≤ r / 2 * ρ → ‖f ξ‖ * Real.exp (-φ ξ) ≤ Cb * n)
    (hD : ∀ ζ, dist ζ z ≤ r / 2 * ρ → ζ ∈ D) :
    ∀ ζ, dist ζ z ≤ r / 2 * ρ → ‖G ζ‖ ≤ Real.exp (φ z) * (Real.exp V * (Cb * n)) := by
  intro ζ hζ
  have hζD : ζ ∈ D := hD ζ hζ
  have h1 := hGnorm ζ hζD
  have h2 : Real.exp (v ζ) ≤ Real.exp V := Real.exp_le_exp.2 ((le_abs_self _).trans (hvV ζ hζD))
  have h3 : ‖G ζ‖ * Real.exp (-φ z) ≤ Real.exp V * (Cb * n) := by
    rw [h1, mul_comm]
    exact mul_le_mul h2 (hsup ζ hζ) (by positivity) (Real.exp_pos _).le
  calc ‖G ζ‖ = (‖G ζ‖ * Real.exp (-φ z)) * Real.exp (φ z) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ (Real.exp V * (Cb * n)) * Real.exp (φ z) := by gcongr
    _ = _ := by ring

/-- Geometry for the oscillation estimate: `D^{r/(2+r)}(ξ) ⊆ D^r(z)` when
`|ξ - z| ≤ (r/2) ρ(z)`. -/
private theorem oscillation_rhoBall_sub (μ : Measure ℂ) {r : ℝ} (hr : 0 < r) (z ξ : ℂ)
    (hρ : 0 < massRadius μ z)
    (hξ : dist ξ z ≤ r / 2 * massRadius μ z) : rhoBall μ ξ (r / (2 + r)) ⊆ rhoBall μ z r := by
  intro ζ hζ
  have h1 : dist ζ ξ < r / (2 + r) * massRadius μ ξ := hζ
  have h2 := massRadius_le_add_dist μ ξ z
  have h3 : r / (2 + r) * massRadius μ ξ ≤
      r / (2 + r) * (massRadius μ z + r / 2 * massRadius μ z) := by gcongr; linarith
  have h4 : r / (2 + r) * (massRadius μ z + r / 2 * massRadius μ z) = r / 2 * massRadius μ z := by
    field_simp
  change dist ζ z < r * massRadius μ z
  linarith [dist_triangle ζ ξ z]

/-- Far case of the oscillation estimate: both terms are bounded by `Cb n`. -/
private theorem oscillation_far {a b τ₀ κ C t ρ n Cb : ℝ} (hτ₀0 : 0 < τ₀) (hρ : 0 < ρ)
    (hκ : 0 < κ) (hCb : 0 ≤ Cb) (hn : 0 ≤ n) (ha : 0 ≤ a) (haM : a ≤ Cb * n) (hb : 0 ≤ b)
    (hbM : b ≤ Cb * n) (hτ : τ₀ * ρ < t) (hC : 2 * Cb * (τ₀ ^ κ)⁻¹ ≤ C) :
    |a - b| ≤ C * (t / ρ) ^ κ * n := by
  have hτρ : τ₀ ≤ t / ρ := by rw [le_div_iff₀ hρ]; linarith
  have hτκ : τ₀ ^ κ ≤ (t / ρ) ^ κ := Real.rpow_le_rpow hτ₀0.le hτρ hκ.le
  calc |a - b| ≤ 2 * Cb * n := by
        rw [abs_le]; constructor <;> linarith
    _ = 2 * Cb * (τ₀ ^ κ)⁻¹ * τ₀ ^ κ * n := by field_simp
    _ ≤ 2 * Cb * (τ₀ ^ κ)⁻¹ * (t / ρ) ^ κ * n := by gcongr
    _ ≤ C * (t / ρ) ^ κ * n := by
        have := Real.rpow_nonneg (hτ₀0.le.trans hτρ) κ
        gcongr

/-- The case of an infinite norm in the oscillation estimate. -/
private theorem oscillation_top {a b C κ t ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ) (ht0 : 0 ≤ t)
    (h0 : t = 0 → a = b) :
    ENNReal.ofReal |a - b| ≤ ENNReal.ofReal (C * (t / ρ) ^ κ) * ∞ := by
  rcases ht0.eq_or_lt with ht0' | ht0'
  · rw [h0 ht0'.symm, sub_self, abs_zero, ENNReal.ofReal_zero]; exact zero_le
  · rw [ENNReal.mul_top]
    · exact le_top
    · rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact mul_pos hC (Real.rpow_pos_of_pos (by positivity) _)

/-- The local sup bound in the oscillation estimate (from Lemma 19(a) at the smaller radius). -/
private theorem oscillation_hsup {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {f : ℂ → ℂ} {z : ℂ}
    {r Cb : ℝ} (hr : 0 < r) (hρ : 0 < massRadius μ z) (hCb : 0 < Cb)
    (hNt : eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
      ((sigmaMeasure μ).restrict (rhoBall μ z r)) ≠ ∞)
    (h19 : ∀ ξ : ℂ, DifferentiableOn ℂ f (rhoBall μ ξ (r / (2 + r))) →
      ENNReal.ofReal (‖f ξ‖ * Real.exp (-φ ξ)) ≤ ENNReal.ofReal Cb *
        eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
          ((sigmaMeasure μ).restrict (rhoBall μ ξ (r / (2 + r)))))
    (hf : DifferentiableOn ℂ f (rhoBall μ z r)) :
    ∀ ξ, dist ξ z ≤ r / 2 * massRadius μ z → ‖f ξ‖ * Real.exp (-φ ξ) ≤
      Cb * (eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
        ((sigmaMeasure μ).restrict (rhoBall μ z r))).toReal := by
  intro ξ hξ
  have hsub : rhoBall μ ξ (r / (2 + r)) ⊆ rhoBall μ z r :=
    oscillation_rhoBall_sub μ hr z ξ hρ hξ
  have h1 := h19 ξ (hf.mono hsub)
  have h2 : eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
      ((sigmaMeasure μ).restrict (rhoBall μ ξ (r / (2 + r)))) ≤
      eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
        ((sigmaMeasure μ).restrict (rhoBall μ z r)) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
  have h3 := h1.trans (mul_le_mul_right h2 _)
  rw [← ENNReal.ofReal_toReal hNt, ← ENNReal.ofReal_mul hCb.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  exact h3

/-- **Oscillation estimate** (replaces Lemma 19(b), README §2.9): for `|w - z| ≤ (r/2) ρ(z)`,
`||f(w)| e^{-φ(w)} - |f(z)| e^{-φ(z)}| ≤ C (|w - z|/ρ(z))^κ ‖f e^{-φ}‖_{L^p(σ|D^r(z))}`,
with `C, κ` depending only on `Cd` and `r`. -/
theorem oscillation (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ ≤ 1 ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ),
        DifferentiableOn ℂ f (rhoBall μ z r) → ∀ w : ℂ, dist w z ≤ r / 2 * massRadius μ z →
          ENNReal.ofReal |‖f w‖ * Real.exp (-φ w) - ‖f z‖ * Real.exp (-φ z)| ≤
            ENNReal.ofReal (C * (dist w z / massRadius μ z) ^ κ) *
              eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
                ((sigmaMeasure μ).restrict (rhoBall μ z r)) := by
  -- constants
  set s'' := r / (2 + r)
  have hs''0 : 0 < s'' := by positivity
  obtain ⟨Cb, hCb, h19⟩ := lemma19a Cd s'' hs''0
  obtain ⟨C₁, hC₁, hP1⟩ := abs_localPotential_sub_le Cd
  obtain ⟨C₂, κ, hC₂, hκ, hκ1, hP2⟩ := abs_localPotential_sub_le_rpow Cd
  obtain ⟨γ, A, -, -, hA, hbd⟩ := measure_rhoBall_bounds Cd
  set mr := A * max (r ^ γ) (r ^ (1 / γ))
  have hmr0 : 0 ≤ mr := by positivity
  set V := C₁ * mr with hV
  set τ₀ := min (r / 4) (1 / 4)
  have hτ₀0 : 0 < τ₀ := by positivity
  set C' := 4 * Real.exp (2 * V) * Cb / r + Cb * Real.exp V * (C₂ * (1 + mr)) with hC'
  have hC'0 : 0 < C' := by positivity
  set C := max C' (2 * Cb * (τ₀ ^ κ)⁻¹)
  refine ⟨C, κ, lt_of_lt_of_le hC'0 (le_max_left _ _), hκ, hκ1, ?_⟩
  intro φ μ hφ hd p hp f z hf w hw
  have hμ := hφ.isDoublingMeasure hd
  set ρ := massRadius μ z
  have hρ : 0 < ρ := hμ.massRadius_pos z
  set D := rhoBall μ z r
  have hr2 : r / 2 * ρ < r * ρ := by nlinarith
  have hr2' : 0 ≤ r / 2 * ρ := by positivity
  set N := eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p ((sigmaMeasure μ).restrict D)
  set t := dist w z with ht
  have ht0 : 0 ≤ t := dist_nonneg
  -- the case `N = ∞`
  rcases eq_or_ne N ∞ with hNt | hNt
  · rw [hNt]
    exact oscillation_top (lt_of_lt_of_le hC'0 (le_max_left _ _)) hρ ht0 fun h0 ↦ by
      rw [dist_eq_zero.1 h0]
  set n := N.toReal
  -- local sup bound
  have hsup : ∀ ξ, dist ξ z ≤ r / 2 * ρ → ‖f ξ‖ * Real.exp (-φ ξ) ≤ Cb * n :=
    oscillation_hsup hr hρ hCb hNt (fun ξ h ↦ h19 φ μ hφ hd p hp f ξ h) hf
  -- Lemma 13: `φ = φ(z) + Re H + v` on `D`
  obtain ⟨H, hH, hH0, hdec⟩ := lemma13_decomposition hφ r z
  set v : ℂ → ℝ := fun ζ ↦ localPotential μ z (r * ρ) ζ - localPotential μ z (r * ρ) z
  have hmeas : (μ (ball z (r * ρ))).toReal ≤ mr :=
    ENNReal.toReal_le_of_le_ofReal hmr0 (hbd μ hμ z r hr).2
  have hvV : ∀ ζ ∈ D, |v ζ| ≤ V := fun ζ hζ ↦ by
    refine (hP1 μ hμ z ζ (r * ρ) hζ).trans ?_
    rw [hV]; gcongr
  have hwD : w ∈ D := by
    change dist w z < r * ρ
    linarith
  -- the holomorphic factor
  set G : ℂ → ℂ := fun ζ ↦ f ζ * Complex.exp (-H ζ) with hGdef
  have hGd : DifferentiableOn ℂ G D := hf.mul hH.neg.cexp
  have hGnorm : ∀ ζ ∈ D, ‖G ζ‖ * Real.exp (-φ z) = ‖f ζ‖ * Real.exp (-φ ζ) * Real.exp (v ζ) :=
    fun ζ hζ ↦ oscillation_Gnorm hdec hζ
  have hGbd : ∀ ζ, dist ζ z ≤ r / 2 * ρ → ‖G ζ‖ ≤ Real.exp (φ z) * (Real.exp V * (Cb * n)) :=
    oscillation_Gbd (D := D) hGnorm hvV hsup fun ζ hζ ↦ by
      change dist ζ z < r * ρ; linarith
  -- the quantity to estimate
  have hFw : ‖f w‖ * Real.exp (-φ w) = (‖G w‖ * Real.exp (-φ z)) * Real.exp (-v w) := by
    rw [hGnorm w hwD, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hFz : ‖f z‖ * Real.exp (-φ z) = ‖G z‖ * Real.exp (-φ z) := by
    simp [hGdef, hH0]
  have hzz : dist z z ≤ r / 2 * ρ := by rw [dist_self]; exact hr2'
  have hb : ‖G z‖ * Real.exp (-φ z) ≤ Cb * n := hFz ▸ hsup z hzz
  have hb0 : 0 ≤ ‖G z‖ * Real.exp (-φ z) := by positivity
  have hn : 0 ≤ n := ENNReal.toReal_nonneg
  have hreal : |‖f w‖ * Real.exp (-φ w) - ‖f z‖ * Real.exp (-φ z)| ≤ C * (t / ρ) ^ κ * n := by
    by_cases hτ : t ≤ τ₀ * ρ
    · -- near case: Cauchy estimate and the mean value theorem for `G`
      have hτ1 : τ₀ ≤ r / 4 := min_le_left _ _
      have hτ2 : τ₀ ≤ 1 / 4 := min_le_right _ _
      have hτρ2 : τ₀ * ρ ≤ 1 / 4 * ρ := mul_le_mul_of_nonneg_right hτ2 hρ.le
      have hvw : |v w| ≤ C₂ * (1 + mr) * (t / ρ) ^ κ := by
        have h1 := hP2 μ hμ z (r * ρ) z w (by linarith)
        refine h1.trans ?_
        gcongr
      have h := oscillation_near (G := G) (z := z) (w := w) (r := r) (ρ := ρ) (τ₀ := τ₀)
        (V := V) (Cb := Cb) (n := n) (C₂ := C₂) (mr := mr) (t := t) (φz := φ z) (κ := κ)
        (vw := v w) hr hρ hτ₀0 hτ1 hτ2 hκ hκ1 hCb hGd hGbd hb hb0 ht.symm hτ hvw
        (hvV w hwD) hn
      rw [hFw, hFz]
      refine h.trans ?_
      rw [← hC']
      gcongr; exact le_max_left _ _
    · -- far case: both terms are bounded by `Cb n`
      push Not at hτ
      have h1 := hsup w hw
      have h2 : 0 ≤ ‖f w‖ * Real.exp (-φ w) := by positivity
      have h3 : ‖f z‖ * Real.exp (-φ z) ≤ Cb * n := hFz ▸ hb
      exact oscillation_far hτ₀0 hρ hκ hCb.le hn h2 h1 (by positivity) h3 hτ (le_max_right _ _)
  rw [← ENNReal.ofReal_toReal hNt, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Oscillation estimate, `ε`–`δ` form** (used for Lemma 27(a)). -/
theorem oscillation_small (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ∀ w : ℂ, dist w z ≤ δ * massRadius μ z →
          ENNReal.ofReal |‖f w‖ * Real.exp (-φ w) - ‖f z‖ * Real.exp (-φ z)| ≤
            ENNReal.ofReal ε * eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
              ((sigmaMeasure μ).restrict (rhoBall μ z r)) := by
  obtain ⟨C, κ, hC, hκ, -, h⟩ := oscillation Cd r hr
  set δ := min (r / 2) ((ε / C) ^ (1 / κ))
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ0, fun φ μ hφ hd p hp f z hf w hw ↦ ?_⟩
  have hρ : 0 < massRadius μ z := (hφ.isDoublingMeasure hd).massRadius_pos z
  have hw' : dist w z ≤ r / 2 * massRadius μ z :=
    hw.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hρ.le)
  refine (h φ μ hφ hd p hp f z hf w hw').trans ?_
  gcongr
  have hs : dist w z / massRadius μ z ≤ (ε / C) ^ (1 / κ) := by
    rw [div_le_iff₀ hρ]
    exact hw.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hρ.le)
  calc C * (dist w z / massRadius μ z) ^ κ ≤ C * ((ε / C) ^ (1 / κ)) ^ κ := by
        gcongr
    _ = ε := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hκ.ne', Real.rpow_one]
        field_simp

/-! ## Lemma 20 -/

/-- **Lemma 20 at radius `s`** (`lemma20` is the case `s = 1`; Theorem 31 uses `s = δ/2`):
if `g(a) = 0` then `|g'(a)| e^{-φ(a)} ρ(a) ≤ C ‖g e^{-φ}‖_{L^p(σ|D^s(a))}`, `C = C(Cd, s)`. -/
theorem lemma20_radius (Cd : ℝ≥0) (s : ℝ) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (g : ℂ → ℂ) (a : ℂ), DifferentiableOn ℂ g (rhoBall μ a s) →
        g a = 0 →
        ENNReal.ofReal (‖deriv g a‖ * Real.exp (-φ a) * massRadius μ a) ≤
          ENNReal.ofReal C * eLpNorm (fun w ↦ g w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ a s)) := by
  obtain ⟨Cc, hCc, h19c⟩ := lemma19c Cd (s / 2) s hs (by linarith)
  refine ⟨2 * Cc / s, by positivity, fun φ μ hφ hd p hp g a hg ha ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  set ρ := massRadius μ a
  have hρ : 0 < ρ := hμ.massRadius_pos a
  have hDn : rhoBall μ a s ∈ 𝓝 a := isOpen_ball.mem_nhds (mem_ball_self (by positivity))
  have hG : DifferentiableOn ℂ (dslope g a) (rhoBall μ a s) := (differentiableOn_dslope hDn).2 hg
  have h1 := h19c φ μ hφ hd p hp (dslope g a) a hG
  rw [dslope_same] at h1
  set Ann := rhoBall μ a s \ rhoBall μ a (s / 2)
  have hAnnm : MeasurableSet Ann := measurableSet_ball.diff measurableSet_ball
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have he : Continuous fun w ↦ ((Real.exp (-φ w) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφc.neg)
  have hGm : AEStronglyMeasurable (fun w ↦ dslope g a w * (Real.exp (-φ w) : ℂ))
      ((sigmaMeasure μ).restrict Ann) :=
    ((hG.continuousOn.mono sdiff_subset).mul he.continuousOn).aestronglyMeasurable hAnnm
  have h2 : eLpNorm (fun w ↦ dslope g a w * (Real.exp (-φ w) : ℂ)) p
      ((sigmaMeasure μ).restrict Ann) ≤ ENNReal.ofReal (2 / (s * ρ)) *
        eLpNorm (fun w ↦ g w * (Real.exp (-φ w) : ℂ)) p
          ((sigmaMeasure μ).restrict (rhoBall μ a s)) := by
    calc eLpNorm (fun w ↦ dslope g a w * (Real.exp (-φ w) : ℂ)) p ((sigmaMeasure μ).restrict Ann)
        ≤ eLpNorm ((((2 / (s * ρ)) : ℝ) : ℂ) • fun w ↦ g w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict Ann) := by
          refine eLpNorm_mono_ae hGm ?_
          rw [ae_restrict_iff' hAnnm]
          refine Eventually.of_forall fun w hw ↦ ?_
          have hwa : s / 2 * ρ ≤ dist w a := not_lt.1 hw.2
          have hpos : 0 < dist w a := lt_of_lt_of_le (by positivity) hwa
          have hne : w ≠ a := dist_pos.1 hpos
          rw [dslope_of_ne _ hne, slope_def_field, ha, sub_zero]
          simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_div, Complex.norm_real,
            Real.norm_eq_abs, ← dist_eq_norm]
          rw [abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos hs, abs_of_pos hρ]
          have hk : 1 / dist w a ≤ 2 / (s * ρ) := by
            rw [div_le_div_iff₀ hpos (by positivity)]; linarith
          calc ‖g w‖ / dist w a * |Real.exp (-φ w)|
              = 1 / dist w a * (‖g w‖ * |Real.exp (-φ w)|) := by ring
            _ ≤ 2 / (s * ρ) * (‖g w‖ * |Real.exp (-φ w)|) := by gcongr
      _ ≤ ENNReal.ofReal (2 / (s * ρ)) * eLpNorm (fun w ↦ g w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ a s)) := by
          rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity : 0 < 2 / (s * ρ))]
          gcongr
          exact sdiff_subset
  calc ENNReal.ofReal (‖deriv g a‖ * Real.exp (-φ a) * ρ)
      = ENNReal.ofReal ρ * ENNReal.ofReal (‖deriv g a‖ * Real.exp (-φ a)) := by
        rw [mul_comm, ENNReal.ofReal_mul hρ.le]
    _ ≤ ENNReal.ofReal ρ * (ENNReal.ofReal Cc * (ENNReal.ofReal (2 / (s * ρ)) *
          eLpNorm (fun w ↦ g w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ a s)))) := by
        gcongr; exact h1.trans (by gcongr)
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hρ.le, ← ENNReal.ofReal_mul
          (by positivity)]
        congr 2
        field_simp

/-- **Lemma 20** (paper, p. 884), root form, uniform:
if `g(a) = 0` then `|g'(a)| e^{-φ(a)} ρ(a) ≤ C ‖g e^{-φ}‖_{L^p(σ|D(a))}`. -/
theorem lemma20 (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (g : ℂ → ℂ) (a : ℂ), DifferentiableOn ℂ g (rhoBall μ a 1) →
        g a = 0 →
        ENNReal.ofReal (‖deriv g a‖ * Real.exp (-φ a) * massRadius μ a) ≤
          ENNReal.ofReal C * eLpNorm (fun w ↦ g w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ a 1)) :=
  lemma20_radius Cd 1 one_pos

/-! ## Inclusions `F^p_φ ⊆ F^q_φ` -/

/-- Pointwise bound in `F^p_φ`: `|f(z)| e^{-φ(z)} ≤ C ‖f‖_{F^p_φ}` (from Lemma 19(a), `r = 1`). -/
theorem norm_le_fockNorm (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ z : ℂ,
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C * fockNorm φ μ p f := by
  obtain ⟨C, hC, h⟩ := lemma19a Cd 1 one_pos
  refine ⟨max C 1, by positivity, fun φ μ hφ hd p hp f hf z ↦ ?_⟩
  unfold fockNorm
  split_ifs with htop
  · calc ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))
        ≤ ⨆ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) :=
          le_iSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) z
      _ ≤ _ := le_mul_of_one_le_left' (by simp)
  · calc ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))
        ≤ ENNReal.ofReal C * eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ z 1)) := h φ μ hφ hd p hp f z hf.differentiableOn
      _ ≤ _ := by
          gcongr
          · exact le_max_left _ _
          · exact Measure.restrict_le_self

/-- `F^p_φ ⊆ F^∞_φ` with `‖f‖_∞ ≤ C ‖f‖_p`. -/
theorem fockNorm_top_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : ℂ → ℂ, Differentiable ℂ f →
        fockNorm φ μ ∞ f ≤ ENNReal.ofReal C * fockNorm φ μ p f := by
  obtain ⟨C, hC, h⟩ := norm_le_fockNorm Cd
  refine ⟨C, hC, fun φ μ hφ hd p hp f hf ↦ ?_⟩
  simp only [fockNorm, ↓reduceIte]
  exact iSup_le fun z ↦ by simpa [fockNorm] using h φ μ hφ hd p hp f hf z

/-- `F^p_φ ⊆ F^q_φ` for `1 ≤ p ≤ q ≤ ∞`, with `‖f‖_q ≤ C ‖f‖_p` (`C` independent of `p, q`). -/
theorem fockNorm_le_of_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p q : ℝ≥0∞, 1 ≤ p → p ≤ q → ∀ f : ℂ → ℂ, Differentiable ℂ f →
        fockNorm φ μ q f ≤ ENNReal.ofReal C * fockNorm φ μ p f := by
  obtain ⟨C₀, hC₀, h⟩ := norm_le_fockNorm Cd
  set C := max C₀ 1
  have hC1 : 1 ≤ C := le_max_right _ _
  refine ⟨C, by positivity, fun φ μ hφ hd p q hp hpq f hf ↦ ?_⟩
  set X := fockNorm φ μ p f with hX
  have hpt : ∀ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C * X := fun z ↦
    (h φ μ hφ hd p hp f hf z).trans (by gcongr; exact le_max_left _ _)
  rcases eq_or_ne q ∞ with rfl | hq
  · simp only [fockNorm, ↓reduceIte]
    exact iSup_le hpt
  rcases eq_or_ne X ∞ with hXt | hXt
  · rw [hXt, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']; exact le_top
  have hp' : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hq0 : q ≠ 0 := (lt_of_lt_of_le (lt_of_lt_of_le one_pos hp) hpq).ne'
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  set F : ℂ → ℂ := fun z ↦ f z * (Real.exp (-φ z) : ℂ) with hF
  have hFm : AEStronglyMeasurable F (sigmaMeasure μ) :=
    (hf.continuous.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp hφc.neg))).aestronglyMeasurable
  have hFz : ∀ z, ‖F z‖ₑ = ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) := fun z ↦ by
    rw [← ofReal_norm, hF, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  set t := p.toReal with ht
  set u := q.toReal
  have ht1 : 1 ≤ t := by rw [ht, ← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp' hp
  have htu : t ≤ u := ENNReal.toReal_mono hq hpq
  have hX' : X = (∫⁻ z, ‖F z‖ₑ ^ t ∂(sigmaMeasure μ)) ^ (1 / t) := by
    rw [hX, fockNorm_of_ne_top hp', eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hFm]
  have hXt' : X ^ t = ∫⁻ z, ‖F z‖ₑ ^ t ∂(sigmaMeasure μ) := by
    rw [hX', ← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]
  rw [show fockNorm φ μ q f = (∫⁻ z, ‖F z‖ₑ ^ u ∂(sigmaMeasure μ)) ^ (1 / u) by
    rw [fockNorm_of_ne_top hq, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hFm]]
  have hint : ∫⁻ z, ‖F z‖ₑ ^ u ∂(sigmaMeasure μ) ≤
      (ENNReal.ofReal C * X) ^ (u - t) * X ^ t := by
    rw [hXt', ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXt))]
    refine lintegral_mono fun z ↦ ?_
    have hsplit : ‖F z‖ₑ ^ u = ‖F z‖ₑ ^ (u - t) * ‖F z‖ₑ ^ t := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by linarith), sub_add_cancel]
    rw [hsplit]
    gcongr
    rw [hFz]; exact hpt z
  have hu0 : 0 < u := by linarith
  calc (∫⁻ z, ‖F z‖ₑ ^ u ∂(sigmaMeasure μ)) ^ (1 / u)
      ≤ ((ENNReal.ofReal C * X) ^ (u - t) * X ^ t) ^ (1 / u) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = ENNReal.ofReal C ^ ((u - t) / u) * X := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.2 htu), mul_assoc,
          ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 htu) (by linarith), sub_add_cancel,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          mul_one_div_cancel hu0.ne', ENNReal.rpow_one, mul_one_div]
    _ ≤ ENNReal.ofReal C * X := by
        gcongr
        calc ENNReal.ofReal C ^ ((u - t) / u) ≤ ENNReal.ofReal C ^ (1 : ℝ) :=
              ENNReal.rpow_le_rpow_of_exponent_le (by simpa using hC1)
                (by rw [div_le_one hu0]; linarith)
          _ = ENNReal.ofReal C := ENNReal.rpow_one _

theorem MemFock.of_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p ≤ q) {f : ℂ → ℂ} (hf : MemFock φ μ p f) : MemFock φ μ q f := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨C, -, h⟩ := fockNorm_le_of_le Cd
  exact ⟨hf.1, (h φ μ hφ hd p q hp hpq f hf.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

/-- An entire function dominated by a function of `F^p_φ` outside a disc is in `F^p_φ`
(every `p`). -/
theorem MemFock.of_norm_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞}
    {f g : ℂ → ℂ} (hf : MemFock φ μ p f) (hg : Differentiable ℂ g) {R C : ℝ}
    (hle : ∀ z, R ≤ ‖z‖ → ‖g z‖ ≤ C * ‖f z‖) : MemFock φ μ p g := by
  refine ⟨hg, ?_⟩
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have he : Continuous fun z ↦ ((Real.exp (-φ z) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφc.neg)
  set F : ℂ → ℂ := fun z ↦ f z * (Real.exp (-φ z) : ℂ) with hF
  set G : ℂ → ℂ := fun z ↦ g z * (Real.exp (-φ z) : ℂ) with hG
  have hGc : Continuous G := hg.continuous.mul he
  set D := closedBall (0 : ℂ) R with hD
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hGc.continuousOn
  set M' := max M 0
  have hpt : ∀ z, ‖G z‖ ≤ D.indicator (fun _ ↦ M') z + |C| * ‖F z‖ := by
    intro z
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]
      have h1 := hM z hz
      have h2 : 0 ≤ |C| * ‖F z‖ := by positivity
      linarith [le_max_left M 0]
    · rw [indicator_of_notMem hz, zero_add]
      have hR : R ≤ ‖z‖ := by
        rw [hD, mem_closedBall, dist_zero_right, not_le] at hz; exact hz.le
      have h1 := hle z hR
      simp only [hG, hF, norm_mul]
      have h2 : C * ‖f z‖ ≤ |C| * ‖f z‖ := by
        gcongr; exact le_abs_self C
      calc ‖g z‖ * ‖((Real.exp (-φ z) : ℝ) : ℂ)‖
          ≤ (|C| * ‖f z‖) * ‖((Real.exp (-φ z) : ℝ) : ℂ)‖ := by gcongr; linarith
        _ = |C| * (‖f z‖ * ‖((Real.exp (-φ z) : ℝ) : ℂ)‖) := by ring
  rcases eq_or_ne p ∞ with rfl | hpt'
  · have hf2 := hf.2
    rw [fockNorm_top] at hf2 ⊢
    have hbd : ∀ z, ENNReal.ofReal (‖g z‖ * Real.exp (-φ z)) ≤
        ENNReal.ofReal M' + ENNReal.ofReal |C| * ⨆ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) := by
      intro z
      have h1 : ‖g z‖ * Real.exp (-φ z) ≤ M' + |C| * (‖f z‖ * Real.exp (-φ z)) := by
        have := hpt z
        simp only [hG, hF, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)] at this
        refine this.trans ?_
        gcongr
        by_cases hz : z ∈ D
        · rw [indicator_of_mem hz]
        · rw [indicator_of_notMem hz]; exact le_max_right _ _
      calc ENNReal.ofReal (‖g z‖ * Real.exp (-φ z))
          ≤ ENNReal.ofReal (M' + |C| * (‖f z‖ * Real.exp (-φ z))) := ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal M' + ENNReal.ofReal |C| *
              ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) := by
            rw [ENNReal.ofReal_add (le_max_right _ _) (by positivity),
              ENNReal.ofReal_mul (abs_nonneg _)]
        _ ≤ _ := by gcongr; exact le_iSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) z
    exact (iSup_le hbd).trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf2⟩)
  · have hf2 := hf.2
    rw [fockNorm_of_ne_top hpt'] at hf2 ⊢
    rcases eq_or_ne p 0 with rfl | hp0
    · exact (eLpNorm_exponent_zero hGc.aestronglyMeasurable).trans_lt ENNReal.zero_lt_top
    have hfL : MemLp F p (sigmaMeasure μ) := (memLp_iff_eLpNorm_of_ne_zero hp0).2 hf2
    have hσD : sigmaMeasure μ D ≠ ∞ :=
      (lt_of_le_of_lt (measure_mono ((closedBall_subset_closedBall (le_abs_self R)).trans
        (closedBall_subset_ball (lt_add_one |R|))))
        (hμ.sigmaMeasure_ball_lt_top 0 (|R| + 1))).ne
    have hI : MemLp (D.indicator fun _ ↦ M') p (sigmaMeasure μ) :=
      memLp_indicator_const p measurableSet_closedBall.nullMeasurableSet M' (Or.inr hσD)
    have hsum : MemLp (D.indicator (fun _ ↦ M') + fun z ↦ |C| * ‖F z‖) p (sigmaMeasure μ) :=
      hI.add (hfL.norm.const_mul |C|)
    exact (hsum.mono' hGc.aestronglyMeasurable (Eventually.of_forall fun z ↦ by
      simpa using hpt z)).eLpNorm_lt_top

/-! ## Bessel inequality for separated sequences -/

/-- **Local Bessel inequality** (Proposition 28): for `Λ` `ρ`-separated with constant `δ` and `f`
holomorphic on a set `U`, the points `a ∈ Λ` with `D^{δ/2}(a) ⊆ U` satisfy
`‖f|_{Λ_U}‖_{ℓ^p_φ} ≤ C ‖f e^{-φ}‖_{L^p(σ|U)}`, `C = C(Cd, δ)` (`bessel` is `U = ℂ`).
`U` need not be open or measurable. -/
theorem bessel_local (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ U : Set ℂ,
        ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U →
          seqNorm φ p {a ∈ Λ | rhoBall μ a (δ / 2) ⊆ U} f ≤
            ENNReal.ofReal C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p
              ((sigmaMeasure μ).restrict U) := by
  obtain ⟨C₀, hC₀, h19⟩ := lemma19a Cd (δ / 2) (by positivity)
  refine ⟨C₀, hC₀, fun φ μ hφ hd Λ hΛ p hp U f hf ↦ ?_⟩
  set F : ℂ → ℂ := fun z ↦ f z * (Real.exp (-φ z) : ℂ)
  set ΛU := {a ∈ Λ | rhoBall μ a (δ / 2) ⊆ U}
  have hpt : ∀ a ∈ ΛU, ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ≤
      ENNReal.ofReal C₀ * eLpNorm F p ((sigmaMeasure μ).restrict (rhoBall μ a (δ / 2))) :=
    fun a ha ↦ h19 φ μ hφ hd p hp f a (hf.mono ha.2)
  unfold seqNorm
  split_ifs with htop
  · refine iSup₂_le fun a ha ↦ (hpt a ha).trans ?_
    gcongr
    exact ha.2
  · set t := p.toReal
    have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
    have ht0 : 0 < t := ENNReal.toReal_pos hp0 htop
    by_cases hFm : AEStronglyMeasurable F ((sigmaMeasure μ).restrict U)
    swap
    · rw [eLpNorm_of_not_aestronglyMeasurable hFm, ENNReal.mul_top (by simp [hC₀])]
      exact le_top
    have hterm : ∀ a ∈ ΛU, ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ^ t ≤
        ENNReal.ofReal C₀ ^ t * ∫⁻ z in rhoBall μ a (δ / 2), ‖F z‖ₑ ^ t ∂(sigmaMeasure μ) := by
      intro a ha
      have hm : AEStronglyMeasurable F ((sigmaMeasure μ).restrict (rhoBall μ a (δ / 2))) :=
        hFm.mono_measure (Measure.restrict_mono ha.2 le_rfl)
      have h1 := hpt a ha
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 htop hm] at h1
      calc ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ^ t
          ≤ (ENNReal.ofReal C₀ * (∫⁻ z in rhoBall μ a (δ / 2), ‖F z‖ₑ ^ t ∂(sigmaMeasure μ)) ^
              (1 / t)) ^ t := ENNReal.rpow_le_rpow h1 ht0.le
        _ = _ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ ht0.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel ht0.ne', ENNReal.rpow_one]
    have hsum : ∑' a : ΛU, ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ^ t ≤
        ENNReal.ofReal C₀ ^ t * ∫⁻ z in U, ‖F z‖ₑ ^ t ∂(sigmaMeasure μ) := by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun S ↦ ?_
      calc ∑ a ∈ S, ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ^ t
          ≤ ∑ a ∈ S, ENNReal.ofReal C₀ ^ t *
              ∫⁻ z in rhoBall μ a (δ / 2), ‖F z‖ₑ ^ t ∂(sigmaMeasure μ) :=
            Finset.sum_le_sum fun a _ ↦ hterm a a.property
        _ = ENNReal.ofReal C₀ ^ t * ∫⁻ z in ⋃ a ∈ S, rhoBall μ (a : ℂ) (δ / 2),
              ‖F z‖ₑ ^ t ∂(sigmaMeasure μ) := by
            rw [lintegral_biUnion_finset (t := fun a : ↥ΛU ↦ rhoBall μ (a : ℂ) (δ / 2))
              (fun (a : ↥ΛU) _ (b : ↥ΛU) _ hab ↦ hΛ.pairwiseDisjoint a.property.1 b.property.1
              (Subtype.coe_injective.ne hab)) (fun _ _ ↦ measurableSet_ball), Finset.mul_sum]
        _ ≤ _ := by
            gcongr
            exact iUnion₂_subset fun a _ ↦ a.property.2
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 htop hFm]
    calc (∑' a : ΛU, ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ^ t) ^ (1 / t)
        ≤ (ENNReal.ofReal C₀ ^ t * ∫⁻ z in U, ‖F z‖ₑ ^ t ∂(sigmaMeasure μ)) ^ (1 / t) :=
          ENNReal.rpow_le_rpow hsum (by positivity)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel ht0.ne', ENNReal.rpow_one]

/-- **Bessel inequality**: for `Λ` `ρ`-separated with constant `δ`,
`‖f|Λ‖_{ℓ^p_φ(Λ)} ≤ C ‖f‖_{F^p_φ}`, `C = C(Cd, δ)`, for every `p ∈ [1, ∞]`. -/
theorem bessel (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ → ∀ p : ℝ≥0∞, 1 ≤ p →
        ∀ f : ℂ → ℂ, Differentiable ℂ f → seqNorm φ p Λ f ≤ ENNReal.ofReal C * fockNorm φ μ p f :=
            by
  obtain ⟨C, hC, h⟩ := bessel_local Cd δ hδ
  refine ⟨C, hC, fun φ μ hφ hd Λ hΛ p hp f hf ↦ ?_⟩
  have h1 := h φ μ hφ hd Λ hΛ p hp univ f hf.differentiableOn
  have hset : {a ∈ Λ | rhoBall μ a (δ / 2) ⊆ univ} = Λ := by simp
  rw [hset, Measure.restrict_univ] at h1
  refine h1.trans ?_
  rcases eq_or_ne p ∞ with rfl | hpt
  · rw [fockNorm_top_eq_eLpNorm hφ hf.continuous]
  · rw [fockNorm_of_ne_top hpt]

/-- **Bessel (Carleson) inequality, per weight** (form used by M14, M16, M19). -/
theorem bessel_inequality {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) :
    ∃ B : ℝ≥0, ∀ f : ℂ → ℂ, MemFock φ μ p f → seqNorm φ p Λ f ≤ B * fockNorm φ μ p f := by
  obtain ⟨δ, hδ, hΛ⟩ := (isRhoSeparated_iff μ Λ).1 hsep
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨C, -, h⟩ := bessel Cd δ hδ
  exact ⟨C.toNNReal, fun f hf ↦ h φ μ hφ hd Λ hΛ p hp f hf.1⟩

/-! ## Completeness, Fatou, normal families -/

/-- For `0 < p < ∞`: `‖h‖_{F^p_ψ(ν)} = (∫ (|h| e^{-ψ})^p ρ_ν⁻² dm)^{1/p}` (measurable data;
no hypothesis on `ν`). -/
theorem fockNorm_eq_lintegral {ψ : ℂ → ℝ} {ν : Measure ℂ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞)
    {h : ℂ → ℂ} (hm : Measurable fun z ↦ h z * (Real.exp (-ψ z) : ℂ)) :
    fockNorm ψ ν p h = (∫⁻ z, ENNReal.ofReal ((‖h z‖ * Real.exp (-ψ z)) ^ p.toReal *
      (massRadius ν z ^ 2)⁻¹)) ^ (1 / p.toReal) := by
  rw [fockNorm_of_ne_top hpt,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm.aestronglyMeasurable,
    sigmaMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_sigmaDensity ν)
      (hm.eNorm.pow_const _)]
  congr 1
  refine lintegral_congr fun z ↦ ?_
  simp only [Pi.mul_apply]
  rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- `‖f - g‖ = ‖g - f‖` in `F^p_φ`. -/
theorem fockNorm_sub_comm (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (f g : ℂ → ℂ) :
    fockNorm φ μ p (fun z ↦ f z - g z) = fockNorm φ μ p (fun z ↦ g z - f z) := by
  have h := fockNorm_const_mul φ μ p (-1) (fun z ↦ g z - f z)
  simp only [neg_mul, one_mul, neg_sub, eNorm_neg, eNorm_one] at h
  exact h

/-- **Fatou's lemma for `fockNorm` with varying weights**: if `f_n → g`, `φ_n → φ'` and
`ρ_{μ_n} → ρ_{μ'}` pointwise, then `‖g‖_{F^p_{φ'}} ≤ liminf ‖f_n‖_{F^p_{φ_n}}`. -/
theorem fockNorm_le_liminf {p : ℝ≥0∞} {φs : ℕ → ℂ → ℝ} {μs : ℕ → Measure ℂ}
    {fs : ℕ → ℂ → ℂ} {φ' : ℂ → ℝ} {μ' : Measure ℂ} {g : ℂ → ℂ}
    (hφc : ∀ n, Continuous (φs n)) (hfc : ∀ n, Continuous (fs n))
    (hφ : ∀ z, Tendsto (fun n ↦ φs n z) atTop (𝓝 (φ' z)))
    (hρ : ∀ z, Tendsto (fun n ↦ massRadius (μs n) z) atTop (𝓝 (massRadius μ' z)))
    (hg : ∀ z, Tendsto (fun n ↦ fs n z) atTop (𝓝 (g z))) :
    fockNorm φ' μ' p g ≤ liminf (fun n ↦ fockNorm (φs n) (μs n) p (fs n)) atTop := by
  have hexp : ∀ z, Tendsto (fun n ↦ Real.exp (-φs n z)) atTop (𝓝 (Real.exp (-φ' z))) :=
    fun z ↦ (Real.continuous_exp.tendsto _).comp (hφ z).neg
  have hval : ∀ z, Tendsto (fun n ↦ ‖fs n z‖ * Real.exp (-φs n z)) atTop
      (𝓝 (‖g z‖ * Real.exp (-φ' z))) := fun z ↦ (hg z).norm.mul (hexp z)
  rcases eq_or_ne p ∞ with rfl | hpt
  · rw [fockNorm_top]
    refine iSup_le fun z ↦ ?_
    calc ENNReal.ofReal (‖g z‖ * Real.exp (-φ' z))
        = liminf (fun n ↦ ENNReal.ofReal (‖fs n z‖ * Real.exp (-φs n z))) atTop :=
          ((ENNReal.tendsto_ofReal (hval z)).liminf_eq).symm
      _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun n ↦ by
          rw [fockNorm_top]
          exact le_iSup (fun z ↦ ENNReal.ofReal (‖fs n z‖ * Real.exp (-φs n z))) z)
  have hφ'm : Measurable φ' :=
    measurable_of_tendsto_metrizable (fun n ↦ (hφc n).measurable) (tendsto_pi_nhds.2 hφ)
  have hgm : Measurable g :=
    measurable_of_tendsto_metrizable (fun n ↦ (hfc n).measurable) (tendsto_pi_nhds.2 hg)
  have hGm : Measurable fun z ↦ g z * (Real.exp (-φ' z) : ℂ) :=
    hgm.mul (Complex.measurable_ofReal.comp (Real.measurable_exp.comp hφ'm.neg))
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [fockNorm_of_ne_top ENNReal.zero_ne_top, eLpNorm_exponent_zero hGm.aestronglyMeasurable]
    exact zero_le
  set t := p.toReal
  have ht0 : 0 < t := ENNReal.toReal_pos hp0 hpt
  have hFm : ∀ n, Measurable fun z ↦ fs n z * (Real.exp (-φs n z) : ℂ) := fun n ↦
    ((hfc n).mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (hφc n).neg))).measurable
  set a : ℕ → ℂ → ℝ≥0∞ := fun n z ↦ ENNReal.ofReal ((‖fs n z‖ * Real.exp (-φs n z)) ^ t *
    (massRadius (μs n) z ^ 2)⁻¹)
  have ham : ∀ n, AEMeasurable (a n) volume := fun n ↦
    ((((hfc n).norm.mul (Real.continuous_exp.comp (hφc n).neg)).rpow_const
      (fun _ ↦ Or.inr ht0.le)).measurable.mul
      ((continuous_massRadius_any (μs n)).pow 2).measurable.inv).ennreal_ofReal.aemeasurable
  have hpt' : ∀ z, ENNReal.ofReal ((‖g z‖ * Real.exp (-φ' z)) ^ t * (massRadius μ' z ^ 2)⁻¹) ≤
      liminf (fun n ↦ a n z) atTop := by
    intro z
    rcases (massRadius_nonneg μ' z).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    have hlim : Tendsto (fun n ↦ (‖fs n z‖ * Real.exp (-φs n z)) ^ t *
        (massRadius (μs n) z ^ 2)⁻¹) atTop
        (𝓝 ((‖g z‖ * Real.exp (-φ' z)) ^ t * (massRadius μ' z ^ 2)⁻¹)) :=
      ((hval z).rpow_const (Or.inr ht0.le)).mul (((hρ z).pow 2).inv₀ (by positivity))
    exact ((ENNReal.tendsto_ofReal hlim).liminf_eq).symm.le
  have hmono : Monotone fun x : ℝ≥0∞ ↦ x ^ (1 / t) :=
    ENNReal.monotone_rpow_of_nonneg (by positivity)
  calc fockNorm φ' μ' p g
      = (∫⁻ z, ENNReal.ofReal ((‖g z‖ * Real.exp (-φ' z)) ^ t * (massRadius μ' z ^ 2)⁻¹)) ^
          (1 / t) := fockNorm_eq_lintegral hp0 hpt hGm
    _ ≤ (∫⁻ z, liminf (fun n ↦ a n z) atTop) ^ (1 / t) := hmono (lintegral_mono hpt')
    _ ≤ (liminf (fun n ↦ ∫⁻ z, a n z) atTop) ^ (1 / t) := hmono (lintegral_liminf_le' ham)
    _ = liminf (fun n ↦ (∫⁻ z, a n z) ^ (1 / t)) atTop :=
        hmono.map_liminf_of_continuousAt _ (ENNReal.continuous_rpow_const.continuousAt)
    _ = _ := by
        congr 1; funext n
        exact (fockNorm_eq_lintegral hp0 hpt (hFm n)).symm

/-- **Completeness of `F^p_φ`**: a Cauchy sequence converges, in norm and locally uniformly. -/
theorem memFock_complete {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : ℕ → ℂ → ℂ} (hf : ∀ n, MemFock φ μ p (f n))
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m, N ≤ m → ∀ n, N ≤ n →
      fockNorm φ μ p (fun z ↦ f m z - f n z) < ε) :
    ∃ g : ℂ → ℂ, MemFock φ μ p g ∧ TendstoLocallyUniformly f g atTop ∧
      Tendsto (fun n ↦ fockNorm φ μ p (fun z ↦ f n z - g z)) atTop (𝓝 0) := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨C₀, hC₀, hpt⟩ := norm_le_fockNorm Cd
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hdiff : ∀ m n, Differentiable ℂ (fun z ↦ f m z - f n z) := fun m n ↦ (hf m).1.sub (hf n).1
  -- uniformly Cauchy on compact sets
  have hUC : ∀ K, IsCompact K → UniformCauchySeqOn f atTop K := by
    intro K hK
    obtain ⟨E, hE⟩ := hK.exists_bound_of_continuousOn (Real.continuous_exp.comp hφc).continuousOn
    set E' := max E 1
    have hE'0 : 0 < E' := lt_of_lt_of_le one_pos (le_max_right _ _)
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hc (ENNReal.ofReal (ε / (2 * C₀ * E'))) (ENNReal.ofReal_pos.2 (by positivity))
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    have h1 := (hpt φ μ hφ hd p hp _ (hdiff m n) z).trans
      (mul_le_mul_right (hN m hm n hn).le _)
    rw [← ENNReal.ofReal_mul hC₀.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have h3 : ‖f m z - f n z‖ * Real.exp (-φ z) ≤ ε / (2 * E') := by
      refine h1.trans_eq ?_
      field_simp
    have hEz : Real.exp (φ z) ≤ E' := by
      have := hE z hz
      rw [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
      exact this.trans (le_max_left _ _)
    rw [dist_eq_norm]
    calc ‖f m z - f n z‖ = (‖f m z - f n z‖ * Real.exp (-φ z)) * Real.exp (φ z) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ ε / (2 * E') * E' := by gcongr
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have hcs : ∀ z, CauchySeq fun n ↦ f n z := fun z ↦
    (hUC {z} isCompact_singleton).cauchySeq (mem_singleton z)
  choose g hg using fun z ↦ cauchySeq_tendsto_of_complete (hcs z)
  have hTLU : TendstoLocallyUniformly f g atTop :=
    tendstoLocallyUniformly_iff_forall_isCompact.2 fun K hK ↦
      (hUC K hK).tendstoUniformlyOn_of_tendsto fun z _ ↦ hg z
  have hgd : Differentiable ℂ g :=
    differentiableOn_univ.1 ((tendstoLocallyUniformlyOn_univ.2 hTLU).differentiableOn
      (Eventually.of_forall fun n ↦ (hf n).1.differentiableOn) isOpen_univ)
  have hnorm : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ n, N ≤ n → fockNorm φ μ p (fun z ↦ f n z - g z) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hF := fockNorm_le_liminf (p := p) (φs := fun _ ↦ φ) (μs := fun _ ↦ μ)
      (fs := fun m z ↦ f m z - f n z) (φ' := φ) (μ' := μ) (g := fun z ↦ g z - f n z)
      (fun _ ↦ hφc) (fun m ↦ (hdiff m n).continuous) (fun _ ↦ tendsto_const_nhds)
      (fun _ ↦ tendsto_const_nhds) (fun z ↦ (hg z).sub_const _)
    rw [fockNorm_sub_comm]
    exact hF.trans (liminf_le_of_frequently_le'
      (eventually_atTop.2 ⟨N, fun m hm ↦ (hN m hm n hn).le⟩).frequently)
  refine ⟨g, ⟨hgd, ?_⟩, hTLU, ENNReal.tendsto_atTop_zero.2 hnorm⟩
  obtain ⟨N, hN⟩ := hnorm 1 one_pos
  have h1 := fockNorm_add_le (φ := φ) μ hp (fun z ↦ g z - f N z) (f N)
  simp only [sub_add_cancel] at h1
  refine h1.trans_lt (ENNReal.add_lt_top.2 ⟨?_, (hf N).2⟩)
  rw [fockNorm_sub_comm]
  exact (hN N le_rfl).trans_lt ENNReal.one_lt_top

/-- **Montel, locally bounded form**: a sequence of entire functions that is uniformly bounded on
every disc `D̄(0, R)` has a locally uniformly convergent subsequence (limit entire). -/
theorem exists_subseq_tendstoLocallyUniformly_of_bounded {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n))
    (hb : ∀ R : ℝ, ∃ B : ℝ, ∀ n, ∀ z ∈ closedBall (0 : ℂ) R, ‖F n z‖ ≤ B) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      TendstoLocallyUniformly (fun k ↦ F (ns k)) g atTop :=
  exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall hF hb

/-- **Normal families in `F^p` with varying weights** (used by Proposition 28, Lemma 29,
Theorem 36, Lemma 38): if `(φ_n, μ_n)` are doubling weights with a common constant `Cd`,
`φ_n → φ'` locally uniformly, `ρ_{μ_n} → ρ_{μ'}` pointwise, and `‖f_n‖_{F^p_{φ_n}} ≤ M`, then a
subsequence converges locally uniformly to an entire `g` with
`‖g‖_{F^p_{φ'}} ≤ liminf ‖f_n‖_{F^p_{φ_n}}`. -/
theorem exists_subseq_tendsto_fock (Cd : ℝ≥0) {p : ℝ≥0∞} (hp : 1 ≤ p) {φs : ℕ → ℂ → ℝ}
    {μs : ℕ → Measure ℂ} (hφs : ∀ n, IsDoublingWeight (φs n) (μs n))
    (hd : ∀ n, IsDoublingWith (μs n) Cd) {φ' : ℂ → ℝ} {μ' : Measure ℂ}
    (hφ' : TendstoLocallyUniformly φs φ' atTop)
    (hρ : ∀ z, Tendsto (fun n ↦ massRadius (μs n) z) atTop (𝓝 (massRadius μ' z)))
    {fs : ℕ → ℂ → ℂ} (hf : ∀ n, Differentiable ℂ (fs n)) {M : ℝ≥0}
    (hM : ∀ n, fockNorm (φs n) (μs n) p (fs n) ≤ M) :
    ∃ (ns : ℕ → ℕ) (g : ℂ → ℂ), StrictMono ns ∧ Differentiable ℂ g ∧
      TendstoLocallyUniformly (fun k ↦ fs (ns k)) g atTop ∧
      fockNorm φ' μ' p g ≤ liminf (fun n ↦ fockNorm (φs n) (μs n) p (fs n)) atTop := by
  set a : ℕ → ℝ≥0∞ := fun n ↦ fockNorm (φs n) (μs n) p (fs n)
  set L := liminf a atTop
  have hLM : L ≤ M := liminf_le_of_frequently_le' (Frequently.of_forall hM)
  have hLt : L ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hLM
  -- 1. a subsequence realising the `liminf`
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, a n < L + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun k ↦
    frequently_lt_of_liminf_lt (by isBoundedDefault)
      (ENNReal.lt_add_right hLt (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)))
  obtain ⟨n₁, hn₁, hn₁a⟩ := extraction_forall_of_frequently hfreq
  -- 2. uniform bounds on discs
  obtain ⟨C₀, hC₀, hpt⟩ := norm_le_fockNorm Cd
  have hφc : ∀ n, Continuous (φs n) := fun n ↦ continuousOn_univ.1 (hφs n).weight.continuousOn
  have hφ'c : Continuous φ' := hφ'.continuous (Frequently.of_forall hφc)
  have hval : ∀ n z, ‖fs n z‖ * Real.exp (-φs n z) ≤ C₀ * M := fun n z ↦ by
    have h1 := (hpt (φs n) (μs n) (hφs n) (hd n) p hp (fs n) (hf n) z).trans
      (mul_le_mul_right (hM n) _)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hC₀.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    exact h1
  have hbd : ∀ R : ℝ, ∃ B : ℝ, ∀ n, ∀ z ∈ closedBall (0 : ℂ) R, ‖fs n z‖ ≤ B := by
    intro R
    set K := closedBall (0 : ℂ) R
    have hK : IsCompact K := isCompact_closedBall 0 R
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1
      (tendstoLocallyUniformly_iff_forall_isCompact.1 hφ' K hK) 1 one_pos)
    obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn hφ'c.continuousOn
    choose Bn hBn using fun n ↦ hK.exists_bound_of_continuousOn (hφc n).continuousOn
    set B₂ := ∑ n ∈ Finset.range N, |Bn n|
    set E := max (B₁ + 1) B₂
    refine ⟨C₀ * M * Real.exp E, fun n z hz ↦ ?_⟩
    have hφz : φs n z ≤ E := by
      rcases lt_or_ge n N with hn | hn
      · have h1 := hBn n z hz
        rw [Real.norm_eq_abs] at h1
        have h2 : |Bn n| ≤ B₂ :=
          Finset.single_le_sum (f := fun n ↦ |Bn n|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_range.2 hn)
        linarith [le_abs_self (φs n z), le_abs_self (Bn n), le_max_right (B₁ + 1) B₂]
      · have h1 := hN n hn z hz
        have h2 := hB₁ z hz
        rw [Real.dist_eq] at h1
        rw [Real.norm_eq_abs] at h2
        linarith [abs_le.1 h2, abs_lt.1 h1, le_max_left (B₁ + 1) B₂]
    calc ‖fs n z‖ = (‖fs n z‖ * Real.exp (-φs n z)) * Real.exp (φs n z) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ (C₀ * M) * Real.exp E :=
          mul_le_mul (hval n z) (Real.exp_le_exp.2 hφz) (Real.exp_pos _).le (by positivity)
  -- 3. Montel
  obtain ⟨n₂, hn₂, g, hgd, hg⟩ := exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall
    (fun k ↦ hf (n₁ k)) fun R ↦ by
      obtain ⟨B, hB⟩ := hbd R
      exact ⟨B, fun k z hz ↦ hB (n₁ k) z hz⟩
  have hns : StrictMono (n₁ ∘ n₂) := hn₁.comp hn₂
  refine ⟨n₁ ∘ n₂, g, hns, hgd, hg, ?_⟩
  -- 4. Fatou along the subsequence
  have hF := fockNorm_le_liminf (p := p) (φs := fun k ↦ φs (n₁ (n₂ k)))
    (μs := fun k ↦ μs (n₁ (n₂ k))) (fs := fun k ↦ fs (n₁ (n₂ k))) (φ' := φ') (μ' := μ') (g := g)
    (fun k ↦ hφc _) (fun k ↦ (hf _).continuous)
    (fun z ↦ ((tendstoLocallyUniformlyOn_univ.2 hφ').tendsto_at (mem_univ z)).comp
      hns.tendsto_atTop)
    (fun z ↦ (hρ z).comp hns.tendsto_atTop)
    (fun z ↦ (tendstoLocallyUniformlyOn_univ.2 hg).tendsto_at (mem_univ z))
  refine hF.trans ?_
  have hlim : Tendsto (fun k ↦ L + ((n₂ k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 L) := by
    have h0 : Tendsto (fun k ↦ ((n₂ k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp
        ((tendsto_add_atTop_nat 1).comp hn₂.tendsto_atTop)
    simpa using tendsto_const_nhds.add h0
  calc liminf (fun k ↦ a (n₁ (n₂ k))) atTop
      ≤ liminf (fun k ↦ L + ((n₂ k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k ↦ (hn₁a (n₂ k)).le)
    _ = L := hlim.liminf_eq

end MMO
