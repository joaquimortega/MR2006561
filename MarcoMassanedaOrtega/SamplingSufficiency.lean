/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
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

/-- `s ↦ g(s) log|z - s|` is integrable for continuous compactly supported `g`. -/
private lemma integrable_mul_log_norm_sub {g : ℂ → ℝ} (hg : Continuous g)
    (hgs : HasCompactSupport g) (z : ℂ) :
    Integrable (fun s ↦ g s * Real.log ‖z - s‖) := by
  refine ((OC.locallyIntegrable_log_norm_sub z).integrable_smul_left_of_hasCompactSupport hg
    hgs).congr (Eventually.of_forall fun s ↦ ?_)
  simp only [smul_eq_mul, norm_sub_rev]

/-- The logarithmic potential `z ↦ ∫ g(s) log|z - s| dm(s)` of a continuous compactly supported
density is continuous (a convolution with the locally integrable `log|·|`). -/
private lemma continuous_integral_mul_log_norm_sub {g : ℂ → ℝ} (hg : Continuous g)
    (hgs : HasCompactSupport g) :
    Continuous (fun z ↦ ∫ s, g s * Real.log ‖z - s‖) := by
  have hloc : LocallyIntegrable (fun t : ℂ ↦ Real.log ‖t‖) volume := by
    simpa using OC.locallyIntegrable_log_norm_sub 0
  have h := hgs.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hg hloc
    (μ := volume)
  convert h using 1
  ext z
  simp only [convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

/-- `Δ (∫ g(s) log|z - s| dm(s)) = 2π g` weakly. -/
private lemma integral_logPot_mul_laplacian {g : ℂ → ℝ} (hg : Continuous g)
    (hgs : HasCompactSupport g) (hg0 : ∀ s, 0 ≤ g s) (ψ : ℂ → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψs : HasCompactSupport ψ) :
    ∫ z, (∫ s, g s * Real.log ‖z - s‖) * Laplacian.laplacian ψ z =
      2 * Real.pi * ∫ s, g s * ψ s := by
  set ν : Measure ℂ := volume.withDensity fun s ↦ ENNReal.ofReal (g s) with hν
  have hconv : ∀ F : ℂ → ℝ, ∫ s, F s ∂ν = ∫ s, g s * F s := by
    intro F
    rw [hν, integral_withDensity_eq_integral_toReal_smul hg.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1
    ext s
    rw [ENNReal.toReal_ofReal (hg0 s), smul_eq_mul]
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_withDensity_ofReal (hg.integrable_of_hasCompactSupport hgs).2
  have hνL : ν (tsupport g)ᶜ = 0 := by
    rw [hν, withDensity_apply _ (isClosed_tsupport g).measurableSet.compl]
    refine (setLIntegral_congr_fun (isClosed_tsupport g).measurableSet.compl
      fun s hs ↦ ?_).trans lintegral_zero
    simp [image_eq_zero_of_notMem_tsupport hs]
  have h := OC.integral_logPotential_mul_laplacian ν hgs.isCompact hνL ψ hψ hψs
  simp_rw [hconv] at h
  exact h

/-- Fubini on the circle: the circle average of the potential is the potential of the circle
averages of `log|· - s|`. -/
private lemma circleAverage_logPot {g : ℂ → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g)
    (c : ℂ) (R : ℝ) :
    Real.circleAverage (fun z ↦ ∫ s, g s * Real.log ‖z - s‖) c R =
      ∫ s, g s * Real.circleAverage (fun z ↦ Real.log ‖z - s‖) c R := by
  set F : ℝ × ℂ → ℝ := fun p ↦ g p.2 * Real.log ‖circleMap c R p.1 - p.2‖ with hF
  have hFm : Measurable F :=
    (hg.measurable.comp measurable_snd).mul (Real.measurable_log.comp
      (((continuous_circleMap c R).measurable.comp measurable_fst).sub measurable_snd).norm)
  obtain ⟨G, hG⟩ := hg.bounded_above_of_compact_support hgs
  obtain ⟨Ml, hMl⟩ := OC.integrableOn_log_norm_sub_uniform hgs.isCompact
    (isCompact_sphere c |R|)
  have hnorm : ∀ θ, ∫ s, ‖F (θ, s)‖ ≤ G * Ml := by
    intro θ
    have ha := circleMap_mem_sphere' c R θ
    have hsub : ∫ s, ‖F (θ, s)‖ = ∫ s in tsupport g, ‖F (θ, s)‖ := by
      rw [← integral_indicator (isClosed_tsupport g).measurableSet]
      congr 1
      ext s
      by_cases hs : s ∈ tsupport g
      · rw [indicator_of_mem hs]
      · rw [indicator_of_notMem hs]
        simp [hF, image_eq_zero_of_notMem_tsupport hs]
    rw [hsub]
    have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
    calc ∫ s in tsupport g, ‖F (θ, s)‖
        ≤ ∫ s in tsupport g, G * |Real.log ‖s - circleMap c R θ‖| := by
          refine setIntegral_mono_on
            (integrable_mul_log_norm_sub hg hgs (circleMap c R θ)).norm.integrableOn
            ((hMl _ ha).1.abs.const_mul G) (isClosed_tsupport g).measurableSet fun s _ ↦ ?_
          rw [hF, norm_mul, Real.norm_eq_abs, norm_sub_rev (circleMap c R θ)]
          exact mul_le_mul_of_nonneg_right (hG s) (abs_nonneg _)
      _ = G * ∫ s in tsupport g, |Real.log ‖s - circleMap c R θ‖| := integral_const_mul _ _
      _ ≤ G * Ml := mul_le_mul_of_nonneg_left (hMl _ ha).2 hG0
  have hint : Integrable F ((volume.restrict (Ioc 0 (2 * Real.pi))).prod volume) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun θ ↦ integrable_mul_log_norm_sub hg hgs (circleMap c R θ),
      ?_⟩
    refine Integrable.mono' (integrable_const (G * Ml))
      hFm.aestronglyMeasurable.norm.integral_prod_right' (Eventually.of_forall fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hnorm θ
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hswap := integral_integral_swap (f := fun θ s ↦ F (θ, s)) hint
  simp only [hF] at hswap
  rw [hswap, smul_eq_mul, ← integral_const_mul]
  congr 1
  ext s
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    integral_const_mul, smul_eq_mul]
  ring

/-- Integration against the density measure `w⁺ dm` of a continuous `w`. -/
private theorem integral_densityMeasure_eq_max {w : ℂ → ℝ} (hw : Continuous w) (F : ℂ → ℝ) :
    ∫ s, F s ∂(densityMeasure w) = ∫ s, max (w s) 0 * F s := by
  rw [densityMeasure, integral_withDensity_eq_integral_toReal_smul
    hw.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]

/-- **Riesz–Jensen formula** (the "Green's identity" of p. 903) for a weight whose Laplacian has a
continuous density `w`:
`(1/2π) ∫_0^{2π} φ(c + R e^{iθ}) dθ - φ(c) = (1/2π) ∫_{D(c,R)} log(R/|c - ζ|) w(ζ) dm(ζ)`. -/
theorem circleAverage_sub_eq_integral_log {φ w : ℂ → ℝ}
    (hφ : IsSubharmonicWeight univ φ (densityMeasure w)) (hw : Continuous w) (c : ℂ) {R : ℝ}
    (hR : 0 < R) :
    Real.circleAverage φ c R - φ c =
      (2 * Real.pi)⁻¹ * ∫ ζ in ball c R, Real.log (R / dist c ζ) ∂(densityMeasure w) := by
  have hφc : Continuous φ := continuousOn_univ.1 hφ.continuousOn
  /- the cut-off and the local potential -/
  let χ : ContDiffBump c := ⟨2 * R, 3 * R, by positivity, by linarith⟩
  set g : ℂ → ℝ := fun s ↦ χ s * max (w s) 0 with hg
  have hgc : Continuous g := χ.continuous.mul (hw.max continuous_const)
  have hgs : HasCompactSupport g := χ.hasCompactSupport.mul_right
  have hg0 : ∀ s, 0 ≤ g s := fun s ↦ mul_nonneg χ.nonneg (le_max_right _ _)
  have hχ1 : ∀ s ∈ ball c (2 * R), χ s = 1 := fun s hs ↦
    χ.one_of_mem_closedBall (ball_subset_closedBall hs)
  set P : ℂ → ℝ := fun z ↦ ∫ s, g s * Real.log ‖z - s‖ with hP
  set V : ℂ → ℝ := fun z ↦ (2 * Real.pi)⁻¹ * P z with hV
  have hPc : Continuous P := continuous_integral_mul_log_norm_sub hgc hgs
  have hVc : Continuous V := continuous_const.mul hPc
  /- integrals against `μ = w⁺ dm` -/
  have hμint : ∀ F : ℂ → ℝ, ∫ s, F s ∂(densityMeasure w) = ∫ s, max (w s) 0 * F s :=
    integral_densityMeasure_eq_max hw
  /- `φ - V` is harmonic on `D(c, 2R)` (Weyl's lemma) -/
  have hharm : InnerProductSpace.HarmonicOnNhd (φ - V) (ball c (2 * R)) := by
    refine OC.harmonicOnNhd_of_weakHarmonic isOpen_ball (hφc.sub hVc).continuousOn
      fun ψ hψ hψs hψU ↦ ?_
    have hΔ := OC.continuous_laplacian (hψ.of_le (WithTop.coe_le_coe.2 le_top))
    have hΔs := OC.hasCompactSupport_laplacian hψs
    have h1 : Integrable (fun z ↦ φ z * Laplacian.laplacian ψ z) :=
      (hφc.mul hΔ).integrable_of_hasCompactSupport hΔs.mul_left
    have h2 : Integrable (fun z ↦ V z * Laplacian.laplacian ψ z) :=
      (hVc.mul hΔ).integrable_of_hasCompactSupport hΔs.mul_left
    have h3 : ∫ z, V z * Laplacian.laplacian ψ z = ∫ s, g s * ψ s := by
      simp only [hV, mul_assoc]
      rw [integral_const_mul, integral_logPot_mul_laplacian hgc hgs hg0 ψ hψ hψs]
      field_simp
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub h1 h2, hφ.laplacian_eq ψ hψ hψs (subset_univ _), hμint, h3, sub_eq_zero]
    congr 1
    ext s
    by_cases hs : ψ s = 0
    · simp [hs]
    · change max (w s) 0 * ψ s = χ s * max (w s) 0 * ψ s
      rw [hχ1 s (hψU (subset_tsupport ψ hs))]
      ring
  /- the mean value property -/
  have hmean : Real.circleAverage (φ - V) c R = (φ - V) c := by
    refine (hharm.mono ?_).circleAverage_eq
    rw [abs_of_pos hR]
    exact closedBall_subset_ball (by linarith)
  rw [Real.circleAverage_sub hφc.continuousOn.circleIntegrable'
    hVc.continuousOn.circleIntegrable', Pi.sub_apply] at hmean
  /- the circle average of `V` -/
  set A : ℂ → ℝ := fun s ↦ Real.log R + Real.posLog (R⁻¹ * ‖c - s‖) with hA
  have hAc : Continuous A :=
    continuous_const.add (Real.continuous_posLog.comp (continuous_const.mul
      (continuous_const.sub continuous_id).norm))
  have hcircV : Real.circleAverage V c R = (2 * Real.pi)⁻¹ * ∫ s, g s * A s := by
    change Real.circleAverage (fun z ↦ (2 * Real.pi)⁻¹ • P z) c R = _
    rw [Real.circleAverage_fun_smul (f := P), smul_eq_mul, hP, circleAverage_logPot hgc hgs]
    congr 2
    ext s
    rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hR.ne']
  have hdiff : Real.circleAverage V c R - V c =
      (2 * Real.pi)⁻¹ * ∫ s, g s * (A s - Real.log ‖c - s‖) := by
    rw [hcircV]
    change (2 * Real.pi)⁻¹ * (∫ s, g s * A s) - (2 * Real.pi)⁻¹ * ∫ s, g s * Real.log ‖c - s‖ = _
    rw [← mul_sub]
    congr 1
    simp only [mul_sub]
    exact (integral_sub ((hgc.mul hAc).integrable_of_hasCompactSupport hgs.mul_right)
      (integrable_mul_log_norm_sub hgc hgs c)).symm
  /- identification of the integrand -/
  have hne : ∀ᵐ s ∂(volume : Measure ℂ), s ≠ c :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton c)
  have hkey : ∫ s, g s * (A s - Real.log ‖c - s‖) =
      ∫ ζ in ball c R, Real.log (R / dist c ζ) ∂(densityMeasure w) := by
    rw [← integral_indicator measurableSet_ball, hμint]
    refine integral_congr_ae ?_
    filter_upwards [hne] with s hs
    have hd : 0 < ‖c - s‖ := norm_pos_iff.2 (sub_ne_zero.2 hs.symm)
    by_cases hsb : s ∈ ball c R
    · have hsR : ‖c - s‖ < R := by rwa [mem_ball, dist_comm, dist_eq_norm] at hsb
      have hgs' : g s = max (w s) 0 := by
        simp only [hg, hχ1 s (ball_subset_ball (by linarith) hsb), one_mul]
      have hpl : Real.posLog (R⁻¹ * ‖c - s‖) = 0 := (Real.posLog_eq_zero_iff _).2 (by
        rw [abs_of_nonneg (by positivity), inv_mul_le_iff₀ hR, mul_one]; exact hsR.le)
      rw [indicator_of_mem hsb, hgs']
      simp only [hA, hpl, add_zero]
      rw [dist_eq_norm, Real.log_div hR.ne' hd.ne']
    · have hsR : R ≤ ‖c - s‖ := by rwa [mem_ball, dist_comm, dist_eq_norm, not_lt] at hsb
      have hpl : Real.posLog (R⁻¹ * ‖c - s‖) = Real.log (R⁻¹ * ‖c - s‖) :=
        Real.posLog_eq_log (by
          rw [abs_of_nonneg (by positivity), le_inv_mul_iff₀ hR, mul_one]; exact hsR)
      rw [indicator_of_notMem hsb, mul_zero]
      simp only [hA, hpl]
      rw [Real.log_mul (inv_ne_zero hR.ne') hd.ne', Real.log_inv]
      ring
  rw [← hkey, ← hdiff]
  linarith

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
  rw [hfa.circleAverage_log_norm hfc, add_sub_cancel_right]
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
      Real.log M + Real.circleAverage φ c R - Real.log ‖f c‖ := by
  have hfc' : 0 < ‖f c‖ := norm_pos_iff.2 hfc
  have hM0 : 0 < M := by
    by_contra h
    have := hM c
    nlinarith [Real.exp_pos (φ c)]
  have h1 := sum_log_div_le_circleAverage hf hfc hR Z
    (fun u hu ↦ ⟨(hZ u hu).1, by rw [← dist_eq_norm]; exact (hZ u hu).2⟩)
  simp_rw [← dist_eq_norm] at h1
  have h2 : Real.circleAverage (fun z ↦ Real.log ‖f z‖) c R ≤
      Real.log M + Real.circleAverage φ c R := by
    set g : ℂ → ℝ := fun z ↦ min (Real.log ‖f z‖) (Real.log M + φ z) with hg
    have hcod : (fun z ↦ Real.log ‖f z‖) =ᶠ[codiscreteWithin (sphere c |R|)] g := by
      have h0 := codiscreteWithin_mono (subset_univ (sphere c |R|))
        (AnalyticOnNhd.preimage_zero_mem_codiscreteWithin (fun z _ ↦ hf.analyticAt z) hfc
          (mem_univ c) isConnected_univ)
      filter_upwards [h0] with z hz
      simp only [mem_preimage, mem_compl_iff, mem_singleton_iff] at hz
      simp only [hg]
      rw [min_eq_left]
      calc Real.log ‖f z‖ ≤ Real.log (M * Real.exp (φ z)) :=
            Real.log_le_log (norm_pos_iff.2 hz) (hM z)
        _ = Real.log M + φ z := by
            rw [Real.log_mul hM0.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [Real.circleAverage_congr_codiscreteWithin hcod hR.ne']
    have hφi : CircleIntegrable (fun z ↦ Real.log M + φ z) c R :=
      (continuous_const.add hφ).continuousOn.circleIntegrable'
    have hgi : CircleIntegrable g c R :=
      CircleIntegrable.congr_codiscreteWithin hcod
        (MeromorphicOn.circleIntegrable_log_norm fun z _ ↦ (hf.analyticAt z).meromorphicAt)
    calc Real.circleAverage g c R ≤ Real.circleAverage (fun z ↦ Real.log M + φ z) c R :=
          Real.circleAverage_mono hgi hφi fun z _ ↦ min_le_right _ _
      _ = Real.log M + Real.circleAverage φ c R := by
          rw [Real.circleAverage_fun_add (circleIntegrable_const _ c R)
            hφ.continuousOn.circleIntegrable', Real.circleAverage_const]
  linarith

/-- **Layer cake for a finite set**: if `Z ⊆ D̄(c, R) ∖ {c}`, then
`∑_{u ∈ Z} log(R/|c - u|) = ∫_0^R #(Z ∩ D̄(c, t)) dt/t`. -/
theorem sum_log_eq_integral_card {c : ℂ} {R : ℝ} (Z : Finset ℂ)
    (hZ : ∀ u ∈ Z, u ≠ c ∧ dist c u ≤ R) :
    ∑ u ∈ Z, Real.log (R / dist c u) =
      ∫ t in (0 : ℝ)..R, ((Z.filter fun u ↦ dist c u ≤ t).card : ℝ) / t := by
  have hcard : (fun t : ℝ ↦ ((Z.filter fun u ↦ dist c u ≤ t).card : ℝ) / t) =
      fun t ↦ ∑ u ∈ Z, (Ici (dist c u)).indicator (fun t : ℝ ↦ t⁻¹) t := by
    ext t
    rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : dist c u ≤ t <;> simp [h, indicator]
  have hone : ∀ u ∈ Z, IntervalIntegrable ((Ici (dist c u)).indicator (fun t : ℝ ↦ t⁻¹))
      volume 0 R ∧
      ∫ t in (0 : ℝ)..R, (Ici (dist c u)).indicator (fun t : ℝ ↦ t⁻¹) t =
        Real.log (R / dist c u) := by
    intro u hu
    obtain ⟨huc, huR⟩ := hZ u hu
    have hd : 0 < dist c u := dist_pos.2 huc.symm
    have hR : 0 ≤ R := hd.le.trans huR
    have hset : Ici (dist c u) ∩ Ioc 0 R = Icc (dist c u) R := by
      ext t; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]; constructor
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, hd.trans_le h1, h2⟩
    have hint : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Icc (dist c u) R) :=
      (continuousOn_inv₀.mono fun t (ht : t ∈ Icc (dist c u) R) ↦
        (hd.trans_le ht.1).ne').integrableOn_compact isCompact_Icc
    constructor
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR, IntegrableOn,
        integrable_indicator_iff measurableSet_Ici, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ici, hset]
      exact hint
    · rw [intervalIntegral.integral_of_le hR, integral_indicator measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici, hset, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le huR, integral_inv_of_pos hd (hd.trans_le huR)]
  rw [hcard, intervalIntegral.integral_finsetSum fun u hu ↦ (hone u hu).1]
  exact Finset.sum_congr rfl fun u hu ↦ ((hone u hu).2).symm

/-- `∫_{(d,R]} dt/t = log(R/d)` for `0 < d ≤ R` (in `ℝ≥0∞`). -/
private lemma lintegral_Ioc_inv {d R : ℝ} (hd : 0 < d) (hdR : d ≤ R) :
    ∫⁻ t in Ioc d R, (ENNReal.ofReal t)⁻¹ = ENNReal.ofReal (Real.log (R / d)) := by
  rw [← integral_inv_of_pos hd (hd.trans_le hdR), intervalIntegral.integral_of_le hdR,
    ofReal_integral_eq_lintegral_ofReal]
  · refine setLIntegral_congr_fun measurableSet_Ioc (fun t (ht : t ∈ Ioc d R) ↦ ?_)
    rw [ENNReal.ofReal_inv_of_pos (hd.trans ht.1)]
  · exact ((continuousOn_inv₀.mono fun t (ht : t ∈ Icc d R) ↦
      (hd.trans_le ht.1).ne').integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact inv_nonneg.2 (hd.le.trans ht.1.le)

/-- `∫_{(0,R]} 1[d ≤ t] dt/t = log(R/d)` for `0 < d ≤ R` (in `ℝ≥0∞`). -/
private lemma lintegral_Ioc_ite_inv {d R : ℝ} (hd : 0 < d) (hdR : d ≤ R) :
    ∫⁻ t in Ioc 0 R, (if d ≤ t then (ENNReal.ofReal t)⁻¹ else 0) =
      ENNReal.ofReal (Real.log (R / d)) := by
  have hind : (fun t : ℝ ↦ if d ≤ t then (ENNReal.ofReal t)⁻¹ else 0) =
      (Ici d).indicator (fun t ↦ (ENNReal.ofReal t)⁻¹) := by
    ext t; simp [indicator]
  rw [hind, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have hset : Ici d ∩ Ioc 0 R = Icc d R := by
    ext t; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]; constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, hd.trans_le h1, h2⟩
  rw [hset, setLIntegral_congr Ioc_ae_eq_Icc.symm, lintegral_Ioc_inv hd hdR]

/-- **Layer cake for a measure without atoms at `c`**:
`∫_{D̄(c,R)} log(R/|c - ζ|) dμ(ζ) = ∫_0^R μ(D̄(c, t)) dt/t` (in `ℝ≥0∞`). -/
theorem lintegral_log_eq_lintegral_measure {μ : Measure ℂ} [SFinite μ] {c : ℂ}
    (hc : μ {c} = 0) (R : ℝ) :
    ∫⁻ ζ in closedBall c R, ENNReal.ofReal (Real.log (R / dist c ζ)) ∂μ =
      ∫⁻ t in Ioc 0 R, μ (closedBall c t) / ENNReal.ofReal t := by
  set F : ℂ → ℝ → ℝ≥0∞ := fun ζ t ↦ if dist c ζ ≤ t then (ENNReal.ofReal t)⁻¹ else 0 with hF
  have h1 : ∀ t ∈ Ioc 0 R, μ (closedBall c t) / ENNReal.ofReal t =
      ∫⁻ ζ in closedBall c R, F ζ t ∂μ := by
    intro t ht
    have : ∀ ζ, F ζ t = (closedBall c t).indicator (fun _ ↦ (ENNReal.ofReal t)⁻¹) ζ := by
      intro ζ; simp [hF, indicator, mem_closedBall, dist_comm]
    simp_rw [this]
    rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const,
      Measure.restrict_apply measurableSet_closedBall,
      inter_eq_left.2 (closedBall_subset_closedBall ht.2), div_eq_mul_inv, mul_comm]
  rw [setLIntegral_congr_fun measurableSet_Ioc h1]
  have hmeas : Measurable (Function.uncurry fun t ζ ↦ F ζ t) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le (measurable_const.dist measurable_snd) measurable_fst
    · exact (ENNReal.measurable_ofReal.comp measurable_fst).inv
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ ζ ∂(μ.restrict (closedBall c R)), ζ ≠ c :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hc)
  filter_upwards [hne, ae_restrict_mem measurableSet_closedBall] with ζ hζ hζR
  rw [mem_closedBall, dist_comm] at hζR
  exact (lintegral_Ioc_ite_inv (dist_pos.2 hζ.symm) hζR).symm

/-! ## Uniqueness and sufficiency -/

/-- A function in `F^∞_φ` satisfies `|f| ≤ ‖f‖ e^φ`. -/
private theorem norm_le_fockNorm_top_mul_exp {φ : ℂ → ℝ} {μ : Measure ℂ} {f : ℂ → ℂ}
    (hf : MemFock φ μ ∞ f) (z : ℂ) :
    ‖f z‖ ≤ (fockNorm φ μ ∞ f).toReal * Real.exp (φ z) := by
  have h1 : ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ fockNorm φ μ ∞ f := by
    simp only [fockNorm]
    exact le_iSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) z
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hf.2.ne).1 h1
  calc ‖f z‖ = ‖f z‖ * Real.exp (-φ z) * Real.exp (φ z) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ (fockNorm φ μ ∞ f).toReal * Real.exp (φ z) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

/-- Finiteness of `∫_{D̄(c,R)} log(R/|c - ζ|) dμ` (Lemma 5(a)). -/
private theorem lintegral_log_closedBall_lt_top {μ : Measure ℂ} {Cd : ℝ≥0}
    (hdm : IsDoublingMeasure μ Cd) (c : ℂ) {R : ℝ} (hR : 0 < R) :
    ∫⁻ ζ in closedBall c R, ENNReal.ofReal (Real.log (R / dist c ζ)) ∂μ < ∞ := by
  obtain ⟨C5, -, h5⟩ := lemma5a Cd
  calc _ ≤ ∫⁻ ζ in ball c (2 * R), ENNReal.ofReal (Real.log (2 * (2 * R) / dist c ζ)) ∂μ := by
        refine (lintegral_mono_set (closedBall_subset_ball (by linarith))).trans
          (lintegral_mono fun ζ ↦ ENNReal.ofReal_le_ofReal ?_)
        rcases eq_or_ne (dist c ζ) 0 with h | h
        · simp [h]
        · have hd : 0 < dist c ζ := lt_of_le_of_ne dist_nonneg h.symm
          exact Real.log_le_log (div_pos hR hd)
            (div_le_div_of_nonneg_right (by linarith) dist_nonneg)
    _ ≤ ENNReal.ofReal C5 * μ (ball c (2 * R)) := h5 μ hdm c (2 * R) (by linarith)
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hdm.measure_ball_lt_top c _)

/-- The Riesz–Jensen integral as the layer-cake integral, for a measure without mass on
`{c}` and on the circle `∂D(c, R)`. -/
private theorem integral_ball_log_eq_toReal {μ : Measure ℂ} [SFinite μ] {c : ℂ} {R : ℝ}
    (hc : μ {c} = 0) (hs : μ (sphere c R) = 0) :
    ∫ ζ in ball c R, Real.log (R / dist c ζ) ∂μ =
      (∫⁻ t in Ioc 0 R, μ (closedBall c t) / ENNReal.ofReal t).toReal := by
  have hball : (ball c R : Set ℂ) =ᵐ[μ] closedBall c R :=
    ae_eq_set.2 ⟨by simp [sdiff_eq_empty.2 ball_subset_closedBall],
      by rw [closedBall_sdiff_ball]; exact hs⟩
  rw [← lintegral_log_eq_lintegral_measure hc R,
    setIntegral_congr_set hball, integral_eq_lintegral_of_nonneg_ae]
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with ζ hζ
    rw [mem_closedBall, dist_comm] at hζ
    rcases eq_or_ne (dist c ζ) 0 with h | h
    · simp [h]
    · exact Real.log_nonneg ((one_le_div (lt_of_le_of_ne dist_nonneg h.symm)).2 hζ)
  · exact (Real.measurable_log.comp (measurable_const.div
      (measurable_const.dist measurable_id))).aestronglyMeasurable

/-- Lower bound for the Jensen sum over the zeros `Z` of `f` in `D̄(c, R)`, from a lower bound
`a` for the density of `Λ` beyond `t₀`. -/
private theorem ofReal_mul_lintegral_le_sum_log {μ : Measure ℂ} {c : ℂ} {Λ : Set ℂ}
    {a t₀ R : ℝ} (ht₀pos : 0 < t₀) (Z : Finset ℂ)
    (hZmem : ∀ u, u ∈ Z ↔ u ∈ Λ ∧ u ∈ closedBall c R)
    (hZc : ∀ u ∈ Z, u ≠ c ∧ dist c u ≤ R)
    (hdens : ∀ t, t₀ ≤ t →
      ENNReal.ofReal a * μ (closedBall c t) ≤ ((Λ ∩ closedBall c t).encard : ℝ≥0∞)) :
    ENNReal.ofReal a * ∫⁻ t in Ioc t₀ R, μ (closedBall c t) / ENNReal.ofReal t ≤
      ENNReal.ofReal (∑ u ∈ Z, Real.log (R / dist c u)) := by
  have hS0 : ∀ u ∈ Z, 0 ≤ Real.log (R / dist c u) := fun u hu ↦
    Real.log_nonneg ((one_le_div (dist_pos.2 (hZc u hu).1.symm)).2 (hZc u hu).2)
  set ν := Measure.count.restrict (Z : Set ℂ) with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 (by
    rw [Measure.count_apply_finset]; exact ENNReal.natCast_ne_top _)
  have hνc : ν {c} = 0 := by
    rw [hν, Measure.restrict_apply (measurableSet_singleton c)]
    convert measure_empty (μ := (Measure.count : Measure ℂ))
    ext u
    simp only [mem_inter_iff, mem_singleton_iff, Finset.mem_coe, mem_empty_iff_false,
      iff_false, not_and]
    rintro rfl hu
    exact (hZc u hu).1 rfl
  have hνS : ENNReal.ofReal (∑ u ∈ Z, Real.log (R / dist c u)) =
      ∫⁻ ζ in closedBall c R, ENNReal.ofReal (Real.log (R / dist c ζ)) ∂ν := by
    rw [ENNReal.ofReal_sum_of_nonneg hS0, hν, Measure.restrict_restrict measurableSet_closedBall,
      inter_eq_right.2 (fun u hu ↦ ((hZmem u).1 hu).2), lintegral_finset]
    simp
  have hνball : ∀ t, t ≤ R → ν (closedBall c t) = ((Λ ∩ closedBall c t).encard : ℝ≥0∞) := by
    intro t ht
    rw [hν, Measure.restrict_apply measurableSet_closedBall,
      Measure.count_apply (measurableSet_closedBall.inter Z.finite_toSet.measurableSet)]
    congr 2
    ext u
    simp only [mem_inter_iff, Finset.mem_coe, hZmem]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, closedBall_subset_closedBall ht h2⟩
  rw [hνS, lintegral_log_eq_lintegral_measure hνc R,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_).trans
    (lintegral_mono_set (Ioc_subset_Ioc_left ht₀pos.le))
  rw [← mul_div_assoc, hνball t ht.2]
  exact ENNReal.div_le_div_right (hdens t ht.1.le) _

/-- The zeros of `f` in `D̄(c, R)` form a finite set `Z`, not containing `c`, when `f(c) ≠ 0`
and `f` vanishes on `Λ`. -/
private theorem exists_zero_finset {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ}
    (hfc : f c ≠ 0) {Λ : Set ℂ} (hfΛ : ∀ a ∈ Λ, f a = 0) (R : ℝ) :
    ∃ Z : Finset ℂ, (∀ u, u ∈ Z ↔ u ∈ Λ ∧ u ∈ closedBall c R) ∧
      ∀ u ∈ Z, u ≠ c ∧ dist c u ≤ R := by
  have hfin := finite_inter_closedBall_of_eq_zero hf hfc hfΛ c R
  refine ⟨hfin.toFinset, fun u ↦ by simp, fun u hu ↦ ?_⟩
  have hu' : u ∈ Λ ∧ u ∈ closedBall c R := by simpa using hu
  exact ⟨fun h ↦ hfc (h ▸ hfΛ u hu'.1), by rw [dist_comm]; exact hu'.2⟩

/-- **Uniqueness** (paper, p. 903): if the Laplacian of `φ` has a continuous density and
`D⁻_{Δφ}(Λ) > 1/2π`, then every `f ∈ F^∞_φ` vanishing on `Λ` is `0`. -/
theorem eq_zero_of_lowerDensity_gt {φ w : ℂ → ℝ} (hφ : IsDoublingWeight φ (densityMeasure w))
    (hw : Continuous w) {Λ : Set ℂ}
    (hΛ : criticalDensity < lowerDensity (densityMeasure w) Λ) {f : ℂ → ℂ}
    (hf : MemFock φ (densityMeasure w) ∞ f) (hfΛ : ∀ a ∈ Λ, f a = 0) : f = 0 := by
  by_contra hne
  obtain ⟨c, hfc⟩ := Function.ne_iff.1 hne
  set μ := densityMeasure w
  obtain ⟨Cd, hdm⟩ := hφ.exists_isDoublingMeasure
  have : SigmaFinite μ := hdm.sigmaFinite
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  /- the bound `|f| ≤ M e^φ` -/
  set M := (fockNorm φ μ ∞ f).toReal
  have hM : ∀ z, ‖f z‖ ≤ M * Real.exp (φ z) := norm_le_fockNorm_top_mul_exp hf
  /- the density at `c` -/
  obtain ⟨a, ha0, hcrit, hlow⟩ := ENNReal.lt_iff_exists_real_btwn.1 hΛ
  have ha : (2 * Real.pi)⁻¹ < a := by
    rw [criticalDensity] at hcrit
    have := (ENNReal.ofReal_lt_ofReal_iff'.1 hcrit).1
    rwa [one_div] at this
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hlow)
  have hρ := hdm.massRadius_pos c
  set t₀ := max r₀ 1 * massRadius μ c
  have ht₀pos : 0 < t₀ := mul_pos (lt_max_of_lt_right one_pos) hρ
  have hdens : ∀ t, t₀ ≤ t →
      ENNReal.ofReal a * μ (closedBall c t) ≤ ((Λ ∩ closedBall c t).encard : ℝ≥0∞) := by
    intro t ht
    have hr : r₀ ≤ t / massRadius μ c := by
      rw [le_div_iff₀ hρ]
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ.le).trans ht
    have h1 := (hr₀ _ hr).trans_le (iInf_le _ c)
    rw [densityQuot, div_mul_cancel₀ _ hρ.ne'] at h1
    have htpos : 0 < t := ht₀pos.trans_le ht
    rw [hdm.measure_closedBall_eq]
    exact ((ENNReal.lt_div_iff_mul_lt (Or.inl (hdm.measure_ball_pos c htpos).ne')
      (Or.inl (hdm.measure_ball_lt_top c t).ne)).1 h1).le
  /- finiteness of `∫_{D̄(c,R)} log(R/|c - ζ|) dμ` (Lemma 5(a)) -/
  /- the constants and the choice of `R` -/
  set I₀ := ∫⁻ t in Ioc 0 t₀, μ (closedBall c t) / ENNReal.ofReal t
  set A := I₀.toReal
  set B := Real.log M + φ c - Real.log ‖f c‖ with hB
  set m₀ := (μ (closedBall c t₀)).toReal
  have hm₀pos : 0 < m₀ := ENNReal.toReal_pos
    (by rw [hdm.measure_closedBall_eq]; exact (hdm.measure_ball_pos c ht₀pos).ne')
    (hdm.measure_closedBall_lt_top c t₀).ne
  set D := (a - (2 * Real.pi)⁻¹) * m₀ with hD
  have hDpos : 0 < D := mul_pos (sub_pos.2 ha) hm₀pos
  set K := max 0 (((2 * Real.pi)⁻¹ * A + B) / D)
  have hK0 : 0 ≤ K := le_max_left _ _
  have hKD : (2 * Real.pi)⁻¹ * A + B ≤ K * D := (div_le_iff₀ hDpos).1 (le_max_right _ _)
  set R := t₀ * Real.exp (K + 1) with hRdef
  have hRt₀ : t₀ < R := lt_mul_of_one_lt_right ht₀pos (Real.one_lt_exp_iff.2 (by linarith))
  have hR : 0 < R := ht₀pos.trans hRt₀
  have hlogR : Real.log (R / t₀) = K + 1 := by
    rw [hRdef, mul_div_cancel_left₀ _ ht₀pos.ne', Real.log_exp]
  /- the zeros of `f` in `D̄(c, R)` -/
  obtain ⟨Z, hZmem, hZc⟩ := exists_zero_finset hf.1 hfc hfΛ R
  /- Jensen and Riesz–Jensen -/
  have hJ := sum_log_le_of_norm_le_mul_exp hφc hf.1 hM hfc hR Z fun u hu ↦
    ⟨hfΛ u ((hZmem u).1 hu).1, (hZc u hu).2⟩
  have hRJ := circleAverage_sub_eq_integral_log hφ.weight hw c hR
  have hint : ∫ ζ in ball c R, Real.log (R / dist c ζ) ∂μ =
      (∫⁻ t in Ioc 0 R, μ (closedBall c t) / ENNReal.ofReal t).toReal :=
    integral_ball_log_eq_toReal (hdm.measure_singleton c) (hdm.measure_sphere c R)
  set E := ∫⁻ t in Ioc t₀ R, μ (closedBall c t) / ENNReal.ofReal t with hE
  have hsplit : ∫⁻ t in Ioc 0 R, μ (closedBall c t) / ENNReal.ofReal t = I₀ + E := by
    rw [← Ioc_union_Ioc_eq_Ioc ht₀pos.le hRt₀.le, lintegral_union measurableSet_Ioc
      (Ioc_disjoint_Ioc.2 ((min_le_left _ _).trans (le_max_right _ _)))]
  have htop : I₀ + E < ∞ := by
    rw [← hsplit, ← lintegral_log_eq_lintegral_measure (hdm.measure_singleton c) R]
    exact lintegral_log_closedBall_lt_top hdm c hR
  have hI₀top : I₀ < ∞ := (ENNReal.add_lt_top.1 htop).1
  have hEtop : E < ∞ := (ENNReal.add_lt_top.1 htop).2
  /- lower bound for the sum over the zeros -/
  have hS0 : ∀ u ∈ Z, 0 ≤ Real.log (R / dist c u) := fun u hu ↦
    Real.log_nonneg ((one_le_div (dist_pos.2 (hZc u hu).1.symm)).2 (hZc u hu).2)
  have hlow : ENNReal.ofReal a * E ≤ ENNReal.ofReal (∑ u ∈ Z, Real.log (R / dist c u)) :=
    ofReal_mul_lintegral_le_sum_log ht₀pos Z hZmem hZc hdens
  have hElow : μ (closedBall c t₀) * ENNReal.ofReal (Real.log (R / t₀)) ≤ E := by
    rw [← lintegral_Ioc_inv ht₀pos hRt₀.le,
      ← lintegral_const_mul' _ _ (hdm.measure_closedBall_lt_top c t₀).ne]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_left (measure_mono (closedBall_subset_closedBall ht.1.le)) _
  /- back to `ℝ` -/
  set S := ∑ u ∈ Z, Real.log (R / dist c u) with hSdef
  have hSnn : 0 ≤ S := Finset.sum_nonneg hS0
  have h1 : a * E.toReal ≤ S := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlow
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha0, ENNReal.toReal_ofReal hSnn] at this
  have h2 : m₀ * (K + 1) ≤ E.toReal := by
    have := ENNReal.toReal_mono hEtop.ne hElow
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by rw [hlogR]; linarith), hlogR] at this
  have h3 : S ≤ B + (2 * Real.pi)⁻¹ * (A + E.toReal) := by
    rw [hint, hsplit, ENNReal.toReal_add hI₀top.ne hEtop.ne] at hRJ
    rw [hB]
    linarith
  have h4 : D * (K + 1) ≤ (a - (2 * Real.pi)⁻¹) * E.toReal := by
    rw [hD, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (sub_pos.2 ha).le
  nlinarith

/-- **Sufficiency for sampling, regular weights** (paper, §5, p. 903): a `ρ`-separated `Λ` with
`D⁻_{Δφ}(Λ) > 1/2π` is in `Samp F^p_φ` for every `p ∈ [1, ∞]`. -/
theorem sampling_of_lowerDensity_gt_regular {Cd : ℝ≥0} {K : ℝ} {φ w : ℂ → ℝ}
    (hφ : IsRegularWeight φ w Cd K) {Λ : Set ℂ} (hsep : IsRhoSeparated (densityMeasure w) Λ)
    (hΛ : criticalDensity < lowerDensity (densityMeasure w) Λ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsSampling φ (densityMeasure w) p Λ := by
  obtain ⟨ε, hε, h⟩ := lemma29 hφ fun _ _ _ hL _ hf hfΛ ↦
    eq_zero_of_lowerDensity_gt (hL.isRegularWeight hφ).doublingWeight
      (hL.isRegularWeight hφ).continuous (lemma26b hφ hsep hL hΛ) hf hfΛ
  exact theorem36c hφ.doublingWeight hε hsep h hp

/-- **Sufficiency for sampling** (paper, §5, p. 903), doubling weights: a `ρ`-separated `Λ` with
`D⁻_{Δφ}(Λ) > 1/2π` is in `Samp F^p_φ` for every `p ∈ [1, ∞]`. -/
theorem sampling_of_lowerDensity_gt {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) (hΛ : criticalDensity < lowerDensity μ Λ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : IsSampling φ μ p Λ := by
  obtain ⟨ψ, w, Cd', K, C, hreg, hC, hψφ, hρ, hD⟩ := exists_isRegularWeight_comparable hφ
  have hsep' := (isRhoSeparated_iff_of_comparable hρ hC Λ).1 hsep
  have hΛ' : criticalDensity < lowerDensity (densityMeasure w) Λ := by
    rw [(hD Λ).2]; exact hΛ
  have hφm : Measurable φ := (continuousOn_univ.1 hφ.weight.continuousOn).measurable
  have hψm : Measurable ψ :=
    (continuousOn_univ.1 hreg.doublingWeight.weight.continuousOn).measurable
  exact (isSampling_iff_of_comparable hC (fun z ↦ by rw [abs_sub_comm]; exact hψφ z) hρ hφm hψm
    p Λ).2 (sampling_of_lowerDensity_gt_regular hreg hsep' hΛ' hp)

end MMO
