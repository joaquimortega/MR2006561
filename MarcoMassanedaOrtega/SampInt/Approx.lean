/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.SampInt.Limits
import MarcoMassanedaOrtega.SampInt.Cutoff
import MarcoMassanedaOrtega.SampInt.Lemma27b

/-!
# M13, transfer from a weak limit to its approximants (the construction of Proposition 28(a))

Blueprint: `blueprint/M13_SampInt.md`, §4.10.

A function `f ∈ F^p_{φ'}` of the limit space is cut off smoothly at `|z| ≈ R₁`, and the
`∂̄`-error is corrected with Theorem C in `L^p(σ_i)` (M10 `theoremC_sigma_uniform`) for the
approximating weights `φ_i`.  The outer radius is `R₂ = 2R₁` (instead of `R₁²`): the sublinear
growth `ρ'(z) ≲ |z|^β`, `β < 1` (M02 `remark1_five`), makes `|∂̄X| ρ ≲ R₁^{β-1}` small.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

namespace SampIntAux

/-! ## Minkowski's inequality for `seqNorm` -/

/-- Minkowski's inequality for `ℝ≥0∞`-valued series. -/
theorem tsum_rpow_add_le {α : Type*} (f g : α → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    (∑' i, (f i + g i) ^ p) ^ (1 / p) ≤
      (∑' i, f i ^ p) ^ (1 / p) + (∑' i, g i ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  set A := (∑' i, f i ^ p) ^ (1 / p) + (∑' i, g i ^ p) ^ (1 / p)
  have h : ∑' i, (f i + g i) ^ p ≤ A ^ p := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have h1 := ENNReal.Lp_add_le s f g hp
    have h2 : (∑ i ∈ s, f i ^ p) ^ (1 / p) ≤ (∑' i, f i ^ p) ^ (1 / p) := by
      gcongr; exact sum_le_tsum s
    have h3 : (∑ i ∈ s, g i ^ p) ^ (1 / p) ≤ (∑' i, g i ^ p) ^ (1 / p) := by
      gcongr; exact sum_le_tsum s
    calc ∑ i ∈ s, (f i + g i) ^ p = ((∑ i ∈ s, (f i + g i) ^ p) ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ A ^ p := by gcongr; exact h1.trans (add_le_add h2 h3)
  calc (∑' i, (f i + g i) ^ p) ^ (1 / p) ≤ (A ^ p) ^ (1 / p) := by gcongr
    _ = A := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- The triangle inequality for `seqNorm` (`p ≥ 1`), in a pointwise form. -/
theorem seqNorm_le_add {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {S : Set ℂ} {x v w : ℂ → ℂ}
    (h : ∀ a ∈ S, ‖x a‖ ≤ ‖v a‖ + ‖w a‖) :
    seqNorm φ p S x ≤ seqNorm φ p S v + seqNorm φ p S w := by
  have hpt : ∀ a ∈ S, ENNReal.ofReal (‖x a‖ * Real.exp (-φ a)) ≤
      ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) + ENNReal.ofReal (‖w a‖ * Real.exp (-φ a)) :=
    fun a ha ↦ by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := h a ha
      have he := Real.exp_pos (-φ a)
      nlinarith
  unfold seqNorm
  split_ifs with htop
  · refine iSup₂_le fun a ha ↦ (hpt a ha).trans ?_
    gcongr
    · exact le_iSup₂ (f := fun a (_ : a ∈ S) ↦ ENNReal.ofReal (‖v a‖ * Real.exp (-φ a))) a ha
    · exact le_iSup₂ (f := fun a (_ : a ∈ S) ↦ ENNReal.ofReal (‖w a‖ * Real.exp (-φ a))) a ha
  · have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
    refine le_trans ?_ (tsum_rpow_add_le _ _ hq1)
    gcongr with a
    exact hpt a a.property

/-! ## Comparison of local norms for close weights -/

/-- Elementary comparison of squares of close positive numbers. -/
theorem sq_le_of_abs_sub_le {r s c θ : ℝ} (hc : 0 < c) (hcr : c ≤ r) (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / 2) (h : |s - r| ≤ c * θ / 4) :
    r ^ 2 ≤ (1 + θ) * s ^ 2 ∧ s ^ 2 ≤ (1 + θ) * r ^ 2 := by
  have h1 := neg_abs_le (s - r)
  have h2 := le_abs_self (s - r)
  have hcθ : c * θ ≤ r * θ := by nlinarith
  have hs1 : r * (1 - θ / 4) ≤ s := by nlinarith
  have hs2 : s ≤ r * (1 + θ / 4) := by nlinarith
  have hs0 : 0 ≤ r * (1 - θ / 4) := by nlinarith
  constructor
  · have e1 : (r * (1 - θ / 4)) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hs0 hs1 2
    have e2 : r ^ 2 ≤ (1 + θ) * (r * (1 - θ / 4)) ^ 2 := by
      have : 1 ≤ (1 + θ) * (1 - θ / 4) ^ 2 := by
        nlinarith [mul_nonneg hθ (show 0 ≤ 1 / 2 - 7 * θ / 16 by linarith), pow_nonneg hθ 3]
      nlinarith [sq_nonneg r]
    nlinarith
  · have e1 : s ^ 2 ≤ (r * (1 + θ / 4)) ^ 2 := pow_le_pow_left₀ (by linarith) hs2 2
    have e2 : (r * (1 + θ / 4)) ^ 2 ≤ (1 + θ) * r ^ 2 := by
      have : (1 + θ / 4) ^ 2 ≤ 1 + θ := by nlinarith
      nlinarith [sq_nonneg r]
    linarith

/-- On a compact set, eventually the weights and the radii are close. -/
theorem eventually_close {ι : Type*} {l : Filter ι} {φs : ι → ℂ → ℝ} {φ' : ℂ → ℝ}
    (hφ : TendstoLocallyUniformly φs φ' l) {ρs : ι → ℂ → ℝ} {ρ' : ℂ → ℝ}
    (hρ : TendstoLocallyUniformly ρs ρ' l) (hρ'c : Continuous ρ') (hρ'pos : ∀ z, 0 < ρ' z)
    {K : Set ℂ} (hK : IsCompact K) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2) :
    ∀ᶠ i in l, ∀ z ∈ K, |φs i z - φ' z| ≤ θ ∧
      (ρs i z ^ 2)⁻¹ ≤ (1 + θ) * (ρ' z ^ 2)⁻¹ ∧ (ρ' z ^ 2)⁻¹ ≤ (1 + θ) * (ρs i z ^ 2)⁻¹ ∧
      ρs i z ≤ ρ' z + 1 ∧ 0 < ρs i z := by
  obtain ⟨c, hc, hcK, -⟩ := exists_pos_eventually_le hρ hρ'c hρ'pos hK
  have hφK := (tendstoLocallyUniformly_iff_forall_isCompact.1 hφ) K hK
  have hρK := (tendstoLocallyUniformly_iff_forall_isCompact.1 hρ) K hK
  rw [Metric.tendstoUniformlyOn_iff] at hφK hρK
  filter_upwards [hφK θ hθ, hρK (min (c * θ / 4) 1) (by positivity)] with i hi1 hi2 z hz
  have h1 := hi1 z hz
  have h2 := hi2 z hz
  rw [Real.dist_eq, abs_sub_comm] at h1 h2
  have h2' : |ρs i z - ρ' z| ≤ c * θ / 4 := h2.le.trans (min_le_left _ _)
  have h2'' : |ρs i z - ρ' z| ≤ 1 := h2.le.trans (min_le_right _ _)
  obtain ⟨e1, e2⟩ := sq_le_of_abs_sub_le hc (hcK z hz) hθ.le hθ1 h2'
  have hr := hcK z hz
  have hs : 0 < ρs i z := by
    have := neg_abs_le (ρs i z - ρ' z)
    nlinarith
  have hr0 : 0 < ρ' z := by linarith
  refine ⟨h1.le, ?_, ?_, by linarith [le_abs_self (ρs i z - ρ' z)], hs⟩
  · rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- **Comparison of local norms** for two weights which are close on `S`. -/
theorem eLpNorm_compare {φ₁ φ₂ : ℂ → ℝ} {μ₁ μ₂ : Measure ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u₁ u₂ : ℂ → ℂ} (hu₁ : Continuous u₁) (hφ₁ : Continuous φ₁) {S : Set ℂ} (hS : MeasurableSet S)
        {a b : ℝ} (hb : 1 ≤ b)
    (hu : ∀ z ∈ S, ‖u₁ z‖ * Real.exp (-φ₁ z) ≤ a * (‖u₂ z‖ * Real.exp (-φ₂ z)))
    (hρ : ∀ z ∈ S, (massRadius μ₁ z ^ 2)⁻¹ ≤ b * (massRadius μ₂ z ^ 2)⁻¹) :
    eLpNorm (fun z ↦ u₁ z * (Real.exp (-φ₁ z) : ℂ)) p ((sigmaMeasure μ₁).restrict S) ≤
      ENNReal.ofReal (a * b) *
        eLpNorm (fun z ↦ u₂ z * (Real.exp (-φ₂ z) : ℂ)) p ((sigmaMeasure μ₂).restrict S) := by
  have hmeas : (sigmaMeasure μ₁).restrict S ≤ ENNReal.ofReal b • (sigmaMeasure μ₂).restrict S := by
    rw [sigmaMeasure, sigmaMeasure, restrict_withDensity hS, restrict_withDensity hS,
      ← withDensity_smul _ (measurable_sigmaDensity μ₂)]
    refine withDensity_mono ((ae_restrict_iff' hS).2 (Eventually.of_forall fun z hz ↦ ?_))
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (hρ z hz)
  have hb0 : ENNReal.ofReal b ≠ 0 := by simp; linarith
  have h1 : eLpNorm (fun z ↦ u₁ z * (Real.exp (-φ₁ z) : ℂ)) p ((sigmaMeasure μ₁).restrict S) ≤
      ENNReal.ofReal b * eLpNorm (fun z ↦ u₁ z * (Real.exp (-φ₁ z) : ℂ)) p
        ((sigmaMeasure μ₂).restrict S) := by
    refine (eLpNorm_mono_measure _ hmeas).trans ?_
    rw [eLpNorm_smul_measure_of_ne_zero hb0, smul_eq_mul]
    gcongr
    calc ENNReal.ofReal b ^ (1 / p).toReal ≤ ENNReal.ofReal b ^ (1 : ℝ) := by
          refine ENNReal.rpow_le_rpow_of_exponent_le (by simpa using hb) ?_
          have : 1 / p ≤ 1 := by
            rw [one_div]; exact ENNReal.inv_le_one.2 hp
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top this
      _ = ENNReal.ofReal b := ENNReal.rpow_one _
  have hm2 : AEStronglyMeasurable (fun z ↦ u₁ z * (Real.exp (-φ₁ z) : ℂ))
      ((sigmaMeasure μ₂).restrict S) :=
    (hu₁.mul (continuous_ofReal.comp (Real.continuous_exp.comp hφ₁.neg))).aestronglyMeasurable
  have h2 : eLpNorm (fun z ↦ u₁ z * (Real.exp (-φ₁ z) : ℂ)) p ((sigmaMeasure μ₂).restrict S) ≤
      ENNReal.ofReal a * eLpNorm (fun z ↦ u₂ z * (Real.exp (-φ₂ z) : ℂ)) p
        ((sigmaMeasure μ₂).restrict S) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm2
      ((ae_restrict_iff' hS).2 (Eventually.of_forall fun z hz ↦ ?_)) p
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hu z hz
  calc _ ≤ ENNReal.ofReal b * eLpNorm (fun z ↦ u₁ z * (Real.exp (-φ₁ z) : ℂ)) p
        ((sigmaMeasure μ₂).restrict S) := h1
    _ ≤ ENNReal.ofReal b * (ENNReal.ofReal a * eLpNorm (fun z ↦ u₂ z * (Real.exp (-φ₂ z) : ℂ)) p
        ((sigmaMeasure μ₂).restrict S)) := by gcongr
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith), mul_comm b a]

/-! ## Growth of `ρ` and tails -/

/-- Sublinear growth of `ρ` (M02 `remark1_five`): `ρ ≤ B R^β` on `D̄(0, R)`, `β < 1`. -/
theorem exists_massRadius_le_rpow {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) :
    ∃ B β : ℝ, 0 < B ∧ 0 < β ∧ β < 1 ∧ ∀ R : ℝ, 1 ≤ R → ∀ z : ℂ, ‖z‖ ≤ R →
      massRadius μ z ≤ B * R ^ β := by
  obtain ⟨C₀, η, β, hC₀, -, hβ, hβ1, h⟩ := remark1_five hμ
  refine ⟨max C₀ (massRadius μ 0 + 1), β, by positivity, hβ, hβ1, fun R hR z hz ↦ ?_⟩
  have hRβ : 1 ≤ R ^ β := Real.one_le_rpow hR hβ.le
  rcases le_or_gt ‖z‖ 1 with hz1 | hz1
  · have := massRadius_le_add_dist μ z 0
    rw [dist_zero_right] at this
    calc massRadius μ z ≤ massRadius μ 0 + 1 := by linarith
      _ ≤ max C₀ (massRadius μ 0 + 1) := le_max_right _ _
      _ ≤ max C₀ (massRadius μ 0 + 1) * R ^ β := le_mul_of_one_le_right (by positivity) hRβ
  · calc massRadius μ z ≤ C₀ * ‖z‖ ^ β := (h z hz1).2
      _ ≤ max C₀ (massRadius μ 0 + 1) * R ^ β := by
          gcongr
          exact le_max_left _ _

/-- Tails of a function of `F^p`, `p < ∞`, are small. -/
theorem exists_tail_le {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞)
    {f : ℂ → ℂ} (hf : fockNorm φ μ p f < ∞)
    (hm : AEStronglyMeasurable (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) (sigmaMeasure μ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ r' : ℝ, r ≤ r' →
      eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p
        ((sigmaMeasure μ).restrict (closedBall 0 r')ᶜ) ≤ ENNReal.ofReal ε := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  set g : ℂ → ℝ≥0∞ := fun z ↦ ‖f z * (Real.exp (-φ z) : ℂ)‖ₑ ^ p.toReal with hg
  set ν := (sigmaMeasure μ).withDensity g with hν
  have hfin : ∫⁻ z, g z ∂(sigmaMeasure μ) < ∞ := by
    rw [fockNorm_of_ne_top hpt] at hf
    rw [← eLpNorm_rpow_toReal hp0 hpt hm]
    exact ENNReal.rpow_lt_top_of_nonneg hq.le hf.ne
  have hνfin : ν univ ≠ ∞ := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hfin.ne
  set s : ℕ → Set ℂ := fun n ↦ (closedBall (0 : ℂ) n)ᶜ
  have hanti : Antitone s := fun m n hmn ↦
    compl_subset_compl.2 (closedBall_subset_closedBall (by exact_mod_cast hmn))
  have hinter : ⋂ n, s n = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
    exact (mem_iInter.1 hz n) (by rw [mem_closedBall, dist_zero_right]; exact hn)
  have htend := tendsto_measure_iInter_atTop (μ := ν)
    (fun n ↦ (isClosed_closedBall.isOpen_compl).measurableSet.nullMeasurableSet) hanti
    ⟨0, ne_top_of_le_ne_top hνfin (measure_mono (subset_univ _))⟩
  rw [hinter, measure_empty] at htend
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ε ^ p.toReal :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hε) ENNReal.ofReal_ne_top
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hpos)).exists_forall_of_atTop
  refine ⟨N + 1, by positivity, fun r' hr' ↦ ?_⟩
  have hsub : (closedBall (0 : ℂ) r')ᶜ ⊆ s N :=
    compl_subset_compl.2 (closedBall_subset_closedBall (by linarith))
  have hmeas : MeasurableSet (closedBall (0 : ℂ) r')ᶜ :=
      isClosed_closedBall.isOpen_compl.measurableSet
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm.restrict]
  calc (∫⁻ z in (closedBall 0 r')ᶜ, ‖f z * (Real.exp (-φ z) : ℂ)‖ₑ ^ p.toReal ∂(sigmaMeasure μ)) ^
        (1 / p.toReal) = ν (closedBall 0 r')ᶜ ^ (1 / p.toReal) := by
        rw [hν, withDensity_apply _ hmeas]
    _ ≤ (ENNReal.ofReal ε ^ p.toReal) ^ (1 / p.toReal) := by
        gcongr
        exact (measure_mono hsub).trans (hN N le_rfl).le
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-! ## The `∂̄`-correction for one weight -/

/-- `dbar` of a real function vanishing near `z` vanishes at `z`. -/
theorem dbar_eq_zero_of_eventuallyEq {X : ℂ → ℝ} {z : ℂ} (h : X =ᶠ[𝓝 z] fun _ ↦ 0) :
    dbar (fun ζ ↦ (X ζ : ℂ)) z = 0 := by
  have h' : (fun ζ ↦ (X ζ : ℂ)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := h.mono fun ζ hζ ↦ by simp [hζ]
  simp [dbar, h'.fderiv_eq]

/-- **The correction** (blueprint §4.10, steps 2–3) for one doubling weight: Theorem C in
`L^p(σ)` applied to `f ∂̄X` gives an entire `G` with `fX - G` continuous, holomorphic where `X`
is locally constant, and small in `L^p(σ)`. -/
theorem exists_correction (Cd : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (ψ : ℂ → ℝ) (ν : Measure ℂ), IsDoublingWeight ψ ν → IsDoublingWith ν Cd →
      ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ X : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) X →
        ∀ R₁ R₂ : ℝ, (∀ z, ‖z‖ ≤ R₁ → X z = 1) → (∀ z, R₂ ≤ ‖z‖ → X z = 0) →
        ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ Continuous (fun z ↦ f z * X z - G z) ∧
          DifferentiableOn ℂ (fun z ↦ f z * X z - G z) {z | ‖z‖ < R₁ ∨ R₂ < ‖z‖} ∧
          ∀ p : ℝ≥0∞, 1 ≤ p →
            eLpNorm (fun z ↦ (f z * X z - G z) * (Real.exp (-ψ z) : ℂ)) p (sigmaMeasure ν) ≤
              C * eLpNorm (fun z ↦ (f z * dbar (fun ζ ↦ (X ζ : ℂ)) z) *
                ((Real.exp (-ψ z) * massRadius ν z : ℝ) : ℂ)) p (sigmaMeasure ν) := by
  obtain ⟨C, hC⟩ := theoremC_sigma_uniform Cd
  refine ⟨C, fun ψ ν hψ hd f hf X hX R₁ R₂ h1 h0 ↦ ?_⟩
  have hψc := continuous_of_isDoublingWeight hψ
  have hμ := hψ.isDoublingMeasure hd
  have hX1 : ContDiff ℝ 1 (fun ζ ↦ (X ζ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hX.of_le (by exact_mod_cast le_top))
  have hdbarc : Continuous (dbar (fun ζ ↦ (X ζ : ℂ))) := by
    have := OC.continuousOn_dbar isOpen_univ hX1.contDiffOn
    exact continuousOn_univ.1 this
  set h : ℂ → ℂ := fun z ↦ f z * dbar (fun ζ ↦ (X ζ : ℂ)) z with hh
  have hhc : Continuous h := hf.continuous.mul hdbarc
  have hh0 : ∀ z, R₂ < ‖z‖ → h z = 0 := by
    intro z hz
    have hev : X =ᶠ[𝓝 z] fun _ ↦ 0 := by
      have : {w : ℂ | R₂ < ‖w‖} ∈ 𝓝 z := (isOpen_lt continuous_const continuous_norm).mem_nhds hz
      exact Filter.eventually_of_mem this fun w hw ↦ h0 w (le_of_lt hw)
    simp [hh, dbar_eq_zero_of_eventuallyEq hev]
  set H : ℂ → ℂ := fun z ↦ h z * ((Real.exp (-ψ z) * massRadius ν z : ℝ) : ℂ) with hH
  have hHc : Continuous H := hhc.mul (continuous_ofReal.comp
    ((Real.continuous_exp.comp hψc.neg).mul hμ.continuous_massRadius))
  have hHsupp : HasCompactSupport H := by
    refine HasCompactSupport.intro (isCompact_closedBall 0 R₂) fun z hz ↦ ?_
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    simp [hH, hh0 z hz]
  obtain ⟨M, hM⟩ := hHc.bounded_above_of_compact_support hHsupp
  have hadm : ∃ p : ℝ≥0∞, 1 ≤ p ∧
      eLpNorm (fun z ↦ h z * (Real.exp (-ψ z) * massRadius ν z : ℝ)) p (sigmaMeasure ν) < ∞ := by
    refine ⟨∞, le_top, ?_⟩
    refine (eLpNorm_le_of_ae_bound hHc.aestronglyMeasurable (Eventually.of_forall hM)).trans_lt ?_
    simp
  obtain ⟨u, hu, hest⟩ := hC ψ ν hψ hd h hhc.aestronglyMeasurable hadm
  have hfX : IsWeakDbarSol univ (fun z ↦ f z * (X z : ℂ)) h := isWeakDbarSol_mul_smooth_aux hf hX
  have hdiff : OC.IsWeakDbarSol univ ((fun z ↦ f z * (X z : ℂ)) - u) 0 := by
    have := OC.IsWeakDbarSol.sub hfX hu
    exact OC.IsWeakDbarSol.congr isOpen_univ this fun z _ ↦ by simp
  obtain ⟨G, hG, hae⟩ := hdiff.exists_holomorphic isOpen_univ
  have hGd : Differentiable ℂ G := differentiableOn_univ.1 hG
  have hcont : Continuous (fun z ↦ f z * X z - G z) :=
    (hf.continuous.mul (continuous_ofReal.comp hX.continuous)).sub hGd.continuous
  refine ⟨G, hGd, hcont, ?_, fun p hp ↦ ?_⟩
  · intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases hz with hz | hz
    · have hev : (fun z ↦ f z * X z - G z) =ᶠ[𝓝 z] fun z ↦ f z - G z := by
        have : {w : ℂ | ‖w‖ < R₁} ∈ 𝓝 z := (isOpen_lt continuous_norm continuous_const).mem_nhds hz
        exact Filter.eventually_of_mem this fun w hw ↦ by simp [h1 w (le_of_lt hw)]
      exact ((hf z).sub (hGd z)).congr_of_eventuallyEq hev
    · have hev : (fun z ↦ f z * X z - G z) =ᶠ[𝓝 z] fun z ↦ -G z := by
        have : {w : ℂ | R₂ < ‖w‖} ∈ 𝓝 z := (isOpen_lt continuous_const continuous_norm).mem_nhds hz
        exact Filter.eventually_of_mem this fun w hw ↦ by simp [h0 w (le_of_lt hw)]
      exact (hGd z).neg.congr_of_eventuallyEq hev
  · have hae' : (fun z ↦ (f z * X z - G z) * (Real.exp (-ψ z) : ℂ)) =ᵐ[sigmaMeasure ν]
        fun z ↦ u z * ((Real.exp (-ψ z) : ℝ) : ℂ) := by
      have h1' : ∀ᵐ z ∂volume, f z * X z - G z = u z := by
        rw [Measure.restrict_univ] at hae
        filter_upwards [hae] with z hz
        have : f z * (X z : ℂ) - u z = G z := hz
        linear_combination this
      exact (withDensity_absolutelyContinuous _ _).ae_le (h1'.mono fun z hz ↦ by
        dsimp only
        rw [hz])
    rw [eLpNorm_congr_ae hae']
    exact hest p hp

/-! ## Two facts on norms -/

/-- For a doubling weight and a continuous `g`, `fockNorm` is an `eLpNorm` (also for `p = ∞`). -/
theorem fockNorm_eq_eLpNorm_of_continuous {ψ : ℂ → ℝ} {ν : Measure ℂ}
    (hψ : IsDoublingWeight ψ ν) {g : ℂ → ℂ} (hg : Continuous g) (p : ℝ≥0∞) :
    fockNorm ψ ν p g = eLpNorm (fun z ↦ g z * (Real.exp (-ψ z) : ℂ)) p (sigmaMeasure ν) := by
  rcases eq_or_ne p ∞ with rfl | hpt
  · exact fockNorm_top_eq_eLpNorm hψ hg
  · exact fockNorm_of_ne_top hpt

/-- Splitting an `L^p` norm over a set and its complement (`p ≥ 1`). -/
theorem eLpNorm_le_restrict_add_compl {g : ℂ → ℂ} {ν : Measure ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {B : Set ℂ} (hB : MeasurableSet B) :
    eLpNorm g p ν ≤ eLpNorm g p (ν.restrict B) + eLpNorm g p (ν.restrict Bᶜ) := by
  have h : g = B.indicator g + Bᶜ.indicator g := (indicator_self_add_compl B g).symm
  calc eLpNorm g p ν = eLpNorm (B.indicator g + Bᶜ.indicator g) p ν := by rw [← h]
    _ ≤ eLpNorm (B.indicator g) p ν + eLpNorm (Bᶜ.indicator g) p ν := eLpNorm_add_le hp
    _ = _ := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hB.nullMeasurableSet,
          eLpNorm_indicator_eq_eLpNorm_restrict hB.compl.nullMeasurableSet]

end SampIntAux

end MMO
