/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.SampInt

/-!
# M13, part 2a — Theorem 31 (no sequence is sampling and interpolating)

Split off from `MarcoMassanedaOrtega/NoSampInt.lean` to keep files short; see the docstring there.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Auxiliary lemmas -/

/-- Factoring out the zero at `z` of an entire function that does not vanish identically:
`f(ζ) = (ζ - z)^k q(ζ)` with `q` entire and `q(z) ≠ 0`. -/
theorem NSI.exists_eq_pow_mul_of_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w : ℂ}
    (hw : f w ≠ 0) (z : ℂ) :
    ∃ (k : ℕ) (q : ℂ → ℂ), Differentiable ℂ q ∧ q z ≠ 0 ∧ ∀ ζ, f ζ = (ζ - z) ^ k * q ζ := by
  classical
  have han : AnalyticOnNhd ℂ f univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hnz : ¬ ∀ᶠ ζ in 𝓝 z, f ζ = 0 := by
    intro h
    exact hw (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ z) h (mem_univ w))
  obtain ⟨k, q₀, hq₀, hq₀z, hfq⟩ :=
    ((han z (mem_univ z)).exists_eventuallyEq_pow_smul_ne_zero_iff).2 hnz
  set q : ℂ → ℂ := fun ζ ↦ if ζ = z then q₀ z else f ζ / (ζ - z) ^ k with hq_def
  have hfeq : ∀ ζ, f ζ = (ζ - z) ^ k * q ζ := by
    intro ζ
    by_cases hζ : ζ = z
    · subst hζ
      simpa [q, smul_eq_mul] using hfq.self_of_nhds
    · simp only [q, hζ, ↓reduceIte]
      rw [mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 hζ))]
  have hqeq : q =ᶠ[𝓝 z] q₀ := by
    filter_upwards [hfq] with ζ hζ
    by_cases h : ζ = z
    · subst h
      simp [q]
    · simp only [q, h, ↓reduceIte]
      rw [hζ, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.2 h))]
  refine ⟨k, q, fun ζ ↦ ?_, by simpa [q] using hq₀z, hfeq⟩
  by_cases hζ : ζ = z
  · subst hζ
    exact hq₀.differentiableAt.congr_of_eventuallyEq hqeq
  · have : q =ᶠ[𝓝 ζ] fun y ↦ f y / (y - z) ^ k := by
      filter_upwards [eventually_ne_nhds hζ] with y hy
      simp only [q, hy, ↓reduceIte]
    exact ((hf ζ).div ((differentiableAt_id.sub_const z).pow k)
      (pow_ne_zero _ (sub_ne_zero.2 hζ))).congr_of_eventuallyEq this

/-- The quotient `q = f/(ζ - z)^k` of a function `f ∈ F^p_φ` is in `F^p_φ`. -/
theorem NSI.memFock_of_eq_pow_mul {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞}
    (hφ : IsDoublingWeight φ μ) {f q : ℂ → ℂ} (hf : MemFock φ μ p f) (hq : Differentiable ℂ q)
    {z : ℂ} {k : ℕ} (hfq : ∀ ζ, f ζ = (ζ - z) ^ k * q ζ) : MemFock φ μ p q := by
  refine hf.of_norm_le hφ hq (R := ‖z‖ + 1) (C := 1) fun ζ hζ ↦ ?_
  have h1 : 1 ≤ ‖ζ - z‖ := by
    have := norm_sub_norm_le ζ z
    linarith
  rw [hfq ζ, norm_mul, norm_pow, one_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h1)

/-- `‖v|Λ‖ ≤ ‖v|S‖` when `v` vanishes on `Λ ∖ S`. -/
theorem NSI.seqNorm_le_of_eq_zero {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ S : Set ℂ}
    {v : ℂ → ℂ} (hv : ∀ a ∈ Λ, a ∉ S → v a = 0) : seqNorm φ p Λ v ≤ seqNorm φ p S v := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  calc seqNorm φ p Λ v ≤ seqNorm φ p (S ∪ Λ \ S) v :=
        seqNorm_mono (fun a ha ↦ by
          by_cases h : a ∈ S
          · exact Or.inl h
          · exact Or.inr ⟨ha, h⟩) v
    _ ≤ seqNorm φ p S v + seqNorm φ p (Λ \ S) v := seqNorm_union_le hp _ _ v
    _ = seqNorm φ p S v := by
        rw [(seqNorm_eq_zero_iff (Λ := Λ \ S) hp0).2 fun a ha ↦ hv a ha.1 ha.2, add_zero]

/-- The `ℓ^p_φ` norm on a singleton. -/
theorem NSI.seqNorm_singleton {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0) (a : ℂ) (v : ℂ → ℂ) :
    seqNorm φ p {a} v = ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) := by
  rw [seqNorm]
  split_ifs with hpt
  · exact iSup_singleton
  · have hq : p.toReal ≠ 0 := (ENNReal.toReal_pos hp hpt).ne'
    rw [tsum_singleton (f := fun a ↦ ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ^ p.toReal),
      one_div, ENNReal.rpow_rpow_inv hq]

/-- Summing local bounds over the disjoint discs `D^{δ/2}(a)`, `a` in a `δ`-separated set. -/
private theorem NSI.seqNorm_le_of_local {φ : ℂ → ℝ} {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ) {S : Set ℂ}
    (hS : IsRhoSeparatedWith μ δ S) {u G : ℂ → ℂ} (hG : Continuous G) {C : ℝ≥0∞}
    (hloc : ∀ a ∈ S, ENNReal.ofReal (‖u a‖ * Real.exp (-φ a)) ≤
      C * eLpNorm G p ((sigmaMeasure μ).restrict (rhoBall μ a (δ / 2)))) :
    seqNorm φ p S u ≤ C * eLpNorm G p (sigmaMeasure μ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [seqNorm]
  split_ifs with hpt
  · refine iSup₂_le fun a ha ↦ (hloc a ha).trans ?_
    gcongr
    exact Measure.restrict_le_self
  · have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
    have hN : ∀ ν : Measure ℂ, eLpNorm G p ν ^ p.toReal = ∫⁻ ζ, ‖G ζ‖ₑ ^ p.toReal ∂ν := by
      intro ν
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hG.aestronglyMeasurable,
        ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]
    calc (∑' a : S, ENNReal.ofReal (‖u a‖ * Real.exp (-φ a)) ^ p.toReal) ^ (1 / p.toReal)
        ≤ (∑' a : S, (C * eLpNorm G p ((sigmaMeasure μ).restrict
            (rhoBall μ a (δ / 2)))) ^ p.toReal) ^ (1 / p.toReal) := by
          gcongr with a
          exact hloc a a.2
      _ = (C ^ p.toReal * ∑' a : S, ∫⁻ ζ in rhoBall μ a (δ / 2), ‖G ζ‖ₑ ^ p.toReal
            ∂(sigmaMeasure μ)) ^ (1 / p.toReal) := by
          rw [← ENNReal.tsum_mul_left]
          congr 1
          refine tsum_congr fun a ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, hN]
      _ ≤ (C ^ p.toReal * ∫⁻ ζ, ‖G ζ‖ₑ ^ p.toReal ∂(sigmaMeasure μ)) ^ (1 / p.toReal) := by
          gcongr
          have := hS.tsum_setLIntegral_le hμ hδ (T := univ) (fun _ _ ↦ subset_univ _)
            (sigmaMeasure μ) (fun ζ ↦ ‖G ζ‖ₑ ^ p.toReal)
          rwa [setLIntegral_univ] at this
      _ = C * eLpNorm G p (sigmaMeasure μ) := by
          rw [← hN, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one, ENNReal.rpow_one]

/-! ## Theorem 31 -/

/-- The auxiliary function `F_E` of the key estimate (15) belongs to `F^p_φ`. -/
private theorem NSI.memFock_FE {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞}
    (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ} (hgm : MemFock φ μ p g) {F : Finset ℂ} (b : ℂ)
    (hFg : ∀ a ∈ F, g a = 0) (c : ℂ → ℂ)
    (hFE : Differentiable ℂ fun ζ ↦ (ζ - b) * ∑ a ∈ F, c a * dslope g a ζ) :
    MemFock φ μ p (fun ζ ↦ (ζ - b) * ∑ a ∈ F, c a * dslope g a ζ) := by
  set h : ℂ → ℂ := fun ζ ↦ ∑ a ∈ F, c a * dslope g a ζ
  set FE : ℂ → ℂ := fun ζ ↦ (ζ - b) * h ζ
  set R : ℝ := 1 + 2 * (‖b‖ + ∑ a ∈ F, ‖a‖)
  refine hgm.of_norm_le hφ hFE (R := R) (C := 3 * ∑ a ∈ F, ‖c a‖) fun ζ hζ ↦ ?_
  have hterm : ∀ a ∈ F, ‖(ζ - b) * dslope g a ζ‖ ≤ 3 * ‖g ζ‖ := by
    intro a ha
    have haR : ‖a‖ ≤ ∑ a ∈ F, ‖a‖ := Finset.single_le_sum (fun a _ ↦ norm_nonneg a) ha
    have hb0 := norm_nonneg b
    have ha0 := norm_nonneg a
    have hζ0 := norm_nonneg ζ
    have hζa : ‖ζ‖ / 2 ≤ ‖ζ - a‖ := by
      have := norm_sub_norm_le ζ a
      linarith
    have hζb : ‖ζ - b‖ ≤ 3 * ‖ζ - a‖ := by
      have := norm_sub_le ζ b
      linarith
    have hne : ζ ≠ a := by
      rintro rfl
      linarith
    have hpos : 0 < ‖ζ - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    rw [dslope_of_ne _ hne, slope_def_field, hFg a ha, sub_zero, norm_mul, norm_div,
      mul_div_assoc', div_le_iff₀ hpos]
    have := mul_le_mul_of_nonneg_right hζb (norm_nonneg (g ζ))
    linarith
  calc ‖FE ζ‖ = ‖∑ a ∈ F, c a * ((ζ - b) * dslope g a ζ)‖ := by
        simp only [FE, h, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ ≤ ∑ a ∈ F, ‖c a‖ * (3 * ‖g ζ‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
        rw [norm_mul]
        gcongr
        exact hterm a ha
    _ = 3 * (∑ a ∈ F, ‖c a‖) * ‖g ζ‖ := by
        rw [← Finset.sum_mul]
        ring

/-- The derivative of `(ζ - b) h(ζ)` at `b` is `h(b)`. -/
private theorem NSI.deriv_mul_sub_self {h : ℂ → ℂ} {b : ℂ} (hh : DifferentiableAt ℂ h b) :
    deriv (fun ζ ↦ (ζ - b) * h ζ) b = h b := by
  have h1 := ((hasDerivAt_id b).sub_const b).mul hh.hasDerivAt
  have h2 : HasDerivAt (fun ζ ↦ (ζ - b) * h ζ) (h b) b := by
    convert h1 using 1
    · rfl
    · simp
  exact h2.deriv

/-- The value at `b` of the auxiliary sum of divided slopes in the key estimate (15). -/
private theorem NSI.sum_dslope_at {μ : Measure ℂ} {g : ℂ → ℂ} {F : Finset ℂ} {b : ℂ}
    (hgb : g b = 1) (hFg : ∀ a ∈ F, g a = 0) (hFb : ∀ a ∈ F, a ≠ b) :
    (∑ a ∈ F, (massRadius μ a : ℂ) / (starRingEnd ℂ) (b - a) * dslope g a b) =
      ((∑ a ∈ F, massRadius μ a / ‖a - b‖ ^ 2 : ℝ) : ℂ) := by
  set c : ℂ → ℂ := fun a ↦ (massRadius μ a : ℂ) / (starRingEnd ℂ) (b - a) with hc
  have hcb : ∀ a ∈ F, c a * dslope g a b = ((massRadius μ a / ‖a - b‖ ^ 2 : ℝ) : ℂ) := by
    intro a ha
    have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm (hFb a ha))
    have hconj : (starRingEnd ℂ) (b - a) ≠ 0 := (map_ne_zero _).2 hba
    rw [dslope_of_ne _ (Ne.symm (hFb a ha)), slope_def_field, hgb, hFg a ha, sub_zero, hc]
    rw [← norm_neg (a - b), neg_sub]
    push_cast
    rw [← Complex.conj_mul' (b - a)]
    field_simp
  rw [Finset.sum_congr rfl hcb]
  push_cast
  rfl

/-- A product of `ENNReal.ofReal`s and `ℝ≥0`-constants as a single `ENNReal.ofReal`. -/
private theorem NSI.ofReal_mul_chain {C1 C2 E : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2) (Cs M : ℝ≥0) :
    ENNReal.ofReal C1 * (Cs * (ENNReal.ofReal C2 * (M * ENNReal.ofReal E))) =
      ENNReal.ofReal (C1 * Cs * C2 * M * E) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  ring

/-- Pulling `ρ(b)` out of the sum in the key estimate (15). -/
private theorem NSI.sum_mul_massRadius_div_sq {μ : Measure ℂ} {F : Finset ℂ} {b : ℂ} :
    ∑ a ∈ F, massRadius μ a * massRadius μ b / ‖a - b‖ ^ 2 =
      (∑ a ∈ F, massRadius μ a / ‖a - b‖ ^ 2) * massRadius μ b := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- **The key estimate (15)** (p. 894): if `Λ` is sampling and interpolating, then
`sup_{λ* ∈ Λ} ∑_{λ ≠ λ*} ρ(λ) ρ(λ*) / |λ - λ*|² < ∞`, in the form of a bound on all finite partial
sums (the series of the paper's auxiliary function `F` need not converge). -/
theorem sum_massRadius_mul_div_sq_le {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hS : IsSampling φ μ p Λ)
    (hI : IsInterpolating φ μ p Λ) :
    ∃ S : ℝ, ∀ b ∈ Λ, ∀ F : Finset ℂ, (↑F : Set ℂ) ⊆ Λ → b ∉ F →
      ∑ a ∈ F, massRadius μ a * massRadius μ b / ‖a - b‖ ^ 2 ≤ S := by
  classical
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨Cs, -, hCs⟩ := hS
  obtain ⟨M, hM⟩ := IsInterpolating.exists_isInterpolatingWith hφ hp hI
  obtain ⟨δ, hδ, hsep⟩ := lemma27a hφ hp hI
  obtain ⟨C1, hC1, h20⟩ := lemma20 Cd
  obtain ⟨C2, hC2, h20r⟩ := lemma20_radius Cd (δ / 2) (half_pos hδ)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  refine ⟨C1 * Cs * C2 * M, fun b hb F hF hbF ↦ ?_⟩
  -- the interpolating function `g` of the datum `1_{b}`
  set v : ℂ → ℂ := fun ζ ↦ if ζ = b then 1 else 0
  have hv : seqNorm φ p Λ v ≤ ENNReal.ofReal (Real.exp (-φ b)) := by
    refine (NSI.seqNorm_le_of_eq_zero hp (S := {b}) fun a _ ha ↦ ?_).trans ?_
    · simp [v, Set.notMem_singleton_iff.1 ha]
    · rw [NSI.seqNorm_singleton hp0]
      simp [v]
  obtain ⟨g, hgm, hgv, hgn⟩ := hM v (hv.trans_lt ENNReal.ofReal_lt_top)
  have hgb : g b = 1 := by rw [hgv b hb]; simp [v]
  have hg0 : ∀ a ∈ Λ, a ≠ b → g a = 0 := fun a ha hab ↦ by rw [hgv a ha]; simp [v, hab]
  have hgn' : fockNorm φ μ p g ≤ M * ENNReal.ofReal (Real.exp (-φ b)) :=
    hgn.trans (by gcongr)
  have hgc : Continuous g := hgm.1.continuous
  have hFb : ∀ a ∈ F, a ≠ b := fun a ha hab ↦ hbF (hab ▸ ha)
  have hFg : ∀ a ∈ F, g a = 0 := fun a ha ↦ hg0 a (hF ha) (hFb a ha)
  -- the auxiliary function `F_E`
  set c : ℂ → ℂ := fun a ↦ (massRadius μ a : ℂ) / (starRingEnd ℂ) (b - a) with hc
  set h : ℂ → ℂ := fun ζ ↦ ∑ a ∈ F, c a * dslope g a ζ
  set FE : ℂ → ℂ := fun ζ ↦ (ζ - b) * h ζ
  have hds : ∀ a, Differentiable ℂ (dslope g a) := fun a ↦
    differentiableOn_univ.1 ((differentiableOn_dslope univ_mem).2 hgm.1.differentiableOn)
  have hh : Differentiable ℂ h := by
    intro ζ
    simp only [h]
    exact DifferentiableAt.fun_sum fun a _ ↦ ((hds a) ζ).const_mul (c a)
  have hFE : Differentiable ℂ FE := ((differentiable_id.sub_const b)).mul hh
  have hdsz : ∀ a ∈ F, ∀ ζ ∈ Λ, ζ ≠ a → ζ ≠ b → dslope g a ζ = 0 := by
    intro a ha ζ hζ hζa hζb
    rw [dslope_of_ne _ hζa, slope_def_field, hg0 ζ hζ hζb, hFg a ha, sub_zero, zero_div]
  have hFEΛ : ∀ a' ∈ Λ, a' ∉ F → FE a' = 0 := by
    intro a' ha' haF
    by_cases hab : a' = b
    · simp [FE, hab]
    · simp only [FE, h]
      rw [Finset.sum_eq_zero fun a ha ↦ by
        rw [hdsz a ha a' ha' (fun h ↦ haF (h ▸ ha)) hab, mul_zero], mul_zero]
  have hFEF : ∀ a ∈ F, ‖FE a‖ = massRadius μ a * ‖deriv g a‖ := by
    intro a ha
    have hab : a - b ≠ 0 := sub_ne_zero.2 (hFb a ha)
    have hsum : h a = c a * deriv g a := by
      simp only [h]
      rw [Finset.sum_eq_single a (fun a'' ha'' hne ↦ by
          rw [hdsz a'' ha'' a (hF ha) (Ne.symm hne) (hFb a ha), mul_zero])
        (fun h ↦ (h ha).elim), dslope_same]
    simp only [FE]
    rw [hsum, hc]
    simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    rw [abs_of_nonneg (massRadius_nonneg μ a), ← norm_neg (b - a), neg_sub]
    field_simp
  have hFEm : MemFock φ μ p FE := NSI.memFock_FE hφ hgm b hFg c hFE
  have hsepF : IsRhoSeparatedWith μ δ (↑F : Set ℂ) :=
    (show IsRhoSeparatedWith μ δ Λ from hsep).mono le_rfl hF
  have hstep4 : fockNorm φ μ p FE ≤
      Cs * (ENNReal.ofReal C2 * (M * ENNReal.ofReal (Real.exp (-φ b)))) := by
    calc fockNorm φ μ p FE ≤ Cs * seqNorm φ p Λ FE := (hCs FE hFEm).2
      _ ≤ Cs * seqNorm φ p ↑F FE := by
          gcongr
          exact NSI.seqNorm_le_of_eq_zero hp fun a ha haF ↦ hFEΛ a ha haF
      _ ≤ Cs * (ENNReal.ofReal C2 *
            eLpNorm (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) p (sigmaMeasure μ)) := by
          gcongr
          refine NSI.seqNorm_le_of_local hμ hp hδ hsepF (by fun_prop) fun a ha ↦ ?_
          rw [hFEF a ha]
          have := h20r φ μ hφ hμ.doublingWith p hp g a hgm.1.differentiableOn (hFg a ha)
          calc ENNReal.ofReal (massRadius μ a * ‖deriv g a‖ * Real.exp (-φ a))
              = ENNReal.ofReal (‖deriv g a‖ * Real.exp (-φ a) * massRadius μ a) := by ring_nf
            _ ≤ _ := this
      _ = Cs * (ENNReal.ofReal C2 * fockNorm φ μ p g) := by
          rw [SampIntAux.fockNorm_eq_eLpNorm_of_continuous hφ hgc p]
      _ ≤ Cs * (ENNReal.ofReal C2 * (M * ENNReal.ofReal (Real.exp (-φ b)))) := by
          gcongr
  have hderiv : deriv FE b = h b := NSI.deriv_mul_sub_self (hh b)
  have hhb : h b = ((∑ a ∈ F, massRadius μ a / ‖a - b‖ ^ 2 : ℝ) : ℂ) :=
    NSI.sum_dslope_at hgb hFg hFb
  have hsum0 : 0 ≤ ∑ a ∈ F, massRadius μ a / ‖a - b‖ ^ 2 :=
    Finset.sum_nonneg fun a _ ↦ div_nonneg (massRadius_nonneg μ a) (by positivity)
  have h5 := h20 φ μ hφ hμ.doublingWith p hp FE b hFE.differentiableOn (by simp [FE])
  have h5' := h5.trans (mul_le_mul_right (SampIntAux.eLpNorm_restrict_le_fockNorm
    (continuousOn_univ.1 hφ.weight.continuousOn) μ p hFE.continuous _) _)
  rw [hderiv, hhb, Complex.norm_real, Real.norm_of_nonneg hsum0] at h5'
  have hfin := h5'.trans (mul_le_mul_right hstep4 _)
  have hE := Real.exp_pos (-φ b)
  rw [NSI.ofReal_mul_chain hC1 hC2 Cs M, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin
  rw [NSI.sum_mul_massRadius_div_sq]
  refine le_of_mul_le_mul_right ?_ hE
  linarith

/-- The contribution of one disc to the sum (15) in `NSI.geom_scale`. -/
private theorem NSI.geom_term {r t ρs ρa d : ℝ} (hr : 0 < r) (ht : 0 < t) (hρa0 : 0 ≤ ρa)
    (hρa : ρa ≤ ρs) (h1 : t / 8 < d) (h2 : d < 2 * t) :
    Real.pi * (r * ρa) ^ 2 / (4 * Real.pi * r ^ 2 * t ^ 2) ≤ ρa * ρs / d ^ 2 := by
  have hab : 0 < d := by linarith
  have hab2 : d ^ 2 ≤ 4 * t ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : ρa ^ 2 * d ^ 2 ≤ ρa * ρs * (4 * t ^ 2) := by
    calc ρa ^ 2 * d ^ 2 ≤ ρa * ρs * d ^ 2 := by
          rw [sq ρa]
          gcongr
      _ ≤ ρa * ρs * (4 * t ^ 2) := by
          gcongr
          exact mul_nonneg hρa0 (hρa0.trans hρa)
  calc Real.pi * (r * ρa) ^ 2 * d ^ 2
      = Real.pi * r ^ 2 * (ρa ^ 2 * d ^ 2) := by ring
    _ ≤ Real.pi * r ^ 2 * (ρa * ρs * (4 * t ^ 2)) := by gcongr
    _ = ρa * ρs * (4 * Real.pi * r ^ 2 * t ^ 2) := by ring

/-- One dyadic scale of the geometric half of Theorem 31 (blueprint §4.17, steps 2–3): the discs
`D^r(a)`, `ρ(a) ≤ ρ(b)`, covering `D(c, t/2) ∖ D(w, t/4) ⊆ D(0, M)` lie at distance `≍ t` from
`b` and contribute at least `3/(64 r²)` to the sum (15). -/
private theorem NSI.geom_scale {μ : Measure ℂ} {r M ρs t : ℝ} {b w : ℂ} (T : Finset ℂ)
    (hr : 0 < r) (hM : 0 < M) (hw : ‖w‖ < M) (hwb : dist w b < r * ρs) (hρs : 0 < ρs)
    (ht1 : 16 * r * ρs ≤ t) (ht2 : t ≤ M)
    (hcovT : ∀ z, ‖z‖ < M → ∃ a ∈ T, dist z a < r * massRadius μ a)
    (hmax : ∀ a ∈ T, massRadius μ a ≤ ρs) :
    3 / (64 * r ^ 2) ≤ ∑ a ∈ T.filter (fun a ↦ t / 8 < dist a b ∧ dist a b < 2 * t),
      massRadius μ a * ρs / ‖a - b‖ ^ 2 := by
  classical
  set C := T.filter (fun a ↦ t / 8 < dist a b ∧ dist a b < 2 * t)
  have hrρ : 0 < r * ρs := mul_pos hr hρs
  have ht : 0 < t := by nlinarith
  set c : ℂ := ((1 - t / (2 * M) : ℝ) : ℂ) * w with hc
  have hl0 : 0 ≤ 1 - t / (2 * M) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  have hcnorm : ‖c‖ = (1 - t / (2 * M)) * ‖w‖ := by
    rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0]
  have hcw : dist c w = t / (2 * M) * ‖w‖ := by
    have : c - w = ((-(t / (2 * M)) : ℝ) : ℂ) * w := by
      rw [hc]
      push_cast
      ring
    rw [dist_eq_norm, this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity)]
  have hcw' : dist c w ≤ t / 2 := by
    rw [hcw]
    calc t / (2 * M) * ‖w‖ ≤ t / (2 * M) * M := by gcongr
      _ = t / 2 := by field_simp
  have hsub : ball c (t / 2) \ ball w (t / 4) ⊆ ⋃ a ∈ C, ball a (r * massRadius μ a) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := hz
    rw [mem_ball] at hz1
    rw [mem_ball, not_lt] at hz2
    have hzM : ‖z‖ < M := by
      have h1 : ‖z‖ ≤ ‖c‖ + dist z c := by
        rw [dist_eq_norm]
        exact norm_le_norm_add_norm_sub' z c
      have h2 : (1 - t / (2 * M)) * ‖w‖ ≤ (1 - t / (2 * M)) * M :=
        mul_le_mul_of_nonneg_left hw.le hl0
      have h3 : (1 - t / (2 * M)) * M = M - t / 2 := by field_simp
      rw [hcnorm] at h1
      linarith
    have hzw : dist z w < t := by
      have := dist_triangle z c w
      linarith
    obtain ⟨a, haT, hza⟩ := hcovT z hzM
    have hρa := hmax a haT
    have hrρa : r * massRadius μ a ≤ r * ρs := mul_le_mul_of_nonneg_left hρa hr.le
    have h1 : dist a b < 2 * t := by
      have := dist_triangle4 a z w b
      rw [dist_comm a z] at this
      linarith
    have h2 : t / 8 < dist a b := by
      have := dist_triangle4 z a b w
      rw [dist_comm b w] at this
      linarith
    exact mem_biUnion (Finset.mem_filter.2 ⟨haT, h2, h1⟩) (mem_ball.2 hza)
  have hvol_le : volume (ball c (t / 2) \ ball w (t / 4)) ≤
      ENNReal.ofReal (∑ a ∈ C, Real.pi * (r * massRadius μ a) ^ 2) := by
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le C _).trans ?_)
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ by positivity)]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [volume_ball_eq_ofReal a (mul_nonneg hr.le (massRadius_nonneg μ a))]
  have hvol_ge : ENNReal.ofReal (3 * Real.pi * t ^ 2 / 16) ≤
      volume (ball c (t / 2) \ ball w (t / 4)) := by
    refine le_trans ?_ le_measure_sdiff
    rw [volume_ball_eq_ofReal c (by positivity), volume_ball_eq_ofReal w (by positivity),
      ← ENNReal.ofReal_sub _ (by positivity)]
    apply le_of_eq
    congr 1
    ring
  have hsum : 3 * Real.pi * t ^ 2 / 16 ≤ ∑ a ∈ C, Real.pi * (r * massRadius μ a) ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun a _ ↦ by positivity)).1
      (hvol_ge.trans hvol_le)
  have hterm : ∀ a ∈ C, Real.pi * (r * massRadius μ a) ^ 2 / (4 * Real.pi * r ^ 2 * t ^ 2) ≤
      massRadius μ a * ρs / ‖a - b‖ ^ 2 := by
    intro a ha
    obtain ⟨haT, h1, h2⟩ := Finset.mem_filter.1 ha
    rw [← dist_eq_norm]
    exact NSI.geom_term hr ht (massRadius_nonneg μ a) (hmax a haT) h1 h2
  calc 3 / (64 * r ^ 2) = (3 * Real.pi * t ^ 2 / 16) / (4 * Real.pi * r ^ 2 * t ^ 2) := by
        field_simp
        ring
    _ ≤ (∑ a ∈ C, Real.pi * (r * massRadius μ a) ^ 2) / (4 * Real.pi * r ^ 2 * t ^ 2) := by
        gcongr
    _ = ∑ a ∈ C, Real.pi * (r * massRadius μ a) ^ 2 / (4 * Real.pi * r ^ 2 * t ^ 2) :=
        Finset.sum_div _ _ _
    _ ≤ ∑ a ∈ C, massRadius μ a * ρs / ‖a - b‖ ^ 2 := Finset.sum_le_sum hterm

/-- Sublinear growth of the radius function: `ρ(w) ≤ B M^β` for `|w| < M`, `M ≥ 1`. -/
private theorem NSI.exists_growth_bound {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) :
    ∃ B β : ℝ, 0 < B ∧ 0 < β ∧ β < 1 ∧
      ∀ M : ℝ, 1 ≤ M → ∀ w : ℂ, ‖w‖ < M → massRadius μ w ≤ B * M ^ β := by
  obtain ⟨C₀, η, β, hC₀, -, hβ, hβ1, hrem⟩ := remark1_five hμ
  have hρ0 : 0 < massRadius μ 0 := hμ.massRadius_pos 0
  set B := C₀ + massRadius μ 0 + 1
  have hBpos : 0 < B := by positivity
  refine ⟨B, β, hBpos, hβ, hβ1, ?_⟩
  intro M hM w hw
  have hMβ : 1 ≤ M ^ β := Real.one_le_rpow hM hβ.le
  rcases le_or_gt ‖w‖ 1 with h | h
  · have h1 := massRadius_le_add_dist μ w 0
    rw [dist_zero_right] at h1
    have h2 : B ≤ B * M ^ β := le_mul_of_one_le_right hBpos.le hMβ
    linarith
  · have h1 := (hrem w h).2
    have h2 : ‖w‖ ^ β ≤ M ^ β := Real.rpow_le_rpow (norm_nonneg _) hw.le hβ.le
    have h3 : C₀ * ‖w‖ ^ β ≤ C₀ * M ^ β := mul_le_mul_of_nonneg_left h2 hC₀.le
    have h4 : C₀ * M ^ β ≤ B * M ^ β :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

/-- A set of points of a `ρ`-separated set `Λ`, within `D^r` of a bounded set and with bounded
radius, is finite. -/
private theorem NSI.finite_of_bounded {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hΛ : IsRhoSeparatedWith μ δ Λ) {AM : Set ℂ} {r M Rb : ℝ} (hAMΛ : ∀ a ∈ AM, a ∈ Λ)
    (hz : ∀ a ∈ AM, ∃ z : ℂ, ‖z‖ < M ∧ dist z a < r * massRadius μ a)
    (hρ : ∀ a ∈ AM, massRadius μ a ≤ Rb) (hr0 : 0 ≤ r) : AM.Finite := by
  have hρ0 : 0 < massRadius μ 0 := hμ.massRadius_pos 0
  set R' := max 1 ((M + r * Rb) / massRadius μ 0)
  obtain ⟨Cc, s, -, -, hcnt⟩ := countRho_le Cd δ hδ
  have h1 := hcnt μ hμ Λ hΛ 0 R' (le_max_left _ _)
  have hfin : (Λ ∩ rhoClosedBall μ 0 R').Finite := by
    rw [← Set.encard_ne_top_iff]
    intro htop
    simp only [countRho] at h1
    rw [htop] at h1
    simp at h1
  refine hfin.subset fun a ha ↦ ⟨hAMΛ a ha, ?_⟩
  have hρa := hρ a ha
  obtain ⟨z, hz, hza⟩ := hz a ha
  change dist a 0 ≤ R' * massRadius μ 0
  have h2 : (M + r * Rb) / massRadius μ 0 ≤ R' := le_max_right _ _
  rw [div_le_iff₀ hρ0] at h2
  have h3 : dist a 0 ≤ dist a z + dist z 0 := dist_triangle _ _ _
  rw [dist_zero_right, dist_comm] at h3
  have h4 : r * massRadius μ a ≤ r * Rb := mul_le_mul_of_nonneg_left hρa hr0
  rw [dist_zero_right] at h3 ⊢
  linarith

/-- For `X > 0` and `0 < β < 1` there is `M ≥ 1` with `X M^β ≤ M`. -/
private theorem NSI.exists_scale {X β : ℝ} (hX0 : 0 < X) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ M : ℝ, 1 ≤ M ∧ X * M ^ β ≤ M := by
  set M : ℝ := max 1 (X ^ (1 - β)⁻¹)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  refine ⟨M, hM1, ?_⟩
  have h1 : X ≤ M ^ (1 - β) := by
    calc X = (X ^ (1 - β)⁻¹) ^ (1 - β) := by
          rw [← Real.rpow_mul hX0.le, inv_mul_cancel₀ (by linarith), Real.rpow_one]
      _ ≤ M ^ (1 - β) :=
          Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by linarith)
  calc X * M ^ β ≤ M ^ (1 - β) * M ^ β := by gcongr
    _ = M := by rw [← Real.rpow_add hM0]; simp

/-- The geometric half of Theorem 31 for `r ≥ 1` and the covering in pointwise form. -/
private theorem NSI.exists_sum_gt_aux {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hΛ : IsRhoSeparatedWith μ δ Λ) {r : ℝ} (hr : 1 ≤ r)
    (hcov : ∀ z, ∃ a ∈ Λ, dist z a < r * massRadius μ a) (S : ℝ) :
    ∃ b ∈ Λ, ∃ F : Finset ℂ, (↑F : Set ℂ) ⊆ Λ ∧ b ∉ F ∧
      S < ∑ a ∈ F, massRadius μ a * massRadius μ b / ‖a - b‖ ^ 2 := by
  classical
  have hr0 : 0 < r := by linarith
  obtain ⟨A, γ, hA, -, hcor⟩ := corollary3 Cd
  obtain ⟨B, β, hBpos, hβ, hβ1, hgrowth⟩ := NSI.exists_growth_bound hμ
  set B' := A * r ^ γ * B
  have hcomp : ∀ a w : ℂ, dist w a < r * massRadius μ a →
      massRadius μ a ≤ A * r ^ γ * massRadius μ w := by
    intro a w h
    have h1 := (hcor μ hμ a w r hr (by rw [dist_comm]; exact h.le)).2
    rwa [div_le_iff₀ (hμ.massRadius_pos w)] at h1
  set K : ℕ := ⌈S * (64 * r ^ 2) / 3⌉₊
  set X : ℝ := 16 ^ (K + 1) * r * B'
  have hX0 : 0 < X := by positivity
  obtain ⟨M, hM1, hXM⟩ := NSI.exists_scale hX0 hβ hβ1
  have hM0 : 0 < M := by linarith
  set AM : Set ℂ := {a ∈ Λ | ∃ z, ‖z‖ < M ∧ dist z a < r * massRadius μ a}
  have hAMρ : ∀ a ∈ AM, massRadius μ a ≤ B' * M ^ β := by
    rintro a ⟨-, z, hz, hza⟩
    have h1 := hcomp a z hza
    have h2 := hgrowth M hM1 z hz
    calc massRadius μ a ≤ A * r ^ γ * massRadius μ z := h1
      _ ≤ A * r ^ γ * (B * M ^ β) := by gcongr
      _ = B' * M ^ β := by ring
  have hAMfin : AM.Finite :=
    NSI.finite_of_bounded hμ hδ hΛ (fun a ha ↦ ha.1) (fun a ha ↦ ha.2) hAMρ hr0.le
  have hAMne : AM.Nonempty := by
    obtain ⟨a, ha, h0a⟩ := hcov 0
    exact ⟨a, ha, 0, by simpa using hM0, h0a⟩
  set T := hAMfin.toFinset
  obtain ⟨b, hbT, hbmax⟩ := T.exists_max_image (massRadius μ) (hAMfin.toFinset_nonempty.2 hAMne)
  have hbAM : b ∈ AM := hAMfin.mem_toFinset.1 hbT
  have hρsle : massRadius μ b ≤ B' * M ^ β := hAMρ b hbAM
  obtain ⟨hbΛ, w, hw, hwb⟩ := hbAM
  have hρs : 0 < massRadius μ b := hμ.massRadius_pos b
  have hcovT : ∀ z, ‖z‖ < M → ∃ a ∈ T, dist z a < r * massRadius μ a := by
    intro z hz
    obtain ⟨a, ha, hza⟩ := hcov z
    exact ⟨a, hAMfin.mem_toFinset.2 ⟨ha, z, hz, hza⟩, hza⟩
  set t : ℕ → ℝ := fun k ↦ 16 ^ k * (16 * r * massRadius μ b)
  set cover : ℕ → Finset ℂ :=
    fun k ↦ T.filter (fun a ↦ t k / 8 < dist a b ∧ dist a b < 2 * t k)
  have h16 : 0 < 16 * r * massRadius μ b := by positivity
  have htM : ∀ k ∈ Finset.range (K + 1), t k ≤ M := by
    intro k hk
    have hk' : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    calc t k = 16 ^ k * (16 * r * massRadius μ b) := rfl
      _ ≤ 16 ^ K * (16 * r * massRadius μ b) := by
          gcongr
          norm_num
      _ = 16 ^ (K + 1) * r * massRadius μ b := by ring
      _ ≤ 16 ^ (K + 1) * r * (B' * M ^ β) := by gcongr
      _ = X * M ^ β := by ring
      _ ≤ M := hXM
  have ht1 : ∀ k, 16 * r * massRadius μ b ≤ t k := fun k ↦
    le_mul_of_one_le_left h16.le (one_le_pow₀ (by norm_num))
  have htt : ∀ k k' : ℕ, k < k' → 16 * t k ≤ t k' := by
    intro k k' hkk'
    have : (16 : ℝ) ^ (k + 1) ≤ 16 ^ k' := pow_le_pow_right₀ (by norm_num) hkk'
    calc 16 * t k = 16 ^ (k + 1) * (16 * r * massRadius μ b) := by simp only [t]; ring
      _ ≤ 16 ^ k' * (16 * r * massRadius μ b) := by gcongr
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (K + 1)) : Set ℕ) cover := by
    intro k _ k' _ hkk'
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ha
    obtain ⟨-, h1', h2'⟩ := Finset.mem_filter.1 ha'
    rcases lt_or_gt_of_ne hkk' with h | h
    · have := htt k k' h
      linarith
    · have := htt k' k h
      linarith
  refine ⟨b, hbΛ, (Finset.range (K + 1)).biUnion cover, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨k, -, hak⟩ := Finset.mem_biUnion.1 ha
    exact (hAMfin.mem_toFinset.1 (Finset.mem_filter.1 hak).1).1
  · intro hb
    obtain ⟨k, -, hbk⟩ := Finset.mem_biUnion.1 hb
    have h1 := (Finset.mem_filter.1 hbk).2.1
    rw [dist_self] at h1
    have := ht1 k
    linarith
  · rw [Finset.sum_biUnion hdisj]
    have hKS : S * (64 * r ^ 2) / 3 ≤ K := Nat.le_ceil _
    have hr2 : 0 < 64 * r ^ 2 := by positivity
    calc S < (K + 1) * (3 / (64 * r ^ 2)) := by
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)] at hKS
          rw [mul_div_assoc', lt_div_iff₀ hr2]
          linarith
      _ = ∑ k ∈ Finset.range (K + 1), 3 / (64 * r ^ 2) := by simp
      _ ≤ ∑ k ∈ Finset.range (K + 1), ∑ a ∈ cover k,
            massRadius μ a * massRadius μ b / ‖a - b‖ ^ 2 :=
          Finset.sum_le_sum fun k hk ↦ NSI.geom_scale T hr0 hM0 hw hwb hρs (ht1 k) (htM k hk) hcovT
            (fun a ha ↦ hbmax a ha)

/-- **The geometric half of Theorem 31** (p. 895): if the discs `D^r(λ)` of a `ρ`-separated `Λ`
cover `ℂ`, the partial sums of (15) are unbounded. -/
theorem exists_sum_massRadius_mul_div_sq_gt {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) {r : ℝ}
    (hcov : ⋃ a ∈ Λ, rhoBall μ a r = univ) (S : ℝ) :
    ∃ b ∈ Λ, ∃ F : Finset ℂ, (↑F : Set ℂ) ⊆ Λ ∧ b ∉ F ∧
      S < ∑ a ∈ F, massRadius μ a * massRadius μ b / ‖a - b‖ ^ 2 := by
  obtain ⟨δ, hδ, hΛ⟩ := hsep
  refine NSI.exists_sum_gt_aux hμ hδ hΛ (le_max_right r 1) (fun z ↦ ?_) S
  have hz : z ∈ ⋃ a ∈ Λ, rhoBall μ a r := hcov ▸ mem_univ z
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 hz
  exact ⟨a, ha, lt_of_lt_of_le (mem_ball.1 hza)
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (massRadius_nonneg μ a))⟩

/-- **Theorem 31** (paper, p. 894).  There is no sequence that is both sampling and
interpolating for `F^p_φ`, `p ∈ [1, ∞]`. -/
theorem theorem31 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (Λ : Set ℂ) :
    ¬ (IsSampling φ μ p Λ ∧ IsInterpolating φ μ p Λ) := by
  rintro ⟨hS, hI⟩
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hsep := lemma27a hφ hp hI
  obtain ⟨r, -, hcov⟩ := lemma27d hφ hp hS hsep
  obtain ⟨S, hSle⟩ := sum_massRadius_mul_div_sq_le hφ hp hS hI
  obtain ⟨b, hb, F, hF, hbF, hgt⟩ := exists_sum_massRadius_mul_div_sq_gt hμ hsep hcov S
  exact absurd (hSle b hb F hF hbF) (not_le.2 hgt)

end MMO
