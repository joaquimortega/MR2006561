import MarcoMassanedaOrtega.SampInt

/-!
# M13, part 2 — No sequence is both sampling and interpolating; adding and deleting points
(paper, §4.2 and the end of §4.1, pp. 894–897)

Blueprint: `blueprint/M13_SampInt.md`.

* Theorem 31 (main statement `theorem31`, for general doubling weights and all
  `p ∈ [1, ∞]`), through the key estimate (15) (`sum_massRadius_mul_div_sq_le`, proved with finite
  partial sums) and the geometric contradiction (`exists_sum_massRadius_mul_div_sq_gt`).
* Corollary 32 (deleting finitely many points of a sampling sequence).
* Beurling's `σ^p_φ(z, Λ)` (`beurlingSigma`), its positivity, Beurling's insertion bound,
  Lemma 33 and a uniform version for adding a bounded number of separated points (used in §8).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Auxiliary lemmas -/

/-- Factoring out the zero at `z` of an entire function that does not vanish identically:
`f(ζ) = (ζ - z)^k q(ζ)` with `q` entire and `q(z) ≠ 0`. -/
private theorem exists_eq_pow_mul_of_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w : ℂ}
    (hw : f w ≠ 0) (z : ℂ) :
    ∃ (k : ℕ) (q : ℂ → ℂ), Differentiable ℂ q ∧ q z ≠ 0 ∧ ∀ ζ, f ζ = (ζ - z) ^ k * q ζ := by
  classical
  have han : AnalyticOnNhd ℂ f univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hnz : ¬ ∀ᶠ ζ in 𝓝 z, f ζ = 0 := by
    intro h
    exact hw (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ z) h (mem_univ w))
  obtain ⟨k, q₀, hq₀, hq₀z, hfq⟩ :=
    ((han z (mem_univ z)).exists_eventuallyEq_pow_smul_nonzero_iff).2 hnz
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
private theorem memFock_of_eq_pow_mul {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞}
    (hφ : IsDoublingWeight φ μ) {f q : ℂ → ℂ} (hf : MemFock φ μ p f) (hq : Differentiable ℂ q)
    {z : ℂ} {k : ℕ} (hfq : ∀ ζ, f ζ = (ζ - z) ^ k * q ζ) : MemFock φ μ p q := by
  refine hf.of_norm_le hφ hq (R := ‖z‖ + 1) (C := 1) fun ζ hζ ↦ ?_
  have h1 : 1 ≤ ‖ζ - z‖ := by
    have := norm_sub_norm_le ζ z
    linarith
  rw [hfq ζ, norm_mul, norm_pow, one_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h1)

/-- `‖v|Λ‖ ≤ ‖v|S‖` when `v` vanishes on `Λ ∖ S`. -/
private theorem seqNorm_le_of_eq_zero {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ S : Set ℂ}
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
private theorem seqNorm_singleton {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0) (a : ℂ) (v : ℂ → ℂ) :
    seqNorm φ p {a} v = ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) := by
  rw [seqNorm]
  split_ifs with hpt
  · exact iSup_singleton
  · have hq : p.toReal ≠ 0 := (ENNReal.toReal_pos hp hpt).ne'
    rw [tsum_singleton (f := fun a ↦ ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ^ p.toReal),
      one_div, ENNReal.rpow_rpow_inv hq]

/-- For continuous `f`, `fockNorm` is the `L^p(σ)` norm of `f e^{-φ}` for every `p`. -/
private theorem fockNorm_eq_eLpNorm_of_continuous {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞) {f : ℂ → ℂ} (hf : Continuous f) :
    fockNorm φ μ p f = eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p (sigmaMeasure μ) := by
  by_cases hpt : p = ∞
  · subst hpt
    exact fockNorm_top_eq_eLpNorm hφ hf
  · exact fockNorm_of_ne_top hpt

/-- Local `L^p(σ)` norms are bounded by `fockNorm`. -/
private theorem eLpNorm_restrict_le_fockNorm {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞) {f : ℂ → ℂ} (hf : Continuous f) (U : Set ℂ) :
    eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p ((sigmaMeasure μ).restrict U) ≤
      fockNorm φ μ p f := by
  rw [fockNorm_eq_eLpNorm_of_continuous hφ p hf]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- Summing local bounds over the disjoint discs `D^{δ/2}(a)`, `a` in a `δ`-separated set. -/
private theorem seqNorm_le_of_local {φ : ℂ → ℝ} {μ : Measure ℂ} {Cd : ℝ≥0}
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
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hG.aestronglyMeasurable,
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
  set v : ℂ → ℂ := fun ζ ↦ if ζ = b then 1 else 0 with hv_def
  have hv : seqNorm φ p Λ v ≤ ENNReal.ofReal (Real.exp (-φ b)) := by
    refine (seqNorm_le_of_eq_zero hp (S := {b}) fun a _ ha ↦ ?_).trans ?_
    · simp [v, Set.notMem_singleton_iff.1 ha]
    · rw [seqNorm_singleton hp0]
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
  set h : ℂ → ℂ := fun ζ ↦ ∑ a ∈ F, c a * dslope g a ζ with hh_def
  set FE : ℂ → ℂ := fun ζ ↦ (ζ - b) * h ζ with hFE_def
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
  set R : ℝ := 1 + 2 * (‖b‖ + ∑ a ∈ F, ‖a‖) with hR
  have hFEm : MemFock φ μ p FE := by
    refine hgm.of_norm_le hφ hFE (R := R) (C := 3 * ∑ a ∈ F, ‖c a‖) fun ζ hζ ↦ ?_
    have hterm : ∀ a ∈ F, ‖(ζ - b) * dslope g a ζ‖ ≤ 3 * ‖g ζ‖ := by
      intro a ha
      have haR : ‖a‖ ≤ ∑ a ∈ F, ‖a‖ := Finset.single_le_sum (fun a _ ↦ norm_nonneg a) ha
      have hb0 := norm_nonneg b
      have ha0 := norm_nonneg a
      have hζ0 := norm_nonneg ζ
      have hRζ : 1 + 2 * (‖b‖ + ∑ a ∈ F, ‖a‖) ≤ ‖ζ‖ := hζ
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
  have hsep' : IsRhoSeparatedWith μ δ Λ := hsep
  have hsepF : IsRhoSeparatedWith μ δ (↑F : Set ℂ) := hsep'.mono le_rfl hF
  have hGc : Continuous fun z ↦ g z * (Real.exp (-φ z) : ℂ) := by fun_prop
  have hstep4 : fockNorm φ μ p FE ≤
      Cs * (ENNReal.ofReal C2 * (M * ENNReal.ofReal (Real.exp (-φ b)))) := by
    calc fockNorm φ μ p FE ≤ Cs * seqNorm φ p Λ FE := (hCs FE hFEm).2
      _ ≤ Cs * seqNorm φ p ↑F FE := by
          gcongr
          exact seqNorm_le_of_eq_zero hp fun a ha haF ↦ hFEΛ a ha haF
      _ ≤ Cs * (ENNReal.ofReal C2 *
            eLpNorm (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) p (sigmaMeasure μ)) := by
          gcongr
          refine seqNorm_le_of_local hμ hp hδ hsepF hGc fun a ha ↦ ?_
          rw [hFEF a ha]
          have := h20r φ μ hφ hμ.doublingWith p hp g a hgm.1.differentiableOn (hFg a ha)
          calc ENNReal.ofReal (massRadius μ a * ‖deriv g a‖ * Real.exp (-φ a))
              = ENNReal.ofReal (‖deriv g a‖ * Real.exp (-φ a) * massRadius μ a) := by ring_nf
            _ ≤ _ := this
      _ = Cs * (ENNReal.ofReal C2 * fockNorm φ μ p g) := by
          rw [fockNorm_eq_eLpNorm_of_continuous hφ p hgc]
      _ ≤ Cs * (ENNReal.ofReal C2 * (M * ENNReal.ofReal (Real.exp (-φ b)))) := by
          gcongr
  have hderiv : deriv FE b = h b := by
    have h1 := ((hasDerivAt_id b).sub_const b).mul (hh b).hasDerivAt
    have h2 : HasDerivAt FE (h b) b := by
      convert h1 using 1
      · rfl
      · simp
    exact h2.deriv
  have hcb : ∀ a ∈ F, c a * dslope g a b = ((massRadius μ a / ‖a - b‖ ^ 2 : ℝ) : ℂ) := by
    intro a ha
    have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm (hFb a ha))
    have hconj : (starRingEnd ℂ) (b - a) ≠ 0 := (map_ne_zero _).2 hba
    rw [dslope_of_ne _ (Ne.symm (hFb a ha)), slope_def_field, hgb, hFg a ha, sub_zero, hc]
    rw [← norm_neg (a - b), neg_sub]
    push_cast
    rw [← Complex.conj_mul' (b - a)]
    field_simp
  have hhb : h b = ((∑ a ∈ F, massRadius μ a / ‖a - b‖ ^ 2 : ℝ) : ℂ) := by
    simp only [h]
    rw [Finset.sum_congr rfl hcb]
    push_cast
    rfl
  have hsum0 : 0 ≤ ∑ a ∈ F, massRadius μ a / ‖a - b‖ ^ 2 :=
    Finset.sum_nonneg fun a _ ↦ div_nonneg (massRadius_nonneg μ a) (by positivity)
  have h5 := h20 φ μ hφ hμ.doublingWith p hp FE b hFE.differentiableOn (by simp [FE])
  have h5' := h5.trans (mul_le_mul_right (eLpNorm_restrict_le_fockNorm hφ p hFE.continuous _) _)
  rw [hderiv, hhb, Complex.norm_real, Real.norm_of_nonneg hsum0] at h5'
  have hfin := h5'.trans (mul_le_mul_right hstep4 _)
  have hE := Real.exp_pos (-φ b)
  have hrw : ENNReal.ofReal C1 * (Cs * (ENNReal.ofReal C2 * (M * ENNReal.ofReal (Real.exp (-φ b)))))
      = ENNReal.ofReal (C1 * Cs * C2 * M * Real.exp (-φ b)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    ring
  rw [hrw, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin
  have hsum : ∑ a ∈ F, massRadius μ a * massRadius μ b / ‖a - b‖ ^ 2 =
      (∑ a ∈ F, massRadius μ a / ‖a - b‖ ^ 2) * massRadius μ b := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsum]
  refine le_of_mul_le_mul_right ?_ hE
  linarith

/-- One dyadic scale of the geometric half of Theorem 31 (blueprint §4.17, steps 2–3): the discs
`D^r(a)`, `ρ(a) ≤ ρ(b)`, covering `D(c, t/2) ∖ D(w, t/4) ⊆ D(0, M)` lie at distance `≍ t` from
`b` and contribute at least `3/(64 r²)` to the sum (15). -/
private theorem geom_scale {μ : Measure ℂ} {r M ρs t : ℝ} {b w : ℂ} (T : Finset ℂ)
    (hr : 0 < r) (hM : 0 < M) (hw : ‖w‖ < M) (hwb : dist w b < r * ρs) (hρs : 0 < ρs)
    (ht1 : 16 * r * ρs ≤ t) (ht2 : t ≤ M)
    (hcovT : ∀ z, ‖z‖ < M → ∃ a ∈ T, dist z a < r * massRadius μ a)
    (hmax : ∀ a ∈ T, massRadius μ a ≤ ρs) :
    3 / (64 * r ^ 2) ≤ ∑ a ∈ T.filter (fun a ↦ t / 8 < dist a b ∧ dist a b < 2 * t),
      massRadius μ a * ρs / ‖a - b‖ ^ 2 := by
  classical
  set C := T.filter (fun a ↦ t / 8 < dist a b ∧ dist a b < 2 * t) with hC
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
    have hρa0 := massRadius_nonneg μ a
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
    have hρa := hmax a haT
    have hρa0 := massRadius_nonneg μ a
    have hab : 0 < ‖a - b‖ := by
      rw [← dist_eq_norm]
      linarith
    have hab2 : ‖a - b‖ ^ 2 ≤ 4 * t ^ 2 := by
      rw [← dist_eq_norm]
      nlinarith [dist_nonneg (x := a) (y := b)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : massRadius μ a ^ 2 * ‖a - b‖ ^ 2 ≤ massRadius μ a * ρs * (4 * t ^ 2) := by
      calc massRadius μ a ^ 2 * ‖a - b‖ ^ 2 ≤ massRadius μ a * ρs * ‖a - b‖ ^ 2 := by
            rw [sq (massRadius μ a)]
            gcongr
        _ ≤ massRadius μ a * ρs * (4 * t ^ 2) := by gcongr
    have hpr : 0 ≤ Real.pi * r ^ 2 := by positivity
    calc Real.pi * (r * massRadius μ a) ^ 2 * ‖a - b‖ ^ 2
        = Real.pi * r ^ 2 * (massRadius μ a ^ 2 * ‖a - b‖ ^ 2) := by ring
      _ ≤ Real.pi * r ^ 2 * (massRadius μ a * ρs * (4 * t ^ 2)) := by gcongr
      _ = massRadius μ a * ρs * (4 * Real.pi * r ^ 2 * t ^ 2) := by ring
  calc 3 / (64 * r ^ 2) = (3 * Real.pi * t ^ 2 / 16) / (4 * Real.pi * r ^ 2 * t ^ 2) := by
        field_simp
        ring
    _ ≤ (∑ a ∈ C, Real.pi * (r * massRadius μ a) ^ 2) / (4 * Real.pi * r ^ 2 * t ^ 2) := by
        gcongr
    _ = ∑ a ∈ C, Real.pi * (r * massRadius μ a) ^ 2 / (4 * Real.pi * r ^ 2 * t ^ 2) :=
        Finset.sum_div _ _ _
    _ ≤ ∑ a ∈ C, massRadius μ a * ρs / ‖a - b‖ ^ 2 := Finset.sum_le_sum hterm

/-- The geometric half of Theorem 31 for `r ≥ 1` and the covering in pointwise form. -/
private theorem exists_sum_gt_aux {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hΛ : IsRhoSeparatedWith μ δ Λ) {r : ℝ} (hr : 1 ≤ r)
    (hcov : ∀ z, ∃ a ∈ Λ, dist z a < r * massRadius μ a) (S : ℝ) :
    ∃ b ∈ Λ, ∃ F : Finset ℂ, (↑F : Set ℂ) ⊆ Λ ∧ b ∉ F ∧
      S < ∑ a ∈ F, massRadius μ a * massRadius μ b / ‖a - b‖ ^ 2 := by
  classical
  have hr0 : 0 < r := by linarith
  obtain ⟨A, γ, hA, hγ, hcor⟩ := corollary3 Cd
  obtain ⟨C₀, η, β, hC₀, -, hβ, hβ1, hrem⟩ := remark1_five hμ
  have hρ0 : 0 < massRadius μ 0 := hμ.massRadius_pos 0
  set B := C₀ + massRadius μ 0 + 1 with hB
  have hBpos : 0 < B := by positivity
  set B' := A * r ^ γ * B with hB'
  have hArγ : 0 < A * r ^ γ := by positivity
  have hB'pos : 0 < B' := by positivity
  have hgrowth : ∀ M : ℝ, 1 ≤ M → ∀ w : ℂ, ‖w‖ < M → massRadius μ w ≤ B * M ^ β := by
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
  have hcomp : ∀ a w : ℂ, dist w a < r * massRadius μ a →
      massRadius μ a ≤ A * r ^ γ * massRadius μ w := by
    intro a w h
    have h1 := (hcor μ hμ a w r hr (by rw [dist_comm]; exact h.le)).2
    rwa [div_le_iff₀ (hμ.massRadius_pos w)] at h1
  set K : ℕ := ⌈S * (64 * r ^ 2) / 3⌉₊ with hK
  set X : ℝ := 16 ^ (K + 1) * r * B' with hX
  have hX0 : 0 < X := by positivity
  set M : ℝ := max 1 (X ^ (1 - β)⁻¹) with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  have hXM : X * M ^ β ≤ M := by
    have h1 : X ≤ M ^ (1 - β) := by
      calc X = (X ^ (1 - β)⁻¹) ^ (1 - β) := by
            rw [← Real.rpow_mul hX0.le, inv_mul_cancel₀ (by linarith), Real.rpow_one]
        _ ≤ M ^ (1 - β) :=
            Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by linarith)
    calc X * M ^ β ≤ M ^ (1 - β) * M ^ β := by gcongr
      _ = M := by rw [← Real.rpow_add hM0]; simp
  set AM : Set ℂ := {a ∈ Λ | ∃ z, ‖z‖ < M ∧ dist z a < r * massRadius μ a} with hAM
  have hAMρ : ∀ a ∈ AM, massRadius μ a ≤ B' * M ^ β := by
    rintro a ⟨-, z, hz, hza⟩
    have h1 := hcomp a z hza
    have h2 := hgrowth M hM1 z hz
    calc massRadius μ a ≤ A * r ^ γ * massRadius μ z := h1
      _ ≤ A * r ^ γ * (B * M ^ β) := by gcongr
      _ = B' * M ^ β := by ring
  have hAMfin : AM.Finite := by
    set R' := max 1 ((M + r * (B' * M ^ β)) / massRadius μ 0) with hR'
    obtain ⟨Cc, s, -, -, hcnt⟩ := countRho_le Cd δ hδ
    have h1 := hcnt μ hμ Λ hΛ 0 R' (le_max_left _ _)
    have hfin : (Λ ∩ rhoClosedBall μ 0 R').Finite := by
      rw [← Set.encard_ne_top_iff]
      intro htop
      simp only [countRho] at h1
      rw [htop] at h1
      simp at h1
    refine hfin.subset fun a ha ↦ ⟨ha.1, ?_⟩
    have hρa := hAMρ a ha
    obtain ⟨z, hz, hza⟩ := ha.2
    show dist a 0 ≤ R' * massRadius μ 0
    have h2 : (M + r * (B' * M ^ β)) / massRadius μ 0 ≤ R' := le_max_right _ _
    rw [div_le_iff₀ hρ0] at h2
    have h3 : dist a 0 ≤ dist a z + dist z 0 := dist_triangle _ _ _
    rw [dist_zero_right, dist_comm] at h3
    have h4 : r * massRadius μ a ≤ r * (B' * M ^ β) := mul_le_mul_of_nonneg_left hρa hr0.le
    rw [dist_zero_right] at h3 ⊢
    linarith
  have hAMne : AM.Nonempty := by
    obtain ⟨a, ha, h0a⟩ := hcov 0
    exact ⟨a, ha, 0, by simpa using hM0, h0a⟩
  set T := hAMfin.toFinset with hT
  obtain ⟨b, hbT, hbmax⟩ := T.exists_max_image (massRadius μ) (hAMfin.toFinset_nonempty.2 hAMne)
  have hbAM : b ∈ AM := hAMfin.mem_toFinset.1 hbT
  have hρsle : massRadius μ b ≤ B' * M ^ β := hAMρ b hbAM
  obtain ⟨hbΛ, w, hw, hwb⟩ := hbAM
  have hρs : 0 < massRadius μ b := hμ.massRadius_pos b
  have hcovT : ∀ z, ‖z‖ < M → ∃ a ∈ T, dist z a < r * massRadius μ a := by
    intro z hz
    obtain ⟨a, ha, hza⟩ := hcov z
    exact ⟨a, hAMfin.mem_toFinset.2 ⟨ha, z, hz, hza⟩, hza⟩
  set t : ℕ → ℝ := fun k ↦ 16 ^ k * (16 * r * massRadius μ b) with ht
  set cover : ℕ → Finset ℂ :=
    fun k ↦ T.filter (fun a ↦ t k / 8 < dist a b ∧ dist a b < 2 * t k) with hcover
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
          Finset.sum_le_sum fun k hk ↦ geom_scale T hr0 hM0 hw hwb hρs (ht1 k) (htM k hk) hcovT
            (fun a ha ↦ hbmax a ha)

/-- **The geometric half of Theorem 31** (p. 895): if the discs `D^r(λ)` of a `ρ`-separated `Λ`
cover `ℂ`, the partial sums of (15) are unbounded. -/
theorem exists_sum_massRadius_mul_div_sq_gt {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) {r : ℝ}
    (hcov : ⋃ a ∈ Λ, rhoBall μ a r = univ) (S : ℝ) :
    ∃ b ∈ Λ, ∃ F : Finset ℂ, (↑F : Set ℂ) ⊆ Λ ∧ b ∉ F ∧
      S < ∑ a ∈ F, massRadius μ a * massRadius μ b / ‖a - b‖ ^ 2 := by
  obtain ⟨δ, hδ, hΛ⟩ := hsep
  refine exists_sum_gt_aux hμ hδ hΛ (le_max_right r 1) (fun z ↦ ?_) S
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

/-! ## Corollary 32 -/

/-- **Corollary 32** (p. 895): deleting finitely many points of a sampling sequence leaves a
sampling sequence. -/
theorem corollary32 {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hS : IsSampling φ μ p Λ) {F : Set ℂ}
    (hF : F.Finite) : IsSampling φ μ p (Λ \ F) := sorry

/-! ## Beurling's `σ` and Lemma 33 -/

/-- **Beurling's `σ^p_φ(z, Λ)`** (paper, p. 896, after [Beu, pp. 352–354]):
`sup {|f(z)| e^{-φ(z)} : ‖f‖_{F^p_φ} ≤ 1, f|Λ ≡ 0}`. -/
def beurlingSigma (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (z : ℂ) (Λ : Set ℂ) : ℝ≥0∞ :=
  ⨆ (f : ℂ → ℂ) (_ : MemFock φ μ p f ∧ fockNorm φ μ p f ≤ 1 ∧ ∀ a ∈ Λ, f a = 0),
    ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))

/-- `σ^p_φ(z, Λ) > 0` for interpolating `Λ` and `z ∉ Λ` (p. 896; uses Theorem 31). -/
theorem beurlingSigma_pos {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hI : IsInterpolating φ μ p Λ) {z : ℂ}
    (hz : z ∉ Λ) : 0 < beurlingSigma φ μ p z Λ := by
  have hU : ¬ IsUniquenessSet φ μ p Λ := fun hU ↦
    theorem31 φ μ hφ p hp Λ ⟨isSampling_of_isInterpolating_of_isUniquenessSet hφ hp hI hU, hI⟩
  simp only [IsUniquenessSet, not_forall] at hU
  obtain ⟨f, hfm, hf0, hfne⟩ := hU
  obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
    by_contra h
    exact hfne (funext fun ζ ↦ not_not.1 fun hζ ↦ h ⟨ζ, hζ⟩)
  obtain ⟨k, q, hq, hqz, hfq⟩ := exists_eq_pow_mul_of_ne_zero hfm.1 hw z
  have hqm : MemFock φ μ p q := memFock_of_eq_pow_mul hφ hfm hq hfq
  have hq0 : ∀ a ∈ Λ, q a = 0 := fun a ha ↦ by
    have h := hf0 a ha
    rw [hfq a] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (sub_ne_zero.2 fun h ↦ hz (h ▸ ha)))
  set N := (fockNorm φ μ p q).toReal with hN
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  set c : ℂ := (((N + 1)⁻¹ : ℝ) : ℂ) with hc
  have hcn : ‖c‖ = (N + 1)⁻¹ := by
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hcm : MemFock φ μ p (fun ζ ↦ c * q ζ) :=
    ⟨hq.const_mul c, by rw [fockNorm_const_mul]; exact ENNReal.mul_lt_top enorm_lt_top hqm.2⟩
  have hcle : fockNorm φ μ p (fun ζ ↦ c * q ζ) ≤ 1 := by
    rw [fockNorm_const_mul, ← ENNReal.ofReal_toReal hqm.2.ne, ← hN, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _), hcn]
    refine ENNReal.ofReal_le_one.2 ?_
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  simp only [beurlingSigma]
  refine lt_of_lt_of_le ?_ (le_iSup₂_of_le (fun ζ ↦ c * q ζ)
    ⟨hcm, hcle, fun a ha ↦ by simp [hq0 a ha]⟩ le_rfl)
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact_mod_cast (inv_pos.2 (by linarith : (0 : ℝ) < N + 1)).ne'
  refine ENNReal.ofReal_pos.2 (mul_pos ?_ (Real.exp_pos _))
  exact norm_pos_iff.2 (mul_ne_zero hc0 hqz)

/-- **Beurling's insertion bound** ([Beu, Lemma 4, p. 353]; paper, proof of Lemma 33):
`M(Λ ∪ {z}) ≤ M(Λ) + (1 + C₀ M(Λ)) / c` whenever `σ(z, Λ) > c > 0`, where `C₀` bounds the
point evaluation at `z` (`C₀ = 1` for `p = ∞`; the paper's `(1 + 2M)/σ` is the case `C₀ = 1`).
(`hφ` makes the triangle inequality `fockNorm_add_le` of M07 available.) -/
theorem beurling_insert {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ} {M C₀ c : ℝ≥0}
    {z : ℂ} (hφ : Continuous φ) (hp : 1 ≤ p) (hM : IsInterpolatingWith φ μ p Λ M)
    (hC₀ : ∀ f : ℂ → ℂ, MemFock φ μ p f →
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ C₀ * fockNorm φ μ p f)
    (hc : 0 < c) (hσ : (c : ℝ≥0∞) < beurlingSigma φ μ p z Λ) :
    IsInterpolatingWith φ μ p (insert z Λ) (M + (1 + C₀ * M) / c) := by
  rw [beurlingSigma, lt_iSup_iff] at hσ
  obtain ⟨g, hg⟩ := hσ
  rw [lt_iSup_iff] at hg
  obtain ⟨⟨hgm, hgn, hg0⟩, hgz⟩ := hg
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  intro v hv
  have hvΛ : seqNorm φ p Λ v ≤ seqNorm φ p (insert z Λ) v := seqNorm_mono (subset_insert z Λ) v
  have hvz : ENNReal.ofReal (‖v z‖ * Real.exp (-φ z)) ≤ seqNorm φ p (insert z Λ) v :=
    ofReal_le_seqNorm hp0 (mem_insert z Λ) v
  obtain ⟨f, hf, hfΛ, hfn⟩ := hM v (hvΛ.trans_lt hv)
  set s := seqNorm φ p (insert z Λ) v with hs_def
  have hs_top : s ≠ ∞ := hv.ne
  have hc' : (0 : ℝ) < c := hc
  have hgz' : (c : ℝ) < ‖g z‖ * Real.exp (-φ z) := by
    rw [← ENNReal.ofReal_coe_nnreal] at hgz
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 hgz).1
  have hgz0 : g z ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_mul] at hgz'
    exact absurd hgz' (not_lt.2 hc'.le)
  set k : ℂ := (v z - f z) / g z with hk
  have hvz' : ‖v z‖ * Real.exp (-φ z) ≤ s.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hs_top).1 hvz
  have hfn' : fockNorm φ μ p f ≤ M * s := hfn.trans (by gcongr)
  have hfz : ‖f z‖ * Real.exp (-φ z) ≤ (C₀ : ℝ) * M * s.toReal := by
    have h1 : ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ (C₀ : ℝ≥0∞) * (M * s) :=
      (hC₀ f hf).trans (by gcongr)
    have h2 : (C₀ : ℝ≥0∞) * (M * s) = ENNReal.ofReal ((C₀ : ℝ) * M * s.toReal) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_toReal hs_top, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
        mul_assoc]
    rw [h2] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have hkle : ‖k‖ ≤ ((1 + C₀ * M) / c : ℝ≥0) * s.toReal := by
    have hE := Real.exp_pos (-φ z)
    have hgpos : 0 < ‖g z‖ := norm_pos_iff.2 hgz0
    have hst : 0 ≤ s.toReal := ENNReal.toReal_nonneg
    rw [hk, norm_div, div_le_iff₀ hgpos]
    have h3 : ‖v z - f z‖ * Real.exp (-φ z) ≤ (1 + (C₀ : ℝ) * M) * s.toReal := by
      have := norm_sub_le (v z) (f z)
      nlinarith
    have h4 : (1 + (C₀ : ℝ) * M) * s.toReal ≤
        (1 + (C₀ : ℝ) * M) / c * s.toReal * (‖g z‖ * Real.exp (-φ z)) := by
      calc (1 + (C₀ : ℝ) * M) * s.toReal = (1 + (C₀ : ℝ) * M) / c * s.toReal * c := by
            field_simp
        _ ≤ _ := by gcongr
    push_cast
    have h5 : ‖v z - f z‖ ≤ (1 + (C₀ : ℝ) * M) / c * s.toReal * ‖g z‖ := by
      by_contra hcon
      have hcon := not_le.1 hcon
      have := mul_lt_mul_of_pos_right hcon hE
      nlinarith
    exact h5
  have hbound : fockNorm φ μ p (fun ζ ↦ f ζ + k * g ζ) ≤
      ((M + (1 + C₀ * M) / c : ℝ≥0) : ℝ≥0∞) * s :=
    calc fockNorm φ μ p (fun ζ ↦ f ζ + k * g ζ)
          ≤ fockNorm φ μ p f + fockNorm φ μ p (fun ζ ↦ k * g ζ) := fockNorm_add_le μ hp _ _
        _ = fockNorm φ μ p f + ‖k‖ₑ * fockNorm φ μ p g := by rw [fockNorm_const_mul]
        _ ≤ M * s + ENNReal.ofReal (((1 + C₀ * M) / c : ℝ≥0) * s.toReal) * 1 := by
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal hkle
        _ = ((M + (1 + C₀ * M) / c : ℝ≥0) : ℝ≥0∞) * s := by
            rw [mul_one, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hs_top,
              ENNReal.ofReal_coe_nnreal, ENNReal.coe_add, add_mul]
  refine ⟨fun ζ ↦ f ζ + k * g ζ, ⟨hf.1.add (hgm.1.const_mul k),
    hbound.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hv)⟩, ?_, hbound⟩
  intro a ha
  rcases mem_insert_iff.1 ha with rfl | ha
  · simp only [hk, div_mul_cancel₀ _ hgz0, add_sub_cancel]
  · simp only [hfΛ a ha, hg0 a ha, mul_zero, add_zero]

/-- **Lemma 33**, first part (p. 896), for general doubling weights.  (For `z ∈ Λ` there is
nothing to prove, so the printed hypothesis `z ∉ Λ` is dropped.) -/
theorem isInterpolating_insert {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hI : IsInterpolating φ μ p Λ) (z : ℂ) :
    IsInterpolating φ μ p (insert z Λ) := by
  by_cases hz : z ∈ Λ
  · rwa [insert_eq_of_mem hz]
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨M, hM⟩ := IsInterpolating.exists_isInterpolatingWith hφ hp hI
  obtain ⟨C, -, hev⟩ := norm_le_fockNorm Cd
  obtain ⟨c, hc0, hcσ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (beurlingSigma_pos hφ hp hI hz)
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  exact (beurling_insert (C₀ := C.toNNReal) hφc hp hM
    (fun f hf ↦ hev φ μ hφ hμ.doublingWith p hp f hf.1 z) (ENNReal.coe_pos.1 hc0)
    hcσ).isInterpolating

/-- Translation invariance of `σ` (Lemma 22(b) applied to the competitors), for the standard
translate `τ_x = tau x (ρ(x))` (M11) and any entire `H`. -/
theorem beurlingSigma_transl {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℂ) {H : ℂ → ℂ} (hH : Differentiable ℂ H) (p : ℝ≥0∞) (z : ℂ) (Λ : Set ℂ) :
    beurlingSigma (fun ζ ↦ φ (tau x (massRadius (densityMeasure w) x) ζ) - (H ζ).re)
        (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) p z
        (tau x (massRadius (densityMeasure w) x) ⁻¹' Λ) =
      beurlingSigma φ (densityMeasure w) p (tau x (massRadius (densityMeasure w) x) z) Λ := by
  have hs : 0 < massRadius (densityMeasure w) x :=
    (hφ.doublingWeight.isDoublingMeasure hφ.doublingWith).massRadius_pos x
  have hHm : Measurable H := hH.continuous.measurable
  have hval : ∀ f : ℂ → ℂ,
      ‖transOp x (massRadius (densityMeasure w) x) H f z‖ *
          Real.exp (-(φ (tau x (massRadius (densityMeasure w) x) z) - (H z).re)) =
        ‖f (tau x (massRadius (densityMeasure w) x) z)‖ *
          Real.exp (-φ (tau x (massRadius (densityMeasure w) x) z)) :=
    fun f ↦ norm_transOp_mul_exp (φ := φ)
      (ψ := fun ζ ↦ φ (tau x (massRadius (densityMeasure w) x) ζ) - (H ζ).re) (fun ζ ↦ by ring) f z
  simp only [beurlingSigma]
  apply le_antisymm
  · refine iSup₂_le fun g hg ↦ ?_
    obtain ⟨hgm, hgn, hg0⟩ := hg
    have hTf : transOp x (massRadius (densityMeasure w) x) H
        (transOpInv x (massRadius (densityMeasure w) x) H g) = g :=
      transOp_transOpInv x hs.ne' H g
    have hfm : MemFock φ (densityMeasure w) p
        (transOpInv x (massRadius (densityMeasure w) x) H g) := by
      rw [← memFock_transl_iff hφ x hH p, hTf]
      exact hgm
    have hfn : fockNorm φ (densityMeasure w) p
        (transOpInv x (massRadius (densityMeasure w) x) H g) ≤ 1 := by
      rw [← fockNorm_transl hφ x hHm p, hTf]
      exact hgn
    have hf0 : ∀ a ∈ Λ, transOpInv x (massRadius (densityMeasure w) x) H g a = 0 := by
      intro a ha
      simp only [transOpInv]
      rw [hg0 _ (by simp only [mem_preimage, tau_tauInv x hs.ne', ha]), zero_mul]
    refine le_iSup₂_of_le (transOpInv x (massRadius (densityMeasure w) x) H g)
      ⟨hfm, hfn, hf0⟩ (le_of_eq ?_)
    rw [← hval, hTf]
  · refine iSup₂_le fun f hf ↦ ?_
    obtain ⟨hfm, hfn, hf0⟩ := hf
    refine le_iSup₂_of_le (transOp x (massRadius (densityMeasure w) x) H f)
      ⟨(memFock_transl_iff hφ x hH p f).2 hfm, (fockNorm_transl hφ x hHm p f).le.trans hfn,
        fun a ha ↦ by simp only [transOp, hf0 _ ha, zero_mul]⟩ (le_of_eq ?_)
    rw [hval]

/-- The lower bound for `σ` in the proof of Lemma 33 (p. 896): `σ(z, Λ) ≥ A > 0` whenever
`|z - λ| ≥ ε ρ(z)` for all `λ ∈ Λ` (the paper's `d_φ(z, Λ) ≥ ε`). -/
theorem lemma33_beurlingSigma {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsRegularWeight φ w Cd K) (hp : 1 ≤ p)
    (hI : IsInterpolating φ (densityMeasure w) p Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ≥0, 0 < A ∧ ∀ z : ℂ, (∀ a ∈ Λ, ε * massRadius (densityMeasure w) z ≤ dist z a) →
      (A : ℝ≥0∞) < beurlingSigma φ (densityMeasure w) p z Λ := sorry

/-- **Lemma 33** (p. 896).  Adding a point to an interpolating sequence gives an interpolating
sequence, and at `ρ`-distance `≥ ε` the interpolation constant grows at most by a constant
factor: `M(Λ ∪ {z}) ≤ C (1 + M(Λ))`.  (The printed `C M(Λ)` fails for `Λ = ∅`, where `M(∅) = 0`.) -/
theorem lemma33 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsRegularWeight φ w Cd K) (hp : 1 ≤ p)
    (hI : IsInterpolating φ (densityMeasure w) p Λ) :
    (∀ z ∉ Λ, IsInterpolating φ (densityMeasure w) p (insert z Λ)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ≥0, ∀ M : ℝ≥0, IsInterpolatingWith φ (densityMeasure w) p Λ M →
        ∀ z : ℂ, (∀ a ∈ Λ, ε * massRadius (densityMeasure w) z ≤ dist z a) →
          IsInterpolatingWith φ (densityMeasure w) p (insert z Λ) (C * (1 + M)) := sorry

/-- **Lemma 33, uniform version for finite sets** (needed in the proof of Lemma 45, p. 909):
adding at most `N` points, `ε`-separated from each other and from `Λ`
(`ε ρ(b) ≤ |a - b|`), gives an interpolating sequence with constant `C (1 + M)`, where
`C = C(N, ε, Λ)` does not depend on the added points nor on the interpolation constant `M` of `Λ`.
(No bound on the diameter of the added set is needed.) -/
theorem lemma33_uniform {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsRegularWeight φ w Cd K) (hp : 1 ≤ p)
    (hI : IsInterpolating φ (densityMeasure w) p Λ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ M : ℝ≥0, IsInterpolatingWith φ (densityMeasure w) p Λ M →
      ∀ F : Finset ℂ, F.card ≤ N →
        (∀ b ∈ F, ∀ a ∈ Λ ∪ ↑F, a ≠ b → ε * massRadius (densityMeasure w) b ≤ dist a b) →
        IsInterpolatingWith φ (densityMeasure w) p (Λ ∪ ↑F) (C * (1 + M)) := sorry

end MMO
