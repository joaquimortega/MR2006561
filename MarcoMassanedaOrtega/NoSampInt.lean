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

/-! ## Theorem 31 -/

/-- **The key estimate (15)** (p. 894): if `Λ` is sampling and interpolating, then
`sup_{λ* ∈ Λ} ∑_{λ ≠ λ*} ρ(λ) ρ(λ*) / |λ - λ*|² < ∞`, in the form of a bound on all finite partial
sums (the series of the paper's auxiliary function `F` need not converge). -/
theorem sum_massRadius_mul_div_sq_le {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hS : IsSampling φ μ p Λ)
    (hI : IsInterpolating φ μ p Λ) :
    ∃ S : ℝ, ∀ b ∈ Λ, ∀ F : Finset ℂ, (↑F : Set ℂ) ⊆ Λ → b ∉ F →
      ∑ a ∈ F, massRadius μ a * massRadius μ b / ‖a - b‖ ^ 2 ≤ S := sorry

/-- **The geometric half of Theorem 31** (p. 895): if the discs `D^r(λ)` of a `ρ`-separated `Λ`
cover `ℂ`, the partial sums of (15) are unbounded. -/
theorem exists_sum_massRadius_mul_div_sq_gt {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) {r : ℝ}
    (hcov : ⋃ a ∈ Λ, rhoBall μ a r = univ) (S : ℝ) :
    ∃ b ∈ Λ, ∃ F : Finset ℂ, (↑F : Set ℂ) ⊆ Λ ∧ b ∉ F ∧
      S < ∑ a ∈ F, massRadius μ a * massRadius μ b / ‖a - b‖ ^ 2 := sorry

/-- **Theorem 31** (paper, p. 894).  There is no sequence that is both sampling and
interpolating for `F^p_φ`, `p ∈ [1, ∞]`. -/
theorem theorem31 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (Λ : Set ℂ) :
    ¬ (IsSampling φ μ p Λ ∧ IsInterpolating φ μ p Λ) := sorry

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
