import MarcoMassanedaOrtega.SampInt.Basic

/-!
# M13, part 1 — Preliminary properties of sampling and interpolating sequences
(paper, §4 and §4.1, pp. 890–894)

Blueprint: `blueprint/M13_SampInt.md`.

* The interpolation constant (`IsInterpolating.exists_isInterpolatingWith`, Baire category
  in `ℓ^p(Λ)`; the paper's "closed graph theorem", p. 864).
* Lemma 27 (a)–(d), with gradient-free proofs.
* The two transfer lemmas between a weak limit and its approximants
  (`exists_approx_of_tendstoWeak`, limit → approximants, via Theorem C in `L^p(σ)`;
  `isInterpolatingWith_of_tendstoWeak`, approximants → limit, via normal families and Fatou),
  and Proposition 28 (a), (b) in the abstract form (`isSampling_of_tendstoWeak`) and as printed.
* Lemma 29 and Corollary 30 (Beurling's characterisation of `Samp F^∞_φ`).

Lemma 27 and the interpolation constant are stated for general doubling weights (they are used
in Theorem 31, which is a main statement for general weights); everything involving weak
limits is stated for regular weights (`IsRegularWeight`, blueprint README §2.7).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-- `Λ` is a *uniqueness set* for `F^p_φ`: the only `f ∈ F^p_φ` vanishing on `Λ` is `0`. -/
def IsUniquenessSet (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (Λ : Set ℂ) : Prop :=
  ∀ f : ℂ → ℂ, MemFock φ μ p f → (∀ a ∈ Λ, f a = 0) → f = 0

theorem isSampling_iff_exists_isSamplingWith (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞)
    (Λ : Set ℂ) : IsSampling φ μ p Λ ↔ ∃ C : ℝ≥0, 0 < C ∧ IsSamplingWith φ μ p Λ C := Iff.rfl

theorem IsInterpolatingWith.isInterpolating {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞}
    {Λ : Set ℂ} {M : ℝ≥0} (h : IsInterpolatingWith φ μ p Λ M) : IsInterpolating φ μ p Λ :=
  fun v hv ↦ (h v hv).imp fun _ hf ↦ ⟨hf.1, hf.2.1⟩

/-- **The interpolation constant** (paper, p. 864): an interpolating sequence interpolates with
a bound `‖f‖ ≤ M ‖v‖`.  Proof by the Baire category theorem in `ℓ^p(Λ)`, normal families and
Fatou's lemma. -/
theorem IsInterpolating.exists_isInterpolatingWith {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞}
    {Λ : Set ℂ} (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsInterpolating φ μ p Λ) :
    ∃ M : ℝ≥0, IsInterpolatingWith φ μ p Λ M :=
  SampIntAux.exists_isInterpolatingWith_of_isInterpolating hφ hp h

/-- A sampling sequence is a uniqueness set.  (The weight hypothesis matters: for `μ = 0` the
measure `σ` vanishes and `∅` is sampling for every `p < ∞`.) -/
theorem IsSampling.isUniquenessSet {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (h : IsSampling φ μ p Λ) : IsUniquenessSet φ μ p Λ := by
  intro f hf hzero
  obtain ⟨C, hC, hS⟩ := h
  rcases eq_or_ne p 0 with rfl | hp0
  · -- for `p = 0` there is no sampling sequence: `seqNorm = 1`, `fockNorm = 0`
    have h1 := (hS f hf).1 (by simp)
    have hseq : seqNorm φ 0 Λ f = 1 := by simp [seqNorm]
    have hfock : fockNorm φ μ 0 f = 0 := by
      rw [fockNorm_of_ne_top (by simp), eLpNorm_exponent_zero]
      exact (hf.1.continuous.mul (continuous_ofReal.comp (Real.continuous_exp.comp
        (SampIntAux.continuous_of_isDoublingWeight hφ).neg))).aestronglyMeasurable
    rw [hseq, hfock, mul_one, nonpos_iff_eq_zero, ENNReal.inv_eq_zero] at h1
    exact absurd h1 ENNReal.coe_ne_top
  have hseq : seqNorm φ p Λ f = 0 := (seqNorm_eq_zero_iff hp0).2 hzero
  have h0 : fockNorm φ μ p f = 0 := by
    have := (hS f hf).2
    rwa [hseq, mul_zero, nonpos_iff_eq_zero] at this
  exact SampIntAux.eq_zero_of_fockNorm_eq_zero hφ hp0 hf.1.continuous h0


/-! ## Lemma 27 -/

/-- **Lemma 27(a)**, uniform form: an interpolating sequence with constant `M` is
`δ`-separated, `δ = δ(Cd, p, M)`. -/
theorem lemma27a_uniform (Cd : ℝ≥0) (p : ℝ≥0∞) (hp : 1 ≤ p) (M : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ Λ : Set ℂ, IsInterpolatingWith φ μ p Λ M → IsRhoSeparatedWith μ δ Λ := by
  obtain ⟨C₁, hC₁, h19⟩ := lemma19c Cd (1 / 2) 1 one_pos (by norm_num)
  set B : ℝ := max 1 (C₁ * M) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  have hCB : C₁ * M ≤ B := le_max_right _ _
  refine ⟨1 / (4 * B), by positivity, fun φ μ hφ hd Λ hI ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hφc := SampIntAux.continuous_of_isDoublingWeight hφ
  have hexp : Continuous fun z ↦ (Real.exp (-φ z) : ℂ) :=
    continuous_ofReal.comp (Real.continuous_exp.comp hφc.neg)
  have key : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → 1 / (4 * B) * massRadius μ a ≤ dist a b := by
    intro a ha b hb hab
    have hρ := hμ.massRadius_pos a
    by_contra hlt
    rw [not_le] at hlt
    have h4B : 1 / (4 * B) ≤ 1 / 4 := by gcongr; linarith
    have hab4 : dist a b < massRadius μ a / 4 := by nlinarith
    have hd0 : 0 < dist a b := dist_pos.2 hab
    set v : ℂ → ℂ := fun z ↦ if z = a then (Real.exp (φ a) : ℂ) else 0 with hv
    have hva : v a = Real.exp (φ a) := by simp [hv]
    have hvs : seqNorm φ p Λ v ≤ 1 := by
      refine (SampIntAux.seqNorm_le_of_eq_zero_of_ne hp0 (a := a)
        fun z _ hz ↦ by simp [hv, hz]).trans ?_
      rw [hva, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
    obtain ⟨f, hf, hfi, hfb⟩ := hI v (hvs.trans_lt ENNReal.one_lt_top)
    have hfa : f a = Real.exp (φ a) := by rw [hfi a ha, hva]
    have hfb0 : f b = 0 := by rw [hfi b hb]; simp [hv, Ne.symm hab]
    have hg := SampIntAux.differentiable_dslope hf.1 b
    have hga : dslope f b a = f a / (a - b) := by
      rw [dslope_of_ne _ hab, slope_def_field, hfb0, sub_zero]
    have h1 := h19 φ μ hφ hd p hp (dslope f b) a hg.differentiableOn
    have hlhs : ‖dslope f b a‖ * Real.exp (-φ a) = 1 / dist a b := by
      rw [hga, hfa, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← dist_eq_norm, div_mul_eq_mul_div, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    set ann := rhoBall μ a 1 \ rhoBall μ a (1 / 2) with hann_def
    have hann : ∀ z ∈ ann, ‖dslope f b z * (Real.exp (-φ z) : ℂ)‖ ≤
        4 / massRadius μ a * ‖f z * (Real.exp (-φ z) : ℂ)‖ := by
      intro z hz
      have hz2 : massRadius μ a / 2 ≤ dist z a := by
        have := hz.2
        simp only [rhoBall, mem_ball, not_lt] at this
        linarith
      have hzb : massRadius μ a / 4 < dist z b := by
        have := dist_triangle z b a
        rw [dist_comm b a] at this
        linarith
      have hzb' : z ≠ b := fun h ↦ by rw [h, dist_self] at hzb; linarith
      rw [dslope_of_ne _ hzb', slope_def_field, hfb0, sub_zero, norm_mul, norm_mul, norm_div,
        ← dist_eq_norm]
      have hle : ‖f z‖ / dist z b ≤ 4 / massRadius μ a * ‖f z‖ := by
        rw [div_le_iff₀ (by linarith)]
        calc ‖f z‖ = 4 / massRadius μ a * ‖f z‖ * (massRadius μ a / 4) := by field_simp
          _ ≤ 4 / massRadius μ a * ‖f z‖ * dist z b := by gcongr
      calc ‖f z‖ / dist z b * ‖(Real.exp (-φ z) : ℂ)‖
          ≤ 4 / massRadius μ a * ‖f z‖ * ‖(Real.exp (-φ z) : ℂ)‖ := by gcongr
        _ = _ := by ring
    have h2 : eLpNorm (fun w ↦ dslope f b w * (Real.exp (-φ w) : ℂ)) p
        ((sigmaMeasure μ).restrict ann) ≤
        ENNReal.ofReal (4 / massRadius μ a) * fockNorm φ μ p f := by
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (hg.continuous.mul hexp).aestronglyMeasurable
        (ae_restrict_of_forall_mem (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
          hann) p).trans ?_
      gcongr
      exact SampIntAux.eLpNorm_restrict_le_fockNorm hφc μ p hf.1.continuous ann
    have h3 : fockNorm φ μ p f ≤ M := (hfb.trans (by gcongr)).trans_eq (mul_one _)
    have h4 : ENNReal.ofReal (1 / dist a b) ≤
        ENNReal.ofReal (C₁ * (4 / massRadius μ a) * M) := by
      rw [← hlhs]
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc,
        ENNReal.ofReal_coe_nnreal]
      gcongr
      exact h2.trans (by gcongr)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    have h5 : 1 ≤ C₁ * M * 4 * (dist a b / massRadius μ a) := by
      have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ dist a b by positivity)
      rw [one_div_mul_cancel hd0.ne'] at this
      calc (1 : ℝ) ≤ C₁ * (4 / massRadius μ a) * M * dist a b := this
        _ = C₁ * M * 4 * (dist a b / massRadius μ a) := by ring
    have h6 : dist a b / massRadius μ a < 1 / (4 * B) := by
      rw [div_lt_iff₀ hρ]; linarith
    have h7 : C₁ * M * 4 * (dist a b / massRadius μ a) ≤ B * 4 * (dist a b / massRadius μ a) := by
      gcongr
    have h8 : B * 4 * (dist a b / massRadius μ a) < 1 := by
      calc B * 4 * (dist a b / massRadius μ a) < B * 4 * (1 / (4 * B)) := by gcongr
        _ = 1 := by field_simp
    linarith
  intro a ha b hb hab
  rw [mul_max_of_nonneg _ _ (by positivity)]
  exact max_le (key a ha b hb hab) (by rw [dist_comm]; exact key b hb a ha (Ne.symm hab))

/-- **Lemma 27(a)** (p. 891): interpolating sequences are `ρ`-separated. -/
theorem lemma27a {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsInterpolating φ μ p Λ) :
    IsRhoSeparated μ Λ := by
  obtain ⟨M, hM⟩ := IsInterpolating.exists_isInterpolatingWith hφ hp h
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨δ, hδ, hsep⟩ := lemma27a_uniform Cd p hp M
  exact ⟨δ, hδ, hsep φ μ hφ hd Λ hM⟩

/-- An interpolating uniqueness set is sampling (paper, p. 896: "otherwise `Λ` would also be
sampling"): the interpolant of `f|Λ` is `f` itself. -/
theorem isSampling_of_isInterpolating_of_isUniquenessSet {φ : ℂ → ℝ} {μ : Measure ℂ}
    {p : ℝ≥0∞} {Λ : Set ℂ} (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p)
    (hI : IsInterpolating φ μ p Λ) (hU : IsUniquenessSet φ μ p Λ) : IsSampling φ μ p Λ := by
  obtain ⟨δ, hδ, hsep⟩ := lemma27a hφ hp hI
  obtain ⟨M, hM⟩ := IsInterpolating.exists_isInterpolatingWith hφ hp hI
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨CB, hCB, hbes⟩ := bessel Cd δ hδ
  set C : ℝ≥0 := max (max M CB.toNNReal) 1 with hC
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
  have hMC : (M : ℝ≥0∞) ≤ C := by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
  have hBC : ENNReal.ofReal CB ≤ C := by
    rw [ENNReal.ofReal]
    exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨C, hC0, fun f hf ↦ ?_⟩
  have hs := hbes φ μ hφ hd Λ hsep p hp f hf.1
  have hsfin : seqNorm φ p Λ f < ∞ :=
    hs.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)
  obtain ⟨g, hg, hgi, hgb⟩ := hM f hsfin
  have hfg : f = g := by
    have hdiff : MemFock φ μ p (fun z ↦ f z + (-1 : ℂ) * g z) := by
      refine ⟨hf.1.add ((differentiable_const _).mul hg.1), ?_⟩
      refine (fockNorm_add_le μ hp _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hf.2, ?_⟩)
      rw [fockNorm_const_mul]
      simpa using hg.2
    have h0 := hU _ hdiff fun a ha ↦ by rw [hgi a ha]; ring
    funext z
    have := congrFun h0 z
    simp only [Pi.zero_apply] at this
    linear_combination this
  refine ⟨fun _ ↦ ?_, ?_⟩
  · have hCne : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC0.ne'
    calc (C : ℝ≥0∞)⁻¹ * seqNorm φ p Λ f ≤ (C : ℝ≥0∞)⁻¹ * (C * fockNorm φ μ p f) := by
          gcongr
          exact hs.trans (by gcongr)
      _ = fockNorm φ μ p f := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hCne ENNReal.coe_ne_top, one_mul]
  · calc fockNorm φ μ p f = fockNorm φ μ p g := by rw [← hfg]
      _ ≤ M * seqNorm φ p Λ f := hgb
      _ ≤ C * seqNorm φ p Λ f := by gcongr


/-- The counting bound in the proof of **Lemma 27(c)**: for `p < ∞`, a sampling sequence has at
most `N` points in every disc `D^r(z)`, for some `r > 0`. -/
theorem lemma27c_count {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hp' : p ≠ ∞) (h : IsSampling φ μ p Λ) :
    ∃ (r : ℝ) (N : ℕ), 0 < r ∧ ∀ z : ℂ, (Λ ∩ rhoBall μ z r).encard ≤ N := sorry

/-- **Lemma 27(c)** (p. 891): for `p < ∞`, a sampling sequence is a finite union of `ρ`-separated
sequences. -/
theorem lemma27c {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hp' : p ≠ ∞) (h : IsSampling φ μ p Λ) :
    IsFiniteUnionRhoSeparated μ Λ := sorry

/-- **Lemma 27(b)** (p. 891): a sampling sequence contains a `ρ`-separated sampling
subsequence. -/
theorem lemma27b {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsSampling φ μ p Λ) :
    ∃ Λ' ⊆ Λ, IsRhoSeparated μ Λ' ∧ IsSampling φ μ p Λ' := sorry

/-- **Lemma 27(d)** (p. 891): the discs `D^r(λ)`, `λ` in a `ρ`-separated sampling sequence,
cover `ℂ` for some `r > 0`. -/
theorem lemma27d {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsSampling φ μ p Λ)
    (hsep : IsRhoSeparated μ Λ) : ∃ r : ℝ, 0 < r ∧ ⋃ a ∈ Λ, rhoBall μ a r = univ := sorry

/-! ## Transfer between a weak limit and its approximants -/

/-- A smooth radial cut-off: `X = 1` on `‖z‖ ≤ R₁`, `X = 0` on `‖z‖ ≥ R₂`,
`|∂̄X| ≤ C₀/(R₂ - R₁)` (paper, proof of Proposition 28). -/
theorem exists_cutoff : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ R₁ R₂ : ℝ, 0 < R₁ → R₁ < R₂ →
    ∃ X : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) X ∧ (∀ z, 0 ≤ X z ∧ X z ≤ 1) ∧
      (∀ z, ‖z‖ ≤ R₁ → X z = 1) ∧ (∀ z, R₂ ≤ ‖z‖ → X z = 0) ∧
      ∀ z, ‖dbar (fun ζ ↦ (X ζ : ℂ)) z‖ ≤ C₀ / (R₂ - R₁) := sorry

/-- The product rule for `∂̄` with a smooth real cut-off (proof of Proposition 28(a)):
`∂̄(f X) = f ∂̄X` weakly on `ℂ` for `f` entire and `X` smooth.  (From the vendored
`OC.isWeakDbarSol_of_contDiffOn`, `OC.dbar_mul`, `OC.dbar_eq_zero_of_differentiableAt`.) -/
theorem isWeakDbarSol_mul_smooth {f : ℂ → ℂ} (hf : Differentiable ℂ f) {X : ℂ → ℝ}
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) :
    IsWeakDbarSol univ (fun z ↦ f z * (X z : ℂ)) (fun z ↦ f z * dbar (fun ζ ↦ (X ζ : ℂ)) z) :=
  sorry

/-- **Transfer from the limit to the approximants** (the construction in the proof of
Proposition 28(a), p. 892, and of Lemma 33, p. 897): a function `f ∈ F^p_{φ'}` of the limit space
is approximated, for `i` eventually, by `G ∈ F^p_{φs i}` with almost the same norm, almost
the same `ℓ^p` norm on the sets, and almost the same values on a given disc. -/
theorem exists_approx_of_tendstoWeak {ι : Type*} {l : Filter ι} {Λs : ι → Set ℂ}
    {φs ws : ι → ℂ → ℝ} {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K δ : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hreg : ∀ i, IsRegularWeight (φs i) (ws i) Cd K)
    (hreg' : IsRegularWeight φ' w' Cd K) (hδ : 0 < δ)
    (hsep : ∀ i, IsRhoSeparatedWith (densityMeasure (ws i)) δ (Λs i))
    (hlim : TendstoWeak Λs φs ws l Λ' φ' w') {f : ℂ → ℂ}
    (hf : MemFock φ' (densityMeasure w') p f) {η : ℝ} (hη : 0 < η) (R : ℝ) :
    ∀ᶠ i in l, ∃ G : ℂ → ℂ, MemFock (φs i) (densityMeasure (ws i)) p G ∧
      fockNorm φ' (densityMeasure w') p f ≤
        fockNorm (φs i) (densityMeasure (ws i)) p G + ENNReal.ofReal η ∧
      fockNorm (φs i) (densityMeasure (ws i)) p G ≤
        fockNorm φ' (densityMeasure w') p f + ENNReal.ofReal η ∧
      seqNorm (φs i) p (Λs i) G ≤ seqNorm φ' p Λ' f + ENNReal.ofReal η ∧
      ∀ z, ‖z‖ ≤ R → ‖G z - f z‖ ≤ η := sorry

/-- **Proposition 28(a), abstract form**: weak limits of uniformly separated sequences that are
sampling with a common constant are sampling. -/
theorem isSampling_of_tendstoWeak {ι : Type*} {l : Filter ι} [l.NeBot] {Λs : ι → Set ℂ}
    {φs ws : ι → ℂ → ℝ} {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K δ : ℝ} {p : ℝ≥0∞}
    {C : ℝ≥0} (hp : 1 ≤ p) (hreg : ∀ i, IsRegularWeight (φs i) (ws i) Cd K)
    (hreg' : IsRegularWeight φ' w' Cd K) (hδ : 0 < δ)
    (hsep : ∀ i, IsRhoSeparatedWith (densityMeasure (ws i)) δ (Λs i))
    (hS : ∀ i, IsSamplingWith (φs i) (densityMeasure (ws i)) p (Λs i) C)
    (hlim : TendstoWeak Λs φs ws l Λ' φ' w') :
    IsSampling φ' (densityMeasure w') p Λ' := sorry

/-- **Proposition 28(b), abstract form** (transfer from the approximants to the limit): weak
limits of sequences that are interpolating with a common constant `M` are interpolating with
the same constant. -/
theorem isInterpolatingWith_of_tendstoWeak {Λs : ℕ → Set ℂ} {φs ws : ℕ → ℂ → ℝ}
    {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {M : ℝ≥0} (hp : 1 ≤ p)
    (hreg : ∀ n, IsRegularWeight (φs n) (ws n) Cd K) (hreg' : IsRegularWeight φ' w' Cd K)
    (hI : ∀ n, IsInterpolatingWith (φs n) (densityMeasure (ws n)) p (Λs n) M)
    (hlim : TendstoWeak Λs φs ws atTop Λ' φ' w') :
    IsInterpolatingWith φ' (densityMeasure w') p Λ' M := sorry

/-- **Proposition 28(a)** (p. 892). -/
theorem proposition28a {φ w φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ}
    (hφ : IsRegularWeight φ w Cd K) (hp : 1 ≤ p) (hsep : IsRhoSeparated (densityMeasure w) Λ)
    (hS : IsSampling φ (densityMeasure w) p Λ) (hL : IsWeakLimit φ w Λ φ' w' Λ') :
    IsSampling φ' (densityMeasure w') p Λ' := sorry

/-- **Proposition 28(b)** (p. 892).  (The printed hypothesis "`Λ` `ρ`-separated" is automatic,
Lemma 27(a).) -/
theorem proposition28b {φ w φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ}
    (hφ : IsRegularWeight φ w Cd K) (hp : 1 ≤ p) (hI : IsInterpolating φ (densityMeasure w) p Λ)
    (hL : IsWeakLimit φ w Λ φ' w' Λ') : IsInterpolating φ' (densityMeasure w') p Λ' := sorry

/-! ## Lemma 29 and Corollary 30 -/

/-- The common core of Lemma 29 and Corollary 30: if `Λ` fails to be sampling for
`F^∞_{(1+ε_n)φ}` with constant `n + 1`, `ε_n → 0`, some weak limit of `Λ` is not a uniqueness set
for `F^∞_{φ'}`. -/
theorem exists_isWeakLimit_not_isUniquenessSet {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) {Λ : Set ℂ} (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hns : ∀ n : ℕ, ¬ IsSamplingWith (fun z ↦ (1 + ε n) * φ z)
      (ENNReal.ofReal (1 + ε n) • densityMeasure w) ∞ Λ ((n : ℝ≥0) + 1)) :
    ∃ (φ' w' : ℂ → ℝ) (Λ' : Set ℂ), IsWeakLimit φ w Λ φ' w' Λ' ∧
      ¬ IsUniquenessSet φ' (densityMeasure w') ∞ Λ' := sorry

/-- **Lemma 29** (p. 894). -/
theorem lemma29 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K) {Λ : Set ℂ}
    (h : ∀ (φ' w' : ℂ → ℝ) (Λ' : Set ℂ), IsWeakLimit φ w Λ φ' w' Λ' →
      IsUniquenessSet φ' (densityMeasure w') ∞ Λ') :
    ∃ ε : ℝ, 0 < ε ∧
      IsSampling (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • densityMeasure w) ∞ Λ :=
  sorry

/-- **Corollary 30** (p. 894). -/
theorem corollary30 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    {Λ : Set ℂ} (hsep : IsRhoSeparated (densityMeasure w) Λ) :
    IsSampling φ (densityMeasure w) ∞ Λ ↔ ∀ (φ' w' : ℂ → ℝ) (Λ' : Set ℂ),
      IsWeakLimit φ w Λ φ' w' Λ' → IsUniquenessSet φ' (densityMeasure w') ∞ Λ' := sorry

end MMO
