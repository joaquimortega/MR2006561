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

/-- An interpolating uniqueness set is sampling (paper, p. 896: "otherwise `Λ` would also be
sampling"): the interpolant of `f|Λ` is `f` itself. -/
theorem isSampling_of_isInterpolating_of_isUniquenessSet {φ : ℂ → ℝ} {μ : Measure ℂ}
    {p : ℝ≥0∞} {Λ : Set ℂ} (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p)
    (hI : IsInterpolating φ μ p Λ) (hU : IsUniquenessSet φ μ p Λ) : IsSampling φ μ p Λ := sorry

/-! ## Lemma 27 -/

/-- **Lemma 27(a)**, uniform form: an interpolating sequence with constant `M` is
`δ`-separated, `δ = δ(Cd, p, M)`. -/
theorem lemma27a_uniform (Cd : ℝ≥0) (p : ℝ≥0∞) (hp : 1 ≤ p) (M : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ Λ : Set ℂ, IsInterpolatingWith φ μ p Λ M → IsRhoSeparatedWith μ δ Λ := sorry

/-- **Lemma 27(a)** (p. 891): interpolating sequences are `ρ`-separated. -/
theorem lemma27a {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsInterpolating φ μ p Λ) :
    IsRhoSeparated μ Λ := sorry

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
