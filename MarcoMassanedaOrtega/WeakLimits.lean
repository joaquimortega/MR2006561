import MarcoMassanedaOrtega.Translations
import MarcoMassanedaOrtega.Corona
import MarcoMassanedaOrtega.Local
import MarcoMassanedaOrtega.Foundations.NormalFamily

/-!
# M12 — Weak limits (paper, §3.5, pp. 888–890)

Blueprint: `blueprint/M12_WeakLimits.md`.

* Definition 6 (compactwise convergence `Λ_n ⇀ Λ*`), in the pointwise form
  `TendstoCompactwise`, and its equivalence with the printed form (Hausdorff distance of
  `(Q_j ∩ K) ∪ ∂K`), `definition6_iff`.
* Weak convergence of triples `(Λ_n, φ_n, w_n) → (Λ*, φ*, w*)`, `TendstoWeak`: sets converge
  compactwise, weights and Laplacian densities converge locally uniformly.
* Definition 7 (`IsWeakLimitSet`) and the set `W(Λ, φ)` of weak limits (`IsWeakLimit`): limits of
  translates `φ ∘ τ_{x_n} - Re H_n` (`H_n` entire; blueprint §3.2).
* Translates are M11's objects with the standard scale `s = ρ(x)`: `τ_x = tau x (ρ x)`,
  `Λ_x = tau x (ρ x) ⁻¹' Λ`, `w_x = pullbackDensity w x (ρ x)`, `T f = transOp x (ρ x) H f`.  The
  wrappers `IsRegularWeight.transl`, `massRadius_translDensity`, `fockNorm_transl`, … restate
  M11's Lemmas 22–23 for the measure `densityMeasure w_x` (M11 states them for `pullback μ x s`).
* Lemma 24 (compactness of normalised regular weights, for an arbitrary sequence of regular
  weights with fixed constants, and for translates), Corollary 25, Lemma 26 (densities).
* The toolbox used in §4: convergence of `ρ`, regularity and separation of limits, sums over
  compacts, normal families for varying weights.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

variable {ι : Type*}

/-! ## Definition 6: compactwise convergence of sets -/

/-- **Definition 6** (p. 888), pointwise form: `Λs i ⇀ Λ'` along `l`.
(W1) every point of `Λ'` is eventually approximated by points of `Λs i`;
(W2) on every disc `‖a‖ ≤ R`, eventually every point of `Λs i` is close to `Λ'`.
Equivalent to the printed definition (`definition6_iff`). -/
def TendstoCompactwise (Λs : ι → Set ℂ) (l : Filter ι) (Λ' : Set ℂ) : Prop :=
  (∀ z ∈ Λ', ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∃ a ∈ Λs i, dist a z < ε) ∧
    ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ a ∈ Λs i, ‖a‖ ≤ R → ∃ z ∈ Λ', dist a z < ε

/-- **Definition 6 as printed** (p. 888): `Q_j ⇀ Q` iff for every compact `K`,
`(Q_j ∩ K) ∪ ∂K → (Q ∩ K) ∪ ∂K` in the Hausdorff distance (the paper's "Fréchet distance"). -/
theorem definition6_iff (Λs : ι → Set ℂ) (l : Filter ι) (Λ' : Set ℂ) :
    TendstoCompactwise Λs l Λ' ↔ ∀ K : Set ℂ, IsCompact K →
      Tendsto (fun i ↦ hausdorffDist (Λs i ∩ K ∪ frontier K) (Λ' ∩ K ∪ frontier K)) l (𝓝 0) :=
  sorry

theorem TendstoCompactwise.comp {ι' : Type*} {Λs : ι → Set ℂ} {l : Filter ι} {Λ' : Set ℂ}
    (h : TendstoCompactwise Λs l Λ') {k : ι' → ι} {l' : Filter ι'} (hk : Tendsto k l' l) :
    TendstoCompactwise (Λs ∘ k) l' Λ' :=
  ⟨fun z hz ε hε ↦ hk.eventually (h.1 z hz ε hε), fun R ε hε ↦ hk.eventually (h.2 R ε hε)⟩

theorem TendstoCompactwise.union {Λs Λs' : ι → Set ℂ} {l : Filter ι} {Λ' Λ'' : Set ℂ}
    (h : TendstoCompactwise Λs l Λ') (h' : TendstoCompactwise Λs' l Λ'') :
    TendstoCompactwise (fun i ↦ Λs i ∪ Λs' i) l (Λ' ∪ Λ'') := by
  refine ⟨fun z hz ε hε ↦ ?_, fun R ε hε ↦ ?_⟩
  · rcases hz with hz | hz
    · exact (h.1 z hz ε hε).mono fun i ⟨a, ha, hd⟩ ↦ ⟨a, Or.inl ha, hd⟩
    · exact (h'.1 z hz ε hε).mono fun i ⟨a, ha, hd⟩ ↦ ⟨a, Or.inr ha, hd⟩
  · filter_upwards [h.2 R ε hε, h'.2 R ε hε] with i h1 h2 a ha haR
    rcases ha with ha | ha
    · obtain ⟨z, hz, hd⟩ := h1 a ha haR
      exact ⟨z, Or.inl hz, hd⟩
    · obtain ⟨z, hz, hd⟩ := h2 a ha haR
      exact ⟨z, Or.inr hz, hd⟩

/-- **Compactness for sets** (Blaschke–Fell): every sequence of subsets of `ℂ` has a compactwise
convergent subsequence, with a closed limit. -/
theorem exists_subseq_tendstoCompactwise (Λs : ℕ → Set ℂ) :
    ∃ (ns : ℕ → ℕ) (Λ' : Set ℂ), StrictMono ns ∧ IsClosed Λ' ∧
      TendstoCompactwise (Λs ∘ ns) atTop Λ' := sorry

/-- Partners: a point of the limit is the limit of points of the sets. -/
theorem TendstoCompactwise.exists_tendsto {Λs : ℕ → Set ℂ} {Λ' : Set ℂ}
    (h : TendstoCompactwise Λs atTop Λ') {z : ℂ} (hz : z ∈ Λ') :
    ∃ a : ℕ → ℂ, Tendsto a atTop (𝓝 z) ∧ ∀ᶠ n in atTop, a n ∈ Λs n := sorry

/-- **Upper semicontinuity of sums over compacts.**  If the sets are eventually uniformly
separated on `closedBall 0 (R + 1)` and `g i → g'` uniformly there (`g'` continuous), then
eventually `∑_{a ∈ Λs i, ‖a‖ ≤ R} g i a ≤ ∑_{z ∈ Λ', ‖z‖ ≤ R + 1} g' z + η`. -/
theorem TendstoCompactwise.eventually_tsum_le {Λs : ι → Set ℂ} {l : Filter ι} {Λ' : Set ℂ}
    (h : TendstoCompactwise Λs l Λ') {R s : ℝ} (hs : 0 < s)
    (hsep : ∀ᶠ i in l, ∀ a ∈ Λs i, ∀ b ∈ Λs i, a ≠ b → ‖a‖ ≤ R + 1 → ‖b‖ ≤ R + 1 →
      s ≤ dist a b)
    (hfin : (Λ' ∩ closedBall 0 (R + 1)).Finite) {g : ι → ℂ → ℝ} {g' : ℂ → ℝ}
    (hg' : ContinuousOn g' (closedBall 0 (R + 1)))
    (hg : TendstoUniformlyOn g g' l (closedBall 0 (R + 1))) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∑' a : ↥(Λs i ∩ closedBall 0 R), ENNReal.ofReal (g i a) ≤
      ∑' z : ↥(Λ' ∩ closedBall 0 (R + 1)), ENNReal.ofReal (g' z) + ENNReal.ofReal η := sorry

/-! ## Weak convergence of triples `(Λ, φ, Δφ)` -/

/-- `(Λs i, φs i, ws i) → (Λ', φ', w')` along `l` (paper, p. 890: `(Λ_{x_n}, φ_{x_n}) → (Λ*, φ*)`):
compactwise convergence of the sets and locally uniform convergence of the weights and of the
densities of their Laplacians. -/
structure TendstoWeak (Λs : ι → Set ℂ) (φs ws : ι → ℂ → ℝ) (l : Filter ι) (Λ' : Set ℂ)
    (φ' w' : ℂ → ℝ) : Prop where
  sets : TendstoCompactwise Λs l Λ'
  weight : TendstoLocallyUniformly φs φ' l
  density : TendstoLocallyUniformly ws w' l

/-- Reindexing a locally uniform convergence along `k` with `Tendsto k l' l` (Mathlib's
`TendstoLocallyUniformly.comp` composes in the space variable). -/
theorem TendstoLocallyUniformly.reindex {α β : Type*} [TopologicalSpace α] [UniformSpace β]
    {ι' : Type*} {F : ι → α → β} {f : α → β} {l : Filter ι} (h : TendstoLocallyUniformly F f l)
    {k : ι' → ι} {l' : Filter ι'} (hk : Tendsto k l' l) :
    TendstoLocallyUniformly (F ∘ k) f l' := fun u hu x ↦
  let ⟨t, ht, h'⟩ := h u hu x
  ⟨t, ht, hk.eventually h'⟩

theorem TendstoWeak.comp {ι' : Type*} {Λs : ι → Set ℂ} {φs ws : ι → ℂ → ℝ} {l : Filter ι}
    {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} (h : TendstoWeak Λs φs ws l Λ' φ' w') {k : ι' → ι}
    {l' : Filter ι'} (hk : Tendsto k l' l) :
    TendstoWeak (Λs ∘ k) (φs ∘ k) (ws ∘ k) l' Λ' φ' w' :=
  ⟨h.sets.comp hk, TendstoLocallyUniformly.reindex h.weight hk,
    TendstoLocallyUniformly.reindex h.density hk⟩

/-- **Definition 7** (p. 888): `Λ'` is a weak limit of `Λ` if `Λ_{x_n} ⇀ Λ'` for some `x_n`, where
`Λ_x = τ_x⁻¹(Λ)` and `τ_x(z) = x + ρ(x) z`. -/
def IsWeakLimitSet (μ : Measure ℂ) (Λ Λ' : Set ℂ) : Prop :=
  ∃ x : ℕ → ℂ, TendstoCompactwise (fun n ↦ tau (x n) (massRadius μ (x n)) ⁻¹' Λ) atTop Λ'

/-- **The set `W(Λ, φ)`** (p. 890): `(φ', w', Λ') ∈ W(φ, w, Λ)` (with `Δφ' = w' dm`) if for some
sequence `x_n` and entire functions `H_n`, the translates
`(Λ_{x_n}, φ ∘ τ_{x_n} - Re H_n, w_{x_n})` converge weakly to `(Λ', φ', w')`; here
`τ_x = tau x (ρ(x))` and `w_x = pullbackDensity w x (ρ(x))` (M11).
(The paper uses the canonical translates `φ_{x_n}`; allowing every `H_n` adds exactly the weights
`φ' + Re G`, `G` entire, which define isometric spaces: blueprint `M12_WeakLimits.md` §3.2.) -/
def IsWeakLimit (φ w : ℂ → ℝ) (Λ : Set ℂ) (φ' w' : ℂ → ℝ) (Λ' : Set ℂ) : Prop :=
  ∃ (x : ℕ → ℂ) (H : ℕ → ℂ → ℂ), (∀ n, Differentiable ℂ (H n)) ∧
    TendstoWeak (fun n ↦ tau (x n) (massRadius (densityMeasure w) (x n)) ⁻¹' Λ)
      (fun n z ↦ φ (tau (x n) (massRadius (densityMeasure w) (x n)) z) - (H n z).re)
      (fun n ↦ pullbackDensity w (x n) (massRadius (densityMeasure w) (x n))) atTop Λ' φ' w'

/-! ## Translates of a regular weight (consumer-side wrappers of M11, blueprint §7)

For a regular weight `(φ, w)` the standard scale `ρ(x) = massRadius (densityMeasure w) x` is
positive, so `densityMeasure (pullbackDensity w x (ρ x)) = pullback (densityMeasure w) x (ρ x)`
(`pullback_densityMeasure`), and M11's Lemmas 22–23 transfer to the density form used here. -/

/-- Identity (11) (p. 887) for the standard translate: `ρ_{w_x}(z) = ρ(τ_x z)/ρ(x)`. -/
theorem massRadius_translDensity {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x z : ℂ) :
    massRadius (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) z =
      massRadius (densityMeasure w) (tau x (massRadius (densityMeasure w) x) z) /
        massRadius (densityMeasure w) x := by
  have hs := (hφ.doublingWeight.isDoublingMeasure hφ.doublingWith).massRadius_pos x
  rw [← pullback_densityMeasure w x hs]
  exact massRadius_pullback _ x hs z

/-- Lemma 22(a): `ρ_{w_x}(0) = 1`. -/
theorem massRadius_translDensity_zero {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x : ℂ) :
    massRadius (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) 0 = 1 := by
  have hμ := hφ.doublingWeight.isDoublingMeasure hφ.doublingWith
  rw [← pullback_densityMeasure w x (hμ.massRadius_pos x)]
  exact massRadius_pullback_self_zero hμ x

/-- Every translate `φ ∘ τ_x - Re H` (`H` entire) of a regular weight is regular with the same
constants and density `w_x` (M11 `IsRegularWeight.comp_tau`, plus a harmonic correction). -/
theorem IsRegularWeight.transl {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x : ℂ) {H : ℂ → ℂ} (hH : Differentiable ℂ H) :
    IsRegularWeight (fun z ↦ φ (tau x (massRadius (densityMeasure w) x) z) - (H z).re)
      (pullbackDensity w x (massRadius (densityMeasure w) x)) Cd K := by
  have hs := (hφ.doublingWeight.isDoublingMeasure hφ.doublingWith).massRadius_pos x
  have h1 := hφ.comp_tau x hs
  have hharm : InnerProductSpace.HarmonicOnNhd (fun z ↦ -(H z).re) univ := fun z _ ↦
    ((hH.analyticAt z).harmonicAt_re).neg
  have h2 := (isSubharmonicWeight_iff_oc.1 h1.doublingWeight.weight).add_harmonic isOpen_univ
    hharm
  simp only [← sub_eq_add_neg] at h2
  exact h1.of_isSubharmonicWeight (isSubharmonicWeight_iff_oc.2 h2)

/-- Lemma 23(a) (p. 888) for the standard translate, with the same constant. -/
theorem isRhoSeparatedWith_transl_iff {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x : ℂ) (δ : ℝ) (Λ : Set ℂ) :
    IsRhoSeparatedWith (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) δ
        (tau x (massRadius (densityMeasure w) x) ⁻¹' Λ) ↔
      IsRhoSeparatedWith (densityMeasure w) δ Λ := by
  have hs := (hφ.doublingWeight.isDoublingMeasure hφ.doublingWith).massRadius_pos x
  rw [← pullback_densityMeasure w x hs]
  exact lemma23a_with _ x hs δ Λ

/-- The identity (13) of the proof of Lemma 23(c) (p. 888) for the standard translate. -/
theorem densityQuot_transl {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℂ) (Λ : Set ℂ) (r : ℝ) (z : ℂ) :
    densityQuot (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x)))
        (tau x (massRadius (densityMeasure w) x) ⁻¹' Λ) r z =
      densityQuot (densityMeasure w) Λ r (tau x (massRadius (densityMeasure w) x) z) := by
  have hs := (hφ.doublingWeight.isDoublingMeasure hφ.doublingWith).massRadius_pos x
  rw [← pullback_densityMeasure w x hs]
  exact densityQuot_pullback _ x hs Λ r z

/-- Lemma 22(b) (p. 887) for the standard translate and any `H`: `T f = (f ∘ τ_x) e^{-H}` is an
isometry `F^p_φ → F^p_{φ ∘ τ_x - Re H}`. -/
theorem fockNorm_transl {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℂ) {H : ℂ → ℂ} (hHm : Measurable H) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    fockNorm (fun z ↦ φ (tau x (massRadius (densityMeasure w) x) z) - (H z).re)
        (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) p
        (transOp x (massRadius (densityMeasure w) x) H f) =
      fockNorm φ (densityMeasure w) p f := by
  have hs := (hφ.doublingWeight.isDoublingMeasure hφ.doublingWith).massRadius_pos x
  rw [← pullback_densityMeasure w x hs]
  exact lemma22b _ x hs hHm (fun _ ↦ (sub_sub_cancel _ _).symm) p f

/-- Lemma 22(b), membership, for the standard translate and any entire `H`. -/
theorem memFock_transl_iff {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℂ) {H : ℂ → ℂ} (hH : Differentiable ℂ H) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    MemFock (fun z ↦ φ (tau x (massRadius (densityMeasure w) x) z) - (H z).re)
        (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) p
        (transOp x (massRadius (densityMeasure w) x) H f) ↔
      MemFock φ (densityMeasure w) p f := by
  have hs := (hφ.doublingWeight.isDoublingMeasure hφ.doublingWith).massRadius_pos x
  rw [← pullback_densityMeasure w x hs]
  exact lemma22b_memFock _ x hs hH (fun _ ↦ (sub_sub_cancel _ _).symm) p f

/-- `‖v|Λ‖_{ℓ^p_φ(Λ)} = ‖T v|Λ_x‖` (proof of Lemma 23(b)) for the standard translate. -/
theorem seqNorm_transl {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℂ) (H : ℂ → ℂ) (p : ℝ≥0∞) (Λ : Set ℂ) (v : ℂ → ℂ) :
    seqNorm (fun z ↦ φ (tau x (massRadius (densityMeasure w) x) z) - (H z).re) p
        (tau x (massRadius (densityMeasure w) x) ⁻¹' Λ)
        (transOp x (massRadius (densityMeasure w) x) H v) =
      seqNorm φ p Λ v :=
  seqNorm_transOp x ((hφ.doublingWeight.isDoublingMeasure hφ.doublingWith).massRadius_pos x)
    (fun _ ↦ (sub_sub_cancel _ _).symm) p Λ v

/-- Lemma 23(b) (p. 888), sampling, same constant, for the standard translate and any entire
`H`. -/
theorem isSamplingWith_transl_iff {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x : ℂ) {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (p : ℝ≥0∞) (Λ : Set ℂ) (C : ℝ≥0) :
    IsSamplingWith (fun z ↦ φ (tau x (massRadius (densityMeasure w) x) z) - (H z).re)
        (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) p
        (tau x (massRadius (densityMeasure w) x) ⁻¹' Λ) C ↔
      IsSamplingWith φ (densityMeasure w) p Λ C := by
  have hs := (hφ.doublingWeight.isDoublingMeasure hφ.doublingWith).massRadius_pos x
  rw [← pullback_densityMeasure w x hs]
  exact lemma23b_sampling_with _ x hs hH (fun _ ↦ (sub_sub_cancel _ _).symm) p Λ C

/-- Lemma 23(b) (p. 888), interpolation, same constant, for the standard translate and any entire
`H`. -/
theorem isInterpolatingWith_transl_iff {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x : ℂ) {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (p : ℝ≥0∞) (Λ : Set ℂ) (M : ℝ≥0) :
    IsInterpolatingWith (fun z ↦ φ (tau x (massRadius (densityMeasure w) x) z) - (H z).re)
        (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) p
        (tau x (massRadius (densityMeasure w) x) ⁻¹' Λ) M ↔
      IsInterpolatingWith φ (densityMeasure w) p Λ M := by
  have hs := (hφ.doublingWeight.isDoublingMeasure hφ.doublingWith).massRadius_pos x
  rw [← pullback_densityMeasure w x hs]
  exact lemma23b_interpolating_with _ x hs hH (fun _ ↦ (sub_sub_cancel _ _).symm) p Λ M

/-! ## Limits of regular weights -/

/-- Comparison of the masses of a set for two densities with `w₁ ≤ w₂ + θ` on it (no
measurability of the densities is needed). -/
theorem densityMeasure_le_add_of_le {w₁ w₂ : ℂ → ℝ} {S : Set ℂ} (hS : MeasurableSet S) {θ : ℝ}
    (h : ∀ z ∈ S, w₁ z ≤ w₂ z + θ) :
    densityMeasure w₁ S ≤ densityMeasure w₂ S + ENNReal.ofReal θ * volume S := by
  rw [densityMeasure, densityMeasure, withDensity_apply _ hS, withDensity_apply _ hS,
    ← setLIntegral_const, ← lintegral_add_right _ measurable_const]
  exact setLIntegral_mono' hS fun z hz ↦
    (ENNReal.ofReal_le_ofReal (h z hz)).trans ENNReal.ofReal_add_le

/-- Masses of a set of finite volume converge when the densities converge uniformly on it. -/
theorem tendsto_densityMeasure_of_tendstoUniformlyOn {ws : ι → ℂ → ℝ} {w' : ℂ → ℝ}
    {l : Filter ι} {S : Set ℂ} (hS : MeasurableSet S) (hSv : volume S ≠ ∞)
    (hS' : densityMeasure w' S ≠ ∞) (hw : TendstoUniformlyOn ws w' l S) :
    Tendsto (fun i ↦ densityMeasure (ws i) S) l (𝓝 (densityMeasure w' S)) := by
  rw [ENNReal.tendsto_nhds hS']
  intro ε hε
  obtain ⟨θ, hθ, hθε⟩ : ∃ θ : ℝ, 0 < θ ∧ ENNReal.ofReal θ * volume S ≤ ε := by
    obtain ⟨n, hn, hnε⟩ := ENNReal.exists_nnreal_pos_mul_lt hSv hε.ne'
    exact ⟨n, hn, by rw [ENNReal.ofReal_coe_nnreal]; exact hnε.le⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hw θ hθ] with i hi
  have h1 : ∀ z ∈ S, ws i z ≤ w' z + θ := fun z hz ↦ by
    have := hi z hz
    rw [Real.dist_eq, abs_lt] at this
    linarith
  have h2 : ∀ z ∈ S, w' z ≤ ws i z + θ := fun z hz ↦ by
    have := hi z hz
    rw [Real.dist_eq, abs_lt] at this
    linarith
  constructor
  · rw [tsub_le_iff_right]
    exact (densityMeasure_le_add_of_le hS h2).trans (add_le_add_right hθε _)
  · exact (densityMeasure_le_add_of_le hS h1).trans (add_le_add_right hθε _)

/-- Masses of discs converge when the densities converge locally uniformly. -/
theorem tendsto_densityMeasure_ball {ws : ι → ℂ → ℝ} {w' : ℂ → ℝ} {l : Filter ι}
    (hw : TendstoLocallyUniformly ws w' l) (z : ℂ) (r : ℝ)
    (h' : densityMeasure w' (ball z r) ≠ ∞) :
    Tendsto (fun i ↦ densityMeasure (ws i) (ball z r)) l (𝓝 (densityMeasure w' (ball z r))) :=
  tendsto_densityMeasure_of_tendstoUniformlyOn measurableSet_ball measure_ball_lt_top.ne h'
    ((tendstoLocallyUniformly_iff_forall_isCompact.1 hw _ (isCompact_closedBall z r)).mono
      ball_subset_closedBall)

/-- Pointwise convergence of the mass radii (paper, proof of Lemma 24). -/
theorem tendsto_massRadius_of_tendstoLocallyUniformly {ws : ι → ℂ → ℝ} {w' : ℂ → ℝ}
    {l : Filter ι} {Cd Cd' : ℝ≥0} (hd : ∀ i, IsDoublingMeasure (densityMeasure (ws i)) Cd)
    (hd' : IsDoublingMeasure (densityMeasure w') Cd') (hw : TendstoLocallyUniformly ws w' l)
    (z : ℂ) :
    Tendsto (fun i ↦ massRadius (densityMeasure (ws i)) z) l
      (𝓝 (massRadius (densityMeasure w') z)) := by
  set ρ' := massRadius (densityMeasure w') z with hρ'def
  have hρ' : 0 < ρ' := hd'.massRadius_pos z
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' := min ε ρ' / 2 with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' < ε := by have := min_le_left ε ρ'; linarith
  have hε'2 : ε' < ρ' := by have := min_le_right ε ρ'; linarith
  have hlow : densityMeasure w' (ball z (ρ' - ε')) < 1 :=
    (hd'.measure_ball_lt_one_iff z).2 (by linarith)
  have hup : 1 < densityMeasure w' (ball z (ρ' + ε')) := by
    rw [← hd'.measure_ball_massRadius z]
    exact hd'.strictMonoOn_measure_ball z hρ' (mem_Ioi.2 (by linarith)) (by linarith)
  have t1 := tendsto_densityMeasure_ball hw z (ρ' - ε') (hd'.measure_ball_lt_top _ _).ne
  have t2 := tendsto_densityMeasure_ball hw z (ρ' + ε') (hd'.measure_ball_lt_top _ _).ne
  filter_upwards [t1.eventually (gt_mem_nhds hlow), t2.eventually (lt_mem_nhds hup)] with i h1 h2
  have a1 : ρ' - ε' < massRadius (densityMeasure (ws i)) z :=
    ((hd i).measure_ball_lt_one_iff z).1 h1
  have a2 : massRadius (densityMeasure (ws i)) z ≤ ρ' + ε' :=
    ((hd i).one_le_measure_ball_iff z).1 h2.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- `∫ χ d(w dm) = ∫ χ w` for a continuous nonnegative density. -/
theorem integral_densityMeasure {w : ℂ → ℝ} (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z)
    (χ : ℂ → ℝ) : ∫ z, χ z ∂(densityMeasure w) = ∫ z, χ z * w z := by
  rw [densityMeasure, integral_withDensity_eq_integral_toReal_smul
    (f := fun z ↦ ENNReal.ofReal (w z)) (ENNReal.measurable_ofReal.comp hw.measurable)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (hw0 z), smul_eq_mul, mul_comm]

/-- Integrals against a continuous function with compact support converge under locally uniform
convergence (for an arbitrary filter: no dominated convergence). -/
theorem tendsto_integral_mul_of_tendstoLocallyUniformly {F : ι → ℂ → ℝ} {f : ℂ → ℝ}
    {l : Filter ι} (hF : TendstoLocallyUniformly F f l) (hFc : ∀ i, Continuous (F i))
    (hfc : Continuous f) {g : ℂ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun i ↦ ∫ z, F i z * g z) l (𝓝 (∫ z, f z * g z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set I := ∫ z, |g z| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun z ↦ abs_nonneg _
  set θ := ε / (I + 1) with hθ
  have hθ0 : 0 < θ := by positivity
  have hU := Metric.tendstoUniformlyOn_iff.1
    (tendstoLocallyUniformly_iff_forall_isCompact.1 hF _ hgc.isCompact) θ hθ0
  have hint : ∀ h : ℂ → ℝ, Continuous h → Integrable fun z ↦ h z * g z := fun h hh ↦
    (hh.mul hg).integrable_of_hasCompactSupport hgc.mul_left
  filter_upwards [hU] with i hi
  rw [Real.dist_eq, ← integral_sub (hint _ (hFc i)) (hint _ hfc)]
  have hbound : ∀ z, ‖F i z * g z - f z * g z‖ ≤ θ * |g z| := fun z ↦ by
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
    by_cases hz : z ∈ tsupport g
    · have := hi z hz
      rw [Real.dist_eq, abs_sub_comm] at this
      exact mul_le_mul_of_nonneg_right this.le (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero, mul_zero, mul_zero]
  calc |∫ z, (F i z * g z - f z * g z)| ≤ ∫ z, θ * |g z| :=
        norm_integral_le_of_norm_le ((hg.abs.integrable_of_hasCompactSupport hgc.abs).const_mul θ)
          (Eventually.of_forall hbound)
    _ = θ * I := integral_const_mul _ _
    _ < ε := by
        rw [hθ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

/-- The mass radii converge locally uniformly when the densities do (paper, proof of Lemma 24:
"this implies that `ρ_{φ_{x_n}} → ρ*` uniformly on compacts"). -/
theorem tendstoLocallyUniformly_massRadius {ws : ι → ℂ → ℝ} {w' : ℂ → ℝ} {l : Filter ι}
    {Cd Cd' : ℝ≥0} (hd : ∀ i, IsDoublingMeasure (densityMeasure (ws i)) Cd)
    (hd' : IsDoublingMeasure (densityMeasure w') Cd') (hw : TendstoLocallyUniformly ws w' l) :
    TendstoLocallyUniformly (fun i ↦ massRadius (densityMeasure (ws i)))
      (massRadius (densityMeasure w')) l := by
  rcases l.eq_or_neBot with rfl | hl
  · exact fun _ _ _ ↦ ⟨univ, univ_mem, Filter.eventually_bot⟩
  refine tendstoLocallyUniformlyOn_univ.1 (tendstoLocallyUniformlyOn_of_tendsto_of_lipschitz
    isOpen_univ (fun z _ ↦ tendsto_massRadius_of_tendstoLocallyUniformly hd hd' hw z)
    fun _ _ ↦ ⟨1, one_pos, 1, fun i y _ y' _ ↦ ?_⟩)
  simpa using (hd i).lipschitzWith_massRadius.dist_le_mul y y'

/-- A locally uniform limit of regular weights with constants `Cd, K`, whose mass radii at `0`
stay bounded, is a regular weight with the same constants (paper, Lemma 24: "`Δφ*` is doubling
and `C_{Δφ*} ≤ C_{Δφ}`"). -/
theorem isRegularWeight_of_tendsto {φs ws : ι → ℂ → ℝ} {φ' w' : ℂ → ℝ} {l : Filter ι}
    [l.NeBot] {Cd : ℝ≥0} {K b : ℝ} (hreg : ∀ i, IsRegularWeight (φs i) (ws i) Cd K)
    (hb : ∀ᶠ i in l, massRadius (densityMeasure (ws i)) 0 ≤ b)
    (hφ : TendstoLocallyUniformly φs φ' l) (hw : TendstoLocallyUniformly ws w' l) :
    IsRegularWeight φ' w' Cd K := by
  obtain ⟨i₀⟩ := nonempty_of_neBot l
  have hK1 : 1 ≤ K := (hreg i₀).one_le
  have hK : 0 < K := by linarith
  have hd : ∀ i, IsDoublingMeasure (densityMeasure (ws i)) Cd := fun i ↦
    (hreg i).doublingWeight.isDoublingMeasure (hreg i).doublingWith
  have hwc : Continuous w' := hw.continuous (Frequently.of_forall fun i ↦ (hreg i).continuous)
  have hφic : ∀ i, Continuous (φs i) := fun i ↦
    continuousOn_univ.1 (hreg i).doublingWeight.weight.continuousOn
  have hφc : Continuous φ' := hφ.continuous (Frequently.of_forall hφic)
  have hpt : ∀ z, Tendsto (fun i ↦ ws i z) l (𝓝 (w' z)) := fun z ↦
    (hw.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ z)
  have hwi0 : ∀ i z, 0 ≤ ws i z := fun i z ↦
    le_trans (by have := (hd i).massRadius_pos z; positivity) ((hreg i).le_density z)
  have hw0 : ∀ z, 0 ≤ w' z := fun z ↦ ge_of_tendsto' (hpt z) fun i ↦ hwi0 i z
  -- finiteness on compacts
  have hfin : ∀ L, IsCompact L → densityMeasure w' L < ∞ := fun L hL ↦ by
    obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hwc.continuousOn
    rw [densityMeasure, withDensity_apply _ hL.isClosed.measurableSet]
    calc ∫⁻ z in L, ENNReal.ofReal (w' z) ≤ ∫⁻ _z in L, ENNReal.ofReal C :=
          setLIntegral_mono' hL.isClosed.measurableSet fun z hz ↦
            ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hC z hz))
      _ = ENNReal.ofReal C * volume L := setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL.measure_lt_top
  have hball : ∀ z r, densityMeasure w' (ball z r) < ∞ := fun z r ↦
    (measure_mono ball_subset_closedBall).trans_lt (hfin _ (isCompact_closedBall z r))
  have hmass : ∀ z r, Tendsto (fun i ↦ densityMeasure (ws i) (ball z r)) l
      (𝓝 (densityMeasure w' (ball z r))) := fun z r ↦
    tendsto_densityMeasure_ball hw z r (hball z r).ne
  -- doubling
  have hdbl : IsDoublingWith (densityMeasure w') Cd := fun z r hr ↦
    le_of_tendsto_of_tendsto' (hmass z (2 * r))
      (ENNReal.Tendsto.const_mul (hmass z r) (Or.inr ENNReal.coe_ne_top))
      fun i ↦ (hreg i).doublingWith z r hr
  -- nonzero
  have hne : densityMeasure w' ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ≥0∞) ≤ densityMeasure w' (ball 0 b) :=
      ge_of_tendsto (hmass 0 b) (hb.mono fun i hi ↦ ((hd i).one_le_measure_ball_iff 0).2 hi)
    rw [h0] at h1
    simp at h1
  have hd' : IsDoublingMeasure (densityMeasure w') Cd := ⟨hdbl, hne, fun z r ↦ hball z r⟩
  have hρ := tendsto_massRadius_of_tendstoLocallyUniformly hd hd' hw
  -- the Laplacian
  have hweight : IsSubharmonicWeight univ φ' (densityMeasure w') := by
    refine ⟨hφc.continuousOn, fun L _ hL ↦ hfin L hL, by simp, fun χ hχ hc _ ↦ ?_⟩
    have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
    have hΔc := OC.continuous_laplacian hχ2
    have hΔs := OC.hasCompactSupport_laplacian hc
    have hχc : Continuous χ := hχ.continuous
    have e : ∀ i, ∫ z, φs i z * Laplacian.laplacian χ z = ∫ z, ws i z * χ z := fun i ↦ by
      rw [(hreg i).doublingWeight.weight.laplacian_eq χ hχ hc (subset_univ _),
        integral_densityMeasure (hreg i).continuous (hwi0 i)]
      simp_rw [mul_comm (χ _)]
    have t1 := tendsto_integral_mul_of_tendstoLocallyUniformly hφ hφic hφc hΔc hΔs
    have t2 := tendsto_integral_mul_of_tendstoLocallyUniformly hw (fun i ↦ (hreg i).continuous)
      hwc hχc hc
    simp_rw [e] at t1
    rw [tendsto_nhds_unique t1 t2, integral_densityMeasure hwc hw0]
    simp_rw [mul_comm (χ _)]
  refine ⟨⟨hweight, ⟨Cd, hdbl⟩, hne⟩, hdbl, hwc, hK1, fun z ↦ ?_, fun z ↦ ?_, fun z ζ hzζ ↦ ?_⟩
  · have hρz := hd'.massRadius_pos z
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.div ((hρ z).pow 2) (by positivity))
      (hpt z) fun i ↦ (hreg i).le_density z
  · have hρz := hd'.massRadius_pos z
    exact le_of_tendsto_of_tendsto' (hpt z)
      (tendsto_const_nhds.div ((hρ z).pow 2) (by positivity)) fun i ↦ (hreg i).density_le z
  · set ρ' := massRadius (densityMeasure w') z with hρ'
    have hρz : 0 < ρ' := hd'.massRadius_pos z
    have hclosed : IsClosed {ζ | |w' z - w' ζ| ≤ K * dist z ζ / ρ' ^ 3} :=
      isClosed_le (continuous_const.sub hwc).abs
        ((continuous_const.mul (continuous_const.dist continuous_id)).div_const _)
    have hsub : ball z ρ' ⊆ {ζ | |w' z - w' ζ| ≤ K * dist z ζ / ρ' ^ 3} := by
      intro ζ hζ
      rw [mem_ball, dist_comm] at hζ
      have hev : ∀ᶠ i in l, dist z ζ ≤ massRadius (densityMeasure (ws i)) z :=
        ((hρ z).eventually (lt_mem_nhds hζ)).mono fun i hi ↦ hi.le
      have t1 : Tendsto (fun i ↦ |ws i z - ws i ζ|) l (𝓝 |w' z - w' ζ|) :=
        ((hpt z).sub (hpt ζ)).abs
      have t2 : Tendsto (fun i ↦ K * dist z ζ / massRadius (densityMeasure (ws i)) z ^ 3) l
          (𝓝 (K * dist z ζ / ρ' ^ 3)) :=
        tendsto_const_nhds.div ((hρ z).pow 3) (by positivity)
      exact le_of_tendsto_of_tendsto t1 t2 (hev.mono fun i hi ↦ (hreg i).lipschitz z ζ hi)
    have := closure_minimal hsub hclosed
    rw [closure_ball z hρz.ne'] at this
    exact this (by rw [mem_closedBall, dist_comm]; exact hzζ)

/-- Separation passes to weak limits, with the same constant (paper, Corollary 25). -/
theorem isRhoSeparatedWith_of_tendstoWeak {Λs : ι → Set ℂ} {φs ws : ι → ℂ → ℝ}
    {l : Filter ι} [l.NeBot] {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K δ : ℝ}
    (hreg : ∀ i, IsRegularWeight (φs i) (ws i) Cd K) (hreg' : IsRegularWeight φ' w' Cd K)
    (hsep : ∀ i, IsRhoSeparatedWith (densityMeasure (ws i)) δ (Λs i))
    (h : TendstoWeak Λs φs ws l Λ' φ' w') :
    IsRhoSeparatedWith (densityMeasure w') δ Λ' := by
  intro z hz z' hz' hzz'
  set ρ' := massRadius (densityMeasure w') with hρ'
  have hmax0 : 0 ≤ max (ρ' z) (ρ' z') := (massRadius_nonneg _ _).trans (le_max_left _ _)
  rcases le_or_gt δ 0 with hδ | hδ
  · exact (mul_nonpos_of_nonpos_of_nonneg hδ hmax0).trans dist_nonneg
  have hd : ∀ i, IsDoublingMeasure (densityMeasure (ws i)) Cd := fun i ↦
    (hreg i).doublingWeight.isDoublingMeasure (hreg i).doublingWith
  have hd' := hreg'.doublingWeight.isDoublingMeasure hreg'.doublingWith
  have hρ := tendstoLocallyUniformly_iff_forall_isCompact.1
    (tendstoLocallyUniformly_massRadius hd hd' h.density)
  have hlip := hd'.lipschitzWith_massRadius
  set D := dist z z' with hDdef
  have hD : 0 < D := dist_pos.2 hzz'
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set θ := min (min 1 (D / 4)) (ε / (2 + 2 * δ)) with hθdef
  have hθ : 0 < θ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hθ1 : θ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hθD : θ ≤ D / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hθε : (2 + 2 * δ) * θ ≤ ε := by
    have := min_le_right (min 1 (D / 4)) (ε / (2 + 2 * δ))
    rw [← hθdef, le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨i, ⟨a, ha, hda⟩, ⟨a', ha', hda'⟩, hu, hu'⟩ :=
    ((h.sets.1 z hz θ hθ).and ((h.sets.1 z' hz' θ hθ).and
      ((Metric.tendstoUniformlyOn_iff.1 (hρ _ (isCompact_closedBall z 1)) θ hθ).and
        (Metric.tendstoUniformlyOn_iff.1 (hρ _ (isCompact_closedBall z' 1)) θ hθ)))).exists
  have hdist : dist a a' ≤ D + 2 * θ := by
    have := dist_triangle4 a z z' a'
    rw [dist_comm z' a'] at this
    linarith
  have haa' : a ≠ a' := by
    rintro rfl
    have := dist_triangle_left z z' a
    linarith
  have hsep' := hsep i a ha a' ha' haa'
  have h1 : ρ' z - 2 * θ ≤ massRadius (densityMeasure (ws i)) a := by
    have e1 := hu a (by rw [mem_closedBall]; linarith)
    have e2 : |ρ' a - ρ' z| ≤ dist a z := by simpa [Real.dist_eq] using hlip.dist_le_mul a z
    rw [Real.dist_eq] at e1
    linarith [abs_lt.1 e1, abs_le.1 e2]
  have h2 : ρ' z' - 2 * θ ≤ massRadius (densityMeasure (ws i)) a' := by
    have e1 := hu' a' (by rw [mem_closedBall]; linarith)
    have e2 : |ρ' a' - ρ' z'| ≤ dist a' z' := by simpa [Real.dist_eq] using hlip.dist_le_mul a' z'
    rw [Real.dist_eq] at e1
    linarith [abs_lt.1 e1, abs_le.1 e2]
  set m := max (massRadius (densityMeasure (ws i)) a) (massRadius (densityMeasure (ws i)) a')
    with hm
  have hm1 : massRadius (densityMeasure (ws i)) a ≤ m := le_max_left _ _
  have hm2 : massRadius (densityMeasure (ws i)) a' ≤ m := le_max_right _ _
  have h3 : max (ρ' z) (ρ' z') ≤ m + 2 * θ := max_le (by linarith) (by linarith)
  nlinarith

/-- **Lemma 24** (p. 888), for an arbitrary sequence of regular weights with fixed constants
`Cd, K`, normalised by `ρ_n(0) ∈ [a, b] ⊂ (0, ∞)`: along a subsequence, the densities converge
locally uniformly, the weights converge locally uniformly after subtracting harmonic functions
`Re H_k`, the limit is a regular weight with the same constants, and `ρ_n → ρ*` locally
uniformly.  (The potentials are M11's `potK`.) -/
theorem exists_subseq_tendsto_of_isRegularWeight (Cd : ℝ≥0) (K a b : ℝ) (ha : 0 < a)
    (φs ws : ℕ → ℂ → ℝ) (hreg : ∀ n, IsRegularWeight (φs n) (ws n) Cd K)
    (hρ : ∀ n, a ≤ massRadius (densityMeasure (ws n)) 0 ∧
      massRadius (densityMeasure (ws n)) 0 ≤ b) :
    ∃ (ns : ℕ → ℕ) (H : ℕ → ℂ → ℂ) (φ' w' : ℂ → ℝ), StrictMono ns ∧
      (∀ k, Differentiable ℂ (H k)) ∧ IsRegularWeight φ' w' Cd K ∧
      TendstoLocallyUniformly (fun k z ↦ φs (ns k) z - (H k z).re) φ' atTop ∧
      TendstoLocallyUniformly (fun k ↦ ws (ns k)) w' atTop ∧
      TendstoLocallyUniformly (fun k ↦ massRadius (densityMeasure (ws (ns k))))
        (massRadius (densityMeasure w')) atTop := sorry

/-- **Lemma 24** (p. 888) for the translates of one regular weight. -/
theorem lemma24 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℕ → ℂ) :
    ∃ (ns : ℕ → ℕ) (H : ℕ → ℂ → ℂ) (φ' w' : ℂ → ℝ), StrictMono ns ∧
      (∀ k, Differentiable ℂ (H k)) ∧ IsRegularWeight φ' w' Cd K ∧
      TendstoLocallyUniformly
        (fun k z ↦ φ (tau (x (ns k)) (massRadius (densityMeasure w) (x (ns k))) z) - (H k z).re)
        φ' atTop ∧
      TendstoLocallyUniformly
        (fun k ↦ pullbackDensity w (x (ns k)) (massRadius (densityMeasure w) (x (ns k)))) w'
        atTop ∧
      TendstoLocallyUniformly
        (fun k ↦ massRadius (densityMeasure
          (pullbackDensity w (x (ns k)) (massRadius (densityMeasure w) (x (ns k))))))
        (massRadius (densityMeasure w')) atTop := sorry

/-- **Corollary 25** (p. 890): for a `ρ`-separated `Λ` and any sequence `z_n`, a subsequence of
the translates converges weakly to a triple `(Λ', φ', w')` with `(φ', w')` regular with the same
constants and `Λ'` `ρ'`-separated with the same constant. -/
theorem corollary25 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K δ : ℝ} (hφ : IsRegularWeight φ w Cd K)
    {Λ : Set ℂ} (hΛ : IsRhoSeparatedWith (densityMeasure w) δ Λ) (z : ℕ → ℂ) :
    ∃ (ns : ℕ → ℕ) (H : ℕ → ℂ → ℂ) (φ' w' : ℂ → ℝ) (Λ' : Set ℂ), StrictMono ns ∧
      (∀ k, Differentiable ℂ (H k)) ∧ IsRegularWeight φ' w' Cd K ∧
      IsRhoSeparatedWith (densityMeasure w') δ Λ' ∧
      TendstoWeak (fun k ↦ tau (z (ns k)) (massRadius (densityMeasure w) (z (ns k))) ⁻¹' Λ)
        (fun k ζ ↦ φ (tau (z (ns k)) (massRadius (densityMeasure w) (z (ns k))) ζ) - (H k ζ).re)
        (fun k ↦ pullbackDensity w (z (ns k)) (massRadius (densityMeasure w) (z (ns k)))) atTop
        Λ' φ' w' := sorry

/-! ## Properties of `W(Λ, φ)` -/

theorem IsWeakLimit.isRegularWeight {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (h : IsWeakLimit φ w Λ φ' w' Λ') :
    IsRegularWeight φ' w' Cd K := by
  obtain ⟨x, H, hH, hw⟩ := h
  exact isRegularWeight_of_tendsto (b := 1) (fun n ↦ hφ.transl (x n) (hH n))
    (Eventually.of_forall fun n ↦ (massRadius_translDensity_zero hφ (x n)).le) hw.weight
    hw.density

theorem IsWeakLimit.isRhoSeparatedWith {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0}
    {K δ : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (hΛ : IsRhoSeparatedWith (densityMeasure w) δ Λ) (h : IsWeakLimit φ w Λ φ' w' Λ') :
    IsRhoSeparatedWith (densityMeasure w') δ Λ' := by
  have hreg' := h.isRegularWeight hφ
  obtain ⟨x, H, hH, hw⟩ := h
  exact isRhoSeparatedWith_of_tendstoWeak (fun n ↦ hφ.transl (x n) (hH n)) hreg'
    (fun n ↦ (isRhoSeparatedWith_transl_iff hφ (x n) δ Λ).2 hΛ) hw

/-- Changing the limit weight by `Re G`, `G` entire, stays in `W(Λ, φ)`. -/
theorem IsWeakLimit.add_re {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ}
    (h : IsWeakLimit φ w Λ φ' w' Λ') {G : ℂ → ℂ} (hG : Differentiable ℂ G) :
    IsWeakLimit φ w Λ (fun z ↦ φ' z + (G z).re) w' Λ' := by
  obtain ⟨x, H, hH, hw⟩ := h
  refine ⟨x, fun n z ↦ H n z - G z, fun n ↦ (hH n).sub hG, hw.sets, ?_, hw.density⟩
  have h1 := hw.weight
  rw [Metric.tendstoLocallyUniformly_iff] at h1 ⊢
  intro ε hε z
  obtain ⟨t, ht, h2⟩ := h1 ε hε z
  refine ⟨t, ht, h2.mono fun n hn y hy ↦ ?_⟩
  convert hn y hy using 1
  simp only [Real.dist_eq, sub_re]
  ring_nf

theorem IsWeakLimit.isWeakLimitSet {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ}
    (h : IsWeakLimit φ w Λ φ' w' Λ') : IsWeakLimitSet (densityMeasure w) Λ Λ' :=
  let ⟨x, _, _, hw⟩ := h
  ⟨x, hw.sets⟩

/-! ## Lemma 26: densities of weak limits -/

/-- **Lemma 26**, quantitative form of (a): `D⁺_{Δφ*}(Λ*) ≤ D⁺_{Δφ}(Λ)`. -/
theorem lemma26_upperDensity_le {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (hΛ : IsRhoSeparated (densityMeasure w) Λ)
    (h : IsWeakLimit φ w Λ φ' w' Λ') :
    upperDensity (densityMeasure w') Λ' ≤ upperDensity (densityMeasure w) Λ := sorry

/-- **Lemma 26**, quantitative form of (b): `D⁻_{Δφ}(Λ) ≤ D⁻_{Δφ*}(Λ*)`. -/
theorem lemma26_lowerDensity_le {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (hΛ : IsRhoSeparated (densityMeasure w) Λ)
    (h : IsWeakLimit φ w Λ φ' w' Λ') :
    lowerDensity (densityMeasure w) Λ ≤ lowerDensity (densityMeasure w') Λ' := sorry

/-- **Lemma 26(a)** (p. 890). -/
theorem lemma26a {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (hΛ : IsRhoSeparated (densityMeasure w) Λ)
    (h : IsWeakLimit φ w Λ φ' w' Λ') (hD : upperDensity (densityMeasure w) Λ < criticalDensity) :
    upperDensity (densityMeasure w') Λ' < criticalDensity := sorry

/-- **Lemma 26(b)** (p. 890). -/
theorem lemma26b {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (hΛ : IsRhoSeparated (densityMeasure w) Λ)
    (h : IsWeakLimit φ w Λ φ' w' Λ') (hD : criticalDensity < lowerDensity (densityMeasure w) Λ) :
    criticalDensity < lowerDensity (densityMeasure w') Λ' := sorry

/-! ## Normal families for converging weights -/

/-- **Montel for varying weights** (sup form): if `φs n → φ'` locally uniformly (`φ'` continuous)
and `|f_n| e^{-φs n} ≤ C`, a subsequence converges locally uniformly to an entire `g` with
`|g| e^{-φ'} ≤ C`.  (Corollary of M01's
`exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall`.) -/
theorem exists_subseq_tendsto_of_norm_mul_exp_le {φs : ℕ → ℂ → ℝ} {φ' : ℂ → ℝ}
    (hφ' : Continuous φ') (hφ : TendstoLocallyUniformly φs φ' atTop) {f : ℕ → ℂ → ℂ}
    (hf : ∀ n, Differentiable ℂ (f n)) {C : ℝ}
    (hC : ∀ n z, ‖f n z‖ * Real.exp (-φs n z) ≤ C) :
    ∃ (ns : ℕ → ℕ) (g : ℂ → ℂ), StrictMono ns ∧ Differentiable ℂ g ∧
      TendstoLocallyUniformly (fun k ↦ f (ns k)) g atTop ∧
      ∀ z, ‖g z‖ * Real.exp (-φ' z) ≤ C := sorry

/-- **Normal families in `F^p` for converging regular weights** (Montel + Fatou): a bounded
sequence `f_n ∈ F^p_{φ_n}` has a subsequence converging locally uniformly to `g ∈ F^p_{φ'}` with
`‖g‖ ≤ liminf ‖f_n‖`.  (Corollary of M07's `exists_subseq_tendsto_fock`, with the convergence of
`ρ` from `tendstoLocallyUniformly_massRadius`.) -/
theorem exists_subseq_tendsto_of_fockNorm_le {φs ws : ℕ → ℂ → ℝ} {φ' w' : ℂ → ℝ}
    {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hreg : ∀ n, IsRegularWeight (φs n) (ws n) Cd K) (hreg' : IsRegularWeight φ' w' Cd K)
    (hφ : TendstoLocallyUniformly φs φ' atTop) (hw : TendstoLocallyUniformly ws w' atTop)
    {f : ℕ → ℂ → ℂ} (hf : ∀ n, MemFock (φs n) (densityMeasure (ws n)) p (f n)) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hfC : ∀ n, fockNorm (φs n) (densityMeasure (ws n)) p (f n) ≤ C) :
    ∃ (ns : ℕ → ℕ) (g : ℂ → ℂ), StrictMono ns ∧ MemFock φ' (densityMeasure w') p g ∧
      TendstoLocallyUniformly (fun k ↦ f (ns k)) g atTop ∧
      fockNorm φ' (densityMeasure w') p g ≤
        liminf (fun n ↦ fockNorm (φs n) (densityMeasure (ws n)) p (f n)) atTop := sorry

end MMO
