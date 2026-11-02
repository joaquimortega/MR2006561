import MarcoMassanedaOrtega.Integrals
import MarcoMassanedaOrtega.Foundations.NormalFamily
import MarcoMassanedaOrtega.Interface.WeakLimits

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
    TendstoCompactwise (Λs ∘ k) l' Λ' := sorry

theorem TendstoCompactwise.union {Λs Λs' : ι → Set ℂ} {l : Filter ι} {Λ' Λ'' : Set ℂ}
    (h : TendstoCompactwise Λs l Λ') (h' : TendstoCompactwise Λs' l Λ'') :
    TendstoCompactwise (fun i ↦ Λs i ∪ Λs' i) l (Λ' ∪ Λ'') := sorry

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

theorem TendstoWeak.comp {ι' : Type*} {Λs : ι → Set ℂ} {φs ws : ι → ℂ → ℝ} {l : Filter ι}
    {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} (h : TendstoWeak Λs φs ws l Λ' φ' w') {k : ι' → ι}
    {l' : Filter ι'} (hk : Tendsto k l' l) :
    TendstoWeak (Λs ∘ k) (φs ∘ k) (ws ∘ k) l' Λ' φ' w' := sorry

/-- **Definition 7** (p. 888): `Λ'` is a weak limit of `Λ` if `Λ_{x_n} ⇀ Λ'` for some `x_n`. -/
def IsWeakLimitSet (μ : Measure ℂ) (Λ Λ' : Set ℂ) : Prop :=
  ∃ x : ℕ → ℂ, TendstoCompactwise (fun n ↦ translSet μ (x n) Λ) atTop Λ'

/-- **The set `W(Λ, φ)`** (p. 890): `(Λ', φ', w') ∈ W(Λ, φ)` (with `Δφ' = w' dm`) if for some
sequence `x_n` and entire functions `H_n`, the translates
`(Λ_{x_n}, φ ∘ τ_{x_n} - Re H_n, w_{x_n})` converge weakly to `(Λ', φ', w')`.
(The paper uses the canonical translates `φ_{x_n}`; allowing every `H_n` adds exactly the weights
`φ' + Re G`, `G` entire, which define isometric spaces: blueprint `M12_WeakLimits.md` §3.2.) -/
def IsWeakLimit (φ w : ℂ → ℝ) (Λ Λ' : Set ℂ) (φ' w' : ℂ → ℝ) : Prop :=
  ∃ (x : ℕ → ℂ) (H : ℕ → ℂ → ℂ), (∀ n, Differentiable ℂ (H n)) ∧
    TendstoWeak (fun n ↦ translSet (densityMeasure w) (x n) Λ)
      (fun n z ↦ φ (scaledTransl (densityMeasure w) (x n) z) - (H n z).re)
      (fun n ↦ translDensity w (x n)) atTop Λ' φ' w'

/-! ## Limits of regular weights -/

/-- The mass radii converge locally uniformly when the densities do (paper, proof of Lemma 24:
"this implies that `ρ_{φ_{x_n}} → ρ*` uniformly on compacts"). -/
theorem tendstoLocallyUniformly_massRadius {ws : ι → ℂ → ℝ} {w' : ℂ → ℝ} {l : Filter ι}
    {Cd Cd' : ℝ≥0} (hd : ∀ i, IsDoublingMeasure (densityMeasure (ws i)) Cd)
    (hd' : IsDoublingMeasure (densityMeasure w') Cd') (hw : TendstoLocallyUniformly ws w' l) :
    TendstoLocallyUniformly (fun i ↦ massRadius (densityMeasure (ws i)))
      (massRadius (densityMeasure w')) l := sorry

/-- A locally uniform limit of regular weights with constants `Cd, K`, whose mass radii at `0`
stay bounded, is a regular weight with the same constants (paper, Lemma 24: "`Δφ*` is doubling
and `C_{Δφ*} ≤ C_{Δφ}`"). -/
theorem isRegularWeight_of_tendsto {φs ws : ι → ℂ → ℝ} {φ' w' : ℂ → ℝ} {l : Filter ι}
    [l.NeBot] {Cd : ℝ≥0} {K b : ℝ} (hreg : ∀ i, IsRegularWeight (φs i) (ws i) Cd K)
    (hb : ∀ᶠ i in l, massRadius (densityMeasure (ws i)) 0 ≤ b)
    (hφ : TendstoLocallyUniformly φs φ' l) (hw : TendstoLocallyUniformly ws w' l) :
    IsRegularWeight φ' w' Cd K := sorry

/-- Separation passes to weak limits, with the same constant (paper, Corollary 25). -/
theorem isRhoSeparatedWith_of_tendstoWeak {Λs : ι → Set ℂ} {φs ws : ι → ℂ → ℝ}
    {l : Filter ι} [l.NeBot] {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K δ : ℝ}
    (hreg : ∀ i, IsRegularWeight (φs i) (ws i) Cd K) (hreg' : IsRegularWeight φ' w' Cd K)
    (hsep : ∀ i, IsRhoSeparatedWith (densityMeasure (ws i)) δ (Λs i))
    (h : TendstoWeak Λs φs ws l Λ' φ' w') :
    IsRhoSeparatedWith (densityMeasure w') δ Λ' := sorry

/-- Auxiliary for Lemma 24 (the kernel `K_q` of p. 886): densities with a uniform polynomial
bound that converge locally uniformly have potentials (`Δψ_n = w_n`, `Δψ' = w'`) that converge
locally uniformly. -/
theorem exists_potential_tendstoLocallyUniformly {ws : ℕ → ℂ → ℝ} {w' : ℂ → ℝ}
    (hw : ∀ n, Continuous (ws n)) (hw0 : ∀ n z, 0 ≤ ws n z)
    (hlim : TendstoLocallyUniformly ws w' atTop) {A s : ℝ}
    (hA : ∀ n z, ws n z ≤ A * (1 + ‖z‖) ^ s) :
    ∃ (ψs : ℕ → ℂ → ℝ) (ψ' : ℂ → ℝ),
      (∀ n, IsSubharmonicWeight univ (ψs n) (densityMeasure (ws n))) ∧
      IsSubharmonicWeight univ ψ' (densityMeasure w') ∧ TendstoLocallyUniformly ψs ψ' atTop :=
  sorry

/-- **Lemma 24** (p. 888), for an arbitrary sequence of regular weights with fixed constants
`Cd, K`, normalised by `ρ_n(0) ∈ [a, b] ⊂ (0, ∞)`: along a subsequence, the densities converge
locally uniformly, the weights converge locally uniformly after subtracting harmonic functions
`Re H_k`, the limit is a regular weight with the same constants, and `ρ_n → ρ*` locally
uniformly. -/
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
        (fun k z ↦ φ (scaledTransl (densityMeasure w) (x (ns k)) z) - (H k z).re) φ' atTop ∧
      TendstoLocallyUniformly (fun k ↦ translDensity w (x (ns k))) w' atTop ∧
      TendstoLocallyUniformly
        (fun k ↦ massRadius (densityMeasure (translDensity w (x (ns k)))))
        (massRadius (densityMeasure w')) atTop := sorry

/-- **Corollary 25** (p. 890): for a `ρ`-separated `Λ` and any sequence `z_n`, a subsequence of
the translates converges weakly to a triple `(Λ', φ', w')` with `(φ', w')` regular with the same
constants and `Λ'` `ρ'`-separated with the same constant. -/
theorem corollary25 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K δ : ℝ} (hφ : IsRegularWeight φ w Cd K)
    {Λ : Set ℂ} (hΛ : IsRhoSeparatedWith (densityMeasure w) δ Λ) (z : ℕ → ℂ) :
    ∃ (ns : ℕ → ℕ) (H : ℕ → ℂ → ℂ) (Λ' : Set ℂ) (φ' w' : ℂ → ℝ), StrictMono ns ∧
      (∀ k, Differentiable ℂ (H k)) ∧ IsRegularWeight φ' w' Cd K ∧
      IsRhoSeparatedWith (densityMeasure w') δ Λ' ∧
      TendstoWeak (fun k ↦ translSet (densityMeasure w) (z (ns k)) Λ)
        (fun k ζ ↦ φ (scaledTransl (densityMeasure w) (z (ns k)) ζ) - (H k ζ).re)
        (fun k ↦ translDensity w (z (ns k))) atTop Λ' φ' w' := sorry

/-! ## Properties of `W(Λ, φ)` -/

theorem IsWeakLimit.isRegularWeight {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (h : IsWeakLimit φ w Λ Λ' φ' w') :
    IsRegularWeight φ' w' Cd K := sorry

theorem IsWeakLimit.isRhoSeparatedWith {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0}
    {K δ : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (hΛ : IsRhoSeparatedWith (densityMeasure w) δ Λ) (h : IsWeakLimit φ w Λ Λ' φ' w') :
    IsRhoSeparatedWith (densityMeasure w') δ Λ' := sorry

/-- Changing the limit weight by `Re G`, `G` entire, stays in `W(Λ, φ)`. -/
theorem IsWeakLimit.add_re {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ}
    (h : IsWeakLimit φ w Λ Λ' φ' w') {G : ℂ → ℂ} (hG : Differentiable ℂ G) :
    IsWeakLimit φ w Λ Λ' (fun z ↦ φ' z + (G z).re) w' := sorry

theorem IsWeakLimit.isWeakLimitSet {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ}
    (h : IsWeakLimit φ w Λ Λ' φ' w') : IsWeakLimitSet (densityMeasure w) Λ Λ' := sorry

/-! ## Lemma 26: densities of weak limits -/

/-- **Lemma 26**, quantitative form of (a): `D⁺_{Δφ*}(Λ*) ≤ D⁺_{Δφ}(Λ)`. -/
theorem lemma26_upperDensity_le {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (hΛ : IsRhoSeparated (densityMeasure w) Λ)
    (h : IsWeakLimit φ w Λ Λ' φ' w') :
    upperDensity (densityMeasure w') Λ' ≤ upperDensity (densityMeasure w) Λ := sorry

/-- **Lemma 26**, quantitative form of (b): `D⁻_{Δφ}(Λ) ≤ D⁻_{Δφ*}(Λ*)`. -/
theorem lemma26_lowerDensity_le {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (hΛ : IsRhoSeparated (densityMeasure w) Λ)
    (h : IsWeakLimit φ w Λ Λ' φ' w') :
    lowerDensity (densityMeasure w) Λ ≤ lowerDensity (densityMeasure w') Λ' := sorry

/-- **Lemma 26(a)** (p. 890). -/
theorem lemma26a {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (hΛ : IsRhoSeparated (densityMeasure w) Λ)
    (h : IsWeakLimit φ w Λ Λ' φ' w') (hD : upperDensity (densityMeasure w) Λ < criticalDensity) :
    upperDensity (densityMeasure w') Λ' < criticalDensity := sorry

/-- **Lemma 26(b)** (p. 890). -/
theorem lemma26b {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (hΛ : IsRhoSeparated (densityMeasure w) Λ)
    (h : IsWeakLimit φ w Λ Λ' φ' w') (hD : criticalDensity < lowerDensity (densityMeasure w) Λ) :
    criticalDensity < lowerDensity (densityMeasure w') Λ' := sorry

/-! ## Normal families for converging weights -/

/-- **Montel for varying weights** (sup form): if `φs n → φ'` locally uniformly (`φ'` continuous)
and `|f_n| e^{-φs n} ≤ C`, a subsequence converges locally uniformly to an entire `g` with
`|g| e^{-φ'} ≤ C`. -/
theorem exists_subseq_tendsto_of_norm_mul_exp_le {φs : ℕ → ℂ → ℝ} {φ' : ℂ → ℝ}
    (hφ' : Continuous φ') (hφ : TendstoLocallyUniformly φs φ' atTop) {f : ℕ → ℂ → ℂ}
    (hf : ∀ n, Differentiable ℂ (f n)) {C : ℝ}
    (hC : ∀ n z, ‖f n z‖ * Real.exp (-φs n z) ≤ C) :
    ∃ (ns : ℕ → ℕ) (g : ℂ → ℂ), StrictMono ns ∧ Differentiable ℂ g ∧
      TendstoLocallyUniformly (fun k ↦ f (ns k)) g atTop ∧
      ∀ z, ‖g z‖ * Real.exp (-φ' z) ≤ C := sorry

/-- **Normal families in `F^p` for converging regular weights** (Montel + Fatou): a bounded
sequence `f_n ∈ F^p_{φ_n}` has a subsequence converging locally uniformly to `g ∈ F^p_{φ'}` with
`‖g‖ ≤ liminf ‖f_{n_k}‖`. -/
theorem exists_subseq_tendsto_of_fockNorm_le {φs ws : ℕ → ℂ → ℝ} {φ' w' : ℂ → ℝ}
    {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hreg : ∀ n, IsRegularWeight (φs n) (ws n) Cd K) (hreg' : IsRegularWeight φ' w' Cd K)
    (hφ : TendstoLocallyUniformly φs φ' atTop) (hw : TendstoLocallyUniformly ws w' atTop)
    {f : ℕ → ℂ → ℂ} (hf : ∀ n, MemFock (φs n) (densityMeasure (ws n)) p (f n)) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hfC : ∀ n, fockNorm (φs n) (densityMeasure (ws n)) p (f n) ≤ C) :
    ∃ (ns : ℕ → ℕ) (g : ℂ → ℂ), StrictMono ns ∧ MemFock φ' (densityMeasure w') p g ∧
      TendstoLocallyUniformly (fun k ↦ f (ns k)) g atTop ∧
      fockNorm φ' (densityMeasure w') p g ≤
        liminf (fun k ↦ fockNorm (φs (ns k)) (densityMeasure (ws (ns k))) p (f (ns k))) atTop :=
  sorry

end MMO
