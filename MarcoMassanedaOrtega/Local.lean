import MarcoMassanedaOrtega.Integrals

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
* **Lemma 20** (`lemma20`).
* `F^p_φ ⊆ F^q_φ` for `p ≤ q` (`norm_le_fockNorm`, `fockNorm_top_le`, `fockNorm_le_of_le`,
  `MemFock.of_le`), the Bessel inequality for `ρ`-separated sets (`bessel`), completeness
  (`memFock_complete`), Fatou and normal families (`fockNorm_le_liminf`,
  `exists_subseq_tendsto_fock`).

Every quantitative statement is uniform: the constants depend only on the doubling constant
`Cd` and the explicit parameters (README §2.6), so that §4 can apply them to the translated
weights `φ_x` and to `(1 + ε)φ`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Basic API of the norm `‖·‖_{F^p_φ}` -/

/-- Homogeneity of `fockNorm`. -/
theorem fockNorm_const_mul (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (c : ℂ) (f : ℂ → ℂ) :
    fockNorm φ μ p (fun z ↦ c * f z) = ‖c‖ₑ * fockNorm φ μ p f := sorry

/-- Triangle inequality for `fockNorm` (`1 ≤ p`, continuous data). -/
theorem fockNorm_add_le {φ : ℂ → ℝ} (μ : Measure ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hφ : Continuous φ)
    {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    fockNorm φ μ p (fun z ↦ f z + g z) ≤ fockNorm φ μ p f + fockNorm φ μ p g := sorry

/-! ## `ρ` for an arbitrary measure -/

theorem massRadius_nonneg (μ : Measure ℂ) (z : ℂ) : 0 ≤ massRadius μ z := sorry

/-- `ρ` is 1-Lipschitz for **every** measure (no doubling needed): if `μ(D(w, r)) ≥ 1` then
`μ(D(z, r + |z - w|)) ≥ 1`; if no disc around `w` has mass `≥ 1`, neither has any disc around `z`,
and both radii are `0`. -/
theorem massRadius_le_add_dist (μ : Measure ℂ) (z w : ℂ) :
    massRadius μ z ≤ massRadius μ w + dist z w := sorry

/-- `ρ` is continuous for every measure (so `sigmaMeasure μ` has a measurable density). -/
theorem continuous_massRadius_any (μ : Measure ℂ) : Continuous (massRadius μ) := sorry

/-! ## The local logarithmic potential and Lemma 13 -/

/-- The logarithmic potential of `μ|D(z,R)`:
`p_{z,R}(w) = (2π)⁻¹ ∫_{D(z,R)} log|w - η| dμ(η)`.  (`Δ p_{z,R} = μ|D(z,R)`.) -/
def localPotential (μ : Measure ℂ) (z : ℂ) (R : ℝ) (w : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ η in ball z R, Real.log ‖w - η‖ ∂μ

/-- Boundedness of the local potential on its disc (the estimate in the proof of Lemma 13):
`|p_{z,R}(w) - p_{z,R}(z)| ≤ C μ(D(z,R))` for `w ∈ D(z,R)`. -/
theorem abs_localPotential_sub_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z w : ℂ) (R : ℝ),
      w ∈ ball z R →
        |localPotential μ z R w - localPotential μ z R z| ≤ C * (μ (ball z R)).toReal := sorry

/-- **Hölder modulus of continuity of the local potential at scale `ρ`**: for `|w - x| ≤ ρ(x)/4`,
`|p_{z,R}(w) - p_{z,R}(x)| ≤ C (1 + μ(D(z,R))) (|w - x|/ρ(x))^κ`, with `C, κ` depending only on
`Cd`. -/
theorem abs_localPotential_sub_le_rpow (Cd : ℝ≥0) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ ≤ 1 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z : ℂ) (R : ℝ) (x w : ℂ), dist w x ≤ massRadius μ x / 4 →
        |localPotential μ z R w - localPotential μ z R x| ≤
          C * (1 + (μ (ball z R)).toReal) * (dist w x / massRadius μ x) ^ κ := sorry

theorem continuous_localPotential {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    (z : ℂ) (R : ℝ) : Continuous (localPotential μ z R) := sorry

/-- `Δ p_{z,R} = μ|D(z,R)` in the sense of distributions. -/
theorem integral_localPotential_mul_laplacian {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) (z : ℂ) (R : ℝ) (χ : ℂ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hc : HasCompactSupport χ) :
    ∫ w, localPotential μ z R w * Laplacian.laplacian χ w = ∫ w in ball z R, χ w ∂μ := sorry

/-- **Lemma 13, exact local decomposition** (per weight): on `D^K(z)`,
`φ(w) = φ(z) + Re H(w) + (p(w) - p(z))`, where `H` is holomorphic on `D^K(z)`, `H(z) = 0`,
and `p = localPotential μ z (Kρ(z))`. -/
theorem lemma13_decomposition {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) (K : ℝ)
    (z : ℂ) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (rhoBall μ z K) ∧ H z = 0 ∧
      ∀ w ∈ rhoBall μ z K, φ w = φ z + (H w).re +
        (localPotential μ z (K * massRadius μ z) w - localPotential μ z (K * massRadius μ z) z) :=
  sorry

/-- **Lemma 13** (paper, p. 875), uniform: for every `K` there is `A = A(Cd, K)` such that for every
`z` there is `h_z` harmonic in `D^K(z)` with `h_z(z) = 0` and `|φ - φ(z) - h_z| ≤ A` on `D^K(z)`. -/
theorem lemma13 (Cd : ℝ≥0) (K : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ z : ℂ, ∃ h : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd h (rhoBall μ z K) ∧ h z = 0 ∧
        ∀ w ∈ rhoBall μ z K, |φ w - φ z - h w| ≤ A := sorry

/-- **Lemma 13, holomorphic form** (used in the proof of Lemma 19): `h_z = Re H_z` with `H_z`
holomorphic on `D^K(z)` and `H_z(z) = 0`. -/
theorem lemma13_holomorphic (Cd : ℝ≥0) (K : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ z : ℂ, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (rhoBall μ z K) ∧ H z = 0 ∧
        ∀ w ∈ rhoBall μ z K, |φ w - φ z - (H w).re| ≤ A := sorry

/-! ## Lemma 19 (a), (c): pointwise estimates -/

/-- **Lemma 19(a)** (paper, p. 883), root form, uniform in `p ∈ [1, ∞]` and `Cd`:
`|f(z)| e^{-φ(z)} ≤ C ‖f e^{-φ}‖_{L^p(σ|D^r(z))}` for `f` holomorphic on `D^r(z)`. -/
theorem lemma19a (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
          ENNReal.ofReal C * eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ z r)) := sorry

/-- **Lemma 19(a)** in the printed form, `1 ≤ p < ∞`:
`|f(z)|^p e^{-pφ(z)} ≤ C ∫_{D^r(z)} |f|^p e^{-pφ} dσ`. -/
theorem lemma19a_pow (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ^ p ≤
          ENNReal.ofReal C * ∫⁻ w in rhoBall μ z r,
            ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ^ p ∂(sigmaMeasure μ) := sorry

/-- **Lemma 19(c)** (paper, p. 883), root form: for `r < s` (and `0 < s`),
`|f(z)| e^{-φ(z)} ≤ C ‖f e^{-φ}‖_{L^p(σ|D^s(z) \ D^r(z))}`. -/
theorem lemma19c (Cd : ℝ≥0) (r s : ℝ) (hs : 0 < s) (hrs : r < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z s) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
          ENNReal.ofReal C * eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ z s \ rhoBall μ z r)) := sorry

/-! ## The oscillation estimate (replaces Lemma 19(b)) -/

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
                ((sigmaMeasure μ).restrict (rhoBall μ z r)) := sorry

/-- **Oscillation estimate, `ε`–`δ` form** (used for Lemma 27(a)). -/
theorem oscillation_small (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ∀ w : ℂ, dist w z ≤ δ * massRadius μ z →
          ENNReal.ofReal |‖f w‖ * Real.exp (-φ w) - ‖f z‖ * Real.exp (-φ z)| ≤
            ENNReal.ofReal ε * eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
              ((sigmaMeasure μ).restrict (rhoBall μ z r)) := sorry

/-! ## Lemma 20 -/

/-- **Lemma 20** (paper, p. 884), root form, uniform:
if `g(a) = 0` then `|g'(a)| e^{-φ(a)} ρ(a) ≤ C ‖g e^{-φ}‖_{L^p(σ|D(a))}`. -/
theorem lemma20 (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (g : ℂ → ℂ) (a : ℂ), DifferentiableOn ℂ g (rhoBall μ a 1) →
        g a = 0 →
        ENNReal.ofReal (‖deriv g a‖ * Real.exp (-φ a) * massRadius μ a) ≤
          ENNReal.ofReal C * eLpNorm (fun w ↦ g w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ a 1)) := sorry

/-! ## Inclusions `F^p_φ ⊆ F^q_φ` -/

/-- Pointwise bound in `F^p_φ`: `|f(z)| e^{-φ(z)} ≤ C ‖f‖_{F^p_φ}` (from Lemma 19(a), `r = 1`). -/
theorem norm_le_fockNorm (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ z : ℂ,
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C * fockNorm φ μ p f := sorry

/-- `F^p_φ ⊆ F^∞_φ` with `‖f‖_∞ ≤ C ‖f‖_p`. -/
theorem fockNorm_top_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : ℂ → ℂ, Differentiable ℂ f →
        fockNorm φ μ ∞ f ≤ ENNReal.ofReal C * fockNorm φ μ p f := sorry

/-- `F^p_φ ⊆ F^q_φ` for `1 ≤ p ≤ q ≤ ∞`, with `‖f‖_q ≤ C ‖f‖_p` (`C` independent of `p, q`). -/
theorem fockNorm_le_of_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p q : ℝ≥0∞, 1 ≤ p → p ≤ q → ∀ f : ℂ → ℂ, Differentiable ℂ f →
        fockNorm φ μ q f ≤ ENNReal.ofReal C * fockNorm φ μ p f := sorry

theorem MemFock.of_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p ≤ q) {f : ℂ → ℂ} (hf : MemFock φ μ p f) : MemFock φ μ q f := sorry

/-! ## Bessel inequality for separated sequences -/

/-- **Bessel inequality**: for `Λ` `ρ`-separated with constant `δ`,
`‖f|Λ‖_{ℓ^p_φ(Λ)} ≤ C ‖f‖_{F^p_φ}`, `C = C(Cd, δ)`, for every `p ∈ [1, ∞]`. -/
theorem bessel (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ → ∀ p : ℝ≥0∞, 1 ≤ p →
        ∀ f : ℂ → ℂ, Differentiable ℂ f → seqNorm φ p Λ f ≤ ENNReal.ofReal C * fockNorm φ μ p f :=
  sorry

/-! ## Completeness, Fatou, normal families -/

/-- **Completeness of `F^p_φ`**: a Cauchy sequence converges, in norm and locally uniformly. -/
theorem memFock_complete {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : ℕ → ℂ → ℂ} (hf : ∀ n, MemFock φ μ p (f n))
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m, N ≤ m → ∀ n, N ≤ n →
      fockNorm φ μ p (fun z ↦ f m z - f n z) < ε) :
    ∃ g : ℂ → ℂ, MemFock φ μ p g ∧ TendstoLocallyUniformly f g atTop ∧
      Tendsto (fun n ↦ fockNorm φ μ p (fun z ↦ f n z - g z)) atTop (𝓝 0) := sorry

/-- **Fatou's lemma for `fockNorm` with varying weights**: if `f_n → g`, `φ_n → φ'` and
`ρ_{μ_n} → ρ_{μ'}` pointwise, then `‖g‖_{F^p_{φ'}} ≤ liminf ‖f_n‖_{F^p_{φ_n}}`. -/
theorem fockNorm_le_liminf {p : ℝ≥0∞} {φs : ℕ → ℂ → ℝ} {μs : ℕ → Measure ℂ}
    {fs : ℕ → ℂ → ℂ} {φ' : ℂ → ℝ} {μ' : Measure ℂ} {g : ℂ → ℂ}
    (hφc : ∀ n, Continuous (φs n)) (hfc : ∀ n, Continuous (fs n))
    (hφ : ∀ z, Tendsto (fun n ↦ φs n z) atTop (𝓝 (φ' z)))
    (hρ : ∀ z, Tendsto (fun n ↦ massRadius (μs n) z) atTop (𝓝 (massRadius μ' z)))
    (hg : ∀ z, Tendsto (fun n ↦ fs n z) atTop (𝓝 (g z))) :
    fockNorm φ' μ' p g ≤ liminf (fun n ↦ fockNorm (φs n) (μs n) p (fs n)) atTop := sorry

/-- **Montel, locally bounded form**: a sequence of entire functions that is uniformly bounded on
every disc `D̄(0, R)` has a locally uniformly convergent subsequence (limit entire). -/
theorem exists_subseq_tendstoLocallyUniformly_of_bounded {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n))
    (hb : ∀ R : ℝ, ∃ B : ℝ, ∀ n, ∀ z ∈ closedBall (0 : ℂ) R, ‖F n z‖ ≤ B) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      TendstoLocallyUniformly (fun k ↦ F (ns k)) g atTop := sorry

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
      fockNorm φ' μ' p g ≤ liminf (fun n ↦ fockNorm (φs n) (μs n) p (fs n)) atTop := sorry

end MMO
