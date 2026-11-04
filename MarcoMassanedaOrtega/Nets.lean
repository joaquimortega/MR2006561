import MarcoMassanedaOrtega.Inclusions
import MarcoMassanedaOrtega.Corona

/-!
# M14 — Nets (paper, §4.5, pp. 901–902)

Blueprint: `blueprint/M14_Inclusions.md`, §4.7.

* `IsNet φ μ Λ`: `Λ` is the zero set of a multiplier (`IsMultiplierWith`, Theorem 17, M09) and
  its counting function satisfies the bound obtained in the proof of Lemma 37,
  `(1/2π) μ(D^{(1-θ)t}(z)) ≤ #(Λ ∩ D̄^t(z)) ≤ (1/2π) μ(D^{(1+θ)t}(z))` for `t ≥ t₀(θ)`.
* `exists_isNet` (from the counting form of Theorem 17 of M09), **Lemma 37** (`lemma37`).
* Multipliers: the dual family `g/((z - λ) g'(λ))` (`IsMultiplierWith.exists_dualFamily`, with
  `|g'(λ)| ≃ e^{φ(λ)}/ρ(λ)` from M09's `IsMultiplierWith.norm_deriv_bounds`), the representation
  `h(z) = ∑_λ h(λ) P_z(λ) g_λ(z)` for `h ∈ F^∞_{(1-ε)φ}` and the resulting pointwise domination
  (`IsMultiplierWith.norm_le_tsum`).
* **Lemma 38** (`lemma38`), and its multiplier form (`IsMultiplierWith.isInterpolating`,
  `IsMultiplierWith.isSampling`), for general doubling weights.  The sampling half is proved
  without weak limits (Lagrange-type representation, maximum principle and Liouville).
* Packaged forms: `lemma38_int` (used by M17: the conclusion of `theorem17` unpacked) and
  `exists_net` (nets for regular weights; no consumer, M18 uses the unpacked lemmas).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-- `Λ` is a *net* associated to the weight `(φ, μ)` (paper, Lemma 37, p. 901): `Λ` is the zero
set of a multiplier for `(φ, μ)` (M09's `IsMultiplierWith`, with `0 < C` and separation constant
`0 < δ`), and for every `θ > 0` there is `t₀` with
`(1/2π) μ(D^{(1-θ)t}(z)) ≤ #(Λ ∩ D̄^t(z)) ≤ (1/2π) μ(D^{(1+θ)t}(z))` for all `z` and `t ≥ t₀`.
(This is the counting bound `(1/2π) μ(D^{t-ε(t)}) ≤ n(z, tρ(z)) ≤ (1/2π) μ(D^{t+ε(t)})`,
`ε(t) = o(t)`, obtained in the proof of Lemma 37 for the multiplier constructed in the proof of
Theorem 17.) -/
structure IsNet (φ : ℂ → ℝ) (μ : Measure ℂ) (Λ : Set ℂ) : Prop where
  exists_multiplier : ∃ (g : ℂ → ℂ) (C R δ : ℝ), 0 < C ∧ 0 < δ ∧
    IsMultiplierWith φ μ C R δ g ∧ {w | g w = 0} = Λ
  counting : ∀ θ : ℝ, 0 < θ → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t → ∀ z : ℂ,
    criticalDensity * μ (rhoBall μ z ((1 - θ) * t)) ≤ (countRho μ Λ z t : ℝ≥0∞) ∧
      (countRho μ Λ z t : ℝ≥0∞) ≤ criticalDensity * μ (rhoBall μ z ((1 + θ) * t))

/-- Nets exist (the multiplier constructed in the proof of Theorem 17, with the counting bound of
the proof of Lemma 37; from the counting form of Theorem 17 of M09). -/
theorem exists_isNet {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) :
    ∃ Λ : Set ℂ, IsNet φ μ Λ := sorry

/-- **Lemma 37** (paper, p. 901): a net associated to `φ` has `D⁺_{Δφ}(Λ) = D⁻_{Δφ}(Λ) = 1/2π`. -/
theorem lemma37 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hΛ : IsNet φ μ Λ) :
    upperDensity μ Λ = criticalDensity ∧ lowerDensity μ Λ = criticalDensity := sorry

/-! ## Multipliers: dual family, representation -/

/-- **The dual family of a multiplier** (proof of Lemma 38): `g_λ(z) = g(z)/((z - λ) g'(λ))` is
entire, `g_λ(λ') = δ_{λλ'}` on `Z(g)`, and `|g_λ(z)| ≤ M e^{φ(z) - φ(λ)}`. -/
theorem IsMultiplierWith.exists_dualFamily {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ}
    {g : ℂ → ℂ} (hg : IsMultiplierWith φ μ C R δ g) (hφ : IsDoublingWeight φ μ) (hC : 0 < C)
    (hδ : 0 < δ) :
    ∃ (M : ℝ) (f : ℂ → ℂ → ℂ), 0 < M ∧ (∀ a, g a = 0 → Differentiable ℂ (f a)) ∧
      (∀ a, g a = 0 → ∀ b, g b = 0 → f a b = if a = b then 1 else 0) ∧
      ∀ a, g a = 0 → ∀ z, ‖f a z‖ ≤ M * Real.exp (φ z - φ a) := sorry

/-- **Pointwise domination on the zero set of a multiplier** (proof of Lemma 38, sampling part).
For `ε > 0` and `m ∈ ℕ` there is `C' > 0` such that every `h ∈ F^∞_{(1-ε)φ}` satisfies
`|h(z)| e^{-(1-ε)φ(z)} ≤ C' ∑_{λ ∈ Z(g)} |h(λ)| e^{-(1-ε)φ(λ)} / (1 + (|λ - z|/ρ(z))^m)`.
(From `h(z) = ∑_λ h(λ) P_z(λ) g(z)/((z - λ) g'(λ))`, `P_z` the peak function of Theorem 18 for
`ε`, which follows from the maximum principle and Liouville's theorem.) -/
theorem IsMultiplierWith.norm_le_tsum {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hφ : IsDoublingWeight φ μ) (hC : 0 < C) (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ h : ℂ → ℂ,
      MemFock (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • μ) ∞ h →
      ∀ z : ℂ, ENNReal.ofReal (‖h z‖ * Real.exp (-((1 - ε) * φ z))) ≤ ENNReal.ofReal C' *
        ∑' a : {w | g w = 0}, ENNReal.ofReal
          (‖h a‖ * Real.exp (-((1 - ε) * φ a)) / (1 + (dist (a : ℂ) z / massRadius μ z) ^ m)) :=
  sorry

/-- **Lemma 38, interpolation, for zero sets of multipliers**:
`Z(g) ∈ Int F^p_{(1+ε)φ}` for every `ε > 0` and `p ∈ [1, ∞]`. -/
theorem IsMultiplierWith.isInterpolating {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hφ : IsDoublingWeight φ μ) (hC : 0 < C) (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsInterpolating (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p {w | g w = 0} :=
  sorry

/-- **Lemma 38, interpolation part, in the form of the conclusion of `theorem17`** (used by M17,
Theorem 41): the zero set of an entire `g` with `ρ`-separated, `ρ`-dense zeros and
`|g| ≃ e^{φ} d(·, Z(g))/ρ` is in `Int F^p_{(1+ε)φ}` for every `ε > 0` and `p ∈ [1, ∞]`. -/
theorem lemma38_int {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    {R C : ℝ} (hg : Differentiable ℂ g) (hC : 0 < C) (hsep : IsRhoSeparated μ {w | g w = 0})
    (hdense : ∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z)
    (hbd : ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖ ∧
      ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)))
    {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsInterpolating (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p {w | g w = 0} :=
  sorry

/-- **Lemma 38, sampling, for zero sets of multipliers**:
`Z(g) ∈ Samp F^p_{(1-ε)φ}` for every `0 < ε < 1` and `p ∈ [1, ∞]`. -/
theorem IsMultiplierWith.isSampling {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hφ : IsDoublingWeight φ μ) (hC : 0 < C) (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsSampling (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • μ) p {w | g w = 0} := sorry

/-- **Lemma 38** (paper, p. 901): a net `Λ` associated to `φ` is in `Int F^p_{(1+ε)φ}` and,
for `ε < 1`, in `Samp F^p_{(1-ε)φ}`, for all `ε > 0` and `1 ≤ p ≤ ∞`.  (The paper says "for all
`ε > 0`"; for `ε ≥ 1` the weight `(1-ε)φ` is not a doubling weight.) -/
theorem lemma38 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hΛ : IsNet φ μ Λ) {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsInterpolating (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p Λ ∧
      (ε < 1 → IsSampling (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • μ) p Λ) := sorry

/-- **Nets for regular weights, packaged** (Theorem 17 + Lemma 37 + Lemma 38, sampling part):
there is a `ρ`-separated `S` with `D⁺_{Δφ}(S) = D⁻_{Δφ}(S) = 1/2π`
and `S ∈ Samp F^p_{(1-ε)φ}` for all `0 < ε < 1` and `p ∈ [1, ∞]`.  (Only the doubling-weight
part of `IsRegularWeight` is used.) -/
theorem exists_net {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K) :
    ∃ S : Set ℂ, IsRhoSeparated (densityMeasure w) S ∧
      upperDensity (densityMeasure w) S = criticalDensity ∧
      lowerDensity (densityMeasure w) S = criticalDensity ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ p : ℝ≥0∞, 1 ≤ p →
        IsSampling (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • densityMeasure w) p S :=
  sorry

end MMO
