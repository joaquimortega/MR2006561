import MarcoMassanedaOrtega.Nets

/-!
# M16 — Necessary conditions for sampling (paper, §6, pp. 903–905)

Blueprint: `blueprint/M16_SamplingNecessity.md`.

* **Lemma 40** by a dimension argument instead of the trace argument of [OS, Lemma 4]
  (`lemma40_general`): if `I ∈ Int F²_{ψ₁}` and `S ∈ Samp F²_{ψ₂}` is `ρ`-separated, with
  `ψ₂ = c ψ₁`, `c > 1`, then `#(I ∩ D̄^t(z)) ≤ #(S ∩ D̄^{t + A(1+t)^{1-δ}}(z))` for all `z` and
  `t ≥ 0`, with discs measured with the `ρ` of either weight.  The printed form is `lemma40`.
* Comparison of densities from a counting inequality with an `o(t)` loss in the radius
  (`density_le_of_countRho_le`, Lemma 11), and Lemma 40 in density form for regular weights
  (`lemma40_density`, used by M18).
* **Theorem 39** (`theorem39`): `D⁻_{Δφ}(Λ) ≥ 1/2π` for `ρ`-separated `Λ ∈ Samp F²_φ`, general
  doubling weights.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-- **Lemma 40, general form, by a dimension argument** (paper, p. 903; used in §6 with
`ψ₁ = (1-ε)φ`, `ψ₂ = φ`, and in §8 with `ψ₁ = φ`, `ψ₂ = (1+ε)φ`).  Let `ψ₁` be a doubling weight
with Laplacian `ν₁`, `c > 1`, `ψ₂ = c ψ₁` with Laplacian `ν₂ = c ν₁`.  If `I ∈ Int F²_{ψ₁}` and
`S ∈ Samp F²_{ψ₂}` is `ρ`-separated, there are `A > 0` and `δ ∈ (0, 1)` with
`#(I ∩ D̄^t(z)) ≤ #(S ∩ D̄^{t + A(1+t)^{1-δ}}(z))` for all `z` and `t ≥ 0`, both for the discs of
`ρ_{ν₁}` and for those of `ρ_{ν₂}`.  There is no `(1 - ε)` loss. -/
theorem lemma40_general {ψ₁ ψ₂ : ℂ → ℝ} {ν₁ ν₂ : Measure ℂ} (h₁ : IsDoublingWeight ψ₁ ν₁)
    {c : ℝ} (hc : 1 < c) (hψ : ∀ z, ψ₂ z = c * ψ₁ z) (hν : ν₂ = ENNReal.ofReal c • ν₁)
    {I S : Set ℂ} (hI : IsInterpolating ψ₁ ν₁ 2 I) (hS : IsSampling ψ₂ ν₂ 2 S)
    (hSsep : IsRhoSeparated ν₂ S) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ < 1 ∧ ∀ (z : ℂ) (t : ℝ), 0 ≤ t →
      countRho ν₁ I z t ≤ countRho ν₁ S z (t + A * (1 + t) ^ (1 - δ)) ∧
        countRho ν₂ I z t ≤ countRho ν₂ S z (t + A * (1 + t) ^ (1 - δ)) := sorry

/-- **Lemma 40** (paper, p. 903), as printed: let `0 < ε < 1`, `I ∈ Int F²_{(1-ε)φ}` and
`S ∈ Samp F²_φ` `ρ`-separated.  There is a positive function `E(t)` with `E(t)/t → 0` such that
for every `η > 0` there is `t₀` with `(1 - η) #(I ∩ D̄^t(z)) ≤ #(S ∩ D̄^{t + E(t)}(z))` for all
`z ∈ ℂ` and `t ≥ t₀`.  (The paper says "`ε > 0`"; `ε < 1` is needed for `(1-ε)φ` to be a
weight.) -/
theorem lemma40 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) {I S : Set ℂ}
    (hI : IsInterpolating (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • μ) 2 I)
    (hS : IsSampling φ μ 2 S) (hSsep : IsRhoSeparated μ S) :
    ∃ E : ℝ → ℝ, (∀ t, 0 < E t) ∧ Tendsto (fun t ↦ E t / t) atTop (𝓝 0) ∧
      ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, ∀ (z : ℂ) (t : ℝ), t₀ ≤ t →
        ENNReal.ofReal (1 - η) * (countRho μ I z t : ℝ≥0∞) ≤ countRho μ S z (t + E t) := sorry

/-- **Densities from a counting inequality** (end of the proofs of Theorems 39 and 44): if
`#(I ∩ D̄^t(z)) ≤ #(S ∩ D̄^{t + A(1+t)^{1-δ}}(z))` for all `z` and `t ≥ 0`, with `δ > 0`, then
`D⁻(I) ≤ D⁻(S)` and `D⁺(I) ≤ D⁺(S)` (Lemma 11). -/
theorem density_le_of_countRho_le {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {I S : Set ℂ} {A δ : ℝ} (hδ : 0 < δ)
    (hcount : ∀ (z : ℂ) (t : ℝ), 0 ≤ t →
      countRho μ I z t ≤ countRho μ S z (t + A * (1 + t) ^ (1 - δ))) :
    lowerDensity μ I ≤ lowerDensity μ S ∧ upperDensity μ I ≤ upperDensity μ S := sorry

/-- **Lemma 40 in density form** (Lemma 40 + Lemma 11; used by M18, Theorem 44): for
`0 < ε < 1`, if `I ∈ Int F²_{(1-ε)ψ}` and `S ∈ Samp F²_ψ` is `ρ`-separated, then
`D⁺_{Δψ}(I) ≤ D⁺_{Δψ}(S)` and `D⁻_{Δψ}(I) ≤ D⁻_{Δψ}(S)`.  (Only the doubling-weight part of
`IsRegularWeight` is used.) -/
theorem lemma40_density {ψ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hψ : IsRegularWeight ψ w Cd K)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {I S : Set ℂ}
    (hI : IsInterpolating (fun z ↦ (1 - ε) * ψ z) (ENNReal.ofReal (1 - ε) • densityMeasure w) 2 I)
    (hS : IsSampling ψ (densityMeasure w) 2 S) (hSsep : IsRhoSeparated (densityMeasure w) S) :
    upperDensity (densityMeasure w) I ≤ upperDensity (densityMeasure w) S ∧
      lowerDensity (densityMeasure w) I ≤ lowerDensity (densityMeasure w) S := sorry

/-- **Theorem 39** (paper, p. 903): if `Λ` is `ρ`-separated and `Λ ∈ Samp F²_φ`, then
`D⁻_{Δφ}(Λ) ≥ 1/2π`. -/
theorem theorem39 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hsep : IsRhoSeparated μ Λ) (hΛ : IsSampling φ μ 2 Λ) : criticalDensity ≤ lowerDensity μ Λ :=
  sorry

end MMO
