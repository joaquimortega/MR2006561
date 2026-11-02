import MarcoMassanedaOrtega.InterpolationSufficiency
import MarcoMassanedaOrtega.InterpolationNecessity

/-!
# M19 — Main theorems A and B (paper, p. 865)

Blueprint: `blueprint/M19_Main.md`.

The theorems are first proved for regular weights (`theoremA_regular`, `theoremA_top_regular`,
`theoremB_regular`), assembling §§4–8:
* sampling: Lemma 27(b),(c) (M13), Theorem 36 (M14), Theorem 39 (M16) for `(1+ε)φ`, the scaling
  `D⁻_{cμ} = c⁻¹ D⁻_μ` (M08), and the sampling sufficiency of §5 (M15) with the Bessel
  inequality for separated sequences (M07);
* interpolation: Lemma 27(a) (M13), `interpolation_necessity` (M18), `interpolation_sufficiency`
  (M17).
They are then transferred to general doubling weights through the regularisation (Theorem 14 and
the transfer lemmas of M08).  `theoremA`, `theoremA_top` and `theoremB` are verbatim copies of the
statements in `comparator/statements.lean`.

All statements are proved in the blueprint; proofs here are `sorry`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## `seqNorm` and sampling: elementary facts -/

/-- `‖v|Λ‖_{ℓ^p_φ}` is monotone in the set. -/
theorem seqNorm_mono {φ : ℂ → ℝ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ} (h : Λ ⊆ Λ') (v : ℂ → ℂ) :
    seqNorm φ p Λ v ≤ seqNorm φ p Λ' v := sorry

/-- `‖v|Λ‖_{ℓ^p_φ}` is subadditive over finite unions (`p ≥ 1`). -/
theorem seqNorm_iUnion_le {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {n : ℕ} (Λs : Fin n → Set ℂ)
    (v : ℂ → ℂ) : seqNorm φ p (⋃ i, Λs i) v ≤ ∑ i, seqNorm φ p (Λs i) v := sorry

/-- A sequence containing a sampling sequence and satisfying the Bessel (Carleson) inequality is
sampling. -/
theorem IsSampling.of_subset {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ}
    (h : IsSampling φ μ p Λ') (hsub : Λ' ⊆ Λ)
    (hB : ∃ B : ℝ≥0, ∀ f, MemFock φ μ p f → seqNorm φ p Λ f ≤ B * fockNorm φ μ p f) :
    IsSampling φ μ p Λ := sorry

/-- For `p = ∞` a sequence containing a sampling sequence is sampling. -/
theorem IsSampling.of_subset_top {φ : ℂ → ℝ} {μ : Measure ℂ} {Λ Λ' : Set ℂ}
    (h : IsSampling φ μ ∞ Λ') (hsub : Λ' ⊆ Λ) : IsSampling φ μ ∞ Λ := sorry

/-! ## Theorems A and B for regular weights -/

/-- **Theorem A, `p < ∞`, for regular weights.** -/
theorem theoremA_regular {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ∞) (Λ : Set ℂ) :
    IsSampling φ (densityMeasure w) p Λ ↔
      IsFiniteUnionRhoSeparated (densityMeasure w) Λ ∧
        ∃ Λ' ⊆ Λ, IsRhoSeparated (densityMeasure w) Λ' ∧
          criticalDensity < lowerDensity (densityMeasure w) Λ' := sorry

/-- **Theorem A, `p = ∞`, for regular weights.** -/
theorem theoremA_top_regular {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (Λ : Set ℂ) :
    IsSampling φ (densityMeasure w) ∞ Λ ↔
      ∃ Λ' ⊆ Λ, IsRhoSeparated (densityMeasure w) Λ' ∧
        criticalDensity < lowerDensity (densityMeasure w) Λ' := sorry

/-- **Theorem B for regular weights.** -/
theorem theoremB_regular {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (Λ : Set ℂ) :
    IsInterpolating φ (densityMeasure w) p Λ ↔
      IsRhoSeparated (densityMeasure w) Λ ∧
        upperDensity (densityMeasure w) Λ < criticalDensity := sorry

/-! ## The main theorems (verbatim from `comparator/statements.lean`) -/

/-- **Theorem A, `p < ∞`** (paper, p. 865).  A sequence `Λ` is sampling for `F^p_φ`,
`1 ≤ p < ∞`, if and only if `Λ` is a finite union of `ρ`-separated sequences and contains a
`ρ`-separated subsequence `Λ'` with `D⁻_{Δφ}(Λ') > 1/2π`. -/
theorem theoremA (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (Λ : Set ℂ) :
    IsSampling φ μ p Λ ↔
      IsFiniteUnionRhoSeparated μ Λ ∧
        ∃ Λ' ⊆ Λ, IsRhoSeparated μ Λ' ∧ criticalDensity < lowerDensity μ Λ' := sorry

/-- **Theorem A, `p = ∞`** (paper, p. 865).  A sequence `Λ` is sampling for `F^∞_φ` if and only
if it contains a `ρ`-separated subsequence `Λ'` with `D⁻_{Δφ}(Λ') > 1/2π`. -/
theorem theoremA_top (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (Λ : Set ℂ) :
    IsSampling φ μ ∞ Λ ↔
      ∃ Λ' ⊆ Λ, IsRhoSeparated μ Λ' ∧ criticalDensity < lowerDensity μ Λ' := sorry

/-- **Theorem B** (paper, p. 865).  A sequence `Λ` is interpolating for `F^p_φ`, `p ∈ [1, ∞]`,
if and only if `Λ` is `ρ`-separated and `D⁺_{Δφ}(Λ) < 1/2π`. -/
theorem theoremB (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (Λ : Set ℂ) :
    IsInterpolating φ μ p Λ ↔ IsRhoSeparated μ Λ ∧ upperDensity μ Λ < criticalDensity := sorry

end MMO
