import MarcoMassanedaOrtega.Doubling.Basic

/-!
# M21 — The metric `d_φ` and Lemma 4 (paper, p. 869)

The paper's distance `d_φ` is the path metric of `ρ⁻² dz ⊗ dz̄`,
`d_φ(z, ζ) = inf ∫₀¹ |γ'(t)| ρ(γ(t))⁻¹ dt` over piecewise `C¹` curves from `z` to `ζ`.  We take
the infimum over **polygonal** paths (finite lists of vertices), which gives the same value for
continuous `ρ > 0` and avoids reparametrisation and concatenation of `C¹` curves.

The rest of the project does not use `d_φ` (blueprint README §2.5): every statement is phrased
with `qdist μ z ζ = |z - ζ|/ρ(z)`.  This module records the comparison (Lemma 4), with the upper
exponent of Lemma 4(b) corrected (NOTEBOOK: the printed exponent `2 - δ` is false).
See `blueprint/M21_Metric.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-- The `ρ`-length of the segment `[a, b]`: `|b - a| ∫₀¹ ρ(a + t(b - a))⁻¹ dt`. -/
def segLength (μ : Measure ℂ) (a b : ℂ) : ℝ :=
  ‖b - a‖ * ∫ t in (0 : ℝ)..1, (massRadius μ (a + (t : ℂ) * (b - a)))⁻¹

/-- The `ρ`-length of the polygonal path through the vertices of a list. -/
def polyLength (μ : Measure ℂ) : List ℂ → ℝ
  | a :: b :: l => segLength μ a b + polyLength μ (b :: l)
  | _ => 0

/-- The distance `d_φ(z, ζ)` (with `Δφ = μ`): the infimum of the `ρ`-lengths of the polygonal
paths `z = z₀, z₁, …, z_n, z_{n+1} = ζ`. -/
def rhoDist (μ : Measure ℂ) (z ζ : ℂ) : ℝ :=
  ⨅ l : List ℂ, polyLength μ (z :: (l ++ [ζ]))

theorem segLength_nonneg (μ : Measure ℂ) (a b : ℂ) : 0 ≤ segLength μ a b := sorry

theorem rhoDist_nonneg (μ : Measure ℂ) (z ζ : ℂ) : 0 ≤ rhoDist μ z ζ := sorry

theorem rhoDist_le_segLength (μ : Measure ℂ) (z ζ : ℂ) : rhoDist μ z ζ ≤ segLength μ z ζ := sorry

theorem rhoDist_self (μ : Measure ℂ) (z : ℂ) : rhoDist μ z z = 0 := sorry

theorem rhoDist_comm (μ : Measure ℂ) (z ζ : ℂ) : rhoDist μ z ζ = rhoDist μ ζ z := sorry

theorem rhoDist_triangle (μ : Measure ℂ) (z w ζ : ℂ) :
    rhoDist μ z ζ ≤ rhoDist μ z w + rhoDist μ w ζ := sorry

/-- **Lemma 4(a)** (p. 869): at bounded scale, `d_φ(z, ζ) ≃ |z - ζ|/ρ(z)`:
for every `r` there is `C` (depending on `Cd`, `r`) with
`C⁻¹ |z-ζ|/ρ(z) ≤ d_φ(z,ζ) ≤ C |z-ζ|/ρ(z)` if `|z - ζ| ≤ rρ(z)`. -/
theorem lemma4a (Cd : ℝ≥0) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ,
      dist z ζ ≤ r * massRadius μ z →
        C⁻¹ * qdist μ z ζ ≤ rhoDist μ z ζ ∧ rhoDist μ z ζ ≤ C * qdist μ z ζ := sorry

/-- **Lemma 4(b)** (p. 869), corrected: there is `δ ∈ (0, 1)` (depending on `Cd`) such that for
every `r > 0`, `C⁻¹ (|z-ζ|/ρ(z))^δ ≤ d_φ(z,ζ) ≤ C (|z-ζ|/ρ(z))^{1/δ}` if `|z - ζ| > rρ(z)`.
The paper prints the upper exponent `2 - δ`, which is false in general (NOTEBOOK; for
`μ = |z|^{10} dm` and `z = 0`, `d_φ(0, ζ) ≃ |ζ|^6`). -/
theorem lemma4b (Cd : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ, r * massRadius μ z < dist z ζ →
        C⁻¹ * qdist μ z ζ ^ δ ≤ rhoDist μ z ζ ∧ rhoDist μ z ζ ≤ C * qdist μ z ζ ^ (1 / δ) :=
  sorry

/-- (p. 869, after Lemma 4): `Λ` is `ρ`-separated iff `inf_{λ ≠ λ'} d_φ(λ, λ') > 0`. -/
theorem isRhoSeparated_iff_rhoDist {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd)
    (Λ : Set ℂ) :
    IsRhoSeparated μ Λ ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → ε ≤ rhoDist μ a b := sorry

end MMO
