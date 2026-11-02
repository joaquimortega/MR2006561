import MarcoMassanedaOrtega.Basic

/-!
# Provisional interface for M14 (`Nets.lean`)

`IsMultiplier` packages the conclusion of Theorem 17 (paper, p. 880), without the prescribed zero.
It is needed to *state* Lemma 38 for zero sets of multipliers and to define nets (`IsNet`,
`Nets.lean`).

-- PROVISIONAL: to be provided by M09 (`Multiplier.lean`). If M09 defines an equivalent predicate,
-- delete this file and rename the uses; if M09 does not, move this definition to `Nets.lean`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-- `g` is a *multiplier* for the weight `(φ, μ)` (paper, Theorem 17, p. 880): `g` is entire, its
zero set `Z(g)` is `ρ`-separated and `ρ`-dense (every `z` is within `R ρ(z)` of `Z(g)`), and
`|g(z)| ≃ e^{φ(z)} dist(z, Z(g))/ρ(z)`.  This is the conclusion of `theorem17` without the
prescribed zero. -/
structure IsMultiplier (φ : ℂ → ℝ) (μ : Measure ℂ) (g : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ g
  isRhoSeparated : IsRhoSeparated μ {w | g w = 0}
  dense : ∃ R : ℝ, ∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z
  bound : ∃ C : ℝ, 0 < C ∧ ∀ z,
    C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖ ∧
      ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z))

end MMO
