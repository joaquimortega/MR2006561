import MarcoMassanedaOrtega.Basic

/-!
# Provisional interface for M17 (blueprint `M17_InterpolationSufficiency.md`, "Interface")

Definitions that the statements of M17 need and that another module will provide.  Each one is
marked `PROVISIONAL` with the module that should provide it; at reconciliation the provisional
copy is deleted and the M17 statements are rewritten to the provider's name (they are meant to be
definitionally equal).
-/

open MeasureTheory Metric Set
open scoped ENNReal NNReal

noncomputable section

namespace MMO

-- PROVISIONAL: to be provided by M04 (Remark 4, quasi-squares; unify with the cells of M05).
/-- The quasi-square `R^s_α(z)` of p. 906: the (half-open) rectangle centred at `z` with
horizontal half-side `s ρ(z)` and vertical half-side `α s ρ(z)`, i.e. with vertices
`z ± s ρ(z) ± i α s ρ(z)`.  It is `OC.rect (z.re - sρ) (z.re + sρ) (z.im - αsρ) (z.im + αsρ)`
(definitionally).  Half-open, so that partitions into such cells are exact. -/
def rhoRectProv (μ : Measure ℂ) (z : ℂ) (s α : ℝ) : Set ℂ :=
  {w : ℂ | w.re ∈ Ico (z.re - s * massRadius μ z) (z.re + s * massRadius μ z) ∧
    w.im ∈ Ico (z.im - α * s * massRadius μ z) (z.im + α * s * massRadius μ z)}

end MMO
