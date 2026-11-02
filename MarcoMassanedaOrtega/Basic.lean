import MarcoMassanedaOrtega.Defs

/-!
# Shared internal definitions (blueprint M00, §3)

Definitions used by several modules but not by the main statements (so they are not in
`Defs.lean`).  See `blueprint/M00_Defs.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace MMO

/-- The disc `D^r(z) = D(z, r ρ(z))` (paper, p. 868). -/
def rhoBall (μ : Measure ℂ) (z : ℂ) (r : ℝ) : Set ℂ :=
  ball z (r * massRadius μ z)

/-- The closed disc `D̄(z, r ρ(z))`. -/
def rhoClosedBall (μ : Measure ℂ) (z : ℂ) (r : ℝ) : Set ℂ :=
  closedBall z (r * massRadius μ z)

/-- The counting function `n_Λ(z, r ρ(z)) = #(Λ ∩ D̄(z, rρ(z)))` (paper, p. 888). -/
def countRho (μ : Measure ℂ) (Λ : Set ℂ) (z : ℂ) (r : ℝ) : ℕ∞ :=
  (Λ ∩ rhoClosedBall μ z r).encard

/-- The measure `w dm` with density `w`. -/
def densityMeasure (w : ℂ → ℝ) : Measure ℂ :=
  volume.withDensity fun z ↦ ENNReal.ofReal (w z)

/-- **Regular weights** (blueprint M00 §3.2): `φ` is a doubling weight whose Laplacian is
`w dm` with a continuous density `w ≃ ρ⁻²` that is locally Lipschitz at scale `ρ`,
`|w(z) - w(ζ)| ≤ K |z - ζ| ρ(z)⁻³` for `|z - ζ| ≤ ρ(z)`.  This is the class that the paper
works with from Remark 5 on (`Δφ ≃ ρ⁻²`, `|∇Δφ| ≲ ρ⁻³`); unlike `C^∞` it is invariant under the
scaled translations `τ_x` with the same constants and closed under locally uniform limits of the
densities (M11, M12). -/
structure IsRegularWeight (φ : ℂ → ℝ) (w : ℂ → ℝ) (Cd : ℝ≥0) (K : ℝ) : Prop where
  doublingWeight : IsDoublingWeight φ (densityMeasure w)
  doublingWith : IsDoublingWith (densityMeasure w) Cd
  continuous : Continuous w
  one_le : 1 ≤ K
  le_density : ∀ z, K⁻¹ / massRadius (densityMeasure w) z ^ 2 ≤ w z
  density_le : ∀ z, w z ≤ K / massRadius (densityMeasure w) z ^ 2
  lipschitz : ∀ z ζ, dist z ζ ≤ massRadius (densityMeasure w) z →
    |w z - w ζ| ≤ K * dist z ζ / massRadius (densityMeasure w) z ^ 3



/-- A *doubling measure with constant `Cd`* in the sense used by the measure-theoretic lemmas of
§2 (M02–M05): doubling with constant `Cd`, nonzero, and finite on balls.  For a doubling weight
`(φ, μ)` this holds with any doubling constant of `μ`
(`IsDoublingWeight.isDoublingMeasure`). -/
structure IsDoublingMeasure (μ : Measure ℂ) (Cd : ℝ≥0) : Prop where
  doublingWith : IsDoublingWith μ Cd
  ne_zero : μ ≠ 0
  measure_ball_lt_top : ∀ (z : ℂ) (r : ℝ), μ (ball z r) < ∞

/-- The quasi-distance `|z - ζ| / ρ(z)` that replaces the paper's `d_φ(z, ζ)` (blueprint §2.5). -/
def qdist (μ : Measure ℂ) (z ζ : ℂ) : ℝ :=
  dist z ζ / massRadius μ z

end MMO
