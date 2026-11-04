import MarcoMassanedaOrtega.Local
import MarcoMassanedaOrtega.Discretization

/-!
# M09 — The multiplier (paper, Theorem 17, pp. 880–881)

Blueprint: `blueprint/M09_Multiplier.md`.

* `IsMultiplierWith φ μ C R δ g`: `g` is a multiplier for `φ` with explicit constants: entire,
  zero set `ρ`-separated (`δ`) and `ρ`-dense (`R`), `|g| ≃ e^φ d(·, Z(g))/ρ` (`C`).
* `theorem17_strong`: the uniform construction (constants depending only on `Cd` and the
  separation `δ₀` of `Λ₀`), with zeros avoiding a given separated set `Λ₀`, `Z ∪ Λ₀` separated,
  and the counting bound
  `(1/2π) μ(D^{t - ε(t)}(z)) ≤ #(Z ∩ D̄^t(z)) ≤ (1/2π) μ(D^{t + ε(t)}(z))`,
  `ε(t) = C₁ (1 + t)^κ`, `κ < 1` (used by Lemma 37 and by §8).
* `IsMultiplierWith.replace_zero`: moving one zero; `theorem17_uniform` (prescribed zero `z₀`,
  uniform constants); `theorem17` (the main statement).
* `IsMultiplierWith.norm_deriv_bounds`: `|g'(λ)| ≃ e^{φ(λ)}/ρ(λ)` at the zeros (used by
  Lemma 38).
* `exists_countRho_ge`: a lower counting bound gives `#(Z ∩ D̄^r(z)) ≥ M` for some `r = r(M)`
  (used by Theorem 18).
* For §4 (M14): `IsMultiplierWith.isRhoSeparated`, `exists_isMultiplierWith_iff` (the bundled
  form with some constants `C, δ > 0` is equivalent to the unbundled fields of `theorem17`), and
  `theorem17_counting` (a multiplier whose zero set has the counting bound
  `(1/2π) μ(D^{(1-θ)t}(z)) ≤ #(Z ∩ D̄^t(z)) ≤ (1/2π) μ(D^{(1+θ)t}(z))` for `t ≥ t₀(θ)`; nets).

The construction uses the partitions of M05 (`Partition.lean`) and the cell-potential machinery
of M06 (`CellPotentials.lean`, `Discretization.lean`); the exact interface is listed in the
blueprint, §"Interface: needed from other modules".
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-- `g` is a **multiplier** for the weight `φ` (paper, Theorem 17 and p. 880), with explicit
constants: `g` is entire, its zero set `Z(g)` is `ρ`-separated with constant `δ` and `ρ`-dense
(`d(z, Z(g)) ≤ R ρ(z)`), and `C⁻¹ e^{φ(z)} d(z, Z(g))/ρ(z) ≤ |g(z)| ≤ C e^{φ(z)} d(z, Z(g))/ρ(z)`. -/
structure IsMultiplierWith (φ : ℂ → ℝ) (μ : Measure ℂ) (C R δ : ℝ) (g : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ g
  separated : IsRhoSeparatedWith μ δ {w | g w = 0}
  dense : ∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z
  le_norm : ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖
  norm_le : ∀ z, ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z))

/-- **Theorem 17, uniform strong form.**  Given `δ₀ > 0`, with constants depending only on
`(Cd, δ₀)`: for every set `Λ₀` that is `ρ`-separated with constant `δ₀` there is a multiplier `g`
for `φ` whose zeros avoid `Λ₀`, such that `Z(g) ∪ Λ₀` is `ρ`-separated with constant `δ`
(depending only on `Cd, δ₀`), and whose zeros satisfy the counting bound
`(1/2π) μ(D^{t - ε(t)}(z)) ≤ #(Z(g) ∩ D̄^t(z)) ≤ (1/2π) μ(D^{t + ε(t)}(z))` with
`ε(t) = C₁ (1 + t)^κ`, `κ < 1`. -/
theorem theorem17_strong (Cd : ℝ≥0) (δ₀ : ℝ) (hδ₀ : 0 < δ₀) :
    ∃ (C R δ C₁ κ : ℝ), 0 < C ∧ 0 < R ∧ 0 < δ ∧ 0 < C₁ ∧ 0 < κ ∧ κ < 1 ∧
      ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ Λ₀ : Set ℂ, IsRhoSeparatedWith μ δ₀ Λ₀ →
      ∃ g : ℂ → ℂ, IsMultiplierWith φ μ C R δ g ∧ Disjoint {w | g w = 0} Λ₀ ∧
        IsRhoSeparatedWith μ δ ({w | g w = 0} ∪ Λ₀) ∧
        ∀ (z : ℂ) (t : ℝ), 0 ≤ t →
          ENNReal.ofReal (1 / (2 * Real.pi)) * μ (rhoBall μ z (t - C₁ * (1 + t) ^ κ)) ≤
              (countRho μ {w | g w = 0} z t : ℝ≥0∞) ∧
            (countRho μ {w | g w = 0} z t : ℝ≥0∞) ≤
              ENNReal.ofReal (1 / (2 * Real.pi)) * μ (rhoBall μ z (t + C₁ * (1 + t) ^ κ)) :=
  sorry

/-- **Moving one zero of a multiplier.**  If `g` is a multiplier, `a` a zero of `g`, `w` a point
with `|w - a| ≤ K ρ(a)` that is not another zero of `g`, and `(Z(g) \ {a}) ∪ {w}` is separated
with constant `δ'`, then `(z - w) · (g(z)/(z - a))` is a multiplier, with constants depending
only on `Cd, C, R, δ, K, δ'`. -/
theorem IsMultiplierWith.replace_zero (Cd : ℝ≥0) (C R δ K δ' : ℝ) (hδ : 0 < δ) (hδ' : 0 < δ') :
    ∃ C' R' : ℝ, 0 < C' ∧ 0 < R' ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ g : ℂ → ℂ, IsMultiplierWith φ μ C R δ g →
      ∀ a w : ℂ, g a = 0 → dist w a ≤ K * massRadius μ a → (g w = 0 → w = a) →
        IsRhoSeparatedWith μ δ' (insert w ({z | g z = 0} \ {a})) →
        IsMultiplierWith φ μ C' R' δ' (fun z ↦ (z - w) * dslope g a z) := sorry

/-- **Theorem 17, uniform form with a prescribed zero**: constants depending only on `Cd`. -/
theorem theorem17_uniform (Cd : ℝ≥0) :
    ∃ C R δ : ℝ, 0 < C ∧ 0 < R ∧ 0 < δ ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ z₀ : ℂ, ∃ g : ℂ → ℂ, IsMultiplierWith φ μ C R δ g ∧ g z₀ = 0 :=
  sorry

/-- **Theorem 17** (paper, p. 880): the multiplier.  There is an entire `g`, vanishing at a
prescribed `z₀`, whose zero set `Z` is `ρ`-separated and `ρ`-dense (every `z` is within
`R ρ(z)` of `Z`; equivalently `sup_z d_φ(z, Z) < ∞`), with `|g(z)| ≃ e^{φ(z)} d(z, Z)/ρ(z)`
(equivalently `≃ e^{φ(z)} d_φ(z, Z)`, by Lemma 4(a)). -/
theorem theorem17 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (z₀ : ℂ) :
    ∃ (g : ℂ → ℂ) (R C : ℝ), Differentiable ℂ g ∧ g z₀ = 0 ∧ 0 < C ∧
      IsRhoSeparated μ {w | g w = 0} ∧
      (∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z) ∧
      ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖ ∧
        ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) := sorry

/-- The zero set of a multiplier with `δ > 0` is `ρ`-separated. -/
theorem IsMultiplierWith.isRhoSeparated {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hδ : 0 < δ) : IsRhoSeparated μ {w | g w = 0} := sorry

/-- **Bundled and unbundled multipliers**: `IsMultiplierWith` for some constants `C, δ > 0` is
equivalent to the fields of `theorem17` without the prescribed zero (entire, `ρ`-separated and
`ρ`-dense zero set, `|g| ≃ e^φ d(·, Z(g))/ρ`).  The right-hand side is the provisional
`IsMultiplier` of M14. -/
theorem exists_isMultiplierWith_iff {φ : ℂ → ℝ} {μ : Measure ℂ} {g : ℂ → ℂ} :
    (∃ C R δ : ℝ, 0 < C ∧ 0 < δ ∧ IsMultiplierWith φ μ C R δ g) ↔
      Differentiable ℂ g ∧ IsRhoSeparated μ {w | g w = 0} ∧
        (∃ R : ℝ, ∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ z,
          C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖ ∧
            ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) := sorry

/-- **Multipliers with the counting bound** (nets, Lemma 37): a multiplier whose zero set `Z`
satisfies, for every `θ > 0` and `t ≥ t₀(θ)`,
`(1/2π) μ(D^{(1-θ)t}(z)) ≤ #(Z ∩ D̄^t(z)) ≤ (1/2π) μ(D^{(1+θ)t}(z))`. -/
theorem theorem17_counting {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) :
    ∃ (g : ℂ → ℂ) (C R δ : ℝ), 0 < C ∧ 0 < δ ∧ IsMultiplierWith φ μ C R δ g ∧
      ∀ θ : ℝ, 0 < θ → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t → ∀ z : ℂ,
        criticalDensity * μ (rhoBall μ z ((1 - θ) * t)) ≤ (countRho μ {w | g w = 0} z t : ℝ≥0∞) ∧
          (countRho μ {w | g w = 0} z t : ℝ≥0∞) ≤
            criticalDensity * μ (rhoBall μ z ((1 + θ) * t)) := sorry

/-- **Derivative of a multiplier at its zeros**: `|g'(a)| ≃ e^{φ(a)}/ρ(a)` (paper, p. 902,
"the growth condition of the multiplier gives `|f'(λ)| ≃ e^{φ(λ)}/ρ(λ)`"). -/
theorem IsMultiplierWith.norm_deriv_bounds {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ}
    {g : ℂ → ℂ} (hg : IsMultiplierWith φ μ C R δ g) (hφ : IsDoublingWeight φ μ) (hδ : 0 < δ)
    {a : ℂ} (ha : g a = 0) :
    C⁻¹ * (Real.exp (φ a) / massRadius μ a) ≤ ‖deriv g a‖ ∧
      ‖deriv g a‖ ≤ C * (Real.exp (φ a) / massRadius μ a) := sorry

/-- **Many points in large discs** (paper, proof of Theorem 18, "for each `M` there exists `r`
such that `#(Σ ∩ B(λ, r)) ≳ M`"): a lower counting bound as in `theorem17_strong` gives
`#(Z ∩ D̄^r(z)) ≥ M` with `r = r(Cd, C₁, κ, M)`. -/
theorem exists_countRho_ge (Cd : ℝ≥0) (C₁ κ : ℝ) (hκ : κ < 1) (M : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (Z : Set ℂ) (z : ℂ),
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal (1 / (2 * Real.pi)) *
          μ (rhoBall μ z (t - C₁ * (1 + t) ^ κ)) ≤ (countRho μ Z z t : ℝ≥0∞)) →
        (M : ℕ∞) ≤ countRho μ Z z r := sorry

end MMO
