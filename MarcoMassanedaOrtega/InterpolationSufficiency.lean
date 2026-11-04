import MarcoMassanedaOrtega.Discretization
import MarcoMassanedaOrtega.Transfer
import MarcoMassanedaOrtega.Nets

/-!
# M17 — Sufficient conditions for interpolation (paper, §7, pp. 905–908)

Blueprint: `blueprint/M17_InterpolationSufficiency.md`.

* Lemma 42 (`lemma42_lipschitz`, `lemma42`), proved by a sandwich argument instead of the paper's
  change of variables (which needs `ρ` differentiable; `ρ` is only Lipschitz).
* (16) (`eq16`): `ρ_{e^{-r}μ}/(r ρ_μ) → ∞` uniformly, directly from Remark 1, (4).
* Theorem 43 (`theorem43`): densities in discs control densities in the quasi-squares
  `R^s_α(z) = rhoRect μ z α s` of M04 (ratios `α ∈ [L⁻¹, L]`); `encard_inter_rhoRect_le` is the
  form used for Theorem 41 (applied to the `Box` cells of M05's partition).
* Theorem 41 (`theorem41`): `Λ` extends to the zero set of a multiplier for `(1-ε)φ`.  The
  conclusion lists the multiplier properties of `theorem17` for the weight `((1-ε)φ, (1-ε)μ)`.
  The proof follows M06 §5.3 (uniform partition `remark3`, `lemma15`, balanced cells).
* `interpolation_sufficiency`: the sufficiency part of Theorem B, for general doubling weights.

The rectangles `rhoRect μ z α s` are the half-open quasi-squares
`[x - sρ, x + sρ) × [y - αsρ, y + αsρ)` (`z = x + iy`, `ρ = ρ(z)`) of M04 (being introduced by the
M04 revision; the statements here are meant for that definition).

All statements are proved in the blueprint; proofs here are `sorry`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Quasi-squares: elementary geometry -/

/-- A quasi-square of ratio `α ≥ L⁻¹` (`L ≥ 1`) contains the disc `D^{s/L}(z)`. -/
theorem rhoBall_subset_rhoRect {μ : Measure ℂ} {z : ℂ} {L α s : ℝ} (hL : 1 ≤ L) (hα : L⁻¹ ≤ α) :
    rhoBall μ z (L⁻¹ * s) ⊆ rhoRect μ z α s := sorry

/-- A quasi-square of ratio `α ≤ L` (`L ≥ 1`) is contained in the disc `D^{2Ls}(z)`.  (For the
half-open `rhoRect` no lower bound on `α` is needed: for `α ≤ 0` the rectangle is empty.) -/
theorem rhoRect_subset_rhoBall {μ : Measure ℂ} {z : ℂ} {L α s : ℝ} (hL : 1 ≤ L) (hα : α ≤ L) :
    rhoRect μ z α s ⊆ rhoBall μ z (2 * L * s) := sorry

/-! ## Lemma 42 -/

/-- **Lemma 42, geometry (inner disc).**  If `τ` is `η`-Lipschitz, the region
`Ω(ζ) = {z : |z - ζ| < τ(z)}` contains `D(ζ, τ(ζ)/(1+η))`. -/
theorem ball_subset_setOf_dist_lt {τ : ℂ → ℝ} {η : ℝ}
    (hlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (hη : 0 ≤ η) (ζ : ℂ) :
    ball ζ (τ ζ / (1 + η)) ⊆ {z | dist z ζ < τ z} := sorry

/-- **Lemma 42, geometry (outer disc).**  If `τ` is `η`-Lipschitz with `η < 1`, then
`Ω(ζ) ⊆ D(ζ, τ(ζ)/(1-η))`. -/
theorem setOf_dist_lt_subset_ball {τ : ℂ → ℝ} {η : ℝ}
    (hlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (hη1 : η < 1) (ζ : ℂ) :
    {z | dist z ζ < τ z} ⊆ ball ζ (τ ζ / (1 - η)) := sorry

/-- **Lemma 42, geometry (values of `τ`).**  On `Ω(ζ)`,
`τ(ζ)/(1+η) ≤ τ(z) ≤ τ(ζ)/(1-η)`. -/
theorem le_and_le_of_dist_lt {τ : ℂ → ℝ} {η : ℝ}
    (hlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (hη : 0 ≤ η) (hη1 : η < 1) {z ζ : ℂ}
    (hz : dist z ζ < τ z) : τ ζ / (1 + η) ≤ τ z ∧ τ z ≤ τ ζ / (1 - η) := sorry

/-- **Lemma 42, abstract form** (no change of variables).  For a positive `η`-Lipschitz `τ` with
`η ≤ 1/2`, `I(ζ) = ∫_{|z-ζ|<τ(z)} dm(z)/(π τ(z)²)` satisfies `1 - 4η ≤ I(ζ) ≤ 1 + 16η`. -/
theorem lemma42_lipschitz {τ : ℂ → ℝ} {η : ℝ} (hη : 0 ≤ η) (hη2 : η ≤ 1 / 2)
    (hτ : ∀ z, 0 < τ z) (hlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (ζ : ℂ) :
    ENNReal.ofReal (1 - 4 * η) ≤
        ∫⁻ z in {z | dist z ζ < τ z}, ENNReal.ofReal ((Real.pi * τ z ^ 2)⁻¹) ∧
      ∫⁻ z in {z | dist z ζ < τ z}, ENNReal.ofReal ((Real.pi * τ z ^ 2)⁻¹) ≤
        ENNReal.ofReal (1 + 16 * η) := sorry

/-- **Lemma 42** (p. 905), corrected (NOTEBOOK: the printed bound `< 1/r` is not what the printed
argument gives; any `o(1)` suffices).  With `φ_r = e^{-r}φ`, i.e. `ρ_r = ρ_{e^{-r}μ}`,
`I_r(ζ) = ∫_{|z-ζ| < ρ_r(z)/r} r² dm(z) / (π ρ_r(z)²)` satisfies `|I_r(ζ) - 1| ≤ 16/r`
for `r ≥ 2`. -/
theorem lemma42 {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {r : ℝ} (hr : 2 ≤ r)
    (ζ : ℂ) :
    |(∫⁻ z in {z | dist z ζ < massRadius (ENNReal.ofReal (Real.exp (-r)) • μ) z / r},
        ENNReal.ofReal
          (r ^ 2 / (Real.pi * massRadius (ENNReal.ofReal (Real.exp (-r)) • μ) z ^ 2))).toReal - 1|
      ≤ 16 / r := sorry

/-- **(16)** (p. 905): `lim_{r→∞} ρ_{φ_r}(z)/(r ρ_φ(z)) = ∞` uniformly in `z`, with
`ρ_{φ_r} = ρ_{e^{-r}μ}`; uniform also in the measure (constants depend only on `Cd`). -/
theorem eq16 (Cd : ℝ≥0) (T : ℝ) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ r : ℝ, r₁ ≤ r → ∀ z : ℂ,
      T * r * massRadius μ z ≤ massRadius (ENNReal.ofReal (Real.exp (-r)) • μ) z := sorry

/-! ## Theorem 43 -/

/-- **Theorem 43** (p. 906).  Let `μ` be doubling and `ν` a positive measure with
`ν(D^r(z)) ≤ (1-ε) μ(D^r(z))` for all `r ≥ r₀` and all `z` (17).  There is `s₀` such that
`ν(R^s_α(z)) ≤ (1 - ε/2) μ(R^s_α(z))` for all `s ≥ s₀`, all ratios `α ∈ [L⁻¹, L]` and all `z`.
(`s₀` depends only on `Cd`, `L`, `ε`, `r₀`.  The paper takes `L = e`, `e` from Theorem 8(b).) -/
theorem theorem43 (Cd : ℝ≥0) (L : ℝ) (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) (r₀ : ℝ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ μ ν : Measure ℂ, IsDoublingMeasure μ Cd →
      (∀ r : ℝ, r₀ ≤ r → ∀ z : ℂ, ν (rhoBall μ z r) ≤ ENNReal.ofReal (1 - ε) * μ (rhoBall μ z r)) →
      ∀ s : ℝ, s₀ ≤ s → ∀ α : ℝ, L⁻¹ ≤ α → α ≤ L → ∀ z : ℂ,
        ν (rhoRect μ z α s) ≤ ENNReal.ofReal (1 - ε / 2) * μ (rhoRect μ z α s) := sorry

/-- **The upper density in quasi-squares** (Theorem 43 for the counting measure of `Λ`): if
`D⁺_μ(Λ) < θ`, then `#(Λ ∩ R^s_α(z)) ≤ θ μ(R^s_α(z))` for all large `s`, all `α ∈ [L⁻¹, L]`
and all `z`. -/
theorem encard_inter_rhoRect_le {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} {θ : ℝ≥0∞} (hD : upperDensity μ Λ < θ) {L : ℝ} (hL : 1 ≤ L) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∀ α : ℝ, L⁻¹ ≤ α → α ≤ L → ∀ z : ℂ,
      ((Λ ∩ rhoRect μ z α s).encard : ℝ≥0∞) ≤ θ * μ (rhoRect μ z α s) := sorry

/-! ## Theorem 41 -/

/-- **Theorem 41** (p. 905).  If `Λ` is `ρ`-separated and `D⁺_{Δφ}(Λ) < 1/2π`, there are `ε > 0`
and a sequence `Σ` such that `Λ ∪ Σ` is a `ρ`-separated net associated to `(1-ε)φ`: here
`Λ ∪ Σ` is the zero set of an entire `g` which is a multiplier for the weight `(1-ε)φ`, whose
Laplacian is `(1-ε)μ` (the properties of `theorem17` for that weight, with its own `ρ`). -/
theorem theorem41 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hsep : IsRhoSeparated μ Λ) (hD : upperDensity μ Λ < criticalDensity) :
    ∃ (ε : ℝ) (g : ℂ → ℂ) (R C : ℝ), 0 < ε ∧ ε < 1 ∧ Differentiable ℂ g ∧
      Λ ⊆ {w | g w = 0} ∧ 0 < C ∧
      IsRhoSeparated (ENNReal.ofReal (1 - ε) • μ) {w | g w = 0} ∧
      (∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius (ENNReal.ofReal (1 - ε) • μ) z) ∧
      ∀ z, C⁻¹ * (Real.exp ((1 - ε) * φ z) *
            (infDist z {w | g w = 0} / massRadius (ENNReal.ofReal (1 - ε) • μ) z)) ≤ ‖g z‖ ∧
        ‖g z‖ ≤ C * (Real.exp ((1 - ε) * φ z) *
            (infDist z {w | g w = 0} / massRadius (ENNReal.ofReal (1 - ε) • μ) z)) := sorry

/-! ## Sufficiency in Theorem B -/

/-- Subsets of interpolating sequences are interpolating (extend the data by `0`). -/
theorem IsInterpolating.mono {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ}
    (h : IsInterpolating φ μ p Λ') (hsub : Λ ⊆ Λ') : IsInterpolating φ μ p Λ := sorry

/-- **Sufficiency in Theorem B** (p. 905: Theorem 41 and Lemma 38), for general doubling weights:
a `ρ`-separated `Λ` with `D⁺_{Δφ}(Λ) < 1/2π` is interpolating for `F^p_φ`, `1 ≤ p ≤ ∞`. -/
theorem interpolation_sufficiency {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) (hD : upperDensity μ Λ < criticalDensity)
    (p : ℝ≥0∞) (hp : 1 ≤ p) : IsInterpolating φ μ p Λ := sorry

end MMO
