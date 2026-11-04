import MarcoMassanedaOrtega.Partition
import OrtegaCerdaMultipliers.LogModulusWeak

/-!
# M06 — Cell potentials (paper, pp. 877–881, 907–908)

Blueprint: `blueprint/M06_CellPotentials.md`.

The analytic machinery shared by Theorem 17 (the multiplier, M09) and Theorem 41 (sufficiency for
interpolation, M17).  A family of *balanced cells* consists of centres
`c k` (`δ`-separated at the scale `ρ = ρ_μ`) and, for each cell, two finite positive measures
`α k`, `β k` without atoms and a finite set of atoms `Λ k`, all within `A ρ(c k)` of `c k`, such
that the signed measure `σ_k = α_k - β_k - Σ_{w ∈ Λ_k} δ_w` has vanishing moments of order `< m`.
The potential is
`U(z) = Σ_k ∫ log|z - ζ| dσ_k(ζ)` (`cellSum`).

Instances (see the blueprint, §5; both have `β_k = 0`, the component `β` is kept for generality):
* Theorem 17: `α_k = (2π)⁻¹ μ|R_k`, `β_k = 0`, `Λ_k` the points of Lemma 15;
* Theorem 41: `α_k = (2π)⁻¹ (1-ε) μ|R_k`, `β_k = 0`, `Λ_k = (Λ ∩ R_k) ∪ Σ_k`.

Results: per-cell Taylor bound (`abs_cellPot_le_of_far`), absolute summability and far field
(`balancedCells_farField`), the near-field estimate (`balancedCells_nearField`: `U(z)` equals
`-Σ_{w ∈ atoms ∩ D(z, Lρ(z))} log(|z - w|/ρ(z))` up to a bounded error), continuity off the atoms,
local integrability, the distributional Laplacian `ΔU = 2π Σ_k σ_k`, the multiplier
(`exists_multiplier_of_balancedCells`, via the vendored `OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus`)
and its two-sided bound `|g| ≃ e^φ d(z, atoms)/ρ(z)` (`multiplier_of_balancedCells`, the step shared
by Theorems 17 and 41).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Tame measures -/

/-- A measure `α` is *log-tame* at the scale `ρ_μ` with energy `E`: its logarithmic energy at the
scale `ρ_μ(z)` is at most `E` at every point, and its logarithmic potential is continuous.
(The first condition excludes atoms when `μ` is doubling.) -/
structure IsLogTame (μ : Measure ℂ) (E : ℝ) (α : Measure ℂ) : Prop where
  logEnergy_le : ∀ z : ℂ,
    ∫⁻ ζ, ENNReal.ofReal (Real.log (massRadius μ z / ‖z - ζ‖)) ∂α ≤ ENNReal.ofReal E
  continuous_logPot : Continuous fun z ↦ ∫ ζ, Real.log ‖z - ζ‖ ∂α

theorem isLogTame_zero (μ : Measure ℂ) (E : ℝ) : IsLogTame μ E 0 := sorry

/-- Measures dominated by a doubling measure with bounded support are log-tame (by Lemma 5(a)). -/
theorem isLogTame_of_le_smul (Cd : ℝ≥0) (K : ℝ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ α : Measure ℂ,
      α ≤ ENNReal.ofReal K • μ → (∃ (c : ℂ) (r : ℝ), α (closedBall c r)ᶜ = 0) →
        IsLogTame μ E α := sorry

/-! ## Balanced cells -/

/-- **Balanced cells** at the scale `ρ = ρ_μ`: centres `c k`, pairwise `δ`-separated; finite
log-tame measures `α k`, `β k` of mass `≤ M` and at most `M` atoms `Λ k`, all carried by
`D̄(c k, A ρ(c k))`; atoms of different cells distinct; and the signed measures
`α_k - β_k - Σ_{w ∈ Λ_k} δ_w` have vanishing complex moments of order `< m`. -/
structure IsBalancedCells (μ : Measure ℂ) (δ A M E : ℝ) (m : ℕ) (c : ℕ → ℂ)
    (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ) : Prop where
  separated : ∀ k l, k ≠ l →
    δ * max (massRadius μ (c k)) (massRadius μ (c l)) ≤ dist (c k) (c l)
  measure_α_le : ∀ k, α k univ ≤ ENNReal.ofReal M
  measure_β_le : ∀ k, β k univ ≤ ENNReal.ofReal M
  card_le : ∀ k, ((Λ k).card : ℝ) ≤ M
  support_α : ∀ k, α k (closedBall (c k) (A * massRadius μ (c k)))ᶜ = 0
  support_β : ∀ k, β k (closedBall (c k) (A * massRadius μ (c k)))ᶜ = 0
  atoms_mem : ∀ k, ∀ w ∈ Λ k, dist w (c k) ≤ A * massRadius μ (c k)
  disjoint_atoms : Pairwise (Function.onFun Disjoint Λ)
  tame_α : ∀ k, IsLogTame μ E (α k)
  tame_β : ∀ k, IsLogTame μ E (β k)
  moments : ∀ k, ∀ j < m, ∫ ζ, ζ ^ j ∂(α k) = ∫ ζ, ζ ^ j ∂(β k) + ∑ w ∈ Λ k, w ^ j

/-- The logarithmic potential of the cell `k`:
`∫ log|z - ζ| dα_k - ∫ log|z - ζ| dβ_k - Σ_{w ∈ Λ_k} log|z - w|`. -/
def cellPot (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ) (k : ℕ) (z : ℂ) : ℝ :=
  ∫ ζ, Real.log ‖z - ζ‖ ∂(α k) - ∫ ζ, Real.log ‖z - ζ‖ ∂(β k) - ∑ w ∈ Λ k, Real.log ‖z - w‖

/-- The potential `U(z) = Σ_k ∫ log|z - ζ| dσ_k(ζ)`. -/
def cellSum (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ) (z : ℂ) : ℝ :=
  ∑' k, cellPot α β Λ k z

/-- The set of all atoms `⋃_k Λ_k`. -/
def atomSet (Λ : ℕ → Finset ℂ) : Set ℂ :=
  ⋃ k, (Λ k : Set ℂ)

/-- **Per-cell far-field bound** (Taylor expansion of `log|z - ζ|` at `c` plus moment
cancellation): if the cell is carried by `D̄(c, r)` and `2r ≤ |z - c|`, then
`|∫ log|z - ζ| dσ_k| ≤ 2 ‖σ_k‖ (r/|z - c|)^m`. -/
theorem abs_cellPot_le_of_far {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ} {k m : ℕ} {c z : ℂ}
    {r : ℝ} (hαf : IsFiniteMeasure (α k)) (hβf : IsFiniteMeasure (β k))
    (hα : α k (closedBall c r)ᶜ = 0) (hβ : β k (closedBall c r)ᶜ = 0)
    (hΛ : ∀ w ∈ Λ k, dist w c ≤ r)
    (hmom : ∀ j < m, ∫ ζ, ζ ^ j ∂(α k) = ∫ ζ, ζ ^ j ∂(β k) + ∑ w ∈ Λ k, w ^ j) (hm : 1 ≤ m)
    (hz : 2 * r ≤ dist z c) :
    |cellPot α β Λ k z| ≤
      2 * ((α k univ).toReal + (β k univ).toReal + (Λ k).card) * (r / dist z c) ^ m := sorry

/-- **Absolute summability and far field**: for `m` larger than a threshold depending only on
`Cd` and `δ`, `Σ_k |∫ log|z - ζ| dσ_k|` converges for every `z`, and the part over the cells with
`|z - c_k| ≥ L₀ ρ(z)` is bounded by a constant `C = C(Cd, δ, m, A, M)`. -/
theorem balancedCells_farField (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ A M E : ℝ, ∃ L₀ C : ℝ, 0 < L₀ ∧ 0 < C ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ)
        (Λ : ℕ → Finset ℂ), IsBalancedCells μ δ A M E m c α β Λ → ∀ z : ℂ,
        Summable (fun k ↦ |cellPot α β Λ k z|) ∧
          ∑' k, {k | L₀ * massRadius μ z ≤ dist z (c k)}.indicator
            (fun k ↦ |cellPot α β Λ k z|) k ≤ C := sorry

/-- **Near field** (the paper's `I₂`, `S₂`; pp. 879, 881, 908): off the atoms,
`U(z) = -Σ_{w ∈ atoms, |z - w| < Lρ(z)} log(|z - w|/ρ(z)) + O(1)`, with a bound depending only on
`Cd, δ, m, A, M, E, L`.  In particular `|U| ≤ C` when there are no atoms. -/
theorem balancedCells_nearField (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ A M E L : ℝ, 0 < L → ∃ C : ℝ, 0 < C ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ)
        (Λ : ℕ → Finset ℂ), IsBalancedCells μ δ A M E m c α β Λ → ∀ z : ℂ, z ∉ atomSet Λ →
        |cellSum α β Λ z + ∑ᶠ w ∈ atomSet Λ ∩ ball z (L * massRadius μ z),
            Real.log (‖z - w‖ / massRadius μ z)| ≤ C := sorry

/-- The atoms are locally finite. -/
theorem balancedCells_atomSet_finite {Cd : ℝ≥0} {δ A M E : ℝ} {m : ℕ} {μ : Measure ℂ}
    {c : ℕ → ℂ} {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ} (hμ : IsDoublingMeasure μ Cd)
    (hδ : 0 < δ) (hcells : IsBalancedCells μ δ A M E m c α β Λ) (K : Set ℂ)
    (hK : Bornology.IsBounded K) : (K ∩ atomSet Λ).Finite := sorry

/-- `U` is continuous off the atoms. -/
theorem balancedCells_continuousOn (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (A M E : ℝ) (μ : Measure ℂ), IsDoublingMeasure μ Cd →
      ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ),
        IsBalancedCells μ δ A M E m c α β Λ → ContinuousOn (cellSum α β Λ) (atomSet Λ)ᶜ := sorry

/-- `U` is locally integrable. -/
theorem balancedCells_locallyIntegrable (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (A M E : ℝ) (μ : Measure ℂ), IsDoublingMeasure μ Cd →
      ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ),
        IsBalancedCells μ δ A M E m c α β Λ → LocallyIntegrable (cellSum α β Λ) := sorry

/-- **The distributional Laplacian** `ΔU = 2π Σ_k σ_k`:
`∫ U Δχ = 2π Σ_k (∫ χ dα_k - ∫ χ dβ_k - Σ_{w ∈ Λ_k} χ(w))` for test functions `χ`. -/
theorem balancedCells_laplacian (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (A M E : ℝ) (μ : Measure ℂ), IsDoublingMeasure μ Cd →
      ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ),
        IsBalancedCells μ δ A M E m c α β Λ → ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ →
          HasCompactSupport χ →
          ∫ z, cellSum α β Λ z * Laplacian.laplacian χ z =
            2 * Real.pi * ∑' k, (∫ ζ, χ ζ ∂(α k) - ∫ ζ, χ ζ ∂(β k) - ∑ w ∈ Λ k, χ w) := sorry

/-- **The multiplier** (pp. 880, 908): if `Δφ = ν` and `ν = 2π Σ_k (α_k - β_k)` as distributions,
there is an entire `g` vanishing exactly on the atoms, with simple zeros, and
`log|g| = φ - U` off the atoms. -/
theorem exists_multiplier_of_balancedCells (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (A M E : ℝ) (μ : Measure ℂ), IsDoublingMeasure μ Cd →
      ∀ (φ : ℂ → ℝ) (ν : Measure ℂ), IsSubharmonicWeight univ φ ν →
      ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ),
        IsBalancedCells μ δ A M E m c α β Λ →
        (∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
          ∫ ζ, χ ζ ∂ν = 2 * Real.pi * ∑' k, (∫ ζ, χ ζ ∂(α k) - ∫ ζ, χ ζ ∂(β k))) →
        ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ w, g w = 0 ↔ w ∈ atomSet Λ) ∧
          (∀ w ∈ atomSet Λ, deriv g w ≠ 0) ∧
          ∀ z, z ∉ atomSet Λ → Real.log ‖g z‖ = φ z - cellSum α β Λ z := sorry

/-- **The multiplier with its two-sided bound** (the last step of Theorems 17 and 41, pp. 881,
908): if moreover the centres are `D`-dense (every `z` is within `D ρ(c_k)` of some `c_k`), every
cell has at least one atom and the atoms are `c₁`-separated, then the multiplier `g` vanishes
exactly on the atoms, the atoms are `R`-dense, and
`C⁻¹ e^{φ(z)} d(z, atoms)/ρ(z) ≤ |g(z)| ≤ C e^{φ(z)} d(z, atoms)/ρ(z)` for all `z`.  The threshold
`m₀` depends only on `Cd` and the separation `δ` of the centres; `C, R` on `Cd, δ, m, A, M, E, c₁, D`.
(Without the density hypothesis the bound fails: far from all cells `φ` may be harmonic.) -/
theorem multiplier_of_balancedCells (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (A M E c₁ D : ℝ), 0 < c₁ → ∃ C R : ℝ, 0 < C ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (φ : ℂ → ℝ) (ν : Measure ℂ),
      IsSubharmonicWeight univ φ ν → ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ),
      IsBalancedCells μ δ A M E m c α β Λ →
      (∀ z, ∃ k, dist z (c k) ≤ D * massRadius μ (c k)) → (∀ k, (Λ k).Nonempty) →
      IsRhoSeparatedWith μ c₁ (atomSet Λ) →
      (∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        ∫ ζ, χ ζ ∂ν = 2 * Real.pi * ∑' k, (∫ ζ, χ ζ ∂(α k) - ∫ ζ, χ ζ ∂(β k))) →
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ {w | g w = 0} = atomSet Λ ∧
        (∀ z, ∃ w ∈ atomSet Λ, dist z w ≤ R * massRadius μ z) ∧
        ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z (atomSet Λ) / massRadius μ z)) ≤ ‖g z‖ ∧
          ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z (atomSet Λ) / massRadius μ z)) := sorry

/-- **Balanced cells from a quasi-square partition** (Theorems 17 and 41): the cells
`α_k = μ|R_k`, `β_k = 0`, with atoms `Λ_k` carried by `D̄(c_k, B ρ_ν(c_k))` that match the
moments of `μ|R_k` of order `< m` (e.g. those of `lemma15`). -/
theorem isBalancedCells_of_partition (Cd : ℝ≥0) (K : ℝ) :
    ∃ E : ℝ, ∀ (μ ν : Measure ℂ), IsDoublingMeasure ν Cd → μ ≤ ENNReal.ofReal K • ν →
      ∀ (s L a A B : ℝ) (R : ℕ → Box), IsQuasiSquarePartition μ ν s L a A R → A ≤ B →
      ∀ (m : ℕ) (Λ : ℕ → Finset ℂ), 1 ≤ m →
        (∀ k, ∀ w ∈ Λ k, dist w (R k).centre ≤ B * massRadius ν (R k).centre) →
        Pairwise (Function.onFun Disjoint Λ) →
        (∀ k, ∀ j < m, ∫ ζ in (R k).toSet, ζ ^ j ∂μ = ∑ w ∈ Λ k, w ^ j) →
        IsBalancedCells ν a B (max s 0) E m (fun k ↦ (R k).centre)
          (fun k ↦ μ.restrict (R k).toSet) 0 Λ := sorry

end MMO
