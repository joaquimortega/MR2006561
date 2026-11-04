import MarcoMassanedaOrtega.CellPotentials
import OrtegaCerdaMultipliers.Quadrature

/-!
# M06 — Discretization: Lemma 15 (paper, pp. 876–877)

Blueprint: `blueprint/M06_CellPotentials.md`, §4.

* `exists_separated_psum`: in one cell (Euclidean, scale `r`), `N` points with prescribed centred
  power sums of order `1 ≤ t < m`, pairwise `c₀ r`-separated, within `B r` of the centre, and at
  distance `≥ c₀ r` from a given finite set of at most `P` points.  Built from
  `OC.exists_multiset_psum` (Newton–Vieta) and the roots-of-unity averaging
  `OC.sum_shift_rootsOfUnity_pow`, with a pigeonhole choice of rotations.
* **Lemma 15** (`lemma15`): the cells are processed one after the other; the points of each cell
  avoid the previously placed points and a given `ρ`-separated set `Γ`.  The signed form
  (prescribed atoms `Λ' k ⊆ Γ` subtracted from the cell measure) covers Theorem 41 (with
  `Λ' k = Λ ∩ R_k`, any integer mass; NOTEBOOK, B17), the prescribed zero `z₀` of Theorem 17
  (`Γ = {z₀}`, `Λ' k₀ = {z₀}`), and the multipliers of M09 whose zeros avoid a separated set
  `Λ₀` (`Γ = Λ₀`; Theorem 18 uses `Λ₀ = {η}`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-- **One cell.**  Given `m` there is `N₀` (`= max m 1 ^ 2`), and given moreover `K` there is
`B`, such that for every bound `P` on the number of forbidden points and every bound `N₁` on the
number of points there is `c₀ > 0` with: for every centre `c`, scale `r > 0`, number of points
`N₀ ≤ N ≤ N₁`, centred power sums `q t` (`1 ≤ t < m`) with `‖q t‖ ≤ K N r^t`, and every finite
set `F` of at most `P` forbidden points, there are `N` distinct points `Z ⊆ D̄(c, B r)` with
`Σ_{w ∈ Z} (w - c)^t = q t` for `1 ≤ t < m`, pairwise at distance `≥ c₀ r` and at distance
`≥ c₀ r` from `F`.  (The order of the quantifiers matters: `N₀` depends only on `m` and `B` only
on `m, K`; this is what makes the greedy construction of `lemma15` possible.) -/
theorem exists_separated_psum (m : ℕ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ K : ℝ, ∃ B : ℝ, 1 ≤ B ∧ ∀ P N₁ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
      ∀ (c : ℂ) (r : ℝ), 0 < r → ∀ (N : ℕ) (q : ℕ → ℂ), N₀ ≤ N → N ≤ N₁ →
        (∀ t, 1 ≤ t → t < m → ‖q t‖ ≤ K * N * r ^ t) → ∀ F : Finset ℂ, F.card ≤ P →
        ∃ Z : Finset ℂ, Z.card = N ∧ (∀ w ∈ Z, dist w c ≤ B * r) ∧
          (∀ t, 1 ≤ t → t < m → ∑ w ∈ Z, (w - c) ^ t = q t) ∧
          (∀ w ∈ Z, ∀ w' ∈ Z, w ≠ w' → c₀ * r ≤ dist w w') ∧
          ∀ w ∈ Z, ∀ f ∈ F, c₀ * r ≤ dist w f := sorry

/-- **Lemma 15** (p. 876), signed and avoiding form.  Fix `m`.  There is `N₀ = N₀(m)`; given the
support radius `A` and the constant `K` there is `B = B(m, A, K)`; given moreover the separation
`δ` (of the centres and of `Γ`) and a bound `N₁` for the number of points per cell there is
`c₀ > 0`, such that: for cells with centres `c k`, measures `α k` carried by `D̄(c k, A ρ(c k))`,
prescribed atoms `Λ' k` in the same discs (in the applications `Λ' k ⊆ Γ`), and numbers of new
points `N k ∈ [N₀, N₁]` with `α k (ℂ) = N k + #Λ' k` and `#Λ' k ≤ K N k`, there are finite sets
`Z k` of `N k` points in `D̄(c k, B ρ(c k))` such that `α_k - Σ_{Λ' k} δ` and `Σ_{Z k} δ` have the
same moments of order `< m`, the `Z k` are pairwise disjoint and disjoint from `Γ`, and
`Γ ∪ ⋃_k Z k` is `c₀`-separated. -/
theorem lemma15 (Cd : ℝ≥0) (m : ℕ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ A K : ℝ, ∃ B : ℝ, 0 < B ∧ ∀ (δ : ℝ) (N₁ : ℕ), 0 < δ →
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (c : ℕ → ℂ) (α : ℕ → Measure ℂ) (Λ' : ℕ → Finset ℂ) (N : ℕ → ℕ) (Γ : Set ℂ),
        (∀ k l, k ≠ l → δ * max (massRadius μ (c k)) (massRadius μ (c l)) ≤ dist (c k) (c l)) →
        (∀ k, α k (closedBall (c k) (A * massRadius μ (c k)))ᶜ = 0) →
        (∀ k, α k univ = ((N k + (Λ' k).card : ℕ) : ℝ≥0∞)) →
        (∀ k, N₀ ≤ N k ∧ N k ≤ N₁) → (∀ k, ((Λ' k).card : ℝ) ≤ K * N k) →
        (∀ k, ∀ w ∈ Λ' k, dist w (c k) ≤ A * massRadius μ (c k)) → IsRhoSeparatedWith μ δ Γ →
        ∃ Z : ℕ → Finset ℂ, (∀ k, (Z k).card = N k) ∧
          (∀ k, ∀ w ∈ Z k, dist w (c k) ≤ B * massRadius μ (c k)) ∧
          (∀ k, ∀ j < m, ∑ w ∈ Z k, w ^ j = ∫ ζ, ζ ^ j ∂(α k) - ∑ w ∈ Λ' k, w ^ j) ∧
          Pairwise (Function.onFun Disjoint Z) ∧ (∀ k, Disjoint (Z k : Set ℂ) Γ) ∧
          IsRhoSeparatedWith μ c₀ (Γ ∪ ⋃ k, (Z k : Set ℂ)) := sorry

end MMO
