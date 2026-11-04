import MarcoMassanedaOrtega.Corona
import OrtegaCerdaMultipliers.Partition.Rectangles

/-!
# M05 — Partition of `ℂ` into quasi-squares of constant mass (paper, pp. 871–874)

Blueprint: `blueprint/M05_Partition.md`.

* `Box`: half-open axis-parallel rectangles `[x₁, x₂) × [y₁, y₂)` (`Box.toSet = OC.rect …`); every
  box is a quasi-square `R^r_α(c)` of M04 around its centre (`Box.toSet_eq_rhoRect`, at the scale of
  any doubling measure).
* `IsQuasiSquarePartition μ ν s L a A R`: the boxes `R k`, `k : ℕ`, are pairwise disjoint, cover
  `ℂ`, have `μ`-mass `s`, side ratio `≤ L`, and `D(c_k, a ρ_ν(c_k)) ⊆ R k ⊆ D̄(c_k, A ρ_ν(c_k))`
  for the centre `c_k`.  The measure `ν` that fixes the scale `ρ_ν` is a separate argument, so
  that the constants can be uniform in the mass (`remark3`).
* **Theorem 8** (`theorem8`, mass `1`), **Remark 3** (`remark3`, mass `s` with constants depending
  only on `Cd`, at the scale `ρ_{μ/s}`; `remark3'`, at the scale `ρ_μ`), Theorem 8(c)
  (`IsQuasiSquarePartition.diam_le`, `le_diam`), the decomposition `μ = Σ_k μ|R_k`
  (`IsQuasiSquarePartition.sum_restrict`) and separation of the centres.
* **Corollary 10** (`corollary10`), for a cover `R k` and enlarged cells `S k ⊇ R k` (the dilated
  quasi-squares together with their nodes, as in Lemma 37).

The construction: a coarse partition of `ℂ` into rectangles of side ratio `≤ 3` and positive
integer mass (an initial square and strips added cyclically on the four sides, each of integer
mass by the intermediate value theorem), then OC's bisection-and-slicing `OC.exists_rect_partition`
inside each coarse rectangle.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Boxes -/

/-- An axis-parallel rectangle, given by its sides; its set is the half-open
`[x₁, x₂) × [y₁, y₂)`. -/
structure Box where
  x₁ : ℝ
  x₂ : ℝ
  y₁ : ℝ
  y₂ : ℝ

namespace Box

/-- The half-open rectangle `[x₁, x₂) × [y₁, y₂)`. -/
def toSet (b : Box) : Set ℂ := OC.rect b.x₁ b.x₂ b.y₁ b.y₂

/-- The centre `((x₁ + x₂)/2, (y₁ + y₂)/2)`. -/
def centre (b : Box) : ℂ := ⟨(b.x₁ + b.x₂) / 2, (b.y₁ + b.y₂) / 2⟩

/-- The horizontal side `x₂ - x₁`. -/
def width (b : Box) : ℝ := b.x₂ - b.x₁

/-- The vertical side `y₂ - y₁`. -/
def height (b : Box) : ℝ := b.y₂ - b.y₁

/-- Non-degenerate box with side ratio at most `L` (`OC.IsRectLE`). -/
def IsRatioLE (L : ℝ) (b : Box) : Prop := OC.IsRectLE L b.x₁ b.x₂ b.y₁ b.y₂

theorem measurableSet_toSet (b : Box) : MeasurableSet b.toSet := sorry

theorem centre_mem_toSet {b : Box} (hx : b.x₁ < b.x₂) (hy : b.y₁ < b.y₂) :
    b.centre ∈ b.toSet := sorry

/-- The side ratio of a box with `IsRatioLE L` lies in `[L⁻¹, L]`. -/
theorem IsRatioLE.height_div_width_mem {L : ℝ} {b : Box} (h : b.IsRatioLE L) :
    b.height / b.width ∈ Icc L⁻¹ L := sorry

/-- **Every box is a quasi-square** `R^r_α(c)` (M04, `rhoRect`) around its centre `c`, with
`α = height/width` and `r = width/(2ρ(c))`, at the scale `ρ = ρ_μ` of any doubling measure `μ`
(degenerate boxes included: both sides are then empty). -/
theorem toSet_eq_rhoRect {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd) (b : Box) :
    b.toSet = rhoRect μ b.centre (b.height / b.width) (b.width / (2 * massRadius μ b.centre)) :=
  sorry

/-- A box with `y₁ < y₂` has the same measure as the open rectangle with the same centre,
`α = height/width` and half-width `width/2` (the boundary is null).  (For `x₂ ≤ x₁` both sides are
empty.) -/
theorem measure_toSet_eq_gaugeBall {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    {b : Box} (hy : b.y₁ < b.y₂) :
    μ b.toSet = μ (gaugeBall (rectGauge (b.height / b.width)) b.centre (b.width / 2)) := sorry

end Box

/-! ## Quasi-square partitions -/

/-- A partition of `ℂ` into the quasi-squares `R k` of `μ`-mass `s`, of side ratio `≤ L`, with
`D(c_k, a ρ_ν(c_k)) ⊆ R k ⊆ D̄(c_k, A ρ_ν(c_k))` for the centres `c_k` (Theorem 8 (a)–(d),
p. 871; (c) and (d) in a stronger form). -/
structure IsQuasiSquarePartition (μ ν : Measure ℂ) (s L a A : ℝ) (R : ℕ → Box) : Prop where
  ratio : ∀ k, (R k).IsRatioLE L
  pairwise_disjoint : Pairwise (Function.onFun Disjoint fun k ↦ (R k).toSet)
  iUnion_eq : ⋃ k, (R k).toSet = univ
  measure_eq : ∀ k, μ (R k).toSet = ENNReal.ofReal s
  ball_subset : ∀ k, ball (R k).centre (a * massRadius ν (R k).centre) ⊆ (R k).toSet
  subset_closedBall : ∀ k, (R k).toSet ⊆ closedBall (R k).centre (A * massRadius ν (R k).centre)

/-- **Theorem 8** (p. 871): a partition of `ℂ` into quasi-squares of mass `1`, with constants
`L, a, A` depending only on the doubling constant. -/
theorem theorem8 (Cd : ℝ≥0) :
    ∃ L a A : ℝ, 1 ≤ L ∧ 0 < a ∧ 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∃ R : ℕ → Box, IsQuasiSquarePartition μ μ 1 L a A R := sorry

/-- **Remark 3** (p. 871), uniform form: quasi-squares of mass `s`, obtained from Theorem 8 for
`s⁻¹ μ`.  The constants depend only on `Cd`; the scale is `ρ_{s⁻¹μ}`. -/
theorem remark3 (Cd : ℝ≥0) :
    ∃ L a A : ℝ, 1 ≤ L ∧ 0 < a ∧ 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ s : ℝ, 0 < s → ∃ R : ℕ → Box, IsQuasiSquarePartition μ (ENNReal.ofReal s⁻¹ • μ) s L a A R :=
  sorry

/-- **Remark 3** at the scale `ρ_μ`: the constants depend on `Cd` and `s`. -/
theorem remark3' (Cd : ℝ≥0) (s : ℝ) (hs : 0 < s) :
    ∃ L a A : ℝ, 1 ≤ L ∧ 0 < a ∧ 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∃ R : ℕ → Box, IsQuasiSquarePartition μ μ s L a A R := sorry

/-- Growth of the scale with the mass: `ρ_{t⁻¹μ}(z) ≥ c t^γ ρ_μ(z)` for `t ≥ 1` (so quasi-squares
of large mass are large in units of `ρ_μ`; used in Theorem 41). -/
theorem massRadius_inv_smul_ge (Cd : ℝ≥0) :
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ t : ℝ, 1 ≤ t →
      ∀ z : ℂ, c * t ^ γ * massRadius μ z ≤ massRadius (ENNReal.ofReal t⁻¹ • μ) z := sorry

namespace IsQuasiSquarePartition

variable {μ ν : Measure ℂ} {s L a A : ℝ} {R : ℕ → Box}

theorem centre_mem (hP : IsQuasiSquarePartition μ ν s L a A R) (k : ℕ) :
    (R k).centre ∈ (R k).toSet := sorry

/-- (a) of Theorem 8: `μ = Σ_k μ|R_k`. -/
theorem sum_restrict (hP : IsQuasiSquarePartition μ ν s L a A R) :
    Measure.sum (fun k ↦ μ.restrict (R k).toSet) = μ := sorry

/-- The centres are `a`-separated at the scale `ρ_ν`. -/
theorem separated (hP : IsQuasiSquarePartition μ ν s L a A R) :
    ∀ k l, k ≠ l → a * max (massRadius ν (R k).centre) (massRadius ν (R l).centre) ≤
      dist (R k).centre (R l).centre := sorry

/-- (c) of Theorem 8 (with `C > 0`, not the printed `C < 0`; NOTEBOOK, B2): upper bound. -/
theorem diam_le (hP : IsQuasiSquarePartition μ ν s L a A R) (k : ℕ) :
    Metric.diam (R k).toSet ≤ 2 * A * massRadius ν (R k).centre := sorry

/-- (c) of Theorem 8: lower bound. -/
theorem le_diam (hP : IsQuasiSquarePartition μ ν s L a A R) (k : ℕ) :
    2 * a * massRadius ν (R k).centre ≤ Metric.diam (R k).toSet := sorry

end IsQuasiSquarePartition

/-- **Corollary 10** (p. 873), for a cover `R` and enlarged cells `S k ⊇ R k` contained in
`D̄(c_k, T ρ(c_k))` (for the paper's statement take `S = R`): with `ε(s) = A (1 + s)^{1-δ}`,
`⋃_{S_k ∩ D^s(z) ≠ ∅} S_k ⊆ D^{s+ε(s)}(z)` (so `G(z, s) ⊆ D^{s+ε(s)}(z)`) and
`D^{s-ε(s)}(z) ⊆ ⋃_{S_k ⊆ D^s(z)} R_k` (so `D^{s-ε(s)}(z) ⊆ F(z, s)`). -/
theorem corollary10 (Cd : ℝ≥0) (T : ℝ) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ < 1 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (R S : ℕ → Set ℂ) (c : ℕ → ℂ), (⋃ k, R k) = univ → (∀ k, R k ⊆ S k) →
      (∀ k, S k ⊆ closedBall (c k) (T * massRadius μ (c k))) → ∀ (z : ℂ) (s : ℝ), 0 ≤ s →
        (⋃ k ∈ {k | (S k ∩ rhoBall μ z s).Nonempty}, S k) ⊆
            rhoBall μ z (s + A * (1 + s) ^ (1 - δ)) ∧
          rhoBall μ z (s - A * (1 + s) ^ (1 - δ)) ⊆ ⋃ k ∈ {k | S k ⊆ rhoBall μ z s}, R k := sorry

end MMO
