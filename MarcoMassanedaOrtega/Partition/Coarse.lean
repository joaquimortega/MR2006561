import MarcoMassanedaOrtega.Doubling.Basic
import OrtegaCerdaMultipliers.Partition.Rectangles

/-!
# M05 — The coarse partition (blueprint `M05_Partition.md`, §3.1)

A partition of `ℂ` into half-open rectangles `OC.rect x₁ x₂ y₁ y₂` of side ratio `≤ 3` and
positive integer mass, for a doubling measure: an initial rectangle of integer mass and then strips
added cyclically on the top, right, bottom and left sides, each of integer mass by the
intermediate value theorem (the "spiral" of the paper's proof of Theorem 8, pp. 872–873, with
explicit invariants).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO.Partition

/-- The coarse partition: rectangles of side ratio `≤ 3` and positive integer mass, pairwise
disjoint and covering `ℂ`. -/
theorem exists_coarse_partition {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd) :
    ∃ B : ℕ → ℝ × ℝ × ℝ × ℝ,
      Pairwise (Function.onFun Disjoint fun j ↦ OC.rect (B j).1 (B j).2.1 (B j).2.2.1 (B j).2.2.2) ∧
      (⋃ j, OC.rect (B j).1 (B j).2.1 (B j).2.2.1 (B j).2.2.2) = univ ∧
      ∀ j, OC.IsRectLE 3 (B j).1 (B j).2.1 (B j).2.2.1 (B j).2.2.2 ∧
        ∃ n : ℕ, 1 ≤ n ∧ μ (OC.rect (B j).1 (B j).2.1 (B j).2.2.1 (B j).2.2.2) = n := sorry

end MMO.Partition
