/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Corona
import OrtegaCerdaMultipliers.Partition.Rectangles
import MarcoMassanedaOrtega.Partition.Fine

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
  /-- The left side. -/
  x₁ : ℝ
  /-- The right side. -/
  x₂ : ℝ
  /-- The bottom side. -/
  y₁ : ℝ
  /-- The top side. -/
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

theorem measurableSet_toSet (b : Box) : MeasurableSet b.toSet := OC.measurableSet_rect _ _ _ _

theorem centre_mem_toSet {b : Box} (hx : b.x₁ < b.x₂) (hy : b.y₁ < b.y₂) :
    b.centre ∈ b.toSet := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [centre] <;> linarith

/-- The side ratio of a box with `IsRatioLE L` lies in `[L⁻¹, L]`. -/
theorem IsRatioLE.height_div_width_mem {L : ℝ} {b : Box} (h : b.IsRatioLE L) :
    b.height / b.width ∈ Icc L⁻¹ L := by
  obtain ⟨hx, hy, hW, hH⟩ := h
  have hw : 0 < b.width := sub_pos.2 hx
  have hh : 0 < b.height := sub_pos.2 hy
  change b.width ≤ L * b.height at hW
  change b.height ≤ L * b.width at hH
  have hL : 0 < L := by
    by_contra hL
    push Not at hL
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hw, inv_mul_le_iff₀ hL]
    exact hW
  · rw [div_le_iff₀ hw]
    exact hH

/-- **Every box is a quasi-square** `R^r_α(c)` (M04, `rhoRect`) around its centre `c`, with
`α = height/width` and `r = width/(2ρ(c))`, at the scale `ρ = ρ_μ` of any doubling measure `μ`
(degenerate boxes included: both sides are then empty). -/
theorem toSet_eq_rhoRect {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd) (b : Box) :
    b.toSet = rhoRect μ b.centre (b.height / b.width) (b.width / (2 * massRadius μ b.centre)) := by
  have hρ := (hμ.massRadius_pos b.centre).ne'
  have h1 : b.width / (2 * massRadius μ b.centre) * massRadius μ b.centre = b.width / 2 := by
    field_simp
  unfold toSet rhoRect
  rw [h1]
  rcases eq_or_ne b.width 0 with hw | hw
  · have hx : b.x₂ ≤ b.x₁ := by unfold width at hw; linarith
    rw [OC.rect_eq_empty_of_le hx, OC.rect_eq_empty_of_le (by rw [hw]; linarith)]
  · have h2 : b.height / b.width * (b.width / (2 * massRadius μ b.centre)) *
        massRadius μ b.centre = b.height / 2 := by
      field_simp
    rw [h2]
    unfold centre width height
    congr 1 <;> ring

/-- A box with `y₁ < y₂` has the same measure as the open rectangle with the same centre,
`α = height/width` and half-width `width/2` (the boundary is null).  (For `x₂ ≤ x₁` both sides are
empty.) -/
theorem measure_toSet_eq_gaugeBall {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    {b : Box} (hy : b.y₁ < b.y₂) :
    μ b.toSet = μ (gaugeBall (rectGauge (b.height / b.width)) b.centre (b.width / 2)) := by
  rcases le_or_gt b.width 0 with hw | hw
  · have h1 : b.toSet = ∅ := OC.rect_eq_empty_of_le (by unfold width at hw; linarith)
    have h2 : gaugeBall (rectGauge (b.height / b.width)) b.centre (b.width / 2) = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw' ↦ ?_
      change rectGauge (b.height / b.width) (w - b.centre) < b.width / 2 at hw'
      unfold rectGauge at hw'
      have := le_max_left |(w - b.centre).re| (|(w - b.centre).im| / (b.height / b.width))
      linarith [abs_nonneg (w - b.centre).re]
    rw [h1, h2]
  · have hα : 0 < b.height / b.width := div_pos (sub_pos.2 hy) hw
    rw [toSet_eq_rhoRect hμ b, measure_rhoRect_eq_open hμ _ hα]
    unfold rhoRectOpen
    have hρ := (hμ.massRadius_pos b.centre).ne'
    rw [show b.width / (2 * massRadius μ b.centre) * massRadius μ b.centre = b.width / 2 by
      field_simp]

/-- Inner and outer discs of a box of mass one (Theorem 8 (c), corrected; blueprint §3.3):
`D(c, ρ(c)/(2L)) ⊆ b ⊆ D̄(c, 2Lρ(c))`. -/
theorem inner_outer {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd) {L : ℝ} {b : Box}
    (hb : b.IsRatioLE L) (h1 : μ b.toSet = 1) :
    ball b.centre (1 / (2 * L) * massRadius μ b.centre) ⊆ b.toSet ∧
      b.toSet ⊆ closedBall b.centre (2 * L * massRadius μ b.centre) := by
  obtain ⟨hx, hy, hW, hH⟩ := hb
  set m := min (b.x₂ - b.x₁) (b.y₂ - b.y₁) with hm
  set M := max (b.x₂ - b.x₁) (b.y₂ - b.y₁) with hM
  have hmw : m ≤ b.x₂ - b.x₁ := min_le_left _ _
  have hmh : m ≤ b.y₂ - b.y₁ := min_le_right _ _
  have hMw : b.x₂ - b.x₁ ≤ M := le_max_left _ _
  have hMh : b.y₂ - b.y₁ ≤ M := le_max_right _ _
  have hMLm : M ≤ L * m := by
    rcases le_total (b.x₂ - b.x₁) (b.y₂ - b.y₁) with hwh | hwh
    · rw [hM, hm, max_eq_right hwh, min_eq_left hwh]; exact hH
    · rw [hM, hm, max_eq_left hwh, min_eq_right hwh]; exact hW
  have hL : 0 < L := by
    by_contra hL
    push Not at hL
    nlinarith
  have hρ : 0 < massRadius μ b.centre := hμ.massRadius_pos b.centre
  have hre : b.centre.re = (b.x₁ + b.x₂) / 2 := rfl
  have him : b.centre.im = (b.y₁ + b.y₂) / 2 := rfl
  have hin : ball b.centre (m / 2) ⊆ b.toSet := by
    intro z hz
    obtain ⟨h1, h2⟩ := OC.rect_abs_lt_of_mem_ball hz
    rw [abs_lt, hre] at h1
    rw [abs_lt, him] at h2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hout : b.toSet ⊆ closedBall b.centre M := by
    rintro z ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    rw [mem_closedBall, Complex.dist_eq]
    have h0 := Complex.norm_le_abs_re_add_abs_im (z - b.centre)
    have e1 : |(z - b.centre).re| ≤ (b.x₂ - b.x₁) / 2 := by
      rw [Complex.sub_re, hre, abs_le]; constructor <;> linarith
    have e2 : |(z - b.centre).im| ≤ (b.y₂ - b.y₁) / 2 := by
      rw [Complex.sub_im, him, abs_le]; constructor <;> linarith
    linarith
  have h2 : m / 2 ≤ massRadius μ b.centre := by
    by_contra hlt
    push Not at hlt
    have h := hμ.strictMonoOn_measure_ball b.centre (show massRadius μ b.centre ∈ Ioi 0 from hρ)
      (show m / 2 ∈ Ioi 0 from by rw [mem_Ioi]; positivity) hlt
    dsimp only at h
    rw [hμ.measure_ball_massRadius] at h
    exact lt_irrefl _ (h.trans_le ((measure_mono hin).trans h1.le))
  have h3 : massRadius μ b.centre ≤ M := by
    rw [← hμ.one_le_measure_ball_iff, ← hμ.measure_closedBall_eq]
    exact h1.symm.le.trans (measure_mono hout)
  constructor
  · refine (ball_subset_ball ?_).trans hin
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · refine hout.trans (closedBall_subset_closedBall ?_)
    nlinarith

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
      ∃ R : ℕ → Box, IsQuasiSquarePartition μ μ 1 L a A R := by
  have hL := Partition.one_le_unitRatioBound Cd
  refine ⟨Partition.unitRatioBound Cd, 1 / (2 * Partition.unitRatioBound Cd),
    2 * Partition.unitRatioBound Cd, hL, by positivity, by positivity, fun μ hμ ↦ ?_⟩
  obtain ⟨q, hdisj, hcov, hq⟩ := Partition.exists_unit_partition hμ
  set R : ℕ → Box := fun i ↦ ⟨(q i).1, (q i).2.1, (q i).2.2.1, (q i).2.2.2⟩
  have hR1 : ∀ k, μ (R k).toSet = 1 := fun k ↦ (hq k).1
  have hRL : ∀ k, (R k).IsRatioLE (Partition.unitRatioBound Cd) := fun k ↦ (hq k).2
  have hio := fun k ↦ Box.inner_outer hμ (hRL k) (hR1 k)
  exact ⟨R, ⟨hRL, hdisj, hcov, fun k ↦ by rw [ENNReal.ofReal_one]; exact hR1 k,
    fun k ↦ (hio k).1, fun k ↦ (hio k).2⟩⟩

/-- **Remark 3** (p. 871), uniform form: quasi-squares of mass `s`, obtained from Theorem 8 for
`s⁻¹ μ`.  The constants depend only on `Cd`; the scale is `ρ_{s⁻¹μ}`. -/
theorem remark3 (Cd : ℝ≥0) :
    ∃ L a A : ℝ, 1 ≤ L ∧ 0 < a ∧ 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ s : ℝ, 0 < s → ∃ R : ℕ → Box, IsQuasiSquarePartition μ (ENNReal.ofReal s⁻¹ • μ) s L a A R :=
          by
  obtain ⟨L, a, A, hL, ha, hA, h8⟩ := theorem8 Cd
  refine ⟨L, a, A, hL, ha, hA, fun μ hμ s hs ↦ ?_⟩
  have hc0 : ENNReal.ofReal s⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hs)).ne'
  obtain ⟨R, hR⟩ := h8 _ (hμ.smul hc0 ENNReal.ofReal_ne_top)
  refine ⟨R, ⟨hR.ratio, hR.pairwise_disjoint, hR.iUnion_eq, fun k ↦ ?_, hR.ball_subset,
    hR.subset_closedBall⟩⟩
  have h1 := hR.measure_eq k
  rw [smul_apply, smul_eq_mul, ENNReal.ofReal_one, mul_comm] at h1
  rw [ENNReal.eq_inv_of_mul_eq_one_left h1, ENNReal.ofReal_inv_of_pos hs, inv_inv]

/-- **Remark 3** at the scale `ρ_μ`: the constants depend on `Cd` and `s`. -/
theorem remark3' (Cd : ℝ≥0) (s : ℝ) (hs : 0 < s) :
    ∃ L a A : ℝ, 1 ≤ L ∧ 0 < a ∧ 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∃ R : ℕ → Box, IsQuasiSquarePartition μ μ s L a A R := by
  obtain ⟨L, a, A, hL, ha, hA, h3⟩ := remark3 Cd
  obtain ⟨A', hA', hcmp⟩ := massRadius_smul_comparison Cd s⁻¹ (inv_pos.2 hs)
  refine ⟨L, a / A', A * A', hL, by positivity, by positivity, fun μ hμ ↦ ?_⟩
  obtain ⟨R, hR⟩ := h3 μ hμ s hs
  refine ⟨R, ⟨hR.ratio, hR.pairwise_disjoint, hR.iUnion_eq, hR.measure_eq, fun k ↦ ?_,
    fun k ↦ ?_⟩⟩
  · refine (ball_subset_ball ?_).trans (hR.ball_subset k)
    have := (hcmp μ hμ (R k).centre).1
    calc a / A' * massRadius μ (R k).centre = a * (A'⁻¹ * massRadius μ (R k).centre) := by ring
      _ ≤ a * massRadius (ENNReal.ofReal s⁻¹ • μ) (R k).centre := by gcongr
  · refine (hR.subset_closedBall k).trans (closedBall_subset_closedBall ?_)
    have := (hcmp μ hμ (R k).centre).2
    calc A * massRadius (ENNReal.ofReal s⁻¹ • μ) (R k).centre
        ≤ A * (A' * massRadius μ (R k).centre) := by gcongr
      _ = A * A' * massRadius μ (R k).centre := by ring

/-- Growth of the scale with the mass: `ρ_{t⁻¹μ}(z) ≥ c t^γ ρ_μ(z)` for `t ≥ 1` (so quasi-squares
of large mass are large in units of `ρ_μ`; used in Theorem 41). -/
theorem massRadius_inv_smul_ge (Cd : ℝ≥0) :
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ t : ℝ, 1 ≤ t →
      ∀ z : ℂ, c * t ^ γ * massRadius μ z ≤ massRadius (ENNReal.ofReal t⁻¹ • μ) z := by
  obtain ⟨γ, A, hγ, hγ1, hA, hb⟩ := measure_rhoBall_bounds Cd
  refine ⟨A ^ (-γ), γ, by positivity, hγ, fun μ hμ t ht z ↦ ?_⟩
  have ht0 : 0 < t := by linarith
  have hc0 : ENNReal.ofReal t⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 ht0)).ne'
  have hμt := hμ.smul hc0 ENNReal.ofReal_ne_top
  have hρ := hμ.massRadius_pos z
  set R' := massRadius (ENNReal.ofReal t⁻¹ • μ) z
  set ρ := massRadius μ z
  have h1 : μ (ball z R') = ENNReal.ofReal t := by
    have h := hμt.measure_ball_massRadius z
    rw [smul_apply, smul_eq_mul, mul_comm] at h
    rw [ENNReal.eq_inv_of_mul_eq_one_left h, ENNReal.ofReal_inv_of_pos ht0, inv_inv]
  have hR'ge : ρ ≤ R' :=
    (hμ.one_le_measure_ball_iff z).1 (by rw [h1]; exact ENNReal.one_le_ofReal.2 ht)
  set r := R' / ρ with hr
  have hr1 : 1 ≤ r := (one_le_div hρ).2 hR'ge
  have hrρ : r * ρ = R' := by rw [hr]; field_simp
  have hball : rhoBall μ z r = ball z R' := by rw [rhoBall, hrρ]
  have h2 := (hb μ hμ z r (by linarith)).2
  rw [hball, h1] at h2
  have hγγ : γ ≤ 1 / γ := hγ1.trans (one_le_one_div hγ hγ1)
  rw [max_eq_right (Real.rpow_le_rpow_of_exponent_le hr1 hγγ),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have h3 : t / A ≤ r ^ (1 / γ) := by rw [div_le_iff₀ hA]; linarith
  have h4 : (t / A) ^ γ ≤ r := by
    have := Real.rpow_le_rpow (by positivity) h3 hγ.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one] at this
  have h5 : A ^ (-γ) * t ^ γ = (t / A) ^ γ := by
    rw [Real.div_rpow ht0.le hA.le, Real.rpow_neg hA.le]
    ring
  calc A ^ (-γ) * t ^ γ * ρ = (t / A) ^ γ * ρ := by rw [h5]
    _ ≤ r * ρ := by gcongr
    _ = R' := hrρ

namespace IsQuasiSquarePartition

variable {μ ν : Measure ℂ} {s L a A : ℝ} {R : ℕ → Box}

theorem centre_mem (hP : IsQuasiSquarePartition μ ν s L a A R) (k : ℕ) :
    (R k).centre ∈ (R k).toSet :=
  Box.centre_mem_toSet (hP.ratio k).1 (hP.ratio k).2.1

/-- (a) of Theorem 8: `μ = Σ_k μ|R_k`. -/
theorem sum_restrict (hP : IsQuasiSquarePartition μ ν s L a A R) :
    Measure.sum (fun k ↦ μ.restrict (R k).toSet) = μ := by
  rw [← Measure.restrict_iUnion hP.pairwise_disjoint (fun k ↦ (R k).measurableSet_toSet),
    hP.iUnion_eq, Measure.restrict_univ]

/-- The centres are `a`-separated at the scale `ρ_ν`. -/
theorem separated (hP : IsQuasiSquarePartition μ ν s L a A R) :
    ∀ k l, k ≠ l → a * max (massRadius ν (R k).centre) (massRadius ν (R l).centre) ≤
      dist (R k).centre (R l).centre := by
  intro k l hkl
  by_contra hlt
  push Not at hlt
  rcases le_total (massRadius ν (R k).centre) (massRadius ν (R l).centre) with h | h
  · rw [max_eq_right h] at hlt
    have h1 : (R k).centre ∈ (R l).toSet := hP.ball_subset l (by rw [mem_ball]; exact hlt)
    exact Set.disjoint_left.1 (hP.pairwise_disjoint hkl) (hP.centre_mem k) h1
  · rw [max_eq_left h] at hlt
    have h1 : (R l).centre ∈ (R k).toSet :=
      hP.ball_subset k (by rw [mem_ball, dist_comm]; exact hlt)
    exact Set.disjoint_left.1 (hP.pairwise_disjoint hkl) h1 (hP.centre_mem l)

/-- (c) of Theorem 8 (with `C > 0`, not the printed `C < 0`; NOTEBOOK, B2): upper bound. -/
theorem diam_le (hP : IsQuasiSquarePartition μ ν s L a A R) (k : ℕ) :
    Metric.diam (R k).toSet ≤ 2 * A * massRadius ν (R k).centre := by
  have hsub := hP.subset_closedBall k
  have h0 : 0 ≤ A * massRadius ν (R k).centre := by
    have := hsub (hP.centre_mem k)
    rwa [mem_closedBall, dist_self] at this
  calc Metric.diam (R k).toSet
      ≤ Metric.diam (closedBall (R k).centre (A * massRadius ν (R k).centre)) :=
        Metric.diam_mono hsub isBounded_closedBall
    _ ≤ 2 * (A * massRadius ν (R k).centre) := Metric.diam_closedBall h0
    _ = 2 * A * massRadius ν (R k).centre := by ring

/-- (c) of Theorem 8: lower bound. -/
theorem le_diam (hP : IsQuasiSquarePartition μ ν s L a A R) (k : ℕ) :
    2 * a * massRadius ν (R k).centre ≤ Metric.diam (R k).toSet := by
  rcases le_or_gt (a * massRadius ν (R k).centre) 0 with h | h
  · exact (by linarith : 2 * a * massRadius ν (R k).centre ≤ 0).trans Metric.diam_nonneg
  · calc 2 * a * massRadius ν (R k).centre
        = Metric.diam (ball (R k).centre (a * massRadius ν (R k).centre)) := by
          rw [Metric.diam_ball_eq _ h.le]; ring
      _ ≤ Metric.diam (R k).toSet :=
        Metric.diam_mono (hP.ball_subset k)
          (isBounded_closedBall.subset (hP.subset_closedBall k))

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
          rhoBall μ z (s - A * (1 + s) ^ (1 - δ)) ⊆ ⋃ k ∈ {k | S k ⊆ rhoBall μ z s}, R k := by
  obtain ⟨A₉, δ₉, hA₉, hδ₉, hδ₉1, h9⟩ := lemma9 Cd
  obtain ⟨A₁, δ₁, η₁, hA₁, -, -, hη₁, hcmp⟩ := massRadius_comparison Cd
  set T' := max T 0
  set r₀ := 2 * T' * (A₁ * (1 + T') ^ η₁) + 1 with hr₀
  have hr₀1 : 1 ≤ r₀ := by
    have : 0 ≤ 2 * T' * (A₁ * (1 + T') ^ η₁) := by positivity
    linarith
  refine ⟨A₉ * r₀, δ₉, by positivity, hδ₉, hδ₉1, fun μ hμ R S c hcov hRS hSc z s hs ↦ ?_⟩
  -- every enlarged cell lies in `D^{r₀}(ζ)` for each of its points `ζ`
  have claim : ∀ k, ∀ ζ ∈ S k, S k ⊆ rhoBall μ ζ r₀ := by
    intro k ζ hζ w hw
    have hρc := hμ.massRadius_pos (c k)
    have hρζ := hμ.massRadius_pos ζ
    have hS' : ∀ x ∈ S k, dist x (c k) ≤ T' * massRadius μ (c k) := fun x hx ↦
      (mem_closedBall.1 (hSc k hx)).trans (by gcongr; exact le_max_left _ _)
    have hq : qdist μ (c k) ζ ≤ T' := by
      unfold qdist
      rw [div_le_iff₀ hρc, dist_comm]
      exact hS' ζ hζ
    have hq0 : 0 ≤ qdist μ (c k) ζ := div_nonneg dist_nonneg hρc.le
    have h1 : massRadius μ (c k) ≤ A₁ * (1 + T') ^ η₁ * massRadius μ ζ := by
      calc massRadius μ (c k) ≤ A₁ * massRadius μ ζ * (1 + qdist μ (c k) ζ) ^ η₁ :=
            (hcmp μ hμ (c k) ζ).2
        _ ≤ A₁ * massRadius μ ζ * (1 + T') ^ η₁ := by
            gcongr
        _ = A₁ * (1 + T') ^ η₁ * massRadius μ ζ := by ring
    rw [rhoBall, mem_ball]
    calc dist w ζ ≤ dist w (c k) + dist ζ (c k) := dist_triangle_right _ _ _
      _ ≤ 2 * T' * massRadius μ (c k) := by linarith [hS' w hw, hS' ζ hζ]
      _ ≤ 2 * T' * (A₁ * (1 + T') ^ η₁ * massRadius μ ζ) := by gcongr
      _ < r₀ * massRadius μ ζ := by rw [hr₀]; nlinarith
  obtain ⟨h9a, h9b⟩ := h9 μ hμ z r₀ s (by linarith) hs
  refine ⟨fun w hw ↦ ?_, fun ζ hζ ↦ ?_⟩
  · simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hw
    obtain ⟨k, ⟨ζ, hζS, hζB⟩, hwS⟩ := hw
    exact h9a (mem_iUnion₂.2 ⟨ζ, hζB, claim k ζ hζS hwS⟩)
  · have hF : rhoBall μ ζ r₀ ⊆ rhoBall μ z s := h9b hζ
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov ▸ mem_univ ζ)
    exact mem_iUnion₂.2 ⟨k, (claim k ζ (hRS k hk)).trans hF, hk⟩

end MMO
