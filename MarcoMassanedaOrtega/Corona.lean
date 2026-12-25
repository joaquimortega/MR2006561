/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Integrals

/-!
# M04 — Corona lemmas (paper, §2.1, pp. 873–875)

Blueprint: `blueprint/M04_Corona.md`.

* **Lemma 9** (`lemma9`, and the gauge form `lemma9_gauge` used for rectangles): the regions
  `F_r(z, s) = {ζ : D^r(ζ) ⊆ D^s(z)}` and `G_r(z, s) = ⋃_{ζ ∈ D^s(z)} D^r(ζ)` are squeezed
  between `D^{s ∓ ε(s)}(z)`.  The printed `ε(s) = c r / s^{γ²}` is corrected to
  `ε(s) = A r (1 + s)^{1-δ}` (NOTEBOOK, B3).
* **Lemma 12** (`lemma12`, `lemma12_gauge`): the radial projection `ν_z` of `μ` is doubling at
  every centre `x ≥ 0`, with constant `Cd³`.  The printed sector argument is replaced by a
  covering argument (NOTEBOOK, B18).
* the one-dimensional decay lemma (`interval_decay`, the "version of Lemma 1 for doubling measures
  on `ℝ⁺`" quoted in the proof of Lemma 11);
* **annular decay** (`annular_decay`, `annular_decay_gauge`): the quantitative form of Lemma 11,
  `μ(D(z, R + h) \ D(z, R)) ≲ (h/R)^γ μ(D(z, R))`;
* **Lemma 11** (`lemma11`) and **Remark 4** (`remark4`, rectangles `R^r_α(z)`), in the limit form,
  uniform in `z`, in `μ` (doubling constant `Cd`) and, for Remark 4, in `α ∈ [L⁻¹, L]`;
  the quantitative forms `lemma11_quant` (`μ(D^{r+t}) ≤ (1 + A(t/r)^γ) μ(D^r)`) and
  `lemma11_ratio` (`μ(D^s) ≤ (1 + η) μ(D^r)` for `s ≤ (1 + θ) r`).

The quasi-squares `R^r_α(z)` of Remark 4 are the **half-open** rectangles `rhoRect μ z α r`
(definitionally an `OC.rect`, so that the cells of an exact partition, M05, are of this form).
For the proofs we use the open rectangles `rhoRectOpen μ z α r`, which are the balls of the gauge
`max(|Re w|, |Im w|/α)`: Lemma 12, annular decay and Lemma 9 are proved once for a gauge comparable
to the Euclidean norm (`IsComparableGauge`), and the boundary is `μ`-null
(`measure_rhoRect_eq_open`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Gauges and rectangles -/

/-- A *gauge* on `ℂ` comparable to the Euclidean norm with constant `c ≥ 1`: positively
homogeneous, symmetric, subadditive and `c⁻¹ ‖w‖ ≤ N w ≤ c ‖w‖`.  Its balls are the discs
(`N = ‖·‖`) or the rectangles `Q^t_α` of Remark 4 (`N = rectGauge α`). -/
structure IsComparableGauge (N : ℂ → ℝ) (c : ℝ) : Prop where
  one_le : 1 ≤ c
  smul : ∀ (t : ℝ) (w : ℂ), 0 ≤ t → N (t * w) = t * N w
  neg : ∀ w : ℂ, N (-w) = N w
  add_le : ∀ v w : ℂ, N (v + w) ≤ N v + N w
  norm_le : ∀ w : ℂ, ‖w‖ ≤ c * N w
  le_norm : ∀ w : ℂ, N w ≤ c * ‖w‖

/-- The gauge ball `{w : N(w - z) < t}`. -/
def gaugeBall (N : ℂ → ℝ) (z : ℂ) (t : ℝ) : Set ℂ :=
  {w | N (w - z) < t}

/-- The rectangle gauge `max(|Re w|, |Im w|/α)`.  Its ball of radius `t` centred at `z` is the
open rectangle `Q^t_α(z)` with vertices `z ± t(1 ± iα)` (Remark 4, p. 875). -/
def rectGauge (α : ℝ) (w : ℂ) : ℝ :=
  max |w.re| (|w.im| / α)

/-- **The quasi-square** `R^r_α(z)` (Remark 4, p. 875; also pp. 905–906): the half-open rectangle
`[x - rρ, x + rρ) × [y - αrρ, y + αrρ)` centred at `z = x + iy`, `ρ = ρ(z)`, i.e. with vertices
`z ± rρ(z)(1 ± iα)`.  It is definitionally an `OC.rect`, so the cells of the exact partitions of
M05 are quasi-squares (`Box.toSet_eq_rhoRect`).  Half-open, so that partitions are exact and
point counts (Theorem 43) are not ambiguous; for `μ` the boundary is null
(`measure_rhoRect_eq_open`). -/
def rhoRect (μ : Measure ℂ) (z : ℂ) (α r : ℝ) : Set ℂ :=
  OC.rect (z.re - r * massRadius μ z) (z.re + r * massRadius μ z)
    (z.im - α * r * massRadius μ z) (z.im + α * r * massRadius μ z)

theorem mem_rhoRect {μ : Measure ℂ} {z w : ℂ} {α r : ℝ} :
    w ∈ rhoRect μ z α r ↔
      (-(r * massRadius μ z) ≤ (w - z).re ∧ (w - z).re < r * massRadius μ z) ∧
        (-(α * r * massRadius μ z) ≤ (w - z).im ∧ (w - z).im < α * r * massRadius μ z) := by
  rw [rhoRect, OC.rect_mem_iff, sub_re, sub_im]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem measurableSet_rhoRect (μ : Measure ℂ) (z : ℂ) (α r : ℝ) :
    MeasurableSet (rhoRect μ z α r) := by
  exact OC.measurableSet_rect _ _ _ _

/-- The open rectangle `Q^{rρ(z)}_α(z)`, the ball of radius `rρ(z)` of the gauge `rectGauge α`:
the proof device for Remark 4 (Lemma 12 and annular decay for gauges). -/
def rhoRectOpen (μ : Measure ℂ) (z : ℂ) (α r : ℝ) : Set ℂ :=
  gaugeBall (rectGauge α) z (r * massRadius μ z)

theorem mem_rhoRectOpen {μ : Measure ℂ} {z w : ℂ} {α r : ℝ} (hα : 0 < α) :
    w ∈ rhoRectOpen μ z α r ↔
      |(w - z).re| < r * massRadius μ z ∧ |(w - z).im| < α * (r * massRadius μ z) := by
  change max |(w - z).re| (|(w - z).im| / α) < r * massRadius μ z ↔ _
  rw [max_lt_iff, div_lt_iff₀ hα, mul_comm (r * massRadius μ z) α]

/-- The half-open and the open quasi-squares have the same mass: they differ by parts of two
lines, which are null for a doubling measure. -/
theorem measure_rhoRect_eq_open {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    (z : ℂ) {α : ℝ} (hα : 0 < α) (r : ℝ) :
    μ (rhoRect μ z α r) = μ (rhoRectOpen μ z α r) := by
  set t := r * massRadius μ z with ht
  have hαt : α * r * massRadius μ z = α * t := by rw [ht]; ring
  have h1 : rhoRectOpen μ z α r ⊆ rhoRect μ z α r := by
    intro w hw
    rw [mem_rhoRectOpen hα, abs_lt, abs_lt] at hw
    rw [mem_rhoRect, hαt]
    exact ⟨⟨hw.1.1.le, hw.1.2⟩, hw.2.1.le, hw.2.2⟩
  have h2 : rhoRect μ z α r ⊆
      rhoRectOpen μ z α r ∪ {w : ℂ | w.re = z.re - t} ∪ {w : ℂ | w.im = z.im - α * t} := by
    intro w hw
    rw [mem_rhoRect, hαt] at hw
    by_cases hre : w.re = z.re - t
    · exact Or.inl (Or.inr hre)
    by_cases him : w.im = z.im - α * t
    · exact Or.inr him
    refine Or.inl (Or.inl ?_)
    rw [mem_rhoRectOpen hα, abs_lt, abs_lt]
    have hre' : -t < (w - z).re := by
      rcases hw.1.1.lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [sub_re] at h; linarith) hre
    have him' : -(α * t) < (w - z).im := by
      rcases hw.2.1.lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [sub_im] at h; linarith) him
    exact ⟨⟨hre', hw.1.2⟩, him', hw.2.2⟩
  refine le_antisymm ?_ (measure_mono h1)
  calc μ (rhoRect μ z α r)
      ≤ μ (rhoRectOpen μ z α r ∪ {w : ℂ | w.re = z.re - t} ∪ {w : ℂ | w.im = z.im - α * t}) :=
        measure_mono h2
    _ ≤ μ (rhoRectOpen μ z α r) + μ {w : ℂ | w.re = z.re - t} +
          μ {w : ℂ | w.im = z.im - α * t} :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ = μ (rhoRectOpen μ z α r) := by rw [hμ.measure_re_eq, hμ.measure_im_eq, add_zero, add_zero]

theorem isComparableGauge_norm : IsComparableGauge (fun w : ℂ ↦ ‖w‖) 1 := by
  refine ⟨le_rfl, fun t w ht ↦ ?_, norm_neg, norm_add_le, fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  · rw [one_mul]
  · rw [one_mul]

/-- The rectangle gauges with ratio `α ∈ [L⁻¹, L]` are comparable to the norm with the uniform
constant `2L`. -/
theorem isComparableGauge_rectGauge {L α : ℝ} (hL : 1 ≤ L) (hα₁ : L⁻¹ ≤ α) (hα₂ : α ≤ L) :
    IsComparableGauge (rectGauge α) (2 * L) := by
  have hα : 0 < α := lt_of_lt_of_le (inv_pos.2 (by linarith)) hα₁
  have hαinv : α⁻¹ ≤ L := by
    rw [inv_le_comm₀ hα (by linarith)]
    exact hα₁
  have hN0 : ∀ w : ℂ, 0 ≤ rectGauge α w := fun w ↦ le_max_of_le_left (abs_nonneg _)
  refine
    { one_le := by linarith
      smul := fun t w ht ↦ ?_
      neg := fun w ↦ ?_
      add_le := fun v w ↦ ?_
      norm_le := fun w ↦ ?_
      le_norm := fun w ↦ ?_ }
  · simp only [rectGauge, re_ofReal_mul, im_ofReal_mul, abs_mul, abs_of_nonneg ht, mul_div_assoc]
    exact (mul_max_of_nonneg _ _ ht).symm
  · simp only [rectGauge, neg_re, neg_im, abs_neg]
  · simp only [rectGauge, add_re, add_im]
    refine max_le ?_ ?_
    · calc |v.re + w.re| ≤ |v.re| + |w.re| := abs_add_le _ _
        _ ≤ max |v.re| (|v.im| / α) + max |w.re| (|w.im| / α) :=
          add_le_add (le_max_left _ _) (le_max_left _ _)
    · calc |v.im + w.im| / α ≤ (|v.im| + |w.im|) / α := by gcongr; exact abs_add_le _ _
        _ = |v.im| / α + |w.im| / α := add_div _ _ _
        _ ≤ max |v.re| (|v.im| / α) + max |w.re| (|w.im| / α) :=
          add_le_add (le_max_right _ _) (le_max_right _ _)
  · have h1 : |w.re| ≤ rectGauge α w := le_max_left _ _
    have h2 : |w.im| / α ≤ rectGauge α w := le_max_right _ _
    have h3 : |w.im| ≤ α * rectGauge α w := by rwa [div_le_iff₀ hα, mul_comm] at h2
    have h4 : α * rectGauge α w ≤ L * rectGauge α w := by gcongr; exact hN0 w
    have h5 : rectGauge α w ≤ L * rectGauge α w := le_mul_of_one_le_left (hN0 w) hL
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ ≤ 2 * L * rectGauge α w := by linarith
  · have h1 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    have h2 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    have h0 : 0 ≤ ‖w‖ := norm_nonneg w
    refine max_le ?_ ?_
    · nlinarith
    · calc |w.im| / α = α⁻¹ * |w.im| := by rw [div_eq_inv_mul]
        _ ≤ L * ‖w‖ := mul_le_mul hαinv h2 (abs_nonneg _) (by linarith)
        _ ≤ 2 * L * ‖w‖ := by nlinarith

theorem gaugeBall_norm (z : ℂ) (t : ℝ) : gaugeBall (fun w : ℂ ↦ ‖w‖) z t = ball z t := by
  ext w
  rw [gaugeBall, mem_ofPred_eq, mem_ball, dist_eq_norm]

/-! ### Elementary properties of comparable gauges (implementation helpers, blueprint §3.1) -/

namespace IsComparableGauge

variable {N : ℂ → ℝ} {c : ℝ}

theorem pos_const (hN : IsComparableGauge N c) : 0 < c := by
  linarith [hN.one_le]

theorem zero (hN : IsComparableGauge N c) : N 0 = 0 := by
  have := hN.smul 0 0 le_rfl
  rwa [ofReal_zero, zero_mul, zero_mul] at this

theorem nonneg (hN : IsComparableGauge N c) (w : ℂ) : 0 ≤ N w := by
  have h := hN.norm_le w
  by_contra hneg
  push Not at hneg
  have : c * N w < 0 := mul_neg_of_pos_of_neg hN.pos_const hneg
  linarith [norm_nonneg w]

theorem pos (hN : IsComparableGauge N c) {w : ℂ} (hw : w ≠ 0) : 0 < N w := by
  have h := hN.norm_le w
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  by_contra hneg
  push Not at hneg
  nlinarith [hN.pos_const]

/-- Homogeneity for real factors of any sign: `N(t w) = |t| N(w)`. -/
theorem smul_abs (hN : IsComparableGauge N c) (t : ℝ) (w : ℂ) : N (t * w) = |t| * N w := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht, hN.smul t w ht]
  · have e : (t : ℂ) * w = -(((-t : ℝ) : ℂ) * w) := by push_cast; ring
    rw [e, hN.neg, hN.smul _ _ (by linarith), abs_of_neg ht]

/-- The reverse triangle inequality `|N(a) - N(b)| ≤ N(a - b)`. -/
theorem abs_sub_le (hN : IsComparableGauge N c) (a b : ℂ) : |N a - N b| ≤ N (a - b) := by
  have h1 : N a ≤ N (a - b) + N b := by
    have := hN.add_le (a - b) b
    rwa [sub_add_cancel] at this
  have h2 : N b ≤ N (b - a) + N a := by
    have := hN.add_le (b - a) a
    rwa [sub_add_cancel] at this
  have h3 : N (b - a) = N (a - b) := by rw [← neg_sub, hN.neg]
  rw [abs_le]
  constructor <;> linarith

theorem lipschitzWith (hN : IsComparableGauge N c) : LipschitzWith (Real.toNNReal c) N := by
  refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hN.pos_const.le]
  exact (hN.abs_sub_le v w).trans (hN.le_norm _)

theorem continuous (hN : IsComparableGauge N c) : Continuous N :=
  hN.lipschitzWith.continuous

theorem measurable_sub (hN : IsComparableGauge N c) (z : ℂ) : Measurable fun ζ ↦ N (ζ - z) :=
  (hN.continuous.comp (continuous_id.sub continuous_const)).measurable

theorem ball_subset_gaugeBall (hN : IsComparableGauge N c) (z : ℂ) (t : ℝ) :
    ball z (t / c) ⊆ gaugeBall N z t := by
  intro w hw
  rw [mem_ball, dist_eq_norm, lt_div_iff₀ hN.pos_const] at hw
  have := hN.le_norm (w - z)
  change N (w - z) < t
  linarith

theorem gaugeBall_subset_ball (hN : IsComparableGauge N c) (z : ℂ) (t : ℝ) :
    gaugeBall N z t ⊆ ball z (c * t) := by
  intro w hw
  change N (w - z) < t at hw
  rw [mem_ball, dist_eq_norm]
  have := hN.norm_le (w - z)
  have := mul_lt_mul_of_pos_left hw hN.pos_const
  linarith

/-- Projection on the gauge sphere `{N(· - z) = x}`, `x ≥ 0`: every `ζ` has a point `ζ'` on it
with `N(ζ - ζ') = |N(ζ - z) - x|` (radial projection; for `ζ = z` any point of the sphere). -/
theorem exists_proj (hN : IsComparableGauge N c) (z ζ : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ∃ ζ' : ℂ, N (ζ' - z) = x ∧ N (ζ - ζ') = |N (ζ - z) - x| := by
  by_cases hζ : ζ = z
  · subst hζ
    have h1 : 0 < N 1 := hN.pos one_ne_zero
    refine ⟨ζ + ((x / N 1 : ℝ) : ℂ) * 1, ?_, ?_⟩
    · rw [add_sub_cancel_left, hN.smul _ _ (by positivity), div_mul_cancel₀ _ h1.ne']
    · rw [sub_self, sub_add_cancel_left, hN.neg, hN.smul _ _ (by positivity),
        div_mul_cancel₀ _ h1.ne', hN.zero, zero_sub, abs_neg, abs_of_nonneg hx]
  · have hn : 0 < N (ζ - z) := hN.pos (sub_ne_zero.2 hζ)
    set n := N (ζ - z) with hndef
    refine ⟨z + ((x / n : ℝ) : ℂ) * (ζ - z), ?_, ?_⟩
    · rw [add_sub_cancel_left, hN.smul _ _ (by positivity), div_mul_cancel₀ _ hn.ne']
    · have e : ζ - (z + ((x / n : ℝ) : ℂ) * (ζ - z)) = ((1 - x / n : ℝ) : ℂ) * (ζ - z) := by
        push_cast; ring
      rw [e, hN.smul_abs, ← hndef, ← abs_of_pos hn, ← abs_mul, abs_of_pos hn, sub_mul,
        one_mul, div_mul_cancel₀ _ hn.ne']

end IsComparableGauge

/-! ## Lemma 9 -/

/-- `F_r(z, s) = {ζ : D^r(ζ) ⊆ D^s(z)}` (paper, p. 873). -/
def flowerF (μ : Measure ℂ) (r : ℝ) (z : ℂ) (s : ℝ) : Set ℂ :=
  {ζ | rhoBall μ ζ r ⊆ rhoBall μ z s}

/-- `G_r(z, s) = ⋃_{ζ ∈ D^s(z)} D^r(ζ)` (paper, p. 873). -/
def flowerG (μ : Measure ℂ) (r : ℝ) (z : ℂ) (s : ℝ) : Set ℂ :=
  ⋃ ζ ∈ rhoBall μ z s, rhoBall μ ζ r

/-- **Lemma 9 for a gauge** (the paper's "similarly to the proof of Lemma 9" for the rectangles
`R^s_α(z)` in the proof of Theorem 43, p. 906):
`⋃_{ζ ∈ B_N(z, sρ(z))} D(ζ, rρ(ζ)) ⊆ B_N(z, (s + ε(s))ρ(z))` and
`B_N(z, (s - ε(s))ρ(z)) ⊆ {ζ : D(ζ, rρ(ζ)) ⊆ B_N(z, sρ(z))}`, `ε(s) = A r (1 + s)^{1-δ}`, with
`A` depending only on `Cd` and the comparability constant `c` of the gauge. -/
theorem lemma9_gauge (Cd : ℝ≥0) (c : ℝ) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ < 1 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ N : ℂ → ℝ, IsComparableGauge N c → ∀ (z : ℂ) (r s : ℝ), 0 ≤ r → 0 ≤ s →
        (⋃ ζ ∈ gaugeBall N z (s * massRadius μ z), ball ζ (r * massRadius μ ζ)) ⊆
            gaugeBall N z ((s + A * r * (1 + s) ^ (1 - δ)) * massRadius μ z) ∧
          gaugeBall N z ((s - A * r * (1 + s) ^ (1 - δ)) * massRadius μ z) ⊆
            {ζ | ball ζ (r * massRadius μ ζ) ⊆ gaugeBall N z (s * massRadius μ z)} := by
  obtain ⟨A₁, δ, η, hA₁, hδ, hδ1, -, hcomp⟩ := massRadius_comparison Cd
  refine ⟨(max c 1) ^ 2 * A₁, δ, by positivity, hδ, hδ1, ?_⟩
  intro μ hμ N hN z r s hr hs
  have hc : 1 ≤ c := hN.one_le
  have hc0 : 0 < c := hN.pos_const
  rw [max_eq_left hc]
  set ρ := massRadius μ z
  have hρ : 0 < ρ := hμ.massRadius_pos z
  set ε := c ^ 2 * A₁ * r * (1 + s) ^ (1 - δ) with hεdef
  have hε : 0 ≤ ε := by positivity
  -- the key inequality: `‖ζ - z‖ < c s ρ(z) → c r ρ(ζ) ≤ ε ρ(z)`
  have key : ∀ ζ : ℂ, ‖ζ - z‖ < c * s * ρ → c * r * massRadius μ ζ ≤ ε * ρ := by
    intro ζ hζ
    have h1 := (hcomp μ hμ z ζ).1
    have hq0 : 0 ≤ qdist μ z ζ := div_nonneg dist_nonneg hρ.le
    have hq : qdist μ z ζ ≤ c * s := by
      rw [qdist, dist_comm, dist_eq_norm, div_le_iff₀ hρ]
      linarith
    have h2 : (1 + qdist μ z ζ) ^ (1 - δ) ≤ c * (1 + s) ^ (1 - δ) := by
      calc (1 + qdist μ z ζ) ^ (1 - δ) ≤ (c * (1 + s)) ^ (1 - δ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        _ = c ^ (1 - δ) * (1 + s) ^ (1 - δ) := Real.mul_rpow (by linarith) (by linarith)
        _ ≤ c * (1 + s) ^ (1 - δ) := by
          gcongr
          calc c ^ (1 - δ) ≤ c ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc (by linarith)
            _ = c := Real.rpow_one c
    calc c * r * massRadius μ ζ ≤ c * r * (A₁ * ρ * (1 + qdist μ z ζ) ^ (1 - δ)) := by gcongr
      _ ≤ c * r * (A₁ * ρ * (c * (1 + s) ^ (1 - δ))) := by gcongr
      _ = ε * ρ := by rw [hεdef]; ring
  constructor
  · intro w hw
    simp only [mem_iUnion] at hw
    obtain ⟨ζ, hζ, hwζ⟩ := hw
    change N (ζ - z) < s * ρ at hζ
    change N (w - z) < (s + ε) * ρ
    rw [mem_ball, dist_eq_norm] at hwζ
    have hζn : ‖ζ - z‖ < c * s * ρ := by
      have h1 := hN.norm_le (ζ - z)
      have h2 := mul_lt_mul_of_pos_left hζ hc0
      linarith
    have hk := key ζ hζn
    have h3 : N (w - z) ≤ N (w - ζ) + N (ζ - z) := by
      have := hN.add_le (w - ζ) (ζ - z)
      rwa [sub_add_sub_cancel] at this
    have h4 : N (w - ζ) ≤ c * ‖w - ζ‖ := hN.le_norm _
    have h5 : c * ‖w - ζ‖ < c * (r * massRadius μ ζ) := mul_lt_mul_of_pos_left hwζ hc0
    nlinarith
  · intro ζ hζ
    change N (ζ - z) < (s - ε) * ρ at hζ
    change ball ζ (r * massRadius μ ζ) ⊆ gaugeBall N z (s * ρ)
    have hζn : ‖ζ - z‖ < c * s * ρ := by
      have h1 := hN.norm_le (ζ - z)
      have h2 := mul_lt_mul_of_pos_left hζ hc0
      have h3 : (s - ε) * ρ ≤ s * ρ := by nlinarith
      nlinarith
    have hk := key ζ hζn
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    change N (w - z) < s * ρ
    have h3 : N (w - z) ≤ N (w - ζ) + N (ζ - z) := by
      have := hN.add_le (w - ζ) (ζ - z)
      rwa [sub_add_sub_cancel] at this
    have h4 : N (w - ζ) ≤ c * ‖w - ζ‖ := hN.le_norm _
    have h5 : c * ‖w - ζ‖ < c * (r * massRadius μ ζ) := mul_lt_mul_of_pos_left hw hc0
    nlinarith

/-- **Lemma 9** (p. 873), corrected: with `ε(s) = A r (1 + s)^{1-δ}` (so `ε(s)/s → 0`),
`G_r(z, s) ⊆ D^{s + ε(s)}(z)` and `D^{s - ε(s)}(z) ⊆ F_r(z, s)`, for all `z`, `r ≥ 0`, `s ≥ 0`.
(The printed `ε(s) = c r / s^{γ²}` makes (a) false already for Lebesgue measure; NOTEBOOK, B3.) -/
theorem lemma9 (Cd : ℝ≥0) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ < 1 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z : ℂ) (r s : ℝ), 0 ≤ r → 0 ≤ s →
        flowerG μ r z s ⊆ rhoBall μ z (s + A * r * (1 + s) ^ (1 - δ)) ∧
          rhoBall μ z (s - A * r * (1 + s) ^ (1 - δ)) ⊆ flowerF μ r z s := by
  obtain ⟨A, δ, hA, hδ, hδ1, h⟩ := lemma9_gauge Cd 1
  refine ⟨A, δ, hA, hδ, hδ1, fun μ hμ z r s hr hs ↦ ?_⟩
  have := h μ hμ _ isComparableGauge_norm z r s hr hs
  simp only [gaugeBall_norm] at this
  exact this

/-! ## Lemma 12: the projected measures are doubling -/

/-- The radial projection of Lemma 12, `ν_z(A) = μ({z + r e^{iθ} : r ∈ A})`, as a measure on
`ℝ` (carried by `[0, ∞)`). -/
def radialProj (μ : Measure ℂ) (z : ℂ) : Measure ℝ :=
  μ.map fun ζ ↦ ‖ζ - z‖

/-- The projection associated with a gauge `N` (Remark 4): `ν(A) = μ({ζ : N(ζ - z) ∈ A})`. -/
def gaugeProj (μ : Measure ℂ) (N : ℂ → ℝ) (z : ℂ) : Measure ℝ :=
  μ.map fun ζ ↦ N (ζ - z)

/-- The projection measure of a set: `ν(B) = μ({ζ : N(ζ - z) ∈ B})`. -/
theorem gaugeProj_apply {N : ℂ → ℝ} {c : ℝ} (hN : IsComparableGauge N c) (μ : Measure ℂ)
    (z : ℂ) {B : Set ℝ} (hB : MeasurableSet B) :
    gaugeProj μ N z B = μ {ζ | N (ζ - z) ∈ B} := by
  rw [gaugeProj, Measure.map_apply (hN.measurable_sub z) hB]
  rfl

/-- `ν(I^t(x)) = μ({ζ : |N(ζ - z) - x| < t})` (the "annulus" `A^t_z(x)` of the paper). -/
theorem gaugeProj_ball {N : ℂ → ℝ} {c : ℝ} (hN : IsComparableGauge N c) (μ : Measure ℂ)
    (z : ℂ) (x t : ℝ) :
    gaugeProj μ N z (ball x t) = μ {ζ | |N (ζ - z) - x| < t} := by
  rw [gaugeProj_apply hN μ z measurableSet_ball]
  simp only [mem_ball, Real.dist_eq]

/-- **Lemma 12 for a gauge, explicit constant** (blueprint §3.3, with Vitali's covering lemma in
place of a maximal separated set): `ν(I^{2r}(x)) ≤ Cd^k ν(I^r(x))` for `x ≥ 0`, `r > 0`, whenever
`6c² ≤ 2^k`.  The balls `D(b, r/(2c))` centred on the gauge sphere `{N(· - z) = x}` given by
`Vitali.exists_disjoint_subfamily_covering_enlargement` are disjoint, lie in `A^r` and, enlarged
to `D(b, 3cr)`, cover `A^{2r}`; their family is countable (disjoint open sets of `ℂ`). -/
theorem gaugeProj_ball_two_mul_le {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    {N : ℂ → ℝ} {c : ℝ} (hN : IsComparableGauge N c) {k : ℕ} (hk : 6 * c ^ 2 ≤ 2 ^ k) (z : ℂ)
    {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    gaugeProj μ N z (ball x (2 * r)) ≤ (Cd : ℝ≥0∞) ^ k * gaugeProj μ N z (ball x r) := by
  have hc0 : 0 < c := hN.pos_const
  rw [gaugeProj_ball hN, gaugeProj_ball hN]
  set ε₀ := r / (2 * c) with hε₀def
  have hε₀ : 0 < ε₀ := by positivity
  have hcε : c * ε₀ = r / 2 := by rw [hε₀def]; field_simp
  -- a disjoint family of balls `D(b, ε₀)` centred on the gauge sphere `{N(· - z) = x}`
  obtain ⟨u, huS, hudisj, hucov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun w ↦ ball w ε₀) {w : ℂ | N (w - z) = x} (fun _ ↦ ε₀) 2 one_lt_two (fun _ _ ↦ hε₀.le) ε₀
    (fun _ _ ↦ le_rfl) (fun w _ ↦ ⟨w, mem_ball_self hε₀⟩)
  have hucount : u.Countable :=
    hudisj.countable_of_isOpen (fun _ _ ↦ isOpen_ball) (fun w _ ↦ ⟨w, mem_ball_self hε₀⟩)
  -- the small balls lie in `A^r`
  have hsmall : ∀ b ∈ u, ball b ε₀ ⊆ {ζ | |N (ζ - z) - x| < r} := by
    intro b hb ζ hζ
    have hbS : N (b - z) = x := huS hb
    rw [mem_ball, dist_eq_norm] at hζ
    have h1 := hN.abs_sub_le (ζ - z) (b - z)
    rw [sub_sub_sub_cancel_right] at h1
    have h2 := hN.le_norm (ζ - b)
    have h3 : c * ‖ζ - b‖ < c * ε₀ := mul_lt_mul_of_pos_left hζ hc0
    change |N (ζ - z) - x| < r
    rw [← hbS]
    linarith
  -- the enlarged balls cover `A^{2r}`
  have hcov : {ζ | |N (ζ - z) - x| < 2 * r} ⊆ ⋃ b ∈ u, ball b (3 * c * r) := by
    intro ζ hζ
    change |N (ζ - z) - x| < 2 * r at hζ
    obtain ⟨ζ', hζ'S, hζζ'⟩ := hN.exists_proj z ζ hx
    obtain ⟨b, hb, ⟨y, hy1, hy2⟩, -⟩ := hucov ζ' hζ'S
    rw [mem_ball] at hy1 hy2
    have hζ'b : ‖ζ' - b‖ < 2 * ε₀ := by
      rw [← dist_eq_norm]
      calc dist ζ' b ≤ dist ζ' y + dist y b := dist_triangle _ _ _
        _ = dist y ζ' + dist y b := by rw [dist_comm ζ' y]
        _ < 2 * ε₀ := by linarith
    have h1 : N (ζ - b) ≤ N (ζ - ζ') + N (ζ' - b) := by
      have := hN.add_le (ζ - ζ') (ζ' - b)
      rwa [sub_add_sub_cancel] at this
    have h2 : N (ζ' - b) ≤ c * ‖ζ' - b‖ := hN.le_norm _
    have h3 : c * ‖ζ' - b‖ < c * (2 * ε₀) := mul_lt_mul_of_pos_left hζ'b hc0
    have h4 : N (ζ - b) < 3 * r := by linarith
    have h5 := hN.norm_le (ζ - b)
    have h6 : c * N (ζ - b) < c * (3 * r) := mul_lt_mul_of_pos_left h4 hc0
    refine mem_iUnion₂.2 ⟨b, hb, ?_⟩
    rw [mem_ball, dist_eq_norm]
    linarith
  -- doubling from `ε₀` to `3cr`
  have hball : ∀ b ∈ u, μ (ball b (3 * c * r)) ≤ (Cd : ℝ≥0∞) ^ k * μ (ball b ε₀) := by
    intro b _
    have hle : 3 * c * r ≤ 2 ^ k * ε₀ := by
      rw [hε₀def, mul_div_assoc', le_div_iff₀ (by positivity)]
      have : 6 * c ^ 2 * r ≤ 2 ^ k * r := mul_le_mul_of_nonneg_right hk hr.le
      nlinarith
    calc μ (ball b (3 * c * r)) ≤ μ (ball b (2 ^ k * ε₀)) := measure_mono (ball_subset_ball hle)
      _ ≤ (Cd : ℝ≥0∞) ^ k * μ (ball b ε₀) := hμ.measure_ball_two_pow_le b ε₀ k
  calc μ {ζ | |N (ζ - z) - x| < 2 * r} ≤ μ (⋃ b ∈ u, ball b (3 * c * r)) := measure_mono hcov
    _ ≤ ∑' b : u, μ (ball b (3 * c * r)) := measure_biUnion_le μ hucount _
    _ ≤ ∑' b : u, (Cd : ℝ≥0∞) ^ k * μ (ball b ε₀) := tsum_le_tsum fun b ↦ hball b b.property
    _ = (Cd : ℝ≥0∞) ^ k * ∑' b : u, μ (ball b ε₀) := ENNReal.tsum_mul_left
    _ = (Cd : ℝ≥0∞) ^ k * μ (⋃ b ∈ u, ball b ε₀) := by
        rw [measure_biUnion hucount hudisj (fun _ _ ↦ measurableSet_ball)]
    _ ≤ (Cd : ℝ≥0∞) ^ k * μ {ζ | |N (ζ - z) - x| < r} := by
        gcongr
        exact iUnion₂_subset hsmall

/-- **Lemma 12 for a gauge** (the projection of Remark 4): the constant depends only on `Cd` and
the comparability constant `c`. -/
theorem lemma12_gauge (Cd : ℝ≥0) (c : ℝ) :
    ∃ K : ℝ≥0, ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ N : ℂ → ℝ, IsComparableGauge N c →
      ∀ (z : ℂ) (x r : ℝ), 0 ≤ x → 0 < r →
        gaugeProj μ N z (ball x (2 * r)) ≤ K * gaugeProj μ N z (ball x r) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (6 * (max c 1) ^ 2) (by norm_num : (1 : ℝ) < 2)
  refine ⟨Cd ^ k, fun μ hμ N hN z x r hx hr ↦ ?_⟩
  rw [max_eq_left hN.one_le] at hk
  rw [ENNReal.coe_pow]
  exact gaugeProj_ball_two_mul_le hμ hN hk.le z hx hr

/-- **Lemma 12** (p. 874), with a corrected proof (NOTEBOOK, B18): `ν_z` is doubling at every
centre `x ≥ 0`, `ν_z(I^{2r}(x)) ≤ K ν_z(I^r(x))`, with `K` depending only on `Cd` (the proof
gives `K = Cd³`), uniformly in `z` and `μ`.  (For centres `x < 0` the inequality fails.) -/
theorem lemma12 (Cd : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (x r : ℝ), 0 ≤ x → 0 < r →
      radialProj μ z (ball x (2 * r)) ≤ K * radialProj μ z (ball x r) := by
  refine ⟨Cd ^ 3, fun μ hμ z x r hx hr ↦ ?_⟩
  rw [ENNReal.coe_pow]
  exact gaugeProj_ball_two_mul_le hμ isComparableGauge_norm (by norm_num) z hx hr

/-! ## The one-dimensional decay lemma and annular decay (quantitative Lemma 11) -/

/-- Iterated doubling at a nonnegative centre, for a measure on `ℝ` doubling at centres `x ≥ 0`. -/
theorem measure_ball_two_pow_le_of_doubling_nonneg {ν : Measure ℝ} {K : ℝ≥0}
    (hd : ∀ x r : ℝ, 0 ≤ x → 0 < r → ν (ball x (2 * r)) ≤ K * ν (ball x r))
    {x : ℝ} (hx : 0 ≤ x) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ν (ball x (2 ^ k * r)) ≤ (K : ℝ≥0∞) ^ k * ν (ball x r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc ν (ball x (2 ^ (k + 1) * r)) = ν (ball x (2 * (2 ^ k * r))) := by ring_nf
      _ ≤ K * ν (ball x (2 ^ k * r)) := hd x _ hx (by positivity)
      _ ≤ K * ((K : ℝ≥0∞) ^ k * ν (ball x r)) := by gcongr
      _ = (K : ℝ≥0∞) ^ (k + 1) * ν (ball x r) := by rw [pow_succ]; ring

/-- One step of the one-dimensional decay (blueprint §3.4):
`ν(I^h(R)) ≤ (1 - K⁻³) ν(I^{2h}(R))`, because `I^{h/2}(R - 3h/2)` is disjoint from `I^h(R)`,
lies in `I^{2h}(R)` and carries at least `K⁻³ ν(I^{2h}(R))` (three doublings at
`R - 3h/2 ≥ 0`). -/
theorem interval_decay_step {ν : Measure ℝ} {K : ℝ≥0} (hK : 1 ≤ K)
    (hfin : ∀ x r : ℝ, ν (ball x r) < ∞)
    (hd : ∀ x r : ℝ, 0 ≤ x → 0 < r → ν (ball x (2 * r)) ≤ K * ν (ball x r))
    {R h : ℝ} (hh : 0 < h) (hhR : 3 * h ≤ 2 * R) :
    ν (ball R h) ≤ ENNReal.ofReal (1 - ((K : ℝ) ^ 3)⁻¹) * ν (ball R (2 * h)) := by
  set x₀ := R - 3 * h / 2 with hx₀def
  have hx₀ : 0 ≤ x₀ := by linarith
  have hdisj : Disjoint (ball R h) (ball x₀ (h / 2)) := by
    rw [Set.disjoint_left]
    intro a ha hb
    rw [mem_ball, Real.dist_eq, abs_lt] at ha hb
    linarith
  have hsub1 : ball R h ∪ ball x₀ (h / 2) ⊆ ball R (2 * h) := by
    intro a ha
    rw [mem_ball, Real.dist_eq, abs_lt]
    rcases ha with ha | ha <;> rw [mem_ball, Real.dist_eq, abs_lt] at ha <;>
      constructor <;> linarith
  have hsub2 : ball R (2 * h) ⊆ ball x₀ (2 ^ 3 * (h / 2)) := by
    intro a ha
    rw [mem_ball, Real.dist_eq, abs_lt] at ha ⊢
    constructor <;> linarith
  have hdoub : ν (ball R (2 * h)) ≤ (K : ℝ≥0∞) ^ 3 * ν (ball x₀ (h / 2)) :=
    (measure_mono hsub2).trans
      (measure_ball_two_pow_le_of_doubling_nonneg hd hx₀ (by positivity) 3)
  have hunion : ν (ball R h) + ν (ball x₀ (h / 2)) ≤ ν (ball R (2 * h)) := by
    rw [← measure_union hdisj measurableSet_ball]
    exact measure_mono hsub1
  have ha : ν (ball R h) ≠ ∞ := (hfin _ _).ne
  have hb : ν (ball x₀ (h / 2)) ≠ ∞ := (hfin _ _).ne
  have hC : ν (ball R (2 * h)) ≠ ∞ := (hfin _ _).ne
  have hunion' : (ν (ball R h)).toReal + (ν (ball x₀ (h / 2))).toReal ≤
      (ν (ball R (2 * h))).toReal := by
    rw [← ENNReal.toReal_add ha hb]
    exact ENNReal.toReal_mono hC hunion
  have hdoub' : (ν (ball R (2 * h))).toReal ≤ (K : ℝ) ^ 3 * (ν (ball x₀ (h / 2))).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hb) hdoub
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal] at this
  have hK1 : (1 : ℝ) ≤ K := hK
  have hK3 : 1 ≤ (K : ℝ) ^ 3 := one_le_pow₀ hK1
  have hκ : ((K : ℝ) ^ 3)⁻¹ * (ν (ball R (2 * h))).toReal ≤ (ν (ball x₀ (h / 2))).toReal := by
    rw [inv_mul_le_iff₀ (by linarith)]
    exact hdoub'
  have key : (ν (ball R h)).toReal ≤ (1 - ((K : ℝ) ^ 3)⁻¹) * (ν (ball R (2 * h))).toReal := by
    nlinarith
  have hκ1 : 0 ≤ 1 - ((K : ℝ) ^ 3)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hK3)
  calc ν (ball R h) = ENNReal.ofReal (ν (ball R h)).toReal := (ENNReal.ofReal_toReal ha).symm
    _ ≤ ENNReal.ofReal ((1 - ((K : ℝ) ^ 3)⁻¹) * (ν (ball R (2 * h))).toReal) :=
        ENNReal.ofReal_le_ofReal key
    _ = ENNReal.ofReal (1 - ((K : ℝ) ^ 3)⁻¹) * ν (ball R (2 * h)) := by
        rw [ENNReal.ofReal_mul hκ1, ENNReal.ofReal_toReal hC]

/-- **Decay of intervals for measures on `ℝ` doubling at centres `x ≥ 0`** (the "version of
Lemma 1 for doubling measures in `ℝ⁺`" used in the proof of Lemma 11):
`ν((R - h, R + h)) ≤ A (h/R)^γ ν((0, R))` for `0 < h ≤ R`, with `A, γ` depending only on the
doubling constant `K`. -/
theorem interval_decay (K : ℝ≥0) :
    ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ ∀ ν : Measure ℝ, (∀ x r : ℝ, ν (ball x r) < ∞) →
      (∀ x r : ℝ, 0 ≤ x → 0 < r → ν (ball x (2 * r)) ≤ K * ν (ball x r)) →
      ∀ R h : ℝ, 0 < R → 0 < h → h ≤ R →
        ν (ball R h) ≤ ENNReal.ofReal (A * (h / R) ^ γ) * ν (Ioo 0 R) := by
  set K' : ℝ≥0 := max K 1
  have hK' : 1 ≤ K' := le_max_right _ _
  set γ : ℝ := ((K' : ℝ) ^ 3)⁻¹
  have hγ : 0 < γ := by positivity
  set A : ℝ := (K' : ℝ) ^ 2 * 8 ^ γ with hAdef
  refine ⟨A, γ, by positivity, hγ, ?_⟩
  intro ν hfin hd R h hR hh hhR
  have hd' : ∀ x r : ℝ, 0 ≤ x → 0 < r → ν (ball x (2 * r)) ≤ K' * ν (ball x r) := by
    intro x r hx hr
    refine (hd x r hx hr).trans ?_
    gcongr
    exact le_max_left _ _
  have hIoo : Ioo 0 R = ball (R / 2) (R / 2) := by
    rw [Real.ball_eq_Ioo]
    congr 1 <;> ring
  -- `θ = 2^{-γ} ≥ 1 - γ = 1 - K'⁻³`
  have hθ : 1 - γ ≤ (2 : ℝ) ^ (-γ) := by
    rw [Real.rpow_def_of_pos two_pos]
    have h1 := Real.add_one_le_exp (Real.log 2 * -γ)
    have h2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    nlinarith
  -- large `h`: two doublings at the centre `R/2`
  have hlarge : ∀ h : ℝ, 0 < h → h ≤ R → R ≤ 8 * h →
      ν (ball R h) ≤ ENNReal.ofReal (A * (h / R) ^ γ) * ν (Ioo 0 R) := by
    intro h hh hhR h8
    have hsub : ball R h ⊆ ball (R / 2) (2 ^ 2 * (R / 2)) := by
      intro a ha
      rw [mem_ball, Real.dist_eq, abs_lt] at ha ⊢
      constructor <;> linarith
    have h8' : (1 : ℝ) ≤ 8 ^ γ * (h / R) ^ γ := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      refine Real.one_le_rpow ?_ hγ.le
      rw [mul_div_assoc', le_div_iff₀ hR]
      linarith
    calc ν (ball R h) ≤ ν (ball (R / 2) (2 ^ 2 * (R / 2))) := measure_mono hsub
      _ ≤ (K' : ℝ≥0∞) ^ 2 * ν (ball (R / 2) (R / 2)) :=
          measure_ball_two_pow_le_of_doubling_nonneg hd' (by positivity) (by positivity) 2
      _ = ENNReal.ofReal ((K' : ℝ) ^ 2) * ν (Ioo 0 R) := by
          rw [hIoo, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal (A * (h / R) ^ γ) * ν (Ioo 0 R) := by
          gcongr
          rw [hAdef, mul_assoc]
          exact le_mul_of_one_le_right (by positivity) h8'
  -- small `h`: induction on the number of halvings
  have hind : ∀ n : ℕ, ∀ h : ℝ, 0 < h → h ≤ R → R ≤ 2 ^ n * (8 * h) →
      ν (ball R h) ≤ ENNReal.ofReal (A * (h / R) ^ γ) * ν (Ioo 0 R) := by
    intro n
    induction n with
    | zero =>
      intro h hh hhR hn
      rw [pow_zero, one_mul] at hn
      exact hlarge h hh hhR hn
    | succ n ih =>
      intro h hh hhR hn
      by_cases h8 : R ≤ 8 * h
      · exact hlarge h hh hhR h8
      push Not at h8
      have hstep := interval_decay_step hK' hfin hd' hh (by linarith : 3 * h ≤ 2 * R)
      have hn' : R ≤ 2 ^ n * (8 * (2 * h)) := by
        rw [pow_succ] at hn
        linarith
      have h2 := ih (2 * h) (by positivity) (by linarith) hn'
      calc ν (ball R h) ≤ ENNReal.ofReal (1 - γ) * ν (ball R (2 * h)) := hstep
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-γ)) *
              (ENNReal.ofReal (A * (2 * h / R) ^ γ) * ν (Ioo 0 R)) := by
            gcongr
        _ = ENNReal.ofReal (A * (h / R) ^ γ) * ν (Ioo 0 R) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity),
              Real.rpow_neg (by norm_num)]
            have : (0 : ℝ) < 2 ^ γ := by positivity
            field_simp
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / (8 * h)) (by norm_num : (1 : ℝ) < 2)
  refine hind n h hh hhR ?_
  rw [div_lt_iff₀ (by positivity)] at hn
  exact hn.le

/-- Gauge-projected balls have finite measure. -/
private theorem annular_decay_gauge_proj_lt_top {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {N : ℂ → ℝ} {c : ℝ} (hN : IsComparableGauge N c) (z : ℂ)
    (x t : ℝ) : gaugeProj μ N z (ball x t) < ∞ := by
  have hc0 : 0 < c := hN.pos_const
  rw [gaugeProj_ball hN]
  refine lt_of_le_of_lt (measure_mono ?_) (hμ.measure_ball_lt_top z (c * (|x| + t)))
  intro ζ hζ
  change |N (ζ - z) - x| < t at hζ
  rw [mem_ball, dist_eq_norm]
  have h1 := hN.norm_le (ζ - z)
  have h2 : N (ζ - z) < |x| + t := by
    have := le_abs_self x
    rw [abs_lt] at hζ
    linarith
  have h3 := mul_lt_mul_of_pos_left h2 hc0
  linarith

/-- Both gauge annuli of width `h` lie in `{|N(ζ - z) - R| < 2h}`. -/
private theorem annular_decay_gauge_subset (N : ℂ → ℝ) (z : ℂ) (R : ℝ) {h : ℝ} (hh : 0 < h) :
    gaugeBall N z (R + h) \ gaugeBall N z R ⊆ {ζ | |N (ζ - z) - R| < 2 * h} ∧
      gaugeBall N z R \ gaugeBall N z (R - h) ⊆ {ζ | |N (ζ - z) - R| < 2 * h} := by
  constructor
  · rintro ζ ⟨h1, h1'⟩
    change N (ζ - z) < R + h at h1
    change ¬ N (ζ - z) < R at h1'
    change |N (ζ - z) - R| < 2 * h
    rw [abs_lt]
    constructor <;> linarith
  · rintro ζ ⟨h1, h1'⟩
    change N (ζ - z) < R at h1
    change ¬ N (ζ - z) < R - h at h1'
    change |N (ζ - z) - R| < 2 * h
    rw [abs_lt]
    constructor <;> linarith

/-- **Annular decay for gauge balls** (quantitative Lemma 11 / Remark 4): for `0 ≤ h ≤ R`, the
gauge annuli of width `h` at the outer and inner side of `B_N(z, R)` carry at most
`A (h/R)^γ μ(B_N(z, R))`. -/
theorem annular_decay_gauge (Cd : ℝ≥0) (c : ℝ) :
    ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ N : ℂ → ℝ, IsComparableGauge N c → ∀ (z : ℂ) (R h : ℝ), 0 < R → 0 ≤ h → h ≤ R →
        μ (gaugeBall N z (R + h) \ gaugeBall N z R) ≤
            ENNReal.ofReal (A * (h / R) ^ γ) * μ (gaugeBall N z R) ∧
          μ (gaugeBall N z R \ gaugeBall N z (R - h)) ≤
            ENNReal.ofReal (A * (h / R) ^ γ) * μ (gaugeBall N z R) := by
  obtain ⟨K, hK⟩ := lemma12_gauge Cd c
  obtain ⟨A₂, γ, hA₂, hγ, hdec⟩ := interval_decay K
  obtain ⟨k₂, hk₂⟩ := pow_unbounded_of_one_lt (2 * (max c 1) ^ 2) (by norm_num : (1 : ℝ) < 2)
  refine ⟨(A₂ + (Cd : ℝ) ^ k₂ + 1) * 2 ^ γ, γ, by positivity, hγ, ?_⟩
  intro μ hμ N hN z R h hR hh hhR
  have hc : 1 ≤ c := hN.one_le
  have hc0 : 0 < c := hN.pos_const
  rw [max_eq_left hc] at hk₂
  rcases hh.eq_or_lt with rfl | hh
  · simp
  have hfin : ∀ x t : ℝ, gaugeProj μ N z (ball x t) < ∞ := fun x t ↦
    annular_decay_gauge_proj_lt_top hμ hN z x t
  have hd : ∀ x r : ℝ, 0 ≤ x → 0 < r →
      gaugeProj μ N z (ball x (2 * r)) ≤ K * gaugeProj μ N z (ball x r) :=
    fun x r hx hr ↦ hK μ hμ N hN z x r hx hr
  have hIoo : gaugeProj μ N z (Ioo 0 R) ≤ μ (gaugeBall N z R) := by
    rw [gaugeProj_apply hN μ z measurableSet_Ioo]
    exact measure_mono fun ζ hζ ↦ hζ.2
  have hpow : (2 * h / R) ^ γ = 2 ^ γ * (h / R) ^ γ := by
    rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
  by_cases h2 : 2 * h ≤ R
  · -- both annuli lie in `{|N(ζ - z) - R| < 2h}`
    have hmain : μ {ζ | |N (ζ - z) - R| < 2 * h} ≤
        ENNReal.ofReal ((A₂ + (Cd : ℝ) ^ k₂ + 1) * 2 ^ γ * (h / R) ^ γ) *
          μ (gaugeBall N z R) := by
      rw [← gaugeProj_ball hN]
      calc gaugeProj μ N z (ball R (2 * h))
          ≤ ENNReal.ofReal (A₂ * (2 * h / R) ^ γ) * gaugeProj μ N z (Ioo 0 R) :=
            hdec _ hfin hd R (2 * h) hR (by positivity) h2
        _ ≤ ENNReal.ofReal ((A₂ + (Cd : ℝ) ^ k₂ + 1) * 2 ^ γ * (h / R) ^ γ) *
              μ (gaugeBall N z R) := by
            gcongr ?_ * ?_
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hpow]
            have : A₂ ≤ A₂ + (Cd : ℝ) ^ k₂ + 1 := by
              have : (0 : ℝ) ≤ (Cd : ℝ) ^ k₂ := by positivity
              linarith
            calc A₂ * (2 ^ γ * (h / R) ^ γ) ≤ (A₂ + (Cd : ℝ) ^ k₂ + 1) * (2 ^ γ * (h / R) ^ γ) := by
                  gcongr
              _ = (A₂ + (Cd : ℝ) ^ k₂ + 1) * 2 ^ γ * (h / R) ^ γ := by ring
    obtain ⟨hs1, hs2⟩ := annular_decay_gauge_subset N z R hh
    exact ⟨(measure_mono hs1).trans hmain, (measure_mono hs2).trans hmain⟩
  · push Not at h2
    have hge : 1 ≤ 2 ^ γ * (h / R) ^ γ := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      refine Real.one_le_rpow ?_ hγ.le
      rw [mul_div_assoc', le_div_iff₀ hR]
      linarith
    have hCd : (0 : ℝ) ≤ (Cd : ℝ) ^ k₂ := by positivity
    have hA' : (Cd : ℝ) ^ k₂ ≤ (A₂ + (Cd : ℝ) ^ k₂ + 1) * 2 ^ γ * (h / R) ^ γ := by
      rw [mul_assoc]
      nlinarith
    have hA1 : 1 ≤ (A₂ + (Cd : ℝ) ^ k₂ + 1) * 2 ^ γ * (h / R) ^ γ := by
      rw [mul_assoc]
      nlinarith
    constructor
    · have hsub : gaugeBall N z (R + h) \ gaugeBall N z R ⊆ ball z (2 ^ k₂ * (R / c)) := by
        intro ζ hζ
        have h1 := hN.gaugeBall_subset_ball z (R + h) hζ.1
        refine ball_subset_ball ?_ h1
        rw [mul_div_assoc', le_div_iff₀ hc0]
        have : 2 * c ^ 2 * R ≤ 2 ^ k₂ * R := mul_le_mul_of_nonneg_right hk₂.le hR.le
        nlinarith
      calc μ (gaugeBall N z (R + h) \ gaugeBall N z R) ≤ μ (ball z (2 ^ k₂ * (R / c))) :=
            measure_mono hsub
        _ ≤ (Cd : ℝ≥0∞) ^ k₂ * μ (ball z (R / c)) := hμ.measure_ball_two_pow_le z _ k₂
        _ ≤ ENNReal.ofReal ((Cd : ℝ) ^ k₂) * μ (gaugeBall N z R) := by
            rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal]
            gcongr
            exact hN.ball_subset_gaugeBall z R
        _ ≤ _ := by gcongr
    · calc μ (gaugeBall N z R \ gaugeBall N z (R - h)) ≤ μ (gaugeBall N z R) :=
            measure_mono sdiff_subset
        _ = ENNReal.ofReal 1 * μ (gaugeBall N z R) := by rw [ENNReal.ofReal_one, one_mul]
        _ ≤ _ := by gcongr

/-- **Annular decay for discs** (quantitative Lemma 11):
`μ(D(z, R + h) \ D(z, R)) ≤ A (h/R)^γ μ(D(z, R))` and
`μ(D(z, R) \ D(z, R - h)) ≤ A (h/R)^γ μ(D(z, R))` for `0 ≤ h ≤ R`. -/
theorem annular_decay (Cd : ℝ≥0) :
    ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z : ℂ) (R h : ℝ), 0 < R → 0 ≤ h → h ≤ R →
        μ (ball z (R + h) \ ball z R) ≤ ENNReal.ofReal (A * (h / R) ^ γ) * μ (ball z R) ∧
          μ (ball z R \ ball z (R - h)) ≤ ENNReal.ofReal (A * (h / R) ^ γ) * μ (ball z R) := by
  obtain ⟨A, γ, hA, hγ, H⟩ := annular_decay_gauge Cd 1
  refine ⟨A, γ, hA, hγ, fun μ hμ z R h hR hh hhR ↦ ?_⟩
  simpa only [gaugeBall_norm] using H μ hμ _ isComparableGauge_norm z R h hR hh hhR

/-! ## Lemma 11 and Remark 4 (limit form) -/

/-- `μ(s) ≤ μ(t) + μ(s \ t)`. -/
private theorem measure_le_add_sdiff (μ : Measure ℂ) (s t : Set ℂ) : μ s ≤ μ t + μ (s \ t) :=
  calc μ s ≤ μ (t ∪ s \ t) := measure_mono fun x hx ↦ by
        by_cases hxt : x ∈ t
        · exact Or.inl hxt
        · exact Or.inr ⟨hx, hxt⟩
    _ ≤ μ t + μ (s \ t) := measure_union_le _ _

theorem gaugeBall_mono {N : ℂ → ℝ} (z : ℂ) {t t' : ℝ} (h : t ≤ t') :
    gaugeBall N z t ⊆ gaugeBall N z t' :=
  fun _ hw ↦ lt_of_lt_of_le hw h

/-- **Lemma 11 for gauge balls, at every scale** (the common core of `lemma11`, `lemma11_ratio`
and `remark4`): for `η > 0` there is `θ > 0`, depending only on `Cd`, `c` and `η`, with
`μ(B_N(z, R + h)) ≤ (1 + η) μ(B_N(z, R))` and `μ(B_N(z, R)) ≤ (1 + η) μ(B_N(z, R - h))` whenever
`|h| ≤ θ R` (either sign of `h`). -/
theorem gauge_ratio (Cd : ℝ≥0) (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ N : ℂ → ℝ,
      IsComparableGauge N c → ∀ (z : ℂ) (R h : ℝ), 0 < R → |h| ≤ θ * R →
        μ (gaugeBall N z (R + h)) ≤ ENNReal.ofReal (1 + η) * μ (gaugeBall N z R) ∧
          μ (gaugeBall N z R) ≤ ENNReal.ofReal (1 + η) * μ (gaugeBall N z (R - h)) := by
  obtain ⟨A, γ, hA, hγ, H⟩ := annular_decay_gauge Cd c
  set κ := η / (1 + η) with hκdef
  have hκ : 0 < κ := by positivity
  have hκη : (1 + η) * κ = η := by rw [hκdef]; field_simp
  have hκ1 : κ ≤ η := div_le_self hη.le (by linarith)
  set θ := min 1 ((κ / A) ^ γ⁻¹)
  have hθ : 0 < θ := lt_min one_pos (Real.rpow_pos_of_pos (div_pos hκ hA) _)
  refine ⟨θ, hθ, fun μ hμ N hN z R h hR hh ↦ ?_⟩
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθγ : A * θ ^ γ ≤ κ := by
    have h1 : θ ^ γ ≤ ((κ / A) ^ γ⁻¹) ^ γ := Real.rpow_le_rpow hθ.le (min_le_right _ _) hγ.le
    rw [← Real.rpow_mul (div_pos hκ hA).le, inv_mul_cancel₀ hγ.ne', Real.rpow_one,
      le_div_iff₀ hA] at h1
    linarith
  have ha0 : 0 ≤ |h| := abs_nonneg h
  have haR : |h| ≤ R := hh.trans (by nlinarith)
  have hdec := H μ hμ N hN z R |h| hR ha0 haR
  have hratio : A * (|h| / R) ^ γ ≤ κ := by
    have h1 : (|h| / R) ^ γ ≤ θ ^ γ :=
      Real.rpow_le_rpow (by positivity) (by rw [div_le_iff₀ hR]; linarith) hγ.le
    nlinarith
  have hfinB : μ (gaugeBall N z R) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono (hN.gaugeBall_subset_ball z R))
      (hμ.measure_ball_lt_top z _)).ne
  have h1η : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + η) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  constructor
  · rcases le_or_gt h 0 with hneg | hpos
    · calc μ (gaugeBall N z (R + h)) ≤ μ (gaugeBall N z R) :=
            measure_mono (gaugeBall_mono z (by linarith))
        _ ≤ _ := le_mul_of_one_le_left zero_le h1η
    · rw [abs_of_pos hpos] at hdec hratio
      calc μ (gaugeBall N z (R + h))
          ≤ μ (gaugeBall N z R) + μ (gaugeBall N z (R + h) \ gaugeBall N z R) :=
            measure_le_add_sdiff _ _ _
        _ ≤ μ (gaugeBall N z R) + ENNReal.ofReal (A * (h / R) ^ γ) * μ (gaugeBall N z R) := by
            gcongr
            exact hdec.1
        _ = ENNReal.ofReal (1 + A * (h / R) ^ γ) * μ (gaugeBall N z R) := by
            rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul,
              one_mul]
        _ ≤ ENNReal.ofReal (1 + η) * μ (gaugeBall N z R) := by
            gcongr
            linarith
  · rcases le_or_gt h 0 with hneg | hpos
    · calc μ (gaugeBall N z R) ≤ μ (gaugeBall N z (R - h)) :=
            measure_mono (gaugeBall_mono z (by linarith))
        _ ≤ _ := le_mul_of_one_le_left zero_le h1η
    · rw [abs_of_pos hpos] at hdec hratio
      have h2 : μ (gaugeBall N z R) ≤ μ (gaugeBall N z (R - h)) +
          ENNReal.ofReal (A * (h / R) ^ γ) * μ (gaugeBall N z R) :=
        (measure_le_add_sdiff _ _ _).trans (by gcongr; exact hdec.2)
      have hfinB' : μ (gaugeBall N z (R - h)) ≠ ∞ :=
        ne_top_of_le_ne_top hfinB (measure_mono (gaugeBall_mono z (by linarith)))
      have h3 : (μ (gaugeBall N z R)).toReal ≤ (μ (gaugeBall N z (R - h))).toReal +
          A * (h / R) ^ γ * (μ (gaugeBall N z R)).toReal := by
        have := ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨hfinB', ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinB⟩) h2
        rwa [ENNReal.toReal_add hfinB' (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinB),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
      have h4 : (μ (gaugeBall N z R)).toReal ≤ (1 + η) * (μ (gaugeBall N z (R - h))).toReal := by
        have ha : 0 ≤ (μ (gaugeBall N z R)).toReal := ENNReal.toReal_nonneg
        have h5 : A * (h / R) ^ γ * (μ (gaugeBall N z R)).toReal ≤
            κ * (μ (gaugeBall N z R)).toReal := mul_le_mul_of_nonneg_right hratio ha
        have h6 : (μ (gaugeBall N z R)).toReal ≤
            (μ (gaugeBall N z (R - h))).toReal + κ * (μ (gaugeBall N z R)).toReal := by linarith
        have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : (0 : ℝ) ≤ 1 + η)
        have h8 : (1 + η) * ((μ (gaugeBall N z (R - h))).toReal +
            κ * (μ (gaugeBall N z R)).toReal) = (1 + η) * (μ (gaugeBall N z (R - h))).toReal +
              η * (μ (gaugeBall N z R)).toReal := by
          rw [mul_add, ← mul_assoc, hκη]
        linarith
      calc μ (gaugeBall N z R) = ENNReal.ofReal (μ (gaugeBall N z R)).toReal :=
            (ENNReal.ofReal_toReal hfinB).symm
        _ ≤ ENNReal.ofReal ((1 + η) * (μ (gaugeBall N z (R - h))).toReal) :=
            ENNReal.ofReal_le_ofReal h4
        _ = ENNReal.ofReal (1 + η) * μ (gaugeBall N z (R - h)) := by
            rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal hfinB']

/-- From `ε(r)/r → 0`: there is `R₀ ≥ 1` with `|ε(r)| ≤ θ r` for `r ≥ R₀`. -/
theorem exists_abs_le_of_tendsto {ε : ℝ → ℝ} (hε : Tendsto (fun r ↦ ε r / r) atTop (𝓝 0))
    {θ : ℝ} (hθ : 0 < θ) : ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r → |ε r| ≤ θ * r := by
  have hev : ∀ᶠ r in atTop, |ε r / r| < θ := by
    have := (Metric.tendsto_nhds.1 hε) θ hθ
    simpa only [Real.dist_eq, sub_zero] using this
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max R₁ 1, le_max_right _ _, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hr)
  have := hR₁ r ((le_max_left _ _).trans hr)
  rw [abs_div, abs_of_pos hr0, div_lt_iff₀ hr0] at this
  exact this.le

/-- **Lemma 11** (p. 874): if `ε(r)/r → 0` then `μ(D^{r ± ε(r)}(z))/μ(D^r(z)) → 1` uniformly in
`z` (and in `μ` with doubling constant `Cd`).  Stated as: for every `η > 0` there is `R₀` with
`μ(D^{r+ε(r)}(z)) ≤ (1 + η) μ(D^r(z))` and `μ(D^r(z)) ≤ (1 + η) μ(D^{r-ε(r)}(z))` for `r ≥ R₀`.
(The sign of `ε` plays no role.) -/
theorem lemma11 (Cd : ℝ≥0) (ε : ℝ → ℝ) (hε : Tendsto (fun r ↦ ε r / r) atTop (𝓝 0)) (η : ℝ)
    (hη : 0 < η) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (r : ℝ), R₀ ≤ r →
      μ (rhoBall μ z (r + ε r)) ≤ ENNReal.ofReal (1 + η) * μ (rhoBall μ z r) ∧
        μ (rhoBall μ z r) ≤ ENNReal.ofReal (1 + η) * μ (rhoBall μ z (r - ε r)) := by
  obtain ⟨θ, hθ, H⟩ := gauge_ratio Cd 1 hη
  obtain ⟨R₀, hR₀, hεR⟩ := exists_abs_le_of_tendsto hε hθ
  refine ⟨R₀, by linarith, fun μ hμ z r hr ↦ ?_⟩
  have hρ := hμ.massRadius_pos z
  have hεr : |ε r * massRadius μ z| ≤ θ * (r * massRadius μ z) := by
    rw [abs_mul, abs_of_pos hρ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hεR r hr) hρ.le
  have := H μ hμ _ isComparableGauge_norm z (r * massRadius μ z) (ε r * massRadius μ z)
    (by have : 0 < r := by linarith
        positivity) hεr
  simp only [gaugeBall_norm] at this
  rw [rhoBall, rhoBall, rhoBall, add_mul, sub_mul]
  exact this

/-- **Lemma 11, quantitative form** (what the proof gives, at every scale):
`μ(D^{r+t}(z)) ≤ (1 + A (t/r)^γ) μ(D^r(z))` for `0 ≤ t ≤ r`, with `A, γ` depending only on `Cd`.
(Used for densities of weak limits, M12.) -/
theorem lemma11_quant (Cd : ℝ≥0) :
    ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (r t : ℝ),
      0 < r → 0 ≤ t → t ≤ r →
        μ (rhoBall μ z (r + t)) ≤ ENNReal.ofReal (1 + A * (t / r) ^ γ) * μ (rhoBall μ z r) := by
  obtain ⟨A, γ, hA, hγ, H⟩ := annular_decay Cd
  refine ⟨A, γ, hA, hγ, fun μ hμ z r t hr ht htr ↦ ?_⟩
  have hρ := hμ.massRadius_pos z
  have hdec := (H μ hμ z (r * massRadius μ z) (t * massRadius μ z) (by positivity)
    (by positivity) (mul_le_mul_of_nonneg_right htr hρ.le)).1
  rw [mul_div_mul_right _ _ hρ.ne'] at hdec
  rw [rhoBall, rhoBall, add_mul]
  calc μ (ball z (r * massRadius μ z + t * massRadius μ z))
      ≤ μ (ball z (r * massRadius μ z)) +
          μ (ball z (r * massRadius μ z + t * massRadius μ z) \ ball z (r * massRadius μ z)) :=
        measure_le_add_sdiff _ _ _
    _ ≤ μ (ball z (r * massRadius μ z)) +
          ENNReal.ofReal (A * (t / r) ^ γ) * μ (ball z (r * massRadius μ z)) := by
        gcongr
    _ = ENNReal.ofReal (1 + A * (t / r) ^ γ) * μ (ball z (r * massRadius μ z)) := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]

/-- **Lemma 11, scale-invariant ratio form**: for every `η > 0` there is `θ > 0`, depending only
on `Cd` and `η`, with `μ(D^s(z)) ≤ (1 + η) μ(D^r(z))` whenever `0 < r` and `s ≤ (1 + θ) r`.
(Used for densities in M14, Lemma 37, and M16, Theorem 39.) -/
theorem lemma11_ratio (Cd : ℝ≥0) :
    ∀ η : ℝ, 0 < η → ∃ θ : ℝ, 0 < θ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z : ℂ) (r s : ℝ), 0 < r → s ≤ (1 + θ) * r →
        μ (rhoBall μ z s) ≤ ENNReal.ofReal (1 + η) * μ (rhoBall μ z r) := by
  intro η hη
  obtain ⟨θ, hθ, H⟩ := gauge_ratio Cd 1 hη
  refine ⟨θ, hθ, fun μ hμ z r s hr hs ↦ ?_⟩
  have hρ := hμ.massRadius_pos z
  have h1η : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + η) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rcases le_or_gt s r with hsr | hsr
  · calc μ (rhoBall μ z s) ≤ μ (rhoBall μ z r) :=
          measure_mono (ball_subset_ball (mul_le_mul_of_nonneg_right hsr hρ.le))
      _ ≤ _ := le_mul_of_one_le_left zero_le h1η
  · have hh : |(s - r) * massRadius μ z| ≤ θ * (r * massRadius μ z) := by
      rw [abs_mul, abs_of_pos hρ, abs_of_pos (by linarith), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hρ.le
    have := (H μ hμ _ isComparableGauge_norm z (r * massRadius μ z) ((s - r) * massRadius μ z)
      (by positivity) hh).1
    simp only [gaugeBall_norm] at this
    rw [rhoBall, rhoBall]
    rwa [← add_mul, add_sub_cancel] at this

/-- **Remark 4** (p. 875), with the second limit corrected to `r - ε(r)` (NOTEBOOK, B26): the
analogue of Lemma 11 for the (half-open) quasi-squares `R^r_α(z)`, uniformly in `z`, in `μ` and
in the ratio `α ∈ [L⁻¹, L]`. -/
theorem remark4 (Cd : ℝ≥0) (L : ℝ) (hL : 1 ≤ L) (ε : ℝ → ℝ)
    (hε : Tendsto (fun r ↦ ε r / r) atTop (𝓝 0)) (η : ℝ) (hη : 0 < η) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (α r : ℝ),
      L⁻¹ ≤ α → α ≤ L → R₀ ≤ r →
        μ (rhoRect μ z α (r + ε r)) ≤ ENNReal.ofReal (1 + η) * μ (rhoRect μ z α r) ∧
          μ (rhoRect μ z α r) ≤ ENNReal.ofReal (1 + η) * μ (rhoRect μ z α (r - ε r)) := by
  obtain ⟨θ, hθ, H⟩ := gauge_ratio Cd (2 * L) hη
  obtain ⟨R₀, hR₀, hεR⟩ := exists_abs_le_of_tendsto hε hθ
  refine ⟨R₀, by linarith, fun μ hμ z α r hα₁ hα₂ hr ↦ ?_⟩
  have hα : 0 < α := lt_of_lt_of_le (inv_pos.2 (by linarith)) hα₁
  have hρ := hμ.massRadius_pos z
  have hεr : |ε r * massRadius μ z| ≤ θ * (r * massRadius μ z) := by
    rw [abs_mul, abs_of_pos hρ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hεR r hr) hρ.le
  have := H μ hμ (rectGauge α) (isComparableGauge_rectGauge hL hα₁ hα₂) z (r * massRadius μ z)
    (ε r * massRadius μ z) (by have : 0 < r := by linarith
                               positivity) hεr
  simp only [measure_rhoRect_eq_open hμ z hα, rhoRectOpen]
  rw [add_mul, sub_mul]
  exact this

end MMO
