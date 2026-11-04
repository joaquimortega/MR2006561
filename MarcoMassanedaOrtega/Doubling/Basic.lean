import MarcoMassanedaOrtega.Basic
import MarcoMassanedaOrtega.Bridge

/-!
# M02 — Doubling measures (paper, §2.1, pp. 868–869): core API

Pre-agreed interface used by all later modules (blueprint `M00_Defs.md` §4, `M02_Doubling.md`).
Every quantitative statement is *uniform*: its constants depend only on the doubling constant
`Cd` (and on the explicit parameters).

The qualitative facts (null circles and lines, continuity of `r ↦ μ(D(z,r))`, `μ(D(z,ρ(z))) = 1`)
are obtained from the vendored local theory `OC.IsLocDoublingM` (global doubling implies local
doubling, `OC.IsDoubling.isLocallyDoubling`); the quantitative ones (Lemma 1 at all scales,
reverse doubling, Lemma 2, Corollary 3) are proved directly, with scale-invariant constants.
The first section collects facts about `ρ` and about doubling that hold for an arbitrary measure.
See `blueprint/M02_Doubling.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## `ρ` and doubling for arbitrary measures

These facts need no doubling (or hold for every scaling factor).  They are the canonical versions
of statements that downstream scaffolds currently declare themselves (`Local.lean`,
`Transfer.lean`, `Peak.lean`).  To avoid a clash of names while those copies exist, they live
in the **temporary namespace `MMO.Canonical`**; the reconciliation pass deletes the downstream
copies and this namespace (blueprint `M02_Doubling.md` §6). -/

namespace Canonical

/-- `ρ ≥ 0` for every measure (`massRadius` is an infimum of positive radii, `sInf ∅ = 0`). -/
theorem massRadius_nonneg (μ : Measure ℂ) (z : ℂ) : 0 ≤ massRadius μ z := sorry

/-- `ρ` is 1-Lipschitz for **every** measure (no doubling needed): if `μ(D(w, r)) ≥ 1` then
`μ(D(z, r + |z - w|)) ≥ 1`; if no disc around `w` has mass `≥ 1`, neither has any disc around `z`,
and both radii are `0`. -/
theorem massRadius_le_add_dist (μ : Measure ℂ) (z w : ℂ) :
    massRadius μ z ≤ massRadius μ w + dist z w := sorry

/-- `ρ` is continuous for every measure (so `sigmaMeasure μ` has a measurable density). -/
theorem continuous_massRadius_any (μ : Measure ℂ) : Continuous (massRadius μ) := sorry

/-- A larger measure has a smaller mass radius (at a point where some disc has `μ`-mass `≥ 1`;
otherwise `ρ_μ(z) = sInf ∅ = 0`). -/
theorem massRadius_antitone_measure {μ ν : Measure ℂ} (h : μ ≤ ν) {z : ℂ}
    (hz : ∃ r : ℝ, 0 < r ∧ 1 ≤ μ (ball z r)) : massRadius ν z ≤ massRadius μ z := sorry

/-- Scaling the measure: `IsDoublingWith (c • μ) Cd` for every `c : ℝ≥0∞`. -/
theorem isDoublingWith_smul {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingWith μ Cd) (c : ℝ≥0∞) :
    IsDoublingWith (c • μ) Cd := sorry

/-- `cφ` is a doubling weight with Laplacian `cμ`, for `c > 0` (the weights `εφ`, `(1 ± ε)φ`). -/
theorem IsDoublingWeight.const_mul {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {c : ℝ} (hc : 0 < c) : IsDoublingWeight (fun z ↦ c * φ z) (ENNReal.ofReal c • μ) := sorry

end Canonical

/-! ## Qualitative facts -/

theorem IsDoublingWeight.isDoublingMeasure {φ : ℂ → ℝ} {μ : Measure ℂ} {Cd : ℝ≥0}
    (hφ : IsDoublingWeight φ μ) (hd : IsDoublingWith μ Cd) : IsDoublingMeasure μ Cd := sorry

theorem IsDoublingWeight.exists_isDoublingMeasure {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) : ∃ Cd : ℝ≥0, IsDoublingMeasure μ Cd := sorry

namespace IsDoublingMeasure

variable {μ : Measure ℂ} {Cd : ℝ≥0}

/-- A doubling measure with constant `Cd` is doubling with every larger constant. -/
theorem mono {Cd' : ℝ≥0} (h : IsDoublingMeasure μ Cd) (hC : Cd ≤ Cd') :
    IsDoublingMeasure μ Cd' := sorry

/-- Iterated doubling: `μ(D(z, 2^k r)) ≤ Cd^k μ(D(z, r))` (every `r`; both sides vanish if
`r ≤ 0`). -/
theorem measure_ball_two_pow_le (h : IsDoublingMeasure μ Cd) (z : ℂ) (r : ℝ) (k : ℕ) :
    μ (ball z (2 ^ k * r)) ≤ (Cd : ℝ≥0∞) ^ k * μ (ball z r) := sorry

theorem measure_ball_pos (h : IsDoublingMeasure μ Cd) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    0 < μ (ball z r) := sorry

theorem one_le_const (h : IsDoublingMeasure μ Cd) : 1 ≤ Cd := sorry

theorem measure_closedBall_lt_top (h : IsDoublingMeasure μ Cd) (z : ℂ) (r : ℝ) :
    μ (closedBall z r) < ∞ := sorry

theorem isLocallyFiniteMeasure (h : IsDoublingMeasure μ Cd) : IsLocallyFiniteMeasure μ := sorry

theorem sigmaFinite (h : IsDoublingMeasure μ Cd) : SigmaFinite μ := sorry

/-- **Reverse doubling** at every scale: `(1 + Cd⁻³) μ(D(z, t)) ≤ μ(D(z, 2t))`
(for `t ≤ 0` both sides vanish). -/
theorem reverse_doubling (h : IsDoublingMeasure μ Cd) (z : ℂ) (t : ℝ) :
    (1 + ((Cd : ℝ≥0∞) ^ 3)⁻¹) * μ (ball z t) ≤ μ (ball z (2 * t)) := sorry

/-- Iterated reverse doubling: `(1 + Cd⁻³)^k μ(D(z, t)) ≤ μ(D(z, 2^k t))`. -/
theorem reverse_doubling_pow (h : IsDoublingMeasure μ Cd) (z : ℂ) (t : ℝ) (k : ℕ) :
    (1 + ((Cd : ℝ≥0∞) ^ 3)⁻¹) ^ k * μ (ball z t) ≤ μ (ball z (2 ^ k * t)) := sorry

/-- Circles are null (paper, p. 862: "doubling measures have no mass on circles"). -/
theorem measure_sphere (h : IsDoublingMeasure μ Cd) (z : ℂ) (r : ℝ) : μ (sphere z r) = 0 := sorry

/-- Vertical lines are null (needed for the partition into rectangles, M05). -/
theorem measure_re_eq (h : IsDoublingMeasure μ Cd) (x : ℝ) : μ {w : ℂ | w.re = x} = 0 := sorry

/-- Horizontal lines are null. -/
theorem measure_im_eq (h : IsDoublingMeasure μ Cd) (y : ℝ) : μ {w : ℂ | w.im = y} = 0 := sorry

theorem measure_singleton (h : IsDoublingMeasure μ Cd) (z : ℂ) : μ {z} = 0 := sorry

/-- Closed and open discs have the same mass. -/
theorem measure_closedBall_eq (h : IsDoublingMeasure μ Cd) (z : ℂ) (r : ℝ) :
    μ (closedBall z r) = μ (ball z r) := sorry

/-- `r ↦ μ(D(z, r))` is continuous (as an `ℝ≥0∞`-valued function on all of `ℝ`). -/
theorem continuous_measure_ball (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    Continuous fun r : ℝ ↦ μ (ball z r) := sorry

/-- `r ↦ μ(D(z, r))` is continuous on `(0, ∞)`. -/
theorem continuousOn_measure_ball (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    ContinuousOn (fun r : ℝ ↦ (μ (ball z r)).toReal) (Ioi 0) := sorry

/-- `r ↦ μ(D(z, r))` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_measure_ball (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    StrictMonoOn (fun r : ℝ ↦ μ (ball z r)) (Ioi 0) := sorry

/-- `μ(ℂ) = ∞`; more precisely `μ(D(z, r)) → ∞` as `r → ∞`. -/
theorem tendsto_measure_ball_atTop (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    Tendsto (fun r : ℝ ↦ μ (ball z r)) atTop (𝓝 ∞) := sorry

theorem massRadius_pos (h : IsDoublingMeasure μ Cd) (z : ℂ) : 0 < massRadius μ z := sorry

/-- `μ(D(z, ρ(z))) = 1` (paper, p. 862). -/
theorem measure_ball_massRadius (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    μ (ball z (massRadius μ z)) = 1 := sorry

theorem measure_closedBall_massRadius (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    μ (closedBall z (massRadius μ z)) = 1 := sorry

/-- `μ(D^1(z)) = 1`. -/
theorem measure_rhoBall_one (h : IsDoublingMeasure μ Cd) (z : ℂ) : μ (rhoBall μ z 1) = 1 := sorry

/-- `μ(D(z, r)) < 1 ↔ r < ρ(z)`.  (For `r ≤ 0` both sides hold.  The pre-agreed version had a
superfluous hypothesis `0 < r`, removed because it would be an unused variable.) -/
theorem measure_ball_lt_one_iff (h : IsDoublingMeasure μ Cd) (z : ℂ) {r : ℝ} :
    μ (ball z r) < 1 ↔ r < massRadius μ z := sorry

/-- `1 ≤ μ(D(z, r)) ↔ ρ(z) ≤ r` (the contrapositive form of `measure_ball_lt_one_iff`). -/
theorem one_le_measure_ball_iff (h : IsDoublingMeasure μ Cd) (z : ℂ) {r : ℝ} :
    1 ≤ μ (ball z r) ↔ massRadius μ z ≤ r := sorry

/-- **(6), p. 869**: `ρ` is 1-Lipschitz, `|ρ(z) - ρ(ζ)| ≤ |z - ζ|`. -/
theorem lipschitzWith_massRadius (h : IsDoublingMeasure μ Cd) : LipschitzWith 1 (massRadius μ) :=
  sorry

theorem continuous_massRadius (h : IsDoublingMeasure μ Cd) : Continuous (massRadius μ) := sorry

/-- Scaling the measure: `c μ` is doubling with the same constant. -/
theorem smul (h : IsDoublingMeasure μ Cd) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) :
    IsDoublingMeasure (c • μ) Cd := sorry

end IsDoublingMeasure

/-! ## Lemma 1 and its consequences (uniform constants) -/

/-- **Upper doubling bound**: for discs `D(z, r) ⊆ D(z', R)`-like configurations,
`μ(D(z', R)) ≤ A (R/r)^s μ(D(z, r))` whenever `r ≤ R` and `|z - z'| ≤ R`. -/
theorem measure_ball_le_rpow (Cd : ℝ≥0) :
    ∃ A s : ℝ, 1 ≤ A ∧ 0 < s ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z z' : ℂ) (r R : ℝ), 0 < r → r ≤ R → dist z z' ≤ R →
        μ (ball z' R) ≤ ENNReal.ofReal (A * (R / r) ^ s) * μ (ball z r) := sorry

/-- **Reverse doubling bound**: `(R/r)^δ μ(D(z, r)) ≤ A μ(D(z', R))` whenever
`D(z, r) ⊆ D(z', R)`. -/
theorem rpow_le_measure_ball (Cd : ℝ≥0) :
    ∃ A δ : ℝ, 1 ≤ A ∧ 0 < δ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z z' : ℂ) (r R : ℝ), 0 < r → ball z r ⊆ ball z' R →
        ENNReal.ofReal ((R / r) ^ δ) * μ (ball z r) ≤ ENNReal.ofReal A * μ (ball z' R) := sorry

/-- **Lemma 1** (paper, p. 868; [Chr91, Lemma 2.1]) in the printed form: there is `γ > 0` such that
for discs `D = D(z, r)`, `D' = D(z', r')` with `r ≥ r'` and `D ∩ D' ≠ ∅`,
`(μ(D)/μ(D'))^γ ≲ r/r' ≲ (μ(D)/μ(D'))^{1/γ}`. -/
theorem lemma1 (Cd : ℝ≥0) :
    ∃ γ A : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 1 ≤ A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z z' : ℂ) (r r' : ℝ), 0 < r' → r' ≤ r → (ball z r ∩ ball z' r').Nonempty →
        ((μ (ball z r)).toReal / (μ (ball z' r')).toReal) ^ γ ≤ A * (r / r') ∧
          r / r' ≤ A * ((μ (ball z r)).toReal / (μ (ball z' r')).toReal) ^ (1 / γ) := sorry

/-- **Remark 1, (4)** (p. 868): `r^γ ≲ μ(D^r(z)) ≲ r^{1/γ}` for `r ≥ 1`, and
`r^{1/γ} ≲ μ(D^r(z)) ≲ r^γ` for `0 < r ≤ 1`, uniformly in `z`. -/
theorem measure_rhoBall_bounds (Cd : ℝ≥0) :
    ∃ γ A : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z : ℂ) (r : ℝ), 0 < r →
        ENNReal.ofReal (A⁻¹ * min (r ^ γ) (r ^ (1 / γ))) ≤ μ (rhoBall μ z r) ∧
          μ (rhoBall μ z r) ≤ ENNReal.ofReal (A * max (r ^ γ) (r ^ (1 / γ))) := sorry

/-- **Lemma 2** (p. 869; [Chr91, p. 205]): if `ζ ∉ D(z)` then
`ρ(z)/ρ(ζ) ≲ (|z - ζ|/ρ(ζ))^{1-δ}` for some `δ ∈ (0, 1)` depending only on `Cd`. -/
theorem lemma2 (Cd : ℝ≥0) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ < 1 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ z ζ : ℂ, massRadius μ z ≤ dist z ζ →
        massRadius μ z / massRadius μ ζ ≤ A * (dist z ζ / massRadius μ ζ) ^ (1 - δ) := sorry

/-- **Global comparison of `ρ`** (scale-invariant form of Remark 1, (5), p. 868, and of
Lemma 2): `ρ(ζ) ≤ A ρ(z) (1 + |z-ζ|/ρ(z))^{1-δ}` and `ρ(z) ≤ A ρ(ζ) (1 + |z-ζ|/ρ(z))^η`. -/
theorem massRadius_comparison (Cd : ℝ≥0) :
    ∃ A δ η : ℝ, 1 ≤ A ∧ 0 < δ ∧ δ < 1 ∧ 0 < η ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ z ζ : ℂ,
        massRadius μ ζ ≤ A * massRadius μ z * (1 + qdist μ z ζ) ^ (1 - δ) ∧
          massRadius μ z ≤ A * massRadius μ ζ * (1 + qdist μ z ζ) ^ η := sorry

/-- **Corollary 3** (p. 869): for every `r ≥ 1` there are `A, γ` with
`r^{-γ}/A ≤ ρ(z)/ρ(ζ) ≤ A r^γ` whenever `ζ ∈ D^r(z)`.  We state it with an explicit power of `r`
and constants depending only on `Cd` (one `γ` for all `r`). -/
theorem corollary3 (Cd : ℝ≥0) :
    ∃ A γ : ℝ, 1 ≤ A ∧ 0 < γ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z ζ : ℂ) (r : ℝ), 1 ≤ r → dist z ζ ≤ r * massRadius μ z →
        A⁻¹ * r ^ (-γ) ≤ massRadius μ z / massRadius μ ζ ∧
          massRadius μ z / massRadius μ ζ ≤ A * r ^ γ := sorry

/-- **Quasi-triangle inequality for `qdist`** (the substitute for the triangle inequality of
`d_φ`): `1 + |z-ζ|/ρ(z) ≤ A (1 + |z-w|/ρ(z)) (1 + |w-ζ|/ρ(w))`, with `A` depending only on `Cd`
(from `massRadius_comparison`: `ρ(w)/ρ(z) ≤ A (1 + |z-w|/ρ(z))`). -/
theorem qdist_triangle (Cd : ℝ≥0) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z w ζ : ℂ,
      1 + qdist μ z ζ ≤ A * (1 + qdist μ z w) * (1 + qdist μ w ζ) := sorry

/-- **Remark 1, (5)** (p. 868) as printed: `C₀⁻¹ |z|^{-η} ≤ ρ(z) ≤ C₀ |z|^β` for `|z| > 1`, with
`β < 1` (here the constants depend on `μ`, through `ρ(0)`). -/
theorem remark1_five {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd) :
    ∃ C₀ η β : ℝ, 0 < C₀ ∧ 0 < η ∧ 0 < β ∧ β < 1 ∧ ∀ z : ℂ, 1 < ‖z‖ →
      C₀⁻¹ * ‖z‖ ^ (-η) ≤ massRadius μ z ∧ massRadius μ z ≤ C₀ * ‖z‖ ^ β := sorry

/-- Scaling: for `c ≥ 1`, `ρ_{cμ} ≤ ρ_μ ≤ A(c) ρ_{cμ}`, and for `0 < c ≤ 1`,
`ρ_μ ≤ ρ_{cμ} ≤ A(c) ρ_μ` (the weights `(1 ± ε)φ`). -/
theorem massRadius_smul_comparison (Cd : ℝ≥0) (c : ℝ) (hc : 0 < c) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ,
      A⁻¹ * massRadius μ z ≤ massRadius (ENNReal.ofReal c • μ) z ∧
        massRadius (ENNReal.ofReal c • μ) z ≤ A * massRadius μ z := sorry

end MMO
