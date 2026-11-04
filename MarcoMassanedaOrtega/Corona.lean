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
        (-(α * r * massRadius μ z) ≤ (w - z).im ∧ (w - z).im < α * r * massRadius μ z) := sorry

theorem measurableSet_rhoRect (μ : Measure ℂ) (z : ℂ) (α r : ℝ) :
    MeasurableSet (rhoRect μ z α r) := sorry

/-- The open rectangle `Q^{rρ(z)}_α(z)`, the ball of radius `rρ(z)` of the gauge `rectGauge α`:
the proof device for Remark 4 (Lemma 12 and annular decay for gauges). -/
def rhoRectOpen (μ : Measure ℂ) (z : ℂ) (α r : ℝ) : Set ℂ :=
  gaugeBall (rectGauge α) z (r * massRadius μ z)

theorem mem_rhoRectOpen {μ : Measure ℂ} {z w : ℂ} {α r : ℝ} (hα : 0 < α) :
    w ∈ rhoRectOpen μ z α r ↔
      |(w - z).re| < r * massRadius μ z ∧ |(w - z).im| < α * (r * massRadius μ z) := sorry

/-- The half-open and the open quasi-squares have the same mass: they differ by parts of two
lines, which are null for a doubling measure. -/
theorem measure_rhoRect_eq_open {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    (z : ℂ) {α : ℝ} (hα : 0 < α) (r : ℝ) :
    μ (rhoRect μ z α r) = μ (rhoRectOpen μ z α r) := sorry

theorem isComparableGauge_norm : IsComparableGauge (fun w : ℂ ↦ ‖w‖) 1 := sorry

/-- The rectangle gauges with ratio `α ∈ [L⁻¹, L]` are comparable to the norm with the uniform
constant `2L`. -/
theorem isComparableGauge_rectGauge {L α : ℝ} (hL : 1 ≤ L) (hα₁ : L⁻¹ ≤ α) (hα₂ : α ≤ L) :
    IsComparableGauge (rectGauge α) (2 * L) := sorry

theorem gaugeBall_norm (z : ℂ) (t : ℝ) : gaugeBall (fun w : ℂ ↦ ‖w‖) z t = ball z t := sorry

/-! ## Lemma 9 -/

/-- `F_r(z, s) = {ζ : D^r(ζ) ⊆ D^s(z)}` (paper, p. 873). -/
def flowerF (μ : Measure ℂ) (r : ℝ) (z : ℂ) (s : ℝ) : Set ℂ :=
  {ζ | rhoBall μ ζ r ⊆ rhoBall μ z s}

/-- `G_r(z, s) = ⋃_{ζ ∈ D^s(z)} D^r(ζ)` (paper, p. 873). -/
def flowerG (μ : Measure ℂ) (r : ℝ) (z : ℂ) (s : ℝ) : Set ℂ :=
  ⋃ ζ ∈ rhoBall μ z s, rhoBall μ ζ r

/-- **Lemma 9** (p. 873), corrected: with `ε(s) = A r (1 + s)^{1-δ}` (so `ε(s)/s → 0`),
`G_r(z, s) ⊆ D^{s + ε(s)}(z)` and `D^{s - ε(s)}(z) ⊆ F_r(z, s)`, for all `z`, `r ≥ 0`, `s ≥ 0`.
(The printed `ε(s) = c r / s^{γ²}` makes (a) false already for Lebesgue measure; NOTEBOOK, B3.) -/
theorem lemma9 (Cd : ℝ≥0) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ < 1 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z : ℂ) (r s : ℝ), 0 ≤ r → 0 ≤ s →
        flowerG μ r z s ⊆ rhoBall μ z (s + A * r * (1 + s) ^ (1 - δ)) ∧
          rhoBall μ z (s - A * r * (1 + s) ^ (1 - δ)) ⊆ flowerF μ r z s := sorry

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
            {ζ | ball ζ (r * massRadius μ ζ) ⊆ gaugeBall N z (s * massRadius μ z)} := sorry

/-! ## Lemma 12: the projected measures are doubling -/

/-- The radial projection of Lemma 12, `ν_z(A) = μ({z + r e^{iθ} : r ∈ A})`, as a measure on
`ℝ` (carried by `[0, ∞)`). -/
def radialProj (μ : Measure ℂ) (z : ℂ) : Measure ℝ :=
  μ.map fun ζ ↦ ‖ζ - z‖

/-- The projection associated with a gauge `N` (Remark 4): `ν(A) = μ({ζ : N(ζ - z) ∈ A})`. -/
def gaugeProj (μ : Measure ℂ) (N : ℂ → ℝ) (z : ℂ) : Measure ℝ :=
  μ.map fun ζ ↦ N (ζ - z)

/-- **Lemma 12** (p. 874), with a corrected proof (NOTEBOOK, B18): `ν_z` is doubling at every
centre `x ≥ 0`, `ν_z(I^{2r}(x)) ≤ K ν_z(I^r(x))`, with `K` depending only on `Cd` (the proof
gives `K = Cd³`), uniformly in `z` and `μ`.  (For centres `x < 0` the inequality fails.) -/
theorem lemma12 (Cd : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (x r : ℝ), 0 ≤ x → 0 < r →
      radialProj μ z (ball x (2 * r)) ≤ K * radialProj μ z (ball x r) := sorry

/-- **Lemma 12 for a gauge** (the projection of Remark 4): the constant depends only on `Cd` and
the comparability constant `c`. -/
theorem lemma12_gauge (Cd : ℝ≥0) (c : ℝ) :
    ∃ K : ℝ≥0, ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ N : ℂ → ℝ, IsComparableGauge N c →
      ∀ (z : ℂ) (x r : ℝ), 0 ≤ x → 0 < r →
        gaugeProj μ N z (ball x (2 * r)) ≤ K * gaugeProj μ N z (ball x r) := sorry

/-! ## The one-dimensional decay lemma and annular decay (quantitative Lemma 11) -/

/-- **Decay of intervals for measures on `ℝ` doubling at centres `x ≥ 0`** (the "version of
Lemma 1 for doubling measures in `ℝ⁺`" used in the proof of Lemma 11):
`ν((R - h, R + h)) ≤ A (h/R)^γ ν((0, R))` for `0 < h ≤ R`, with `A, γ` depending only on the
doubling constant `K`. -/
theorem interval_decay (K : ℝ≥0) :
    ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ ∀ ν : Measure ℝ, (∀ x r : ℝ, ν (ball x r) < ∞) →
      (∀ x r : ℝ, 0 ≤ x → 0 < r → ν (ball x (2 * r)) ≤ K * ν (ball x r)) →
      ∀ R h : ℝ, 0 < R → 0 < h → h ≤ R →
        ν (ball R h) ≤ ENNReal.ofReal (A * (h / R) ^ γ) * ν (Ioo 0 R) := sorry

/-- **Annular decay for gauge balls** (quantitative Lemma 11 / Remark 4): for `0 ≤ h ≤ R`, the
gauge annuli of width `h` at the outer and inner side of `B_N(z, R)` carry at most
`A (h/R)^γ μ(B_N(z, R))`. -/
theorem annular_decay_gauge (Cd : ℝ≥0) (c : ℝ) :
    ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ N : ℂ → ℝ, IsComparableGauge N c → ∀ (z : ℂ) (R h : ℝ), 0 < R → 0 ≤ h → h ≤ R →
        μ (gaugeBall N z (R + h) \ gaugeBall N z R) ≤
            ENNReal.ofReal (A * (h / R) ^ γ) * μ (gaugeBall N z R) ∧
          μ (gaugeBall N z R \ gaugeBall N z (R - h)) ≤
            ENNReal.ofReal (A * (h / R) ^ γ) * μ (gaugeBall N z R) := sorry

/-- **Annular decay for discs** (quantitative Lemma 11):
`μ(D(z, R + h) \ D(z, R)) ≤ A (h/R)^γ μ(D(z, R))` and
`μ(D(z, R) \ D(z, R - h)) ≤ A (h/R)^γ μ(D(z, R))` for `0 ≤ h ≤ R`. -/
theorem annular_decay (Cd : ℝ≥0) :
    ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z : ℂ) (R h : ℝ), 0 < R → 0 ≤ h → h ≤ R →
        μ (ball z (R + h) \ ball z R) ≤ ENNReal.ofReal (A * (h / R) ^ γ) * μ (ball z R) ∧
          μ (ball z R \ ball z (R - h)) ≤ ENNReal.ofReal (A * (h / R) ^ γ) * μ (ball z R) :=
  sorry

/-! ## Lemma 11 and Remark 4 (limit form) -/

/-- **Lemma 11** (p. 874): if `ε(r)/r → 0` then `μ(D^{r ± ε(r)}(z))/μ(D^r(z)) → 1` uniformly in
`z` (and in `μ` with doubling constant `Cd`).  Stated as: for every `η > 0` there is `R₀` with
`μ(D^{r+ε(r)}(z)) ≤ (1 + η) μ(D^r(z))` and `μ(D^r(z)) ≤ (1 + η) μ(D^{r-ε(r)}(z))` for `r ≥ R₀`.
(The sign of `ε` plays no role.) -/
theorem lemma11 (Cd : ℝ≥0) (ε : ℝ → ℝ) (hε : Tendsto (fun r ↦ ε r / r) atTop (𝓝 0)) (η : ℝ)
    (hη : 0 < η) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (r : ℝ), R₀ ≤ r →
      μ (rhoBall μ z (r + ε r)) ≤ ENNReal.ofReal (1 + η) * μ (rhoBall μ z r) ∧
        μ (rhoBall μ z r) ≤ ENNReal.ofReal (1 + η) * μ (rhoBall μ z (r - ε r)) := sorry

/-- **Lemma 11, quantitative form** (what the proof gives, at every scale):
`μ(D^{r+t}(z)) ≤ (1 + A (t/r)^γ) μ(D^r(z))` for `0 ≤ t ≤ r`, with `A, γ` depending only on `Cd`.
(Used for densities of weak limits, M12.) -/
theorem lemma11_quant (Cd : ℝ≥0) :
    ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (r t : ℝ),
      0 < r → 0 ≤ t → t ≤ r →
        μ (rhoBall μ z (r + t)) ≤ ENNReal.ofReal (1 + A * (t / r) ^ γ) * μ (rhoBall μ z r) :=
  sorry

/-- **Lemma 11, scale-invariant ratio form**: for every `η > 0` there is `θ > 0`, depending only
on `Cd` and `η`, with `μ(D^s(z)) ≤ (1 + η) μ(D^r(z))` whenever `0 < r` and `s ≤ (1 + θ) r`.
(Used for densities in M14, Lemma 37, and M16, Theorem 39.) -/
theorem lemma11_ratio (Cd : ℝ≥0) :
    ∀ η : ℝ, 0 < η → ∃ θ : ℝ, 0 < θ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z : ℂ) (r s : ℝ), 0 < r → s ≤ (1 + θ) * r →
        μ (rhoBall μ z s) ≤ ENNReal.ofReal (1 + η) * μ (rhoBall μ z r) := sorry

/-- **Remark 4** (p. 875), with the second limit corrected to `r - ε(r)` (NOTEBOOK, B26): the
analogue of Lemma 11 for the (half-open) quasi-squares `R^r_α(z)`, uniformly in `z`, in `μ` and
in the ratio `α ∈ [L⁻¹, L]`. -/
theorem remark4 (Cd : ℝ≥0) (L : ℝ) (hL : 1 ≤ L) (ε : ℝ → ℝ)
    (hε : Tendsto (fun r ↦ ε r / r) atTop (𝓝 0)) (η : ℝ) (hη : 0 < η) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (α r : ℝ),
      L⁻¹ ≤ α → α ≤ L → R₀ ≤ r →
        μ (rhoRect μ z α (r + ε r)) ≤ ENNReal.ofReal (1 + η) * μ (rhoRect μ z α r) ∧
          μ (rhoRect μ z α r) ≤ ENNReal.ofReal (1 + η) * μ (rhoRect μ z α (r - ε r)) := sorry

end MMO
