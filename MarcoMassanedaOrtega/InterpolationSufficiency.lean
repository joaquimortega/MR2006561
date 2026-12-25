/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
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
`[x - sρ, x + sρ) × [y - αsρ, y + αsρ)` (`z = x + iy`, `ρ = ρ(z)`) of M04.

All statements are proved here (deviations from the blueprint proofs: blueprint §6.1).
`theorem41` and `interpolation_sufficiency` use M06 (`lemma15`, `isBalancedCells_of_partition`,
`multiplier_of_balancedCells`) and M14 (`lemma38_int`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Quasi-squares: elementary geometry -/

/-- A quasi-square of ratio `α ≥ L⁻¹` (`L ≥ 1`) contains the disc `D^{s/L}(z)`. -/
theorem rhoBall_subset_rhoRect {μ : Measure ℂ} {z : ℂ} {L α s : ℝ} (hL : 1 ≤ L) (hα : L⁻¹ ≤ α) :
    rhoBall μ z (L⁻¹ * s) ⊆ rhoRect μ z α s := by
  intro w hw
  rw [rhoBall, mem_ball, dist_eq_norm] at hw
  have hLi0 : 0 < L⁻¹ := inv_pos.2 (by linarith)
  have hLi : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hsρ : 0 < s * massRadius μ z := by
    have h0 : 0 < L⁻¹ * (s * massRadius μ z) := by
      rw [← mul_assoc]; exact lt_of_le_of_lt (norm_nonneg _) hw
    exact pos_of_mul_pos_right h0 hLi0.le
  have h1 : L⁻¹ * s * massRadius μ z ≤ s * massRadius μ z := by
    rw [mul_assoc]; exact mul_le_of_le_one_left hsρ.le hLi
  have h2 : L⁻¹ * s * massRadius μ z ≤ α * s * massRadius μ z := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hα hsρ.le
  have hre := abs_le.1 (Complex.abs_re_le_norm (w - z))
  have him := abs_le.1 (Complex.abs_im_le_norm (w - z))
  rw [mem_rhoRect]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- A quasi-square of ratio `α ≤ L` (`L ≥ 1`) is contained in the disc `D^{2Ls}(z)`.  (For the
half-open `rhoRect` no lower bound on `α` is needed: for `α ≤ 0` the rectangle is empty.) -/
theorem rhoRect_subset_rhoBall {μ : Measure ℂ} {z : ℂ} {L α s : ℝ} (hL : 1 ≤ L) (hα : α ≤ L) :
    rhoRect μ z α s ⊆ rhoBall μ z (2 * L * s) := by
  intro w hw
  rw [mem_rhoRect] at hw
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hw
  set ρ := massRadius μ z
  have hsρ : 0 < s * ρ := by linarith
  have hre : (w - z).re ^ 2 ≤ (s * ρ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨h1, h2.le⟩) 2
  have hαL : α * s * ρ ≤ L * (s * ρ) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hα hsρ.le
  have him : (w - z).im ^ 2 ≤ (L * (s * ρ)) ^ 2 := by
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) 2 <;> linarith
  have hn : ‖w - z‖ ^ 2 = (w - z).re ^ 2 + (w - z).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hlt : ‖w - z‖ ^ 2 < (2 * L * s * ρ) ^ 2 := by
    rw [hn]
    have hsq : 0 < (s * ρ) ^ 2 := by positivity
    have hL2 : 1 ≤ L ^ 2 := by nlinarith
    have : (2 * L * s * ρ) ^ 2 = 4 * L ^ 2 * (s * ρ) ^ 2 := by ring
    rw [this]
    nlinarith
  rw [rhoBall, mem_ball, dist_eq_norm]
  have hpos : 0 ≤ 2 * L * s * ρ := by
    have h6 : 2 * L * s * ρ = (2 * L) * (s * ρ) := by ring
    rw [h6]; exact mul_nonneg (by linarith) hsρ.le
  exact lt_of_pow_lt_pow_left₀ 2 hpos hlt

/-! ## Lemma 42 -/

/-- **Lemma 42, geometry (inner disc).**  If `τ` is `η`-Lipschitz, the region
`Ω(ζ) = {z : |z - ζ| < τ(z)}` contains `D(ζ, τ(ζ)/(1+η))`. -/
theorem ball_subset_setOf_dist_lt {τ : ℂ → ℝ} {η : ℝ}
    (hlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (hη : 0 ≤ η) (ζ : ℂ) :
    ball ζ (τ ζ / (1 + η)) ⊆ {z | dist z ζ < τ z} := by
  intro z hz
  rw [mem_ball, lt_div_iff₀ (by linarith)] at hz
  have h1 := (abs_le.1 (hlip z ζ)).1
  change dist z ζ < τ z
  nlinarith

/-- **Lemma 42, geometry (outer disc).**  If `τ` is `η`-Lipschitz with `η < 1`, then
`Ω(ζ) ⊆ D(ζ, τ(ζ)/(1-η))`. -/
theorem setOf_dist_lt_subset_ball {τ : ℂ → ℝ} {η : ℝ}
    (hlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (hη1 : η < 1) (ζ : ℂ) :
    {z | dist z ζ < τ z} ⊆ ball ζ (τ ζ / (1 - η)) := by
  intro z hz
  have hz' : dist z ζ < τ z := hz
  have h1 := (abs_le.1 (hlip z ζ)).2
  rw [mem_ball, lt_div_iff₀ (by linarith)]
  nlinarith

/-- **Lemma 42, geometry (values of `τ`).**  On `Ω(ζ)`,
`τ(ζ)/(1+η) ≤ τ(z) ≤ τ(ζ)/(1-η)`. -/
theorem le_and_le_of_dist_lt {τ : ℂ → ℝ} {η : ℝ}
    (hlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (hη : 0 ≤ η) (hη1 : η < 1) {z ζ : ℂ}
    (hz : dist z ζ < τ z) : τ ζ / (1 + η) ≤ τ z ∧ τ z ≤ τ ζ / (1 - η) := by
  have h := abs_le.1 (hlip z ζ)
  have h2 : η * dist z ζ ≤ η * τ z := mul_le_mul_of_nonneg_left hz.le hη
  constructor
  · rw [div_le_iff₀ (by linarith)]
    nlinarith
  · rw [le_div_iff₀ (by linarith)]
    nlinarith

/-- **Lemma 42, abstract form** (no change of variables).  For a positive `η`-Lipschitz `τ` with
`η ≤ 1/2`, `I(ζ) = ∫_{|z-ζ|<τ(z)} dm(z)/(π τ(z)²)` satisfies `1 - 4η ≤ I(ζ) ≤ 1 + 16η`. -/
theorem lemma42_lipschitz {τ : ℂ → ℝ} {η : ℝ} (hη : 0 ≤ η) (hη2 : η ≤ 1 / 2)
    (hτ : ∀ z, 0 < τ z) (hlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (ζ : ℂ) :
    ENNReal.ofReal (1 - 4 * η) ≤
        ∫⁻ z in {z | dist z ζ < τ z}, ENNReal.ofReal ((Real.pi * τ z ^ 2)⁻¹) ∧
      ∫⁻ z in {z | dist z ζ < τ z}, ENNReal.ofReal ((Real.pi * τ z ^ 2)⁻¹) ≤
        ENNReal.ofReal (1 + 16 * η) := by
  have hη1 : η < 1 := by linarith
  have ht0 : 0 < τ ζ := hτ ζ
  have hτc : Continuous τ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨η, hη⟩) fun z w ↦ by
      rw [Real.dist_eq]; exact hlip z w).continuous
  have hΩm : MeasurableSet {z | dist z ζ < τ z} :=
    (isOpen_lt (continuous_id.dist continuous_const) hτc).measurableSet
  have hπ := Real.pi_pos
  constructor
  · have hB : ball ζ (τ ζ / (1 + η)) ⊆ {z | dist z ζ < τ z} := ball_subset_setOf_dist_lt hlip hη ζ
    have hc : ∀ z ∈ ball ζ (τ ζ / (1 + η)),
        ENNReal.ofReal ((1 - η) ^ 2 / (Real.pi * τ ζ ^ 2)) ≤
          ENNReal.ofReal ((Real.pi * τ z ^ 2)⁻¹) := by
      intro z hz
      have h2 := (le_and_le_of_dist_lt hlip hη hη1 (hB hz)).2
      rw [le_div_iff₀ (by linarith)] at h2
      have hτz := hτ z
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : (τ z * (1 - η)) ^ 2 ≤ τ ζ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hτz.le (by linarith)) h2 2
      nlinarith
    calc ENNReal.ofReal (1 - 4 * η)
        ≤ ENNReal.ofReal ((1 - η) ^ 2 / (Real.pi * τ ζ ^ 2)) *
            volume (ball ζ (τ ζ / (1 + η))) := by
          rw [volume_ball_eq_ofReal _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h4 : (1 - η) ^ 2 / (Real.pi * τ ζ ^ 2) * (Real.pi * (τ ζ / (1 + η)) ^ 2) =
              (1 - η) ^ 2 / (1 + η) ^ 2 := by
            field_simp
          rw [h4, le_div_iff₀ (by positivity)]
          have h5 : (1 - 4 * η) * (1 + η) ^ 2 = (1 - η) ^ 2 - 8 * η ^ 2 - 4 * η ^ 3 := by ring
          rw [h5]
          nlinarith [pow_nonneg hη 3, sq_nonneg η]
      _ = ∫⁻ _ in ball ζ (τ ζ / (1 + η)), ENNReal.ofReal ((1 - η) ^ 2 / (Real.pi * τ ζ ^ 2)) :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in ball ζ (τ ζ / (1 + η)), ENNReal.ofReal ((Real.pi * τ z ^ 2)⁻¹) :=
          setLIntegral_mono' measurableSet_ball hc
      _ ≤ _ := lintegral_mono_set hB
  · have hB' : {z | dist z ζ < τ z} ⊆ ball ζ (τ ζ / (1 - η)) := setOf_dist_lt_subset_ball hlip hη1 ζ
    have hc : ∀ z ∈ {z | dist z ζ < τ z}, ENNReal.ofReal ((Real.pi * τ z ^ 2)⁻¹) ≤
        ENNReal.ofReal ((1 + η) ^ 2 / (Real.pi * τ ζ ^ 2)) := by
      intro z hz
      have h1 := (le_and_le_of_dist_lt hlip hη hη1 hz).1
      rw [div_le_iff₀ (by linarith)] at h1
      have hτz := hτ z
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : τ ζ ^ 2 ≤ (τ z * (1 + η)) ^ 2 := pow_le_pow_left₀ ht0.le h1 2
      nlinarith
    calc ∫⁻ z in {z | dist z ζ < τ z}, ENNReal.ofReal ((Real.pi * τ z ^ 2)⁻¹)
        ≤ ∫⁻ _ in {z | dist z ζ < τ z}, ENNReal.ofReal ((1 + η) ^ 2 / (Real.pi * τ ζ ^ 2)) :=
          setLIntegral_mono' hΩm hc
      _ = ENNReal.ofReal ((1 + η) ^ 2 / (Real.pi * τ ζ ^ 2)) * volume {z | dist z ζ < τ z} :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((1 + η) ^ 2 / (Real.pi * τ ζ ^ 2)) *
            volume (ball ζ (τ ζ / (1 - η))) := by
          gcongr
      _ ≤ ENNReal.ofReal (1 + 16 * η) := by
          rw [volume_ball_eq_ofReal _ (div_nonneg ht0.le (by linarith)),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h4 : (1 + η) ^ 2 / (Real.pi * τ ζ ^ 2) * (Real.pi * (τ ζ / (1 - η)) ^ 2) =
              (1 + η) ^ 2 / (1 - η) ^ 2 := by
            field_simp
          rw [h4, div_le_iff₀ (by positivity)]
          nlinarith [mul_nonneg hη (by linarith : (0 : ℝ) ≤ 1 - 2 * η),
            mul_nonneg (mul_nonneg hη (by linarith : (0 : ℝ) ≤ 1 - 2 * η))
              (by linarith : (0 : ℝ) ≤ 3 - 2 * η)]

/-- **Lemma 42** (p. 905), corrected (NOTEBOOK: the printed bound `< 1/r` is not what the printed
argument gives; any `o(1)` suffices).  With `φ_r = e^{-r}φ`, i.e. `ρ_r = ρ_{e^{-r}μ}`,
`I_r(ζ) = ∫_{|z-ζ| < ρ_r(z)/r} r² dm(z) / (π ρ_r(z)²)` satisfies `|I_r(ζ) - 1| ≤ 16/r`
for `r ≥ 2`. -/
theorem lemma42 {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {r : ℝ} (hr : 2 ≤ r)
    (ζ : ℂ) :
    |(∫⁻ z in {z | dist z ζ < massRadius (ENNReal.ofReal (Real.exp (-r)) • μ) z / r},
        ENNReal.ofReal
          (r ^ 2 / (Real.pi * massRadius (ENNReal.ofReal (Real.exp (-r)) • μ) z ^ 2))).toReal - 1|
      ≤ 16 / r := by
  have hr0 : 0 < r := by linarith
  have hc0 : ENNReal.ofReal (Real.exp (-r)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hμr := hμ.smul hc0 ENNReal.ofReal_ne_top
  set ρr := massRadius (ENNReal.ofReal (Real.exp (-r)) • μ)
  have hlip : ∀ z ζ, |ρr z / r - ρr ζ / r| ≤ 1 / r * dist z ζ := by
    intro z ζ
    have h := hμr.lipschitzWith_massRadius.dist_le_mul z ζ
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
    rw [← sub_div, abs_div, abs_of_pos hr0, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right h hr0.le
  have hη2 : 1 / r ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr
  obtain ⟨hlo, hhi⟩ := lemma42_lipschitz (τ := fun z ↦ ρr z / r) (η := 1 / r) (by positivity)
    hη2 (fun z ↦ div_pos (hμr.massRadius_pos z) hr0) hlip ζ
  have heq : ∀ z, ENNReal.ofReal (r ^ 2 / (Real.pi * ρr z ^ 2)) =
      ENNReal.ofReal ((Real.pi * (ρr z / r) ^ 2)⁻¹) := by
    intro z
    have := hμr.massRadius_pos z
    congr 1
    field_simp
  rw [lintegral_congr heq]
  set I := ∫⁻ z in {z | dist z ζ < ρr z / r}, ENNReal.ofReal ((Real.pi * (ρr z / r) ^ 2)⁻¹)
  have hI : I ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
  have h1 : I.toReal ≤ 1 + 16 * (1 / r) := ENNReal.toReal_le_of_le_ofReal (by positivity) hhi
  have h2 : 1 - 4 * (1 / r) ≤ I.toReal := (ENNReal.ofReal_le_iff_le_toReal hI).1 hlo
  rw [abs_sub_le_iff, show (16 : ℝ) / r = 16 * (1 / r) by ring]
  constructor <;> [linarith; linarith]

/-- **(16)** (p. 905): `lim_{r→∞} ρ_{φ_r}(z)/(r ρ_φ(z)) = ∞` uniformly in `z`, with
`ρ_{φ_r} = ρ_{e^{-r}μ}`; uniform also in the measure (constants depend only on `Cd`). -/
theorem eq16 (Cd : ℝ≥0) (T : ℝ) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ r : ℝ, r₁ ≤ r → ∀ z : ℂ,
      T * r * massRadius μ z ≤ massRadius (ENNReal.ofReal (Real.exp (-r)) • μ) z := by
  obtain ⟨c, γ, hc, hγ, hgrow⟩ := massRadius_inv_smul_ge Cd
  refine ⟨max 1 (4 * |T| / (c * γ ^ 2)), lt_max_of_lt_left one_pos, fun μ hμ r hr z ↦ ?_⟩
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
  have hrT : 4 * |T| / (c * γ ^ 2) ≤ r := le_trans (le_max_right _ _) hr
  rw [div_le_iff₀ (by positivity)] at hrT
  have hρ := hμ.massRadius_pos z
  have key := hgrow μ hμ (Real.exp r) (Real.one_le_exp (by linarith)) z
  rw [← Real.exp_neg] at key
  have h1 : T * r ≤ c * Real.exp r ^ γ := by
    rw [← Real.exp_mul]
    have h2 : (r * γ / 2 + 1) ^ 2 ≤ Real.exp (r * γ) := by
      calc (r * γ / 2 + 1) ^ 2 ≤ Real.exp (r * γ / 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) 2
        _ = Real.exp (r * γ) := by rw [sq, ← Real.exp_add]; ring_nf
    have h3 : T * r ≤ |T| * r := mul_le_mul_of_nonneg_right (le_abs_self T) (by linarith)
    have h4 : |T| * r ≤ c * (r * γ / 2) ^ 2 := by nlinarith
    have h5 : (r * γ / 2) ^ 2 ≤ (r * γ / 2 + 1) ^ 2 := by
      have : 0 ≤ r * γ / 2 := by positivity
      nlinarith
    nlinarith
  calc T * r * massRadius μ z ≤ c * Real.exp r ^ γ * massRadius μ z :=
        mul_le_mul_of_nonneg_right h1 hρ.le
    _ ≤ _ := key

/-! ## Theorem 43 -/

/-- Monotonicity of the quasi-squares in the size. -/
private theorem rhoRect_mono_size {μ : Measure ℂ} {z : ℂ} {α t t' : ℝ} (hα : 0 ≤ α)
    (h : t ≤ t') : rhoRect μ z α t ⊆ rhoRect μ z α t' := by
  intro w hw
  rw [mem_rhoRect] at hw ⊢
  have hρ := massRadius_nonneg μ z
  have h1 : t * massRadius μ z ≤ t' * massRadius μ z := mul_le_mul_of_nonneg_right h hρ
  have h2 : α * t * massRadius μ z ≤ α * t' * massRadius μ z := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hα
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hw
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- A point at distance `< L⁻¹ e ρ(z)` from the quasi-square `R^t_α(z)` (`α ≥ L⁻¹`, `L ≥ 1`)
lies in `R^{t+e}_α(z)`. -/
private theorem mem_rhoRect_add_of_dist_lt {μ : Measure ℂ} {z w w' : ℂ} {L α t e : ℝ}
    (hL : 1 ≤ L) (hα : L⁻¹ ≤ α) (hw : w ∈ rhoRect μ z α t)
    (hd : dist w' w < L⁻¹ * (e * massRadius μ z)) : w' ∈ rhoRect μ z α (t + e) := by
  rw [mem_rhoRect] at hw ⊢
  have hLi0 : 0 < L⁻¹ := inv_pos.2 (by linarith)
  have hLi : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have heρ : 0 < e * massRadius μ z :=
    pos_of_mul_pos_right (lt_of_le_of_lt dist_nonneg hd) hLi0.le
  rw [dist_eq_norm] at hd
  have hre := abs_le.1 (Complex.abs_re_le_norm (w' - w))
  have him := abs_le.1 (Complex.abs_im_le_norm (w' - w))
  have h1 : L⁻¹ * (e * massRadius μ z) ≤ e * massRadius μ z := mul_le_of_le_one_left heρ.le hLi
  have h2 : L⁻¹ * (e * massRadius μ z) ≤ α * (e * massRadius μ z) :=
    mul_le_mul_of_nonneg_right hα heρ.le
  have hsplit : w' - z = (w - z) + (w' - w) := by ring
  rw [hsplit, add_re, add_im]
  have e1 : (t + e) * massRadius μ z = t * massRadius μ z + e * massRadius μ z := by ring
  have e2 : α * (t + e) * massRadius μ z =
      α * t * massRadius μ z + α * (e * massRadius μ z) := by ring
  rw [e1, e2]
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hw
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The error function `E(s) = 2 E₁(s)` of Theorem 43 is sublinear. -/
private lemma theorem43_E_tendsto {L K δ₂ : ℝ} (hL : 1 ≤ L) (hK : 0 ≤ K) (hδ₂ : 0 < δ₂)
    (hδ₂1 : δ₂ ≤ 1) :
    Tendsto (fun s : ℝ ↦ 2 * (2 * L * K * (1 + 4 * L * s) ^ (1 - δ₂)) / s) atTop (𝓝 0) := by
  have h0 : Tendsto (fun s : ℝ ↦ 4 * L * K * (5 * L) ^ (1 - δ₂) * s ^ (-δ₂)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ₂).const_mul (4 * L * K * (5 * L) ^ (1 - δ₂))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with s hs
    positivity
  · filter_upwards [eventually_ge_atTop 1] with s hs
    have hs0 : 0 < s := by linarith
    have hLs : 1 ≤ L * s := by nlinarith
    have h1 : (1 + 4 * L * s) ^ (1 - δ₂) ≤ (5 * L * s) ^ (1 - δ₂) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have h2 : (5 * L * s) ^ (1 - δ₂) = (5 * L) ^ (1 - δ₂) * s ^ (1 - δ₂) :=
      Real.mul_rpow (by positivity) hs0.le
    have h3 : s ^ (1 - δ₂) = s * s ^ (-δ₂) := by
      rw [show (1 : ℝ) - δ₂ = 1 + -δ₂ by ring, Real.rpow_add hs0, Real.rpow_one]
    rw [div_le_iff₀ hs0]
    calc 2 * (2 * L * K * (1 + 4 * L * s) ^ (1 - δ₂))
        ≤ 2 * (2 * L * K * (5 * L * s) ^ (1 - δ₂)) := by gcongr
      _ = 4 * L * K * (5 * L) ^ (1 - δ₂) * s ^ (-δ₂) * s := by rw [h2, h3]; ring

/-- Step 1 of Theorem 43: the radius function `τ = ρ_{e^{-r}μ} / r` is `1/r`-Lipschitz, and (17)
gives `ν(D(z, τ(z))) ≤ (1 - ε) μ(D(z, τ(z)))` (★). -/
private lemma theorem43_tau {Cd : ℝ≥0} {μ ν : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    {ε r r₀ : ℝ} (hr0 : 0 < r)
    (h16 : ∀ z, r₀ * r * massRadius μ z ≤ massRadius (ENNReal.ofReal (Real.exp (-r)) • μ) z)
    (h17 : ∀ r' : ℝ, r₀ ≤ r' → ∀ z : ℂ,
      ν (rhoBall μ z r') ≤ ENNReal.ofReal (1 - ε) * μ (rhoBall μ z r')) :
    ∃ τ : ℂ → ℝ, (∀ z, τ z = massRadius (ENNReal.ofReal (Real.exp (-r)) • μ) z / r) ∧
      (∀ z, 0 < τ z) ∧ (∀ z ζ, |τ z - τ ζ| ≤ 1 / r * dist z ζ) ∧ Continuous τ ∧
      ∀ z, ν (ball z (τ z)) ≤ ENNReal.ofReal (1 - ε) * μ (ball z (τ z)) := by
  have hρ := hμ.massRadius_pos
  have hc0 : ENNReal.ofReal (Real.exp (-r)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hμr := hμ.smul hc0 ENNReal.ofReal_ne_top
  obtain ⟨τ, hτ⟩ : ∃ τ : ℂ → ℝ,
      τ = fun z ↦ massRadius (ENNReal.ofReal (Real.exp (-r)) • μ) z / r := ⟨_, rfl⟩
  have hτs : ∀ z, τ z = massRadius (ENNReal.ofReal (Real.exp (-r)) • μ) z / r :=
    fun z ↦ by rw [hτ]
  have hτpos : ∀ z, 0 < τ z := fun z ↦ by rw [hτs]; exact div_pos (hμr.massRadius_pos z) hr0
  have hτlip : ∀ z ζ, |τ z - τ ζ| ≤ 1 / r * dist z ζ := by
    intro z ζ
    have h := hμr.lipschitzWith_massRadius.dist_le_mul z ζ
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
    rw [hτs, hτs, ← sub_div, abs_div, abs_of_pos hr0, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right h hr0.le
  refine ⟨τ, hτs, hτpos, hτlip, ?_, fun z ↦ ?_⟩
  · exact (LipschitzWith.of_dist_le_mul (K := ⟨1 / r, (one_div_pos.2 hr0).le⟩) fun z w ↦ by
      rw [Real.dist_eq]; exact hτlip z w).continuous
  · have h1 := h16 z
    have hq : r₀ ≤ τ z / massRadius μ z := by
      rw [le_div_iff₀ (hρ z), hτs, le_div_iff₀ hr0]
      linarith
    have hb : ball z (τ z) = rhoBall μ z (τ z / massRadius μ z) := by
      rw [rhoBall, div_mul_cancel₀ _ (hρ z).ne']
    rw [hb]
    exact h17 _ hq z

/-- Steps 2–3 of Theorem 43 (inclusions): if `τ ≤ L⁻¹ (e/2) ρ(z₀)` on `R^{2s}_α(z₀)`, then the
discs `D(ζ, τ)` through points of `R^s` stay in `R^{s+e}`, and those through points of `R^{s+e}`
stay in `R^{s+2e}`. -/
private lemma theorem43_incl {μ : Measure ℂ} {z₀ : ℂ} {L α s e η : ℝ} {τ : ℂ → ℝ} (hL : 1 ≤ L)
    (hα1 : L⁻¹ ≤ α) (hα0 : 0 < α) (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) (hτpos : ∀ z, 0 < τ z)
    (hτlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (hs0 : 0 < s) (hes : e ≤ s)
    (hT : ∀ ζ ∈ rhoRect μ z₀ α (2 * s), τ ζ ≤ L⁻¹ * (e / 2 * massRadius μ z₀)) :
    (∀ ζ ∈ rhoRect μ z₀ α s, {z | dist z ζ < τ z} ⊆ rhoRect μ z₀ α (s + e)) ∧
      ∀ z ζ, z ∈ rhoRect μ z₀ α (s + e) → dist z ζ < τ z →
        ζ ∈ rhoRect μ z₀ α (s + 2 * e) := by
  have hsub2 : rhoRect μ z₀ α s ⊆ rhoRect μ z₀ α (2 * s) :=
    rhoRect_mono_size hα0.le (by linarith)
  have hRh2 : rhoRect μ z₀ α (s + e) ⊆ rhoRect μ z₀ α (2 * s) :=
    rhoRect_mono_size hα0.le (by linarith)
  refine ⟨fun ζ hζ z hz ↦ ?_, fun z ζ hz hzζ ↦ ?_⟩
  · have h1 := setOf_dist_lt_subset_ball hτlip (by linarith : η < 1) ζ hz
    rw [mem_ball] at h1
    have h2 := hT ζ (hsub2 hζ)
    have h3 : τ ζ / (1 - η) ≤ 2 * τ ζ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [hτpos ζ]
    exact mem_rhoRect_add_of_dist_lt hL hα1 hζ (by linarith)
  · have h2 := hT z (hRh2 hz)
    have h := mem_rhoRect_add_of_dist_lt (w' := ζ) (e := e) hL hα1 hz
      (by rw [dist_comm]; linarith [dist_nonneg (x := z) (y := ζ)])
    rw [show s + 2 * e = s + e + e by ring]
    exact h

/-- The weight `(π τ²)⁻¹` of the Fubini argument in Theorem 43. -/
private noncomputable def t43w (τ : ℂ → ℝ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.pi * τ z ^ 2)⁻¹)

/-- The set `{(z, ζ) : |z - ζ| < τ(z)}`. -/
private def t43U (τ : ℂ → ℝ) : Set (ℂ × ℂ) := {p | dist p.1 p.2 < τ p.1}

/-- The integrand `1_{Rh}(z) w(z) 1_{|z-ζ|<τ(z)}` of the Fubini argument in Theorem 43. -/
private noncomputable def t43F (τ : ℂ → ℝ) (Rh : Set ℂ) (z ζ : ℂ) : ℝ≥0∞ :=
  Rh.indicator (t43w τ) z * (t43U τ).indicator 1 (z, ζ)

/-- Lemma 42 for the integrand `t43F`: lower bound on `R^s`, upper bound `1 + 16 η` on the
quasi-square `Re` containing all the relevant `ζ`. -/
private lemma theorem43_pt_bounds {τ : ℂ → ℝ} {η : ℝ} (hη0 : 0 < η) (hη2 : η ≤ 1 / 2)
    (hτpos : ∀ z, 0 < τ z) (hτlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (hτc : Continuous τ)
    {Rs Rh Re : Set ℂ} (hincl1 : ∀ ζ ∈ Rs, {z | dist z ζ < τ z} ⊆ Rh)
    (hincl2 : ∀ z ζ, z ∈ Rh → dist z ζ < τ z → ζ ∈ Re) :
    (∀ ζ ∈ Rs, ENNReal.ofReal (1 - 4 * η) ≤ ∫⁻ z, t43F τ Rh z ζ) ∧
      ∀ ζ, ∫⁻ z, t43F τ Rh z ζ ≤
        Re.indicator (fun _ ↦ ENNReal.ofReal (1 + 16 * η)) ζ := by
  have hΩm : ∀ ζ, MeasurableSet {z | dist z ζ < τ z} := fun ζ ↦
    (isOpen_lt (continuous_id.dist continuous_const) hτc).measurableSet
  have hI := fun ζ ↦ lemma42_lipschitz hη0.le hη2 hτpos hτlip ζ
  refine ⟨fun ζ hζ ↦ ?_, fun ζ ↦ ?_⟩
  · have hpt : ∀ z, t43F τ Rh z ζ = {z | dist z ζ < τ z}.indicator (t43w τ) z := by
      intro z
      by_cases hz : dist z ζ < τ z
      · have hzU : (z, ζ) ∈ t43U τ := hz
        rw [Set.indicator_of_mem (show z ∈ {z | dist z ζ < τ z} from hz)]
        simp only [t43F]
        rw [Set.indicator_of_mem (hincl1 ζ hζ hz), Set.indicator_of_mem hzU, Pi.one_apply,
          mul_one]
      · have hzU : (z, ζ) ∉ t43U τ := hz
        rw [Set.indicator_of_notMem (show z ∉ {z | dist z ζ < τ z} from hz)]
        simp only [t43F]
        rw [Set.indicator_of_notMem hzU, mul_zero]
    rw [lintegral_congr hpt, lintegral_indicator (hΩm ζ)]
    exact (hI ζ).1
  · by_cases hζ : ζ ∈ Re
    · rw [Set.indicator_of_mem hζ]
      calc ∫⁻ z, t43F τ Rh z ζ ≤ ∫⁻ z, {z | dist z ζ < τ z}.indicator (t43w τ) z := by
            refine lintegral_mono fun z ↦ ?_
            simp only [t43F]
            by_cases hz : dist z ζ < τ z
            · rw [Set.indicator_of_mem (show z ∈ {z | dist z ζ < τ z} from hz),
                Set.indicator_of_mem (show (z, ζ) ∈ t43U τ from hz), Pi.one_apply, mul_one]
              exact Set.indicator_le_self _ _ z
            · rw [Set.indicator_of_notMem (show (z, ζ) ∉ t43U τ from hz), mul_zero]
              exact zero_le
        _ = ∫⁻ z in {z | dist z ζ < τ z}, t43w τ z := lintegral_indicator (hΩm ζ) _
        _ ≤ _ := (hI ζ).2
    · rw [Set.indicator_of_notMem hζ]
      have h0 : ∀ z, t43F τ Rh z ζ = 0 := by
        intro z
        simp only [t43F]
        by_cases hz : z ∈ Rh
        · by_cases hzU : (z, ζ) ∈ t43U τ
          · exact absurd (hincl2 z ζ hz hzU) hζ
          · rw [Set.indicator_of_notMem hzU, mul_zero]
        · rw [Set.indicator_of_notMem hz, zero_mul]
      simp [h0]

/-- The Fubini argument of Theorem 43: `(★)` for the discs `D(z, τ(z))` transfers to the
quasi-squares. -/
private lemma theorem43_fubini {μ ν : Measure ℂ} [IsLocallyFiniteMeasure ν] [SigmaFinite μ]
    {τ : ℂ → ℝ} {η ε : ℝ} (hη0 : 0 < η) (hη2 : η ≤ 1 / 2) (hτpos : ∀ z, 0 < τ z)
    (hτlip : ∀ z ζ, |τ z - τ ζ| ≤ η * dist z ζ) (hτc : Continuous τ)
    (hstar : ∀ z, ν (ball z (τ z)) ≤ ENNReal.ofReal (1 - ε) * μ (ball z (τ z)))
    {Rs Rh Re : Set ℂ} (hRsm : MeasurableSet Rs) (hRhm : MeasurableSet Rh)
    (hRem : MeasurableSet Re) (hincl1 : ∀ ζ ∈ Rs, {z | dist z ζ < τ z} ⊆ Rh)
    (hincl2 : ∀ z ζ, z ∈ Rh → dist z ζ < τ z → ζ ∈ Re) :
    ENNReal.ofReal (1 - 4 * η) * ν Rs ≤
      ENNReal.ofReal (1 - ε) * (ENNReal.ofReal (1 + 16 * η) * μ Re) := by
  obtain ⟨hlow, hup⟩ := theorem43_pt_bounds hη0 hη2 hτpos hτlip hτc hincl1 hincl2
  have hwm : Measurable (t43w τ) :=
    ((measurable_const.mul (hτc.measurable.pow_const 2)).inv).ennreal_ofReal
  have hUm : MeasurableSet (t43U τ) :=
    (isOpen_lt (continuous_fst.dist continuous_snd) (hτc.comp continuous_fst)).measurableSet
  have hFm : Measurable (Function.uncurry (t43F τ Rh)) :=
    ((hwm.indicator hRhm).comp measurable_fst).mul (measurable_one.indicator hUm)
  have hin : ∀ (m : Measure ℂ) (z : ℂ),
      ∫⁻ ζ, t43F τ Rh z ζ ∂m = Rh.indicator (t43w τ) z * m (ball z (τ z)) := by
    intro m z
    have hind : ∀ ζ, (t43U τ).indicator (1 : ℂ × ℂ → ℝ≥0∞) (z, ζ) =
        (ball z (τ z)).indicator 1 ζ := by
      intro ζ
      have hiff : (z, ζ) ∈ t43U τ ↔ ζ ∈ ball z (τ z) := by
        rw [mem_ball, dist_comm]
        exact Iff.rfl
      by_cases h : ζ ∈ ball z (τ z)
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.2 h)]
        rfl
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.1 h)]
    have hne : Rh.indicator (t43w τ) z ≠ ∞ := by
      by_cases hz : z ∈ Rh
      · rw [Set.indicator_of_mem hz]; exact ENNReal.ofReal_ne_top
      · rw [Set.indicator_of_notMem hz]; exact ENNReal.zero_ne_top
    simp only [t43F]
    rw [lintegral_const_mul' _ _ hne, lintegral_congr hind,
      lintegral_indicator_one measurableSet_ball]
  calc ENNReal.ofReal (1 - 4 * η) * ν Rs
      = ∫⁻ _ in Rs, ENNReal.ofReal (1 - 4 * η) ∂ν := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ ζ in Rs, (∫⁻ z, t43F τ Rh z ζ) ∂ν := setLIntegral_mono' hRsm hlow
    _ ≤ ∫⁻ ζ, (∫⁻ z, t43F τ Rh z ζ) ∂ν := setLIntegral_le_lintegral _ _
    _ = ∫⁻ z, ∫⁻ ζ, t43F τ Rh z ζ ∂ν :=
        (lintegral_lintegral_swap (μ := volume) (ν := ν) hFm.aemeasurable).symm
    _ = ∫⁻ z, Rh.indicator (t43w τ) z * ν (ball z (τ z)) := lintegral_congr (hin ν)
    _ ≤ ∫⁻ z, ENNReal.ofReal (1 - ε) * (Rh.indicator (t43w τ) z * μ (ball z (τ z))) := by
        refine lintegral_mono fun z ↦ ?_
        rw [mul_left_comm]
        exact mul_le_mul_right (hstar z) _
    _ = ENNReal.ofReal (1 - ε) * ∫⁻ z, ∫⁻ ζ, t43F τ Rh z ζ ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_congr (hin μ)]
    _ = ENNReal.ofReal (1 - ε) * ∫⁻ ζ, (∫⁻ z, t43F τ Rh z ζ) ∂μ := by
        rw [lintegral_lintegral_swap (μ := volume) (ν := μ) hFm.aemeasurable]
    _ ≤ ENNReal.ofReal (1 - ε) * ∫⁻ ζ, Re.indicator
          (fun _ ↦ ENNReal.ofReal (1 + 16 * η)) ζ ∂μ :=
        mul_le_mul_right (lintegral_mono fun ζ ↦ hup ζ) _
    _ = _ := by rw [lintegral_indicator_const hRem]

/-- The numerics at the end of Theorem 43. -/
private lemma theorem43_conclude {μ ν : Measure ℂ} {ε η : ℝ} {Rs Re : Set ℂ} (hε : 0 < ε)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) (hηε : η ≤ ε / 200)
    (hmain : ENNReal.ofReal (1 - 4 * η) * ν Rs ≤
      ENNReal.ofReal (1 - ε) * (ENNReal.ofReal (1 + 16 * η) * μ Re))
    (hR4s : μ Re ≤ ENNReal.ofReal (1 + ε / 8) * μ Rs) :
    ν Rs ≤ ENNReal.ofReal (1 - ε / 2) * μ Rs := by
  have hnum : ENNReal.ofReal (1 - ε) * (ENNReal.ofReal (1 + 16 * η) * ENNReal.ofReal (1 + ε / 8)) ≤
      ENNReal.ofReal (1 - 4 * η) * ENNReal.ofReal (1 - ε / 2) := by
    rcases lt_or_ge ε 1 with hε1 | hε1
    · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hP1 : (1 - ε) * (1 + ε / 8) ≤ 1 - 7 * ε / 8 := by nlinarith [sq_nonneg ε]
      have hP2 : η * ((1 - ε) * (1 + ε / 8)) ≤ η :=
        mul_le_of_le_one_right hη0.le (by linarith)
      have hεη : 0 ≤ ε * η := by positivity
      have hLHS : (1 - ε) * ((1 + 16 * η) * (1 + ε / 8)) =
          (1 - ε) * (1 + ε / 8) + 16 * (η * ((1 - ε) * (1 + ε / 8))) := by ring
      have hRHS : (1 - 4 * η) * (1 - ε / 2) = 1 - ε / 2 - 4 * η + 2 * (ε * η) := by ring
      rw [hLHS, hRHS]
      linarith
    · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_mul]
      exact zero_le
  have hfinal : ENNReal.ofReal (1 - 4 * η) * ν Rs ≤
      ENNReal.ofReal (1 - 4 * η) * (ENNReal.ofReal (1 - ε / 2) * μ Rs) := by
    calc ENNReal.ofReal (1 - 4 * η) * ν Rs
        ≤ ENNReal.ofReal (1 - ε) * (ENNReal.ofReal (1 + 16 * η) * μ Re) := hmain
      _ ≤ ENNReal.ofReal (1 - ε) * (ENNReal.ofReal (1 + 16 * η) *
            (ENNReal.ofReal (1 + ε / 8) * μ Rs)) := mul_le_mul_right (mul_le_mul_right hR4s _) _
      _ = (ENNReal.ofReal (1 - ε) * (ENNReal.ofReal (1 + 16 * η) *
            ENNReal.ofReal (1 + ε / 8))) * μ Rs := by ring
      _ ≤ (ENNReal.ofReal (1 - 4 * η) * ENNReal.ofReal (1 - ε / 2)) * μ Rs :=
          mul_le_mul_left hnum _
      _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by linarith)).ne'
    ENNReal.ofReal_ne_top).1 hfinal


/-- **Theorem 43** (p. 906).  Let `μ` be doubling and `ν` a positive measure with
`ν(D^r(z)) ≤ (1-ε) μ(D^r(z))` for all `r ≥ r₀` and all `z` (17).  There is `s₀` such that
`ν(R^s_α(z)) ≤ (1 - ε/2) μ(R^s_α(z))` for all `s ≥ s₀`, all ratios `α ∈ [L⁻¹, L]` and all `z`.
(`s₀` depends only on `Cd`, `L`, `ε`, `r₀`.  The paper takes `L = e`, `e` from Theorem 8(b).) -/
theorem theorem43 (Cd : ℝ≥0) (L : ℝ) (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) (r₀ : ℝ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ μ ν : Measure ℂ, IsDoublingMeasure μ Cd →
      (∀ r : ℝ, r₀ ≤ r → ∀ z : ℂ, ν (rhoBall μ z r) ≤ ENNReal.ofReal (1 - ε) * μ (rhoBall μ z r)) →
      ∀ s : ℝ, s₀ ≤ s → ∀ α : ℝ, L⁻¹ ≤ α → α ≤ L → ∀ z : ℂ,
        ν (rhoRect μ z α s) ≤ ENNReal.ofReal (1 - ε / 2) * μ (rhoRect μ z α s) := by
  have hL0 : 0 < L := by linarith
  /- Constants, in the order of the blueprint (§4.4). -/
  obtain ⟨A₂, δ₂, η₂, hA₂, hδ₂, hδ₂1, -, hcmp⟩ := massRadius_comparison Cd
  obtain ⟨r₁, -, h16⟩ := eq16 Cd r₀
  set r := max (max 8 (200 / ε)) r₁
  have hr8 : 8 ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
  have hrε : 200 / ε ≤ r := le_trans (le_max_right _ _) (le_max_left _ _)
  have hrr₁ : r₁ ≤ r := le_max_right _ _
  have hr0 : 0 < r := by linarith
  set η := 1 / r with hη_def
  have hη0 : 0 < η := by positivity
  have hη8 : η ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hr8
  have hηε : η ≤ ε / 200 := by
    rw [div_le_iff₀ hε] at hrε
    rw [hη_def, div_le_div_iff₀ hr0 (by norm_num)]
    linarith
  obtain ⟨Br, hBr, hcmpr⟩ := massRadius_smul_comparison Cd (Real.exp (-r)) (Real.exp_pos _)
  set K := Br * A₂ / r with hK_def
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : ℝ → ℝ, E₁ = fun s ↦ 2 * L * K * (1 + 4 * L * s) ^ (1 - δ₂) :=
    ⟨_, rfl⟩
  have hE₁s : ∀ s, E₁ s = 2 * L * K * (1 + 4 * L * s) ^ (1 - δ₂) := fun s ↦ by rw [hE₁]
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun s ↦ 2 * E₁ s := ⟨_, rfl⟩
  have hEs : ∀ s, E s = 2 * E₁ s := fun s ↦ by rw [hE]
  have hElim : Tendsto (fun s ↦ E s / s) atTop (𝓝 0) := by
    have hK0 : 0 ≤ K := by rw [hK_def]; positivity
    have := theorem43_E_tendsto hL hK0 hδ₂ hδ₂1.le
    rw [hE]
    simp only [hE₁]
    exact this
  obtain ⟨s₁, -, hR4⟩ := remark4 Cd L hL E hElim (ε / 8) (by positivity)
  obtain ⟨s₂, hs₂⟩ := eventually_atTop.1 (hElim.eventually (gt_mem_nhds one_pos))
  refine ⟨max (max 1 s₁) s₂,
    lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro μ ν hμ h17 s hs α hα1 hα2 z₀
  have hs1 : 1 ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have hss₁ : s₁ ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
  have hs0 : 0 < s := by linarith
  have hE₁le : E₁ s ≤ s := by
    have h := (div_lt_one hs0).1 (hs₂ s (le_trans (le_max_right _ _) hs))
    rw [hEs] at h
    linarith
  have hα0 : 0 < α := lt_of_lt_of_le (inv_pos.2 hL0) hα1
  have hρ := hμ.massRadius_pos
  set ρ₀ := massRadius μ z₀
  have hρ₀0 : 0 < ρ₀ := hρ z₀
  /- Step 1: the radius function `τ = ρ_r / r` and (★). -/
  obtain ⟨τ, hτs, hτpos, hτlip, hτc, hstar⟩ :=
    theorem43_tau hμ hr0 (fun z ↦ h16 μ hμ r hrr₁ z) h17
  /- Step 2: size of `τ` on `R(2s)`. -/
  have hT : ∀ ζ ∈ rhoRect μ z₀ α (2 * s), τ ζ ≤ L⁻¹ * (E₁ s / 2 * ρ₀) := by
    intro ζ hζ
    have hζb := rhoRect_subset_rhoBall hL hα2 hζ
    rw [rhoBall, mem_ball, dist_comm] at hζb
    have hq : qdist μ z₀ ζ ≤ 4 * L * s := by
      unfold qdist
      rw [div_le_iff₀ hρ₀0]
      have : 2 * L * (2 * s) * ρ₀ = 4 * L * s * ρ₀ := by ring
      linarith
    have hq0 : 0 ≤ qdist μ z₀ ζ := qdist_nonneg μ z₀ ζ
    have h1 := (hcmp μ hμ z₀ ζ).1
    have h2 := (hcmpr μ hμ ζ).2
    have h3 : (1 + qdist μ z₀ ζ) ^ (1 - δ₂) ≤ (1 + 4 * L * s) ^ (1 - δ₂) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have h4 : L⁻¹ * (E₁ s / 2 * ρ₀) = Br * A₂ * (1 + 4 * L * s) ^ (1 - δ₂) * ρ₀ / r := by
      rw [hE₁s, hK_def]; field_simp
    rw [h4, hτs, div_le_div_iff_of_pos_right hr0]
    calc massRadius (ENNReal.ofReal (Real.exp (-r)) • μ) ζ ≤ Br * massRadius μ ζ := h2
      _ ≤ Br * (A₂ * ρ₀ * (1 + qdist μ z₀ ζ) ^ (1 - δ₂)) := by gcongr
      _ ≤ Br * (A₂ * ρ₀ * (1 + 4 * L * s) ^ (1 - δ₂)) := by gcongr
      _ = Br * A₂ * (1 + 4 * L * s) ^ (1 - δ₂) * ρ₀ := by ring
  /- Steps 3–4: inclusions and Fubini. -/
  obtain ⟨hincl1, hincl2⟩ := theorem43_incl hL hα1 hα0 hη0 hη8 hτpos hτlip hs0 hE₁le hT
  have : IsLocallyFiniteMeasure ν := ⟨fun x ↦ ⟨rhoBall μ x (max r₀ 1),
    ball_mem_nhds x (mul_pos (lt_max_of_lt_right one_pos) (hρ x)),
    (h17 _ (le_max_left _ _) x).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hμ.measure_ball_lt_top _ _))⟩⟩
  have : SigmaFinite μ := hμ.sigmaFinite
  have hmain := theorem43_fubini (μ := μ) (ν := ν) (Re := rhoRect μ z₀ α (s + E s)) hη0
    (by linarith) hτpos hτlip hτc hstar (measurableSet_rhoRect _ _ _ _)
    (measurableSet_rhoRect _ _ _ _) (measurableSet_rhoRect _ _ _ _) hincl1
    (fun z ζ hz hd ↦ by rw [hEs]; exact hincl2 z ζ hz hd)
  /- Steps 5–6: Remark 4 and the numerics. -/
  exact theorem43_conclude hε hη0 hη8 hηε hmain (hR4 μ hμ z₀ α s hα1 hα2 hss₁).1

/-- **The upper density in quasi-squares** (Theorem 43 for the counting measure of `Λ`): if
`D⁺_μ(Λ) < θ`, then `#(Λ ∩ R^s_α(z)) ≤ θ μ(R^s_α(z))` for all large `s`, all `α ∈ [L⁻¹, L]`
and all `z`. -/
theorem encard_inter_rhoRect_le {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} {θ : ℝ≥0∞} (hD : upperDensity μ Λ < θ) {L : ℝ} (hL : 1 ≤ L) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∀ α : ℝ, L⁻¹ ≤ α → α ≤ L → ∀ z : ℂ,
      ((Λ ∩ rhoRect μ z α s).encard : ℝ≥0∞) ≤ θ * μ (rhoRect μ z α s) := by
  /- Reduce to a finite level `θ' ≤ θ`. -/
  set d := upperDensity μ Λ
  have hd : d < ∞ := hD.trans_le le_top
  set θ' := min θ (d + 1)
  have hθ'θ : θ' ≤ θ := min_le_left _ _
  have hdθ' : d < θ' := lt_min hD (ENNReal.lt_add_right hd.ne one_ne_zero)
  have hθ'top : θ' ≠ ∞ :=
    ((min_le_right _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hd, ENNReal.one_lt_top⟩)).ne
  have hθ'0 : θ' ≠ 0 := (lt_of_le_of_lt zero_le hdθ').ne'
  obtain ⟨θ₁, hdθ₁, hθ₁θ'⟩ := exists_between hdθ'
  have hθ₁top : θ₁ < ∞ := lt_of_lt_of_le hθ₁θ' le_top
  /- Step 1: the density bound in discs, for `r ≥ r₀`. -/
  have hlim : limsup (fun r : ℝ ↦ ⨆ z : ℂ, densityQuot μ Λ r z) atTop < θ₁ := hdθ₁
  obtain ⟨r₀', hr₀'⟩ := eventually_atTop.1 (Filter.eventually_lt_of_limsup_lt hlim)
  set r₀ := max r₀' 1
  have hr₀1 : 1 ≤ r₀ := le_max_right _ _
  have hρ := hμ.massRadius_pos
  have hcount : ∀ r, r₀ ≤ r → ∀ z, ((Λ ∩ closedBall z (r * massRadius μ z)).encard : ℝ≥0∞) <
      θ₁ * μ (ball z (r * massRadius μ z)) := by
    intro r hr z
    have hr0 : 0 < r := by linarith
    have h1 : densityQuot μ Λ r z < θ₁ :=
      lt_of_le_of_lt (le_iSup (fun z ↦ densityQuot μ Λ r z) z)
        (hr₀' r (le_trans (le_max_left _ _) hr))
    have hpos : 0 < μ (ball z (r * massRadius μ z)) := hμ.measure_ball_pos z (mul_pos hr0 (hρ z))
    rwa [densityQuot, ENNReal.div_lt_iff (Or.inl hpos.ne')
      (Or.inl (hμ.measure_ball_lt_top _ _).ne)] at h1
  have hfinb : ∀ r, r₀ ≤ r → ∀ z, (Λ ∩ closedBall z (r * massRadius μ z)).Finite := by
    intro r hr z
    have hlt : ((Λ ∩ closedBall z (r * massRadius μ z)).encard : ℝ≥0∞) < ∞ :=
      (hcount r hr z).trans (ENNReal.mul_lt_top hθ₁top (hμ.measure_ball_lt_top _ _))
    exact Set.encard_lt_top_iff.1 (ENat.toENNReal_lt_top.1 hlt)
  have hΛc : Λ.Countable := by
    have hsub : Λ ⊆ ⋃ n : ℕ, Λ ∩ closedBall 0 ((r₀ + n) * massRadius μ 0) := by
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_ge (dist x 0 / massRadius μ 0)
      refine mem_iUnion.2 ⟨n, hx, ?_⟩
      rw [mem_closedBall]
      rw [div_le_iff₀ (hρ 0)] at hn
      have h1 : 0 ≤ r₀ * massRadius μ 0 := mul_nonneg (by linarith) (hρ 0).le
      linarith
    refine (countable_iUnion fun n ↦ (hfinb _ ?_ 0).countable).mono hsub
    have := n.cast_nonneg (α := ℝ)
    linarith
  /- Step 2: the measure `ν = θ'⁻¹ #(Λ ∩ ·)` satisfies (17). -/
  have hΛm : ∀ B : Set ℂ, MeasurableSet (B ∩ Λ) :=
    fun B ↦ (hΛc.mono inter_subset_right).measurableSet
  set ν : Measure ℂ := θ'⁻¹ • Measure.count.restrict Λ with hν
  have hνB : ∀ B, MeasurableSet B → ν B = θ'⁻¹ * ((B ∩ Λ).encard : ℝ≥0∞) := by
    intro B hB
    rw [hν, smul_apply, smul_eq_mul, Measure.restrict_apply hB,
      Measure.count_apply (hΛm B)]
  have hq : θ₁ / θ' < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl hθ'0) (Or.inl hθ'top), one_mul]
    exact hθ₁θ'
  have hqtop : θ₁ / θ' ≠ ∞ := (hq.trans ENNReal.one_lt_top).ne
  set ε := 1 - (θ₁ / θ').toReal
  have hε : 0 < ε := by
    have : (θ₁ / θ').toReal < 1 :=
      ENNReal.toReal_lt_of_lt_ofReal (by rwa [ENNReal.ofReal_one])
    linarith
  have hεeq : ENNReal.ofReal (1 - ε) = θ₁ / θ' := by
    rw [show 1 - ε = (θ₁ / θ').toReal by ring, ENNReal.ofReal_toReal hqtop]
  have h17 : ∀ r, r₀ ≤ r → ∀ z,
      ν (rhoBall μ z r) ≤ ENNReal.ofReal (1 - ε) * μ (rhoBall μ z r) := by
    intro r hr z
    rw [rhoBall, hνB _ measurableSet_ball, hεeq]
    have hsub : ball z (r * massRadius μ z) ∩ Λ ⊆ Λ ∩ closedBall z (r * massRadius μ z) :=
      fun x hx ↦ ⟨hx.2, ball_subset_closedBall hx.1⟩
    calc θ'⁻¹ * ((ball z (r * massRadius μ z) ∩ Λ).encard : ℝ≥0∞)
        ≤ θ'⁻¹ * ((Λ ∩ closedBall z (r * massRadius μ z)).encard : ℝ≥0∞) :=
          mul_le_mul_right (ENat.toENNReal_le.2 (Set.encard_le_encard hsub)) _
      _ ≤ θ'⁻¹ * (θ₁ * μ (ball z (r * massRadius μ z))) := mul_le_mul_right (hcount r hr z).le _
      _ = θ₁ / θ' * μ (ball z (r * massRadius μ z)) := by rw [div_eq_mul_inv]; ring
  /- Step 3: Theorem 43. -/
  obtain ⟨s₀, hs₀, h43⟩ := theorem43 Cd L hL hε r₀
  refine ⟨s₀, hs₀, fun s hs α hα1 hα2 z ↦ ?_⟩
  have hRm := measurableSet_rhoRect μ z α s
  have h := h43 μ ν hμ h17 s hs α hα1 hα2 z
  rw [hνB _ hRm] at h
  have h2 : θ'⁻¹ * ((rhoRect μ z α s ∩ Λ).encard : ℝ≥0∞) ≤ μ (rhoRect μ z α s) :=
    h.trans (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 (by linarith)))
  rw [ENNReal.inv_mul_le_iff hθ'0 hθ'top, inter_comm] at h2
  exact h2.trans (mul_le_mul_left hθ'θ _)

/-! ## Theorem 41 -/

/-- Step 1 of Theorem 41: the parameter `ε` with `D⁺(Λ) < (1 - ε)` for the measure
`((1 - ε)/2π) μ`. -/
private lemma theorem41_eps {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} (hD : upperDensity μ Λ < criticalDensity) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      upperDensity (ENNReal.ofReal (1 / (2 * Real.pi)) • ENNReal.ofReal (1 - ε) • μ) Λ <
        ENNReal.ofReal (1 - ε) := by
  obtain ⟨x, hx0, hdx, hx1⟩ := ENNReal.lt_iff_exists_real_btwn.1 hD
  have hx1' : ENNReal.ofReal x < ENNReal.ofReal (1 / (2 * Real.pi)) := hx1
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), lt_div_iff₀ (by positivity)] at hx1'
  set y := 2 * Real.pi * x with hy_def
  have hy0 : 0 ≤ y := by positivity
  set ε := (1 - y) / 3 with hε_def
  have hε : 0 < ε := div_pos (by linarith) (by norm_num)
  have hε1 : ε < 1 := by rw [hε_def, div_lt_one (by norm_num)]; linarith
  have h1ε : 0 < 1 - ε := by linarith
  have hyε : y < (1 - ε) ^ 2 := by
    rw [hε_def]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - y) (by linarith : (0 : ℝ) < 4 - y)]
  have hcp : 0 < (1 - ε) / (2 * Real.pi) := by positivity
  refine ⟨ε, hε, hε1, ?_⟩
  have hμp_eq : ENNReal.ofReal (1 / (2 * Real.pi)) • ENNReal.ofReal (1 - ε) • μ =
      ENNReal.ofReal ((1 - ε) / (2 * Real.pi)) • μ := by
    rw [smul_smul, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  rw [hμp_eq, upperDensity_smul hμ hcp Λ]
  calc (ENNReal.ofReal ((1 - ε) / (2 * Real.pi)))⁻¹ * upperDensity μ Λ
      ≤ (ENNReal.ofReal ((1 - ε) / (2 * Real.pi)))⁻¹ * ENNReal.ofReal x :=
        mul_le_mul_right hdx.le _
    _ = ENNReal.ofReal (y / (1 - ε)) := by
        rw [← ENNReal.ofReal_inv_of_pos hcp, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hy_def]
        field_simp
    _ < ENNReal.ofReal (1 - ε) := by
        rw [ENNReal.ofReal_lt_ofReal_iff h1ε, div_lt_iff₀ h1ε]
        nlinarith

/-- Steps 5–6 of Theorem 41: every cell of the partition is a large quasi-square, so it
contains at most `(1 - ε) N` points of `Λ`. -/
private lemma theorem41_cell_bound {Cd : ℝ≥0} {μp : Measure ℂ} (hμp : IsDoublingMeasure μp Cd)
    {Λ : Set ℂ} {ε a A c₁ γ₁ s₀ L : ℝ} {N : ℕ} {R : ℕ → Box}
    (hR : IsQuasiSquarePartition μp (ENNReal.ofReal (N : ℝ)⁻¹ • μp) (N : ℝ) L a A R)
    (hcnt : ∀ s : ℝ, s₀ ≤ s → ∀ α : ℝ, L⁻¹ ≤ α → α ≤ L → ∀ z : ℂ,
      ((Λ ∩ rhoRect μp z α s).encard : ℝ≥0∞) ≤ ENNReal.ofReal (1 - ε) * μp (rhoRect μp z α s))
    (hgrow : ∀ z, c₁ * (N : ℝ) ^ γ₁ * massRadius μp z ≤
      massRadius (ENNReal.ofReal (N : ℝ)⁻¹ • μp) z)
    (ha : 0 < a) (hNs₀ : s₀ ≤ a * c₁ * (N : ℝ) ^ γ₁) (h1ε : 0 < 1 - ε) (k : ℕ) :
    ((Λ ∩ (R k).toSet).encard : ℝ≥0∞) ≤ ENNReal.ofReal ((1 - ε) * N) := by
  have hrect := Box.toSet_eq_rhoRect hμp (R k)
  obtain ⟨hα1, hα2⟩ := (hR.ratio k).height_div_width_mem
  obtain ⟨hx12, -, -, -⟩ := hR.ratio k
  have hw : 0 < (R k).width := sub_pos.2 hx12
  have hρp := hμp.massRadius_pos (R k).centre
  have hhalf : a * massRadius (ENNReal.ofReal (N : ℝ)⁻¹ • μp) (R k).centre ≤ (R k).width / 2 := by
    by_contra hlt
    push Not at hlt
    have hpball : (R k).centre + (((R k).width / 2 : ℝ) : ℂ) ∈
        ball (R k).centre (a * massRadius (ENNReal.ofReal (N : ℝ)⁻¹ • μp) (R k).centre) := by
      rw [mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      exact hlt
    have hpR := hR.ball_subset k hpball
    have hre := (OC.rect_mem_iff.1 hpR).1.2
    have hre' : ((R k).centre + (((R k).width / 2 : ℝ) : ℂ)).re = (R k).x₂ := by
      rw [add_re, ofReal_re]
      simp only [Box.centre, Box.width]
      ring
    linarith
  have hgr := hgrow (R k).centre
  have ht : s₀ ≤ (R k).width / (2 * massRadius μp (R k).centre) := by
    rw [le_div_iff₀ (by positivity)]
    calc s₀ * (2 * massRadius μp (R k).centre)
        ≤ a * c₁ * (N : ℝ) ^ γ₁ * (2 * massRadius μp (R k).centre) := by gcongr
      _ = 2 * (a * (c₁ * (N : ℝ) ^ γ₁ * massRadius μp (R k).centre)) := by ring
      _ ≤ 2 * (a * massRadius (ENNReal.ofReal (N : ℝ)⁻¹ • μp) (R k).centre) := by gcongr
      _ ≤ (R k).width := by linarith
  have h := hcnt _ ht _ hα1 hα2 (R k).centre
  rw [← hrect, hR.measure_eq k, ← ENNReal.ofReal_mul h1ε.le] at h
  exact h

/-- The finite sets of atoms `Λ ∩ S k`. -/
private lemma theorem41_atoms {Λ : Set ℂ} {S : ℕ → Set ℂ} {x : ℝ} (hx : 0 ≤ x)
    (hcell : ∀ k, ((Λ ∩ S k).encard : ℝ≥0∞) ≤ ENNReal.ofReal x) :
    ∃ Λ' : ℕ → Finset ℂ, (∀ k w, w ∈ Λ' k ↔ w ∈ Λ ∧ w ∈ S k) ∧ ∀ k, ((Λ' k).card : ℝ) ≤ x := by
  have hfin : ∀ k, (Λ ∩ S k).Finite := fun k ↦
    Set.encard_lt_top_iff.1 (ENat.toENNReal_lt_top.1 ((hcell k).trans_lt ENNReal.ofReal_lt_top))
  refine ⟨fun k ↦ (hfin k).toFinset, fun k w ↦ by
    simp only [Set.Finite.mem_toFinset, mem_inter_iff], fun k ↦ ?_⟩
  have h := hcell k
  rw [(hfin k).encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff hx] at h
  exact h

/-- The numbers `N_k = N - #Λ'_k` of new points per cell. -/
private lemma theorem41_counts {ε : ℝ} {N N₀ : ℕ} {Λ' : ℕ → Finset ℂ} (hε : 0 < ε) (hε1 : ε < 1)
    (hNN₀ : (N₀ : ℝ) ≤ ε * N) (hΛ'card : ∀ k, ((Λ' k).card : ℝ) ≤ (1 - ε) * N) :
    ∃ Nk : ℕ → ℕ, (∀ k, N₀ ≤ Nk k ∧ Nk k ≤ N) ∧ (∀ k, Nk k + (Λ' k).card = N) ∧
      ∀ k, ((Λ' k).card : ℝ) ≤ (1 - ε) / ε * Nk k := by
  have hΛ'leN : ∀ k, (Λ' k).card ≤ N := fun k ↦ by
    have h1 := hΛ'card k
    have h2 : ((Λ' k).card : ℝ) ≤ N := by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    exact_mod_cast h2
  have hNk_ge : ∀ k, ε * N ≤ ((N - (Λ' k).card : ℕ) : ℝ) := fun k ↦ by
    rw [Nat.cast_sub (hΛ'leN k)]
    linarith [hΛ'card k]
  refine ⟨fun k ↦ N - (Λ' k).card, fun k ↦ ⟨?_, Nat.sub_le _ _⟩,
    fun k ↦ Nat.sub_add_cancel (hΛ'leN k), fun k ↦ ?_⟩
  · exact_mod_cast hNN₀.trans (hNk_ge k)
  · calc ((Λ' k).card : ℝ) ≤ (1 - ε) * N := hΛ'card k
      _ = (1 - ε) / ε * (ε * N) := by field_simp
      _ ≤ (1 - ε) / ε * ((N - (Λ' k).card : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (hNk_ge k) (div_nonneg (by linarith) hε.le)

/-- The Laplacian identity for `μ₁` in terms of the cells of the partition of `μp`. -/
private lemma theorem41_hlap {μ₁ μp ν : Measure ℂ} [IsLocallyFiniteMeasure μp] {s L a A : ℝ}
    {R : ℕ → Box} (hR : IsQuasiSquarePartition μp ν s L a A R)
    (hμp_def : μp = ENNReal.ofReal (1 / (2 * Real.pi)) • μ₁) (h2π : 0 < 1 / (2 * Real.pi)) :
    ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      ∫ ζ, χ ζ ∂μ₁ = 2 * Real.pi * ∑' k, (∫ ζ, χ ζ ∂((fun k ↦ μp.restrict (R k).toSet) k) -
        ∫ ζ, χ ζ ∂((0 : ℕ → Measure ℂ) k)) := by
  intro χ hχ hχc
  have hint : Integrable χ (Measure.sum fun k ↦ μp.restrict (R k).toSet) := by
    rw [hR.sum_restrict]
    exact hχ.continuous.integrable_of_hasCompactSupport hχc
  simp only [Pi.zero_apply, integral_zero_measure, sub_zero]
  rw [← integral_sum_measure hint, hR.sum_restrict, hμp_def,
    integral_smul_measure χ (ENNReal.ofReal (1 / (2 * Real.pi))),
    ENNReal.toReal_ofReal h2π.le, smul_eq_mul]
  field_simp

/-- The atoms `Λ'_k ∪ Z_k` lie in `Λ ∪ ⋃ Z_k` and exhaust `Λ`. -/
private lemma theorem41_atom_sets {Λ : Set ℂ} {R : ℕ → Box} {Λ' Z : ℕ → Finset ℂ}
    (hΛ'mem : ∀ k w, w ∈ Λ' k ↔ w ∈ Λ ∧ w ∈ (R k).toSet) (hcover : ⋃ k, (R k).toSet = univ) :
    atomSet (fun k ↦ Λ' k ∪ Z k) ⊆ Λ ∪ ⋃ k, (Z k : Set ℂ) ∧
      Λ ⊆ atomSet (fun k ↦ Λ' k ∪ Z k) := by
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rw [atomSet, mem_iUnion] at hw
    obtain ⟨k, hk⟩ := hw
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hk) with h | h
    · exact Or.inl ((hΛ'mem k w).1 h).1
    · exact Or.inr (mem_iUnion.2 ⟨k, h⟩)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ w : w ∈ ⋃ k, (R k).toSet)
    rw [atomSet, mem_iUnion]
    exact ⟨k, Finset.mem_coe.2 (Finset.mem_union_left _ ((hΛ'mem k w).2 ⟨hw, hk⟩))⟩

/-- Step 10 of Theorem 41: from the scale `ρ_ν` back to the scale `ρ_{μ₁}`. -/
private lemma theorem41_rescale {Cd : ℝ≥0} {μ₁ ν : Measure ℂ} (hμ₁ : IsDoublingMeasure μ₁ Cd)
    {A₀ Cg Rg : ℝ} {S : Set ℂ} {g : ℂ → ℂ} {P : ℂ → ℝ} (hA₀0 : 0 < A₀) (hCg : 0 < Cg)
    (hP : ∀ z, 0 < P z)
    (hρν : ∀ z, A₀⁻¹ * massRadius μ₁ z ≤ massRadius ν z ∧ massRadius ν z ≤ A₀ * massRadius μ₁ z)
    (hν0 : ∀ z, 0 < massRadius ν z) (hZset : {w | g w = 0} = S)
    (hgdense : ∀ z, ∃ w ∈ S, dist z w ≤ Rg * massRadius ν z)
    (hgb : ∀ z, Cg⁻¹ * (P z * (infDist z S / massRadius ν z)) ≤ ‖g z‖ ∧
      ‖g z‖ ≤ Cg * (P z * (infDist z S / massRadius ν z))) :
    (∀ z, ∃ w, g w = 0 ∧ dist z w ≤ (max Rg 0 * A₀ + 1) * massRadius μ₁ z) ∧
      ∀ z, (Cg * A₀)⁻¹ * (P z * (infDist z {w | g w = 0} / massRadius μ₁ z)) ≤ ‖g z‖ ∧
        ‖g z‖ ≤ Cg * A₀ * (P z * (infDist z {w | g w = 0} / massRadius μ₁ z)) := by
  have hρ₁ := hμ₁.massRadius_pos
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨w, hw, hwz⟩ := hgdense z
    refine ⟨w, show w ∈ {w | g w = 0} by rw [hZset]; exact hw, hwz.trans ?_⟩
    calc Rg * massRadius ν z ≤ max Rg 0 * massRadius ν z :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (hν0 z).le
      _ ≤ max Rg 0 * (A₀ * massRadius μ₁ z) :=
          mul_le_mul_of_nonneg_left (hρν z).2 (le_max_right _ _)
      _ ≤ (max Rg 0 * A₀ + 1) * massRadius μ₁ z := by nlinarith [hρ₁ z]
  · rw [hZset]
    have h1 := (hgb z).1
    have h2 := (hgb z).2
    have hν0z := hν0 z
    have hρ₁z := hρ₁ z
    constructor
    · calc (Cg * A₀)⁻¹ * (P z * (infDist z S / massRadius μ₁ z))
          = Cg⁻¹ * (P z * (infDist z S / (A₀ * massRadius μ₁ z))) := by
            rw [mul_inv]
            field_simp
        _ ≤ Cg⁻¹ * (P z * (infDist z S / massRadius ν z)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left infDist_nonneg hν0z (hρν z).2) (hP z).le)
              (inv_nonneg.2 hCg.le)
        _ ≤ ‖g z‖ := h1
    · calc ‖g z‖
          ≤ Cg * (P z * (infDist z S / massRadius ν z)) := h2
        _ ≤ Cg * (P z * (infDist z S / (A₀⁻¹ * massRadius μ₁ z))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hP z).le) hCg.le
            exact div_le_div_of_nonneg_left infDist_nonneg (mul_pos (inv_pos.2 hA₀0) hρ₁z)
              (hρν z).1
        _ = Cg * A₀ * (P z * (infDist z S / massRadius μ₁ z)) := by
            field_simp

/-- Step 8 of Theorem 41: the atoms `Λ'_k ∪ Z_k` of the cells are disjoint, carry the moments of
`μp|R_k`, and lie in `D̄(c_k, B' ρ_ν(c_k))`. -/
private lemma theorem41_cell_facts {μp ν : Measure ℂ} {Λ : Set ℂ} {s L a A B B' : ℝ} {m : ℕ}
    {R : ℕ → Box} {Λ' Z : ℕ → Finset ℂ} (hR : IsQuasiSquarePartition μp ν s L a A R)
    (hΛ'mem : ∀ k w, w ∈ Λ' k ↔ w ∈ Λ ∧ w ∈ (R k).toSet) (hZΛ : ∀ k, Disjoint (Z k : Set ℂ) Λ)
    (hZdisj : Pairwise (Function.onFun Disjoint Z))
    (hZmom : ∀ k, ∀ j < m, ∑ w ∈ Z k, w ^ j =
      ∫ ζ, ζ ^ j ∂(μp.restrict (R k).toSet) - ∑ w ∈ Λ' k, w ^ j)
    (hZdist : ∀ k, ∀ w ∈ Z k, dist w (R k).centre ≤ B * massRadius ν (R k).centre)
    (hAB : A ≤ B') (hBB : B ≤ B') :
    Pairwise (Function.onFun Disjoint fun k ↦ Λ' k ∪ Z k) ∧
      (∀ k, ∀ j < m, ∫ ζ in (R k).toSet, ζ ^ j ∂μp = ∑ w ∈ Λ' k ∪ Z k, w ^ j) ∧
      ∀ k, ∀ w ∈ Λ' k ∪ Z k, dist w (R k).centre ≤ B' * massRadius ν (R k).centre := by
  have hΛ'Λ : ∀ k, (Λ' k : Set ℂ) ⊆ Λ := fun k w hw ↦ ((hΛ'mem k w).1 hw).1
  have hΛ'Z : ∀ k l, Disjoint (Λ' k) (Z l) := fun k l ↦ by
    rw [← Finset.disjoint_coe]
    exact Disjoint.mono_left (hΛ'Λ k) (hZΛ l).symm
  refine ⟨fun k l hkl ↦ ?_, fun k j hj ↦ ?_, fun k w hw ↦ ?_⟩
  · simp only [Function.onFun]
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨?_, hΛ'Z k l⟩, ⟨(hΛ'Z l k).symm, hZdisj hkl⟩⟩
    rw [← Finset.disjoint_coe]
    exact Disjoint.mono (fun w hw ↦ ((hΛ'mem k w).1 hw).2) (fun w hw ↦ ((hΛ'mem l w).1 hw).2)
      (hR.pairwise_disjoint hkl)
  · rw [Finset.sum_union (hΛ'Z k k), hZmom k j hj]
    ring
  · rcases Finset.mem_union.1 hw with h | h
    · exact (mem_closedBall.1 (hR.subset_closedBall k ((hΛ'mem k w).1 h).2)).trans
        (mul_le_mul_of_nonneg_right hAB (massRadius_nonneg ν _))
    · exact (hZdist k w h).trans (mul_le_mul_of_nonneg_right hBB (massRadius_nonneg ν _))

/-- The mass radius of `ofReal N⁻¹ • μp` and the partition cells (the cells are dense). -/
private lemma theorem41_dense {μp ν : Measure ℂ} {s L a A : ℝ} {R : ℕ → Box}
    (hR : IsQuasiSquarePartition μp ν s L a A R) :
    ∀ z, ∃ k, dist z (R k).centre ≤ A * massRadius ν (R k).centre := fun z ↦ by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hR.iUnion_eq.symm ▸ mem_univ z : z ∈ ⋃ k, (R k).toSet)
  exact ⟨k, hR.subset_closedBall k hk⟩

/-- A large `N` for Theorem 41. -/
private lemma theorem41_exists_N {ε a c₁ γ₁ s₀ : ℝ} {N₀ : ℕ} (hε : 0 < ε) (ha : 0 < a)
    (hc₁ : 0 < c₁) (hγ₁ : 0 < γ₁) :
    ∃ N : ℕ, 1 ≤ N ∧ (N₀ : ℝ) ≤ ε * N ∧ s₀ ≤ a * c₁ * (N : ℝ) ^ γ₁ := by
  have hev1 : ∀ᶠ n : ℕ in atTop, s₀ ≤ a * c₁ * (n : ℝ) ^ γ₁ :=
    (((tendsto_rpow_atTop hγ₁).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity : 0 < a * c₁)).eventually_ge_atTop s₀
  have hev2 : ∀ᶠ n : ℕ in atTop, (N₀ : ℝ) ≤ ε * n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop _
  obtain ⟨n, h1, h2, h3⟩ := ((eventually_ge_atTop 1).and (hev2.and hev1)).exists
  exact ⟨n, h1, h2, h3⟩

/-- The comparison of the scales of `μ₁ = (1-ε) μ`, `μp = μ₁/2π` and `ν = μp/N`. -/
private lemma theorem41_scales (Cd : ℝ≥0) {ε : ℝ} (h1ε : 0 < 1 - ε) {N : ℕ} (hN : (0 : ℝ) < N) :
    ∃ A₀ A₃ : ℝ, 0 < A₀ ∧ 0 < A₃ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      (∀ z, A₀⁻¹ * massRadius (ENNReal.ofReal (1 - ε) • μ) z ≤
          massRadius (ENNReal.ofReal (N : ℝ)⁻¹ • ENNReal.ofReal (1 / (2 * Real.pi)) •
            ENNReal.ofReal (1 - ε) • μ) z ∧
        massRadius (ENNReal.ofReal (N : ℝ)⁻¹ • ENNReal.ofReal (1 / (2 * Real.pi)) •
            ENNReal.ofReal (1 - ε) • μ) z ≤ A₀ * massRadius (ENNReal.ofReal (1 - ε) • μ) z) ∧
      (∀ z, massRadius (ENNReal.ofReal (1 - ε) • μ) z ≤ A₀ * massRadius
          (ENNReal.ofReal (N : ℝ)⁻¹ • ENNReal.ofReal (1 / (2 * Real.pi)) •
            ENNReal.ofReal (1 - ε) • μ) z) ∧
      ∀ z, massRadius (ENNReal.ofReal (N : ℝ)⁻¹ • ENNReal.ofReal (1 / (2 * Real.pi)) •
            ENNReal.ofReal (1 - ε) • μ) z ≤ A₀ * A₃ * massRadius μ z := by
  have hc₂ : 0 < (N : ℝ)⁻¹ * (1 / (2 * Real.pi)) := by positivity
  obtain ⟨A₀, hA₀, hcmp⟩ := massRadius_smul_comparison Cd _ hc₂
  obtain ⟨A₃, hA₃, hcmp₃⟩ := massRadius_smul_comparison Cd (1 - ε) h1ε
  have hA₀0 : 0 < A₀ := by linarith
  refine ⟨A₀, A₃, hA₀0, by linarith, fun μ hμ ↦ ?_⟩
  have hμ₁ : IsDoublingMeasure (ENNReal.ofReal (1 - ε) • μ) Cd :=
    hμ.smul (ENNReal.ofReal_pos.2 h1ε).ne' ENNReal.ofReal_ne_top
  generalize hνdef : ENNReal.ofReal (N : ℝ)⁻¹ • ENNReal.ofReal (1 / (2 * Real.pi)) •
    ENNReal.ofReal (1 - ε) • μ = ν
  have hν_eq : ν = ENNReal.ofReal ((N : ℝ)⁻¹ * (1 / (2 * Real.pi))) •
      ENNReal.ofReal (1 - ε) • μ := by
    rw [← hνdef, smul_smul, ← ENNReal.ofReal_mul (inv_pos.2 hN).le]
  have hρν : ∀ z, A₀⁻¹ * massRadius (ENNReal.ofReal (1 - ε) • μ) z ≤ massRadius ν z ∧
      massRadius ν z ≤ A₀ * massRadius (ENNReal.ofReal (1 - ε) • μ) z := fun z ↦ by
    rw [hν_eq]
    exact hcmp _ hμ₁ z
  refine ⟨hρν, fun z ↦ ?_, fun z ↦ ?_⟩
  · have h := (hρν z).1
    rw [inv_mul_le_iff₀ hA₀0] at h
    exact h
  · calc _ ≤ A₀ * massRadius (ENNReal.ofReal (1 - ε) • μ) z := (hρν z).2
      _ ≤ A₀ * (A₃ * massRadius μ z) := mul_le_mul_of_nonneg_left (hcmp₃ μ hμ z).2 hA₀0.le
      _ = A₀ * A₃ * massRadius μ z := by ring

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
            (infDist z {w | g w = 0} / massRadius (ENNReal.ofReal (1 - ε) • μ) z)) := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨δΛ, hδΛ, hΛsep⟩ := (isRhoSeparated_iff μ Λ).1 hsep
  /- Step 1: the parameters `ε` (weight `(1-ε)φ`) and the density level `1 - ε`. -/
  obtain ⟨ε, hε, hε1, hDp'⟩ := theorem41_eps hμ hD
  have h1ε : 0 < 1 - ε := by linarith
  /- Step 2: the measures `μ₁ = (1-ε)μ` (Laplacian of `(1-ε)φ`), `μp = μ₁/2π`, `ν = μp/N`. -/
  set μ₁ := ENNReal.ofReal (1 - ε) • μ
  have hμ₁ : IsDoublingMeasure μ₁ Cd :=
    hμ.smul (ENNReal.ofReal_pos.2 h1ε).ne' ENNReal.ofReal_ne_top
  have h2π : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  set μp := ENNReal.ofReal (1 / (2 * Real.pi)) • μ₁ with hμp_def
  have hμp : IsDoublingMeasure μp Cd :=
    hμ₁.smul (ENNReal.ofReal_pos.2 h2π).ne' ENNReal.ofReal_ne_top
  /- Step 3: constants, in this order (`m` before `N`). -/
  obtain ⟨L, a, A, hL, ha, -, hpart⟩ := remark3 Cd
  obtain ⟨s₀, -, hcnt⟩ := encard_inter_rhoRect_le hμp hDp' hL
  obtain ⟨m₀, hm₀⟩ := multiplier_of_balancedCells Cd a ha
  set m := max m₀ 1
  obtain ⟨N₀, hN₀1, hl15⟩ := lemma15 Cd m
  set K := (1 - ε) / ε
  obtain ⟨B, -, hl15B⟩ := hl15 A K
  set B' := max A B
  obtain ⟨c₁, γ₁, hc₁, hγ₁, hgrow⟩ := massRadius_inv_smul_ge Cd
  obtain ⟨N, hN1, hNN₀, hNs₀⟩ := theorem41_exists_N (N₀ := N₀) (s₀ := s₀) hε ha hc₁ hγ₁
  have hN : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨A₀, A₃, hA₀0, hA₃0, hsc⟩ := theorem41_scales Cd h1ε hN
  obtain ⟨hρν, hρ₁ν, hρνμ⟩ := hsc μ hμ
  set δ := min a (δΛ / (A₀ * A₃))
  obtain ⟨c₀, hc₀, hl15c⟩ := hl15B δ N (lt_min ha (div_pos hδΛ (mul_pos hA₀0 hA₃0)))
  obtain ⟨E, hE⟩ := isBalancedCells_of_partition Cd N
  obtain ⟨Cg, Rg, hCg, hmult⟩ := hm₀ m (le_max_left _ _) B' (max (N : ℝ) 0) E c₀ A hc₀
  /- Step 4: the partition of `μp` into cells of mass `N`. -/
  obtain ⟨R, hR⟩ := hpart μp hμp N hN
  set ν := ENNReal.ofReal (N : ℝ)⁻¹ • μp with hν_def
  have hν : IsDoublingMeasure ν Cd :=
    hμp.smul (ENNReal.ofReal_pos.2 (inv_pos.2 hN)).ne' ENNReal.ofReal_ne_top
  set c : ℕ → ℂ := fun k ↦ (R k).centre
  /- Steps 5–6: every cell is a large quasi-square, so it contains at most `(1-ε)N` points of
  `Λ`. -/
  have hcell : ∀ k, ((Λ ∩ (R k).toSet).encard : ℝ≥0∞) ≤ ENNReal.ofReal ((1 - ε) * N) :=
    theorem41_cell_bound hμp hR hcnt (fun z ↦ hgrow μp hμp N (by exact_mod_cast hN1) z) ha hNs₀
      h1ε
  obtain ⟨Λ', hΛ'mem, hΛ'card⟩ := theorem41_atoms (by positivity) hcell
  obtain ⟨Nk, hNk_bd, hNk_add, hcardK⟩ := theorem41_counts hε hε1 hNN₀ hΛ'card
  /- Step 7: the new nodes (Lemma 15, with prescribed atoms `Λ ∩ R_k`, avoiding `Λ`). -/
  have hΛν : IsRhoSeparatedWith ν δ Λ :=
    (isRhoSeparatedWith_of_massRadius_le (mul_pos hA₀0 hA₃0) hρνμ hΛsep).mono
      (min_le_right _ _) subset_rfl
  obtain ⟨Z, hZcard, hZdist, hZmom, hZdisj, hZΛ, hZsep⟩ :=
    hl15c ν hν c (fun k ↦ μp.restrict (R k).toSet) Λ' Nk Λ
      (fun k l hkl ↦ (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (le_max_of_le_left (massRadius_nonneg ν _))).trans (hR.separated k l hkl))
      (fun k ↦ by
        rw [Measure.restrict_apply' (Box.measurableSet_toSet _)]
        exact measure_mono_null (fun x hx ↦ hx.1 (hR.subset_closedBall k hx.2)) measure_empty)
      (fun k ↦ by
        rw [Measure.restrict_apply_univ, hR.measure_eq k, hNk_add k, ENNReal.ofReal_natCast])
      hNk_bd hcardK
      (fun k w hw ↦ mem_closedBall.1 (hR.subset_closedBall k ((hΛ'mem k w).1 hw).2)) hΛν
  /- Step 8: balanced cells with atoms `(Λ ∩ R_k) ∪ Z_k`. -/
  obtain ⟨hdisj, hmom, hΛatB'⟩ := theorem41_cell_facts hR hΛ'mem hZΛ hZdisj hZmom hZdist
    (le_max_left _ _) (le_max_right _ _)
  set Λat : ℕ → Finset ℂ := fun k ↦ Λ' k ∪ Z k
  have hμpν : μp ≤ ENNReal.ofReal N • ν := le_of_eq (by
    rw [hν_def, smul_smul, ← ENNReal.ofReal_mul hN.le, mul_inv_cancel₀ hN.ne',
      ENNReal.ofReal_one, one_smul])
  have hcells := hE μp ν hν hμpν N L a A B' R hR (le_max_left _ _) m Λat (le_max_right _ _)
    hΛatB' hdisj hmom
  /- Step 9: the multiplier for the weight `((1-ε)φ, μ₁)`. -/
  have := hμp.isLocallyFiniteMeasure
  obtain ⟨hatom, hΛatom⟩ := theorem41_atom_sets hΛ'mem hR.iUnion_eq
  obtain ⟨g, hgd, hgZ, hgdense, hgb⟩ := hmult ν hν (fun z ↦ (1 - ε) * φ z) μ₁
    (hφ.const_mul h1ε).weight c _ 0 Λat hcells
    (theorem41_dense hR)
    (fun k ↦ (Finset.card_pos.1 (by
      rw [hZcard k]
      have := (hNk_bd k).1
      omega)).mono Finset.subset_union_right)
    (hZsep.mono le_rfl hatom) (theorem41_hlap hR hμp_def h2π)
  /- Step 10: back to the scale `ρ₁ = ρ_{μ₁}`. -/
  have hsepμ₁ : IsRhoSeparatedWith μ₁ (c₀ / A₀) (atomSet Λat) :=
    isRhoSeparatedWith_of_massRadius_le hA₀0 hρ₁ν (hZsep.mono le_rfl hatom)
  obtain ⟨hdense₁, hbd₁⟩ := theorem41_rescale hμ₁ hA₀0 hCg
    (P := fun z ↦ Real.exp ((1 - ε) * φ z)) (fun z ↦ Real.exp_pos _) hρν hν.massRadius_pos hgZ
    hgdense hgb
  refine ⟨ε, g, max Rg 0 * A₀ + 1, Cg * A₀, hε, hε1, hgd, ?_, by positivity, ?_, hdense₁, hbd₁⟩
  · rw [hgZ]
    exact hΛatom
  · rw [hgZ]
    exact (isRhoSeparated_iff _ _).2 ⟨c₀ / A₀, div_pos hc₀ hA₀0, hsepμ₁⟩

/-! ## Sufficiency in Theorem B -/

/-- Subsets of interpolating sequences are interpolating (extend the data by `0`). -/
theorem IsInterpolating.mono {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ}
    (h : IsInterpolating φ μ p Λ') (hsub : Λ ⊆ Λ') : IsInterpolating φ μ p Λ := by
  intro v hv
  have hle : seqNorm φ p Λ' (Λ.indicator v) ≤ seqNorm φ p Λ v := by
    unfold seqNorm
    split_ifs with hp
    · refine iSup₂_le fun a _ ↦ ?_
      by_cases haΛ : a ∈ Λ
      · rw [Set.indicator_of_mem haΛ]
        exact le_iSup₂ (f := fun b _ ↦ ENNReal.ofReal (‖v b‖ * Real.exp (-φ b))) a haΛ
      · rw [Set.indicator_of_notMem haΛ, norm_zero, zero_mul, ENNReal.ofReal_zero]
        exact zero_le
    · rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p)) with hq | hq
      · rw [← hq, div_zero, ENNReal.rpow_zero, ENNReal.rpow_zero]
      · refine ENNReal.rpow_le_rpow (le_of_eq ?_) (by positivity)
        set G : ℂ → ℝ≥0∞ := fun a ↦
          ENNReal.ofReal (‖Λ.indicator v a‖ * Real.exp (-φ a)) ^ p.toReal with hG
        have hsupp : Function.support G ⊆ Λ := by
          intro a ha
          by_contra haΛ
          apply ha
          simp only [hG, Set.indicator_of_notMem haΛ, norm_zero, zero_mul, ENNReal.ofReal_zero]
          exact ENNReal.zero_rpow_of_pos hq
        rw [tsum_subtype_eq_of_support_subset (f := G) (hsupp.trans hsub),
          ← tsum_subtype_eq_of_support_subset (f := G) hsupp]
        refine tsum_congr fun a ↦ ?_
        simp only [hG, Set.indicator_of_mem a.property]
  obtain ⟨f, hf, hfv⟩ := h (Λ.indicator v) (hle.trans_lt hv)
  exact ⟨f, hf, fun a ha ↦ by rw [hfv a (hsub ha), Set.indicator_of_mem ha]⟩

/-- **Sufficiency in Theorem B** (p. 905: Theorem 41 and Lemma 38), for general doubling weights:
a `ρ`-separated `Λ` with `D⁺_{Δφ}(Λ) < 1/2π` is interpolating for `F^p_φ`, `1 ≤ p ≤ ∞`. -/
theorem interpolation_sufficiency {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) (hD : upperDensity μ Λ < criticalDensity)
    (p : ℝ≥0∞) (hp : 1 ≤ p) : IsInterpolating φ μ p Λ := by
  obtain ⟨ε, g, R, C, hε, hε1, hg, hΛ, hC, hsepg, hdense, hbd⟩ := theorem41 hφ hsep hD
  have hε1' : 0 < 1 - ε := by linarith
  have hφ₁ := hφ.const_mul hε1'
  have hε' : 0 < ε / (1 - ε) := div_pos hε hε1'
  have h38 := lemma38_int hφ₁ hg hC hsepg hdense hbd hε' hp
  have hw : (fun z ↦ (1 + ε / (1 - ε)) * ((fun z ↦ (1 - ε) * φ z) z)) = φ := by
    funext z
    field_simp
    ring
  have hm : ENNReal.ofReal (1 + ε / (1 - ε)) • ENNReal.ofReal (1 - ε) • μ = μ := by
    rw [smul_smul, ← ENNReal.ofReal_mul (by positivity),
      show (1 + ε / (1 - ε)) * (1 - ε) = 1 by field_simp; ring, ENNReal.ofReal_one, one_smul]
  rw [hw, hm] at h38
  exact h38.mono hΛ

end MMO
