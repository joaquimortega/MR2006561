/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Local
import MarcoMassanedaOrtega.Discretization

/-!
# M09 — The multiplier (paper, Theorem 17, pp. 880–881)

Blueprint: `blueprint/M09_Multiplier.md`.

* `IsMultiplierWith φ μ C R δ g`: `g` is a multiplier for `φ` with explicit constants: entire,
  zero set `ρ`-separated (`δ`) and `ρ`-dense (`R`), `|g| ≃ e^φ d(·, Z(g))/ρ` (`C`).
* `theorem17_strong`: the uniform construction (constants depending only on `Cd` and the
  separation `δ₀` of `Λ₀`), with zeros avoiding a given separated set `Λ₀`, `Z ∪ Λ₀` separated,
  and the counting bound
  `(1/2π) μ(D^{t - ε(t)}(z)) ≤ #(Z ∩ D̄^t(z)) ≤ (1/2π) μ(D^{t + ε(t)}(z))`,
  `ε(t) = C₁ (1 + t)^κ`, `κ < 1` (used by Lemma 37 and by §8).
* `IsMultiplierWith.replace_zero`: moving one zero; `theorem17_uniform` (prescribed zero `z₀`,
  uniform constants); `theorem17` (the main statement).
* `IsMultiplierWith.norm_deriv_bounds`: `|g'(λ)| ≃ e^{φ(λ)}/ρ(λ)` at the zeros (used by
  Lemma 38).
* `exists_countRho_ge`: a lower counting bound gives `#(Z ∩ D̄^r(z)) ≥ M` for some `r = r(M)`
  (used by Theorem 18).
* For §4 (M14): `IsMultiplierWith.isRhoSeparated`, `exists_isMultiplierWith_iff` (the bundled
  form with some constants `C, δ > 0` is equivalent to the unbundled fields of `theorem17`), and
  `theorem17_counting` (a multiplier whose zero set has the counting bound
  `(1/2π) μ(D^{(1-θ)t}(z)) ≤ #(Z ∩ D̄^t(z)) ≤ (1/2π) μ(D^{(1+θ)t}(z))` for `t ≥ t₀(θ)`; nets).

The construction uses the partitions of M05 (`Partition.lean`) and the cell-potential machinery
of M06 (`CellPotentials.lean`, `Discretization.lean`); the exact interface is listed in the
blueprint, §"Interface: needed from other modules".
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-- `g` is a **multiplier** for the weight `φ` (paper, Theorem 17 and p. 880), with explicit
constants: `g` is entire, its zero set `Z(g)` is `ρ`-separated with constant `δ` and `ρ`-dense
(`d(z, Z(g)) ≤ R ρ(z)`), and `C⁻¹ e^{φ(z)} d(z, Z(g))/ρ(z) ≤ |g(z)| ≤ C e^{φ(z)} d(z, Z(g))/ρ(z)`.
-/
structure IsMultiplierWith (φ : ℂ → ℝ) (μ : Measure ℂ) (C R δ : ℝ) (g : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ g
  separated : IsRhoSeparatedWith μ δ {w | g w = 0}
  dense : ∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z
  le_norm : ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖
  norm_le : ∀ z, ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z))

/-! ## Auxiliary lemmas -/

/-! Helpers shared with `Peak.lean` (namespace `MMO.M09`). -/

namespace M09

/-- A continuous inequality that holds off a countable set holds everywhere. -/
theorem le_of_forall_notMem_countable {f₁ f₂ : ℂ → ℝ} (h₁ : Continuous f₁)
    (h₂ : Continuous f₂) {S : Set ℂ} (hS : S.Countable) (h : ∀ z ∉ S, f₁ z ≤ f₂ z) (z : ℂ) :
    f₁ z ≤ f₂ z := by
  have hsub : closure Sᶜ ⊆ {z | f₁ z ≤ f₂ z} :=
    closure_minimal (fun z hz ↦ h z hz) (isClosed_le h₁ h₂)
  rw [(hS.dense_compl ℝ).closure_eq] at hsub
  exact hsub (mem_univ z)

/-- `g(z) = (z - a) · dslope g a z` at a zero `a` of `g`. -/
theorem eq_sub_mul_dslope {g : ℂ → ℂ} {a : ℂ} (ha : g a = 0) (z : ℂ) :
    g z = (z - a) * dslope g a z := by
  have h := sub_smul_dslope g a z
  rw [ha, sub_zero, smul_eq_mul] at h
  exact h.symm

/-- The divided difference of an entire function is entire. -/
theorem differentiable_dslope {g : ℂ → ℂ} (hg : Differentiable ℂ g) (a : ℂ) :
    Differentiable ℂ (dslope g a) :=
  differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 hg.differentiableOn)

end M09

/-- Monotonicity of `r ↦ μ(D^r(z))`. -/
private theorem measure_rhoBall_mono_radius (μ : Measure ℂ) (z : ℂ) {r r' : ℝ} (h : r ≤ r') :
    μ (rhoBall μ z r) ≤ μ (rhoBall μ z r') :=
  measure_mono (ball_subset_ball (mul_le_mul_of_nonneg_right h (massRadius_nonneg μ z)))

/-- The zero set of a multiplier with `δ > 0` is `ρ`-separated. -/
theorem IsMultiplierWith.isRhoSeparated {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hδ : 0 < δ) : IsRhoSeparated μ {w | g w = 0} :=
  ⟨δ, hδ, hg.separated⟩

/-- The constant of a multiplier (with `δ > 0`) is positive. -/
private theorem IsMultiplierWith.const_pos {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) (hδ : 0 < δ) :
    0 < C := by
  by_contra hC'
  have hC := not_lt.1 hC'
  have hz : ∀ z, g z = 0 := fun z ↦ by
    have hX : 0 ≤ Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z) :=
      mul_nonneg (Real.exp_pos _).le (div_nonneg infDist_nonneg (massRadius_nonneg μ z))
    exact norm_le_zero_iff.1 ((hg.norm_le z).trans (mul_nonpos_of_nonpos_of_nonneg hC hX))
  set s := massRadius μ 0
  have hs := hμ.massRadius_pos 0
  have hd : dist (0 : ℂ) ((δ / 2 * s : ℝ) : ℂ) = δ / 2 * s := by
    rw [dist_eq_norm, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hne : (0 : ℂ) ≠ ((δ / 2 * s : ℝ) : ℂ) := by
    intro h
    rw [← h, dist_self] at hd
    have : 0 < δ / 2 * s := by positivity
    linarith
  have h1 := hg.separated 0 (hz 0) _ (hz _) hne
  rw [hd] at h1
  have h2 : δ * s ≤ δ * max s (massRadius μ ((δ / 2 * s : ℝ) : ℂ)) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hδ.le
  have : 0 < δ * s := by positivity
  linarith

/-- **Bundled and unbundled multipliers**: `IsMultiplierWith` for some constants `C, δ > 0` is
equivalent to the fields of `theorem17` without the prescribed zero (entire, `ρ`-separated and
`ρ`-dense zero set, `|g| ≃ e^φ d(·, Z(g))/ρ`), the form in which §4 (M14) uses multipliers. -/
theorem exists_isMultiplierWith_iff {φ : ℂ → ℝ} {μ : Measure ℂ} {g : ℂ → ℂ} :
    (∃ C R δ : ℝ, 0 < C ∧ 0 < δ ∧ IsMultiplierWith φ μ C R δ g) ↔
      Differentiable ℂ g ∧ IsRhoSeparated μ {w | g w = 0} ∧
        (∃ R : ℝ, ∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ z,
          C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖ ∧
            ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) := by
  constructor
  · rintro ⟨C, R, δ, hC, hδ, hg⟩
    exact ⟨hg.differentiable, ⟨δ, hδ, hg.separated⟩, ⟨R, hg.dense⟩,
      ⟨C, hC, fun z ↦ ⟨hg.le_norm z, hg.norm_le z⟩⟩⟩
  · rintro ⟨hd, ⟨δ, hδ, hsep⟩, ⟨R, hR⟩, ⟨C, hC, hb⟩⟩
    exact ⟨C, R, δ, hC, hδ, ⟨hd, hsep, hR, fun z ↦ (hb z).1, fun z ↦ (hb z).2⟩⟩

/-- **Derivative of a multiplier at its zeros**: `|g'(a)| ≃ e^{φ(a)}/ρ(a)` (paper, p. 902,
"the growth condition of the multiplier gives `|f'(λ)| ≃ e^{φ(λ)}/ρ(λ)`"). -/
theorem IsMultiplierWith.norm_deriv_bounds {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ}
    {g : ℂ → ℂ} (hg : IsMultiplierWith φ μ C R δ g) (hφ : IsDoublingWeight φ μ) (hδ : 0 < δ)
    {a : ℂ} (ha : g a = 0) :
    C⁻¹ * (Real.exp (φ a) / massRadius μ a) ≤ ‖deriv g a‖ ∧
      ‖deriv g a‖ ≤ C * (Real.exp (φ a) / massRadius μ a) := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hρ := hμ.massRadius_pos
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hq : Continuous fun z ↦ Real.exp (φ z) / massRadius μ z :=
    (Real.continuous_exp.comp hφc).div hμ.continuous_massRadius fun z ↦ (hρ z).ne'
  have hds := M09.differentiable_dslope hg.differentiable a
  set s := massRadius μ a
  have hs := hρ a
  -- near `a`, the distance to the zero set is `|z - a|`
  have hnear : ∀ z, dist z a < δ / 2 * s → infDist z {w | g w = 0} = dist z a := by
    intro z hz
    refine le_antisymm (infDist_le_dist_of_mem ha) ((le_infDist ⟨a, ha⟩).2 fun y hy ↦ ?_)
    by_cases hya : y = a
    · rw [hya]
    · have h1 := hg.separated y hy a ha hya
      have h2 : δ * s ≤ δ * max (massRadius μ y) s :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le
      have h3 := dist_triangle y z a
      rw [dist_comm y z] at h3
      linarith
  have hev : ∀ᶠ z in 𝓝[≠] a, C⁻¹ * (Real.exp (φ z) / massRadius μ z) ≤ ‖dslope g a z‖ ∧
      ‖dslope g a z‖ ≤ C * (Real.exp (φ z) / massRadius μ z) := by
    have hball : ∀ᶠ z in 𝓝[≠] a, dist z a < δ / 2 * s :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds a (by positivity))
    filter_upwards [hball, self_mem_nhdsWithin] with z hz hza
    have hD : 0 < dist z a := dist_pos.2 hza
    have hgz : ‖g z‖ = dist z a * ‖dslope g a z‖ := by
      rw [M09.eq_sub_mul_dslope ha z, norm_mul, dist_eq_norm]
    have h1 := hg.le_norm z
    have h2 := hg.norm_le z
    rw [hnear z hz, hgz] at h1 h2
    constructor
    · refine le_of_mul_le_mul_left ?_ hD
      calc dist z a * (C⁻¹ * (Real.exp (φ z) / massRadius μ z))
          = C⁻¹ * (Real.exp (φ z) * (dist z a / massRadius μ z)) := by ring
        _ ≤ _ := h1
    · refine le_of_mul_le_mul_left ?_ hD
      calc dist z a * ‖dslope g a z‖ ≤ C * (Real.exp (φ z) * (dist z a / massRadius μ z)) := h2
        _ = dist z a * (C * (Real.exp (φ z) / massRadius μ z)) := by ring
  have hlim₁ : Tendsto (fun z ↦ C⁻¹ * (Real.exp (φ z) / massRadius μ z)) (𝓝[≠] a)
      (𝓝 (C⁻¹ * (Real.exp (φ a) / s))) :=
    ((continuous_const.mul hq).tendsto a).mono_left nhdsWithin_le_nhds
  have hlim₂ : Tendsto (fun z ↦ C * (Real.exp (φ z) / massRadius μ z)) (𝓝[≠] a)
      (𝓝 (C * (Real.exp (φ a) / s))) :=
    ((continuous_const.mul hq).tendsto a).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun z ↦ ‖dslope g a z‖) (𝓝[≠] a) (𝓝 ‖deriv g a‖) := by
    rw [← dslope_same g a]
    exact (hds.continuous.norm.tendsto a).mono_left nhdsWithin_le_nhds
  exact ⟨le_of_tendsto_of_tendsto hlim₁ hlim (hev.mono fun _ h ↦ h.1),
    le_of_tendsto_of_tendsto hlim hlim₂ (hev.mono fun _ h ↦ h.2)⟩

/-- **Many points in large discs** (paper, proof of Theorem 18, "for each `M` there exists `r`
such that `#(Σ ∩ B(λ, r)) ≳ M`"): a lower counting bound as in `theorem17_strong` gives
`#(Z ∩ D̄^r(z)) ≥ M` with `r = r(Cd, C₁, κ, M)`. -/
theorem exists_countRho_ge (Cd : ℝ≥0) (C₁ κ : ℝ) (hκ : κ < 1) (M : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (Z : Set ℂ) (z : ℂ),
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal (1 / (2 * Real.pi)) *
          μ (rhoBall μ z (t - C₁ * (1 + t) ^ κ)) ≤ (countRho μ Z z t : ℝ≥0∞)) →
        (M : ℕ∞) ≤ countRho μ Z z r := by
  obtain ⟨γ, A, hγ, hγ1, hA, hb⟩ := measure_rhoBall_bounds Cd
  set s₀ : ℝ := max 1 ((2 * Real.pi * M * A) ^ (1 / γ))
  set r : ℝ := max (2 * s₀ + 1) ((2 * |C₁|) ^ (1 / (1 - κ)))
  have hs₀ : 1 ≤ s₀ := le_max_left _ _
  have hr1 : 2 * s₀ + 1 ≤ r := le_max_left _ _
  have hr0 : 0 < r := by linarith
  have hκ' : 0 < 1 - κ := by linarith
  have hkey : s₀ ≤ r - C₁ * (1 + r) ^ κ := by
    have h1 : 2 * |C₁| ≤ (1 + r) ^ (1 - κ) := by
      calc 2 * |C₁| = ((2 * |C₁|) ^ (1 / (1 - κ))) ^ (1 - κ) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hκ'.ne', Real.rpow_one]
        _ ≤ r ^ (1 - κ) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hκ'.le
        _ ≤ (1 + r) ^ (1 - κ) := Real.rpow_le_rpow hr0.le (by linarith) hκ'.le
    have h2 : (1 + r) ^ (1 - κ) * (1 + r) ^ κ = 1 + r := by
      rw [← Real.rpow_add (by linarith)]
      simp
    have h3 : C₁ * (1 + r) ^ κ ≤ |C₁| * (1 + r) ^ κ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have h4 : 2 * |C₁| * (1 + r) ^ κ ≤ (1 + r) ^ (1 - κ) * (1 + r) ^ κ :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  refine ⟨r, hr0, fun μ hμ Z z hZ ↦ ?_⟩
  have hs₀γ : 2 * Real.pi * M * A ≤ s₀ ^ γ := by
    calc 2 * Real.pi * M * A = ((2 * Real.pi * M * A) ^ (1 / γ)) ^ γ := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one]
      _ ≤ s₀ ^ γ := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hγ.le
  have hmin : min (s₀ ^ γ) (s₀ ^ (1 / γ)) = s₀ ^ γ := by
    refine min_eq_left (Real.rpow_le_rpow_of_exponent_le hs₀ ?_)
    rw [le_div_iff₀ hγ]
    nlinarith
  have hball : μ (rhoBall μ z s₀) ≤ μ (rhoBall μ z (r - C₁ * (1 + r) ^ κ)) :=
    measure_mono (ball_subset_ball (mul_le_mul_of_nonneg_right hkey (massRadius_nonneg μ z)))
  have hlow := (hb μ hμ z s₀ (by linarith)).1
  rw [hmin] at hlow
  have hM : (M : ℝ≥0∞) ≤ (countRho μ Z z r : ℝ≥0∞) := by
    calc (M : ℝ≥0∞) = ENNReal.ofReal M := (ENNReal.ofReal_natCast M).symm
      _ ≤ ENNReal.ofReal (1 / (2 * Real.pi) * (A⁻¹ * s₀ ^ γ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show 1 / (2 * Real.pi) * (A⁻¹ * s₀ ^ γ) = s₀ ^ γ / (2 * Real.pi * A) by
            field_simp, le_div_iff₀ (by positivity)]
          linarith
      _ = ENNReal.ofReal (1 / (2 * Real.pi)) * ENNReal.ofReal (A⁻¹ * s₀ ^ γ) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (1 / (2 * Real.pi)) * μ (rhoBall μ z (r - C₁ * (1 + r) ^ κ)) := by
          gcongr
          exact hlow.trans hball
      _ ≤ _ := hZ r hr0.le
  rw [← ENat.toENNReal_coe] at hM
  exact ENat.toENNReal_le.1 hM

/-- Separation transfers between measures with comparable mass radii. -/
private theorem IsRhoSeparatedWith.of_massRadius_le {μ ν : Measure ℂ} {δ K : ℝ} {S : Set ℂ}
    (h : IsRhoSeparatedWith ν δ S) (hδ : 0 ≤ δ) (hK : 0 < K)
    (hρ : ∀ z, massRadius μ z ≤ K * massRadius ν z) : IsRhoSeparatedWith μ (δ / K) S := by
  intro x hx y hy hxy
  refine le_trans ?_ (h x hx y hy hxy)
  have hmax : max (massRadius μ x) (massRadius μ y) ≤
      K * max (massRadius ν x) (massRadius ν y) := by
    rw [mul_max_of_nonneg _ _ hK.le]
    exact max_le_max (hρ x) (hρ y)
  calc δ / K * max (massRadius μ x) (massRadius μ y)
      ≤ δ / K * (K * max (massRadius ν x) (massRadius ν y)) :=
        mul_le_mul_of_nonneg_left hmax (div_nonneg hδ hK.le)
    _ = δ * max (massRadius ν x) (massRadius ν y) := by field_simp

/-- Theorem 17 (strong form): the multiplier bounds for `μ` from those for the rescaled
measure `ν` (comparable radii). -/
private theorem theorem17_strong_fields {φ : ℂ → ℝ} {μ ν : Measure ℂ} {g : ℂ → ℂ} {S : Set ℂ}
    {Cg Rg A₀ : ℝ} (hρ : ∀ z, 0 < massRadius μ z) (hCg : 0 < Cg) (hA₀0 : 0 < A₀)
    (hρν : ∀ z, A₀⁻¹ * massRadius μ z ≤ massRadius ν z ∧
      massRadius ν z ≤ A₀ * massRadius μ z) (hν : ∀ z, 0 < massRadius ν z)
    (hgdense : ∀ z, ∃ w ∈ S, dist z w ≤ Rg * massRadius ν z)
    (hgb : ∀ z, Cg⁻¹ * (Real.exp (φ z) * (infDist z S / massRadius ν z)) ≤ ‖g z‖ ∧
      ‖g z‖ ≤ Cg * (Real.exp (φ z) * (infDist z S / massRadius ν z))) :
    (∀ z, ∃ w ∈ S, dist z w ≤ (max Rg 0 * A₀ + 1) * massRadius μ z) ∧
      (∀ z, (Cg * A₀)⁻¹ * (Real.exp (φ z) * (infDist z S / massRadius μ z)) ≤ ‖g z‖) ∧
      ∀ z, ‖g z‖ ≤ Cg * A₀ * (Real.exp (φ z) * (infDist z S / massRadius μ z)) := by
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨w, hw, hwz⟩ := hgdense z
    refine ⟨w, hw, hwz.trans ?_⟩
    calc Rg * massRadius ν z ≤ max Rg 0 * massRadius ν z :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (massRadius_nonneg ν z)
      _ ≤ max Rg 0 * (A₀ * massRadius μ z) :=
          mul_le_mul_of_nonneg_left (hρν z).2 (le_max_right _ _)
      _ ≤ (max Rg 0 * A₀ + 1) * massRadius μ z := by nlinarith [hρ z]
  · have h1 := (hgb z).1
    have hν0 := hν z
    calc (Cg * A₀)⁻¹ * (Real.exp (φ z) * (infDist z S / massRadius μ z))
        = Cg⁻¹ * (Real.exp (φ z) * (infDist z S / (A₀ * massRadius μ z))) := by
          rw [mul_inv]
          field_simp
      _ ≤ Cg⁻¹ * (Real.exp (φ z) * (infDist z S / massRadius ν z)) := by
          gcongr
          · exact infDist_nonneg
          · exact (hρν z).2
      _ ≤ ‖g z‖ := h1
  · have h2 := (hgb z).2
    calc ‖g z‖ ≤ Cg * (Real.exp (φ z) * (infDist z S / massRadius ν z)) := h2
      _ ≤ Cg * (Real.exp (φ z) * (infDist z S / (A₀⁻¹ * massRadius μ z))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
            hCg.le
          exact div_le_div_of_nonneg_left infDist_nonneg (mul_pos (inv_pos.2 hA₀0) (hρ z))
            (hρν z).1
      _ = Cg * A₀ * (Real.exp (φ z) * (infDist z S / massRadius μ z)) := by
          field_simp

/-- Theorem 17 (strong form), counting bound: each cell `R_k` carries as many zeros as its mass
(`μ'(R_k) = N`), and unions of cells compare with discs (Corollary 10). -/
private theorem theorem17_strong_count {μ μ' ν : Measure ℂ} {Gset : Set ℂ} {Rb : ℕ → Set ℂ}
    {Z : ℕ → Finset ℂ} {A₁ C₁ κ B' A₀ : ℝ} {c : ℕ → ℂ} (hρ : ∀ z, 0 < massRadius μ z)
    (hκ0 : 0 < κ) (hA₁ : 0 < A₁) (hC₁ : C₁ = 1 + 2 ^ κ * A₁)
    (hkey : ∀ I : Set ℕ, Measure.count (⋃ k ∈ I, (Z k : Set ℂ)) = μ' (⋃ k ∈ I, Rb k))
    (hcount_eq : ∀ z t, (countRho μ Gset z t : ℝ≥0∞) =
      Measure.count (Gset ∩ rhoClosedBall μ z t))
    (hZset : Gset = atomSet Z) (hμ'_def : μ' = ENNReal.ofReal (1 / (2 * Real.pi)) • μ)
    (hB' : 0 < B') (hρν : ∀ z, massRadius ν z ≤ A₀ * massRadius μ z)
    (hRB : ∀ k, Rb k ⊆ closedBall (c k) (B' * massRadius ν (c k)))
    (hZB : ∀ k, ∀ w ∈ Z k, dist w (c k) ≤ B' * massRadius ν (c k)) (hRuniv : (⋃ k, Rb k) = univ)
    (hcor : ∀ (R S : ℕ → Set ℂ) (c : ℕ → ℂ), (⋃ k, R k) = univ → (∀ k, R k ⊆ S k) →
      (∀ k, S k ⊆ closedBall (c k) (B' * A₀ * massRadius μ (c k))) → ∀ (z : ℂ) (s : ℝ), 0 ≤ s →
      (⋃ k ∈ {k | (S k ∩ rhoBall μ z s).Nonempty}, S k) ⊆
          rhoBall μ z (s + A₁ * (1 + s) ^ κ) ∧
        rhoBall μ z (s - A₁ * (1 + s) ^ κ) ⊆ ⋃ k ∈ {k | S k ⊆ rhoBall μ z s}, R k)
    (z : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (1 / (2 * Real.pi)) * μ (rhoBall μ z (t - C₁ * (1 + t) ^ κ)) ≤
        (countRho μ Gset z t : ℝ≥0∞) ∧
      (countRho μ Gset z t : ℝ≥0∞) ≤
        ENNReal.ofReal (1 / (2 * Real.pi)) * μ (rhoBall μ z (t + C₁ * (1 + t) ^ κ)) := by
  set S : ℕ → Set ℂ := fun k ↦ closedBall (c k) (B' * massRadius ν (c k))
  have hZS : ∀ k, (Z k : Set ℂ) ⊆ S k := fun k w hw ↦ hZB k w hw
  have hST : ∀ k, S k ⊆ closedBall (c k) (B' * A₀ * massRadius μ (c k)) := fun k ↦
    closedBall_subset_closedBall (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hρν _) hB'.le)
  have hcov := hcor Rb S c hRuniv hRB hST
  have hsmul : ∀ X, ENNReal.ofReal (1 / (2 * Real.pi)) * μ X = μ' X := fun X ↦ by
    rw [hμ'_def, smul_apply, smul_eq_mul]
  rw [hsmul, hsmul]
  have hRS := hRB
  rw [hcount_eq]
  have hρz := hρ z
  have hC₁A₁ : A₁ ≤ C₁ := by
    have h2κ : 1 ≤ (2 : ℝ) ^ κ := Real.one_le_rpow (by norm_num) hκ0.le
    rw [hC₁]; nlinarith
  have h1t : 1 ≤ (1 + t) ^ κ := Real.one_le_rpow (by linarith) hκ0.le
  constructor
  · obtain ⟨-, hlow⟩ := hcov z t ht
    calc μ' (rhoBall μ z (t - C₁ * (1 + t) ^ κ))
        ≤ μ' (rhoBall μ z (t - A₁ * (1 + t) ^ κ)) := by
          refine measure_mono (ball_subset_ball (mul_le_mul_of_nonneg_right ?_ hρz.le))
          nlinarith
      _ ≤ μ' (⋃ k ∈ {k | S k ⊆ rhoBall μ z t}, Rb k) := measure_mono hlow
      _ = Measure.count (⋃ k ∈ {k | S k ⊆ rhoBall μ z t}, (Z k : Set ℂ)) := (hkey _).symm
      _ ≤ Measure.count (Gset ∩ rhoClosedBall μ z t) := by
        refine measure_mono (iUnion₂_subset fun k hk w hw ↦ ⟨?_, ?_⟩)
        · show w ∈ Gset
          rw [hZset]
          exact mem_iUnion.2 ⟨k, hw⟩
        · exact ball_subset_closedBall (hk (hZS k hw))
  · obtain ⟨hup, -⟩ := hcov z (t + 1) (by linarith)
    have hrad : t + 1 + A₁ * (1 + (t + 1)) ^ κ ≤ t + C₁ * (1 + t) ^ κ := by
      have h2 : (1 + (t + 1)) ^ κ ≤ 2 ^ κ * (1 + t) ^ κ := by
        rw [← Real.mul_rpow (by norm_num) (by linarith)]
        exact Real.rpow_le_rpow (by linarith) (by linarith) hκ0.le
      have h3 : A₁ * (1 + (t + 1)) ^ κ ≤ A₁ * (2 ^ κ * (1 + t) ^ κ) :=
        mul_le_mul_of_nonneg_left h2 hA₁.le
      nlinarith
    calc Measure.count (Gset ∩ rhoClosedBall μ z t)
        ≤ Measure.count (⋃ k ∈ {k | (S k ∩ rhoBall μ z (t + 1)).Nonempty},
            (Z k : Set ℂ)) := by
          refine measure_mono fun w hw ↦ ?_
          obtain ⟨hw, hwz⟩ := hw
          have hw' : w ∈ atomSet Z := hZset ▸ hw
          obtain ⟨k, hk⟩ := mem_iUnion.1 hw'
          refine mem_biUnion (show k ∈ {k | (S k ∩ rhoBall μ z (t + 1)).Nonempty} from
            ⟨w, hZS k hk, ?_⟩) hk
          have hwz' : dist w z ≤ t * massRadius μ z := hwz
          change dist w z < (t + 1) * massRadius μ z
          nlinarith
      _ = μ' (⋃ k ∈ {k | (S k ∩ rhoBall μ z (t + 1)).Nonempty}, Rb k) := hkey _
      _ ≤ μ' (⋃ k ∈ {k | (S k ∩ rhoBall μ z (t + 1)).Nonempty}, S k) :=
          measure_mono (biUnion_mono subset_rfl fun k _ ↦ hRS k)
      _ ≤ μ' (rhoBall μ z (t + 1 + A₁ * (1 + (t + 1)) ^ κ)) := measure_mono hup
      _ ≤ μ' (rhoBall μ z (t + C₁ * (1 + t) ^ κ)) :=
          measure_mono (ball_subset_ball (mul_le_mul_of_nonneg_right hrad hρz.le))

/-- Theorem 17 (strong form): the distributional identity `∫ χ dμ = 2π ∑_k ∫ χ d(μ'|R_k)` for the
rescaled measure `μ' = (2π)⁻¹ μ` and a partition `(R_k)`. -/
private theorem theorem17_strong_hlap {μ μ' : Measure ℂ} {Rb : ℕ → Set ℂ}
    [IsLocallyFiniteMeasure μ'] (h2π : 0 < 1 / (2 * Real.pi))
    (hμ'_def : μ' = ENNReal.ofReal (1 / (2 * Real.pi)) • μ)
    (hsum : Measure.sum (fun k ↦ μ'.restrict (Rb k)) = μ') :
    ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      ∫ ζ, χ ζ ∂μ = 2 * Real.pi * ∑' k, (∫ ζ, χ ζ ∂((fun k ↦ μ'.restrict (Rb k)) k) -
        ∫ ζ, χ ζ ∂((0 : ℕ → Measure ℂ) k)) := by
  intro χ hχ hχc
  have hint : Integrable χ (Measure.sum fun k ↦ μ'.restrict (Rb k)) := by
    rw [hsum]
    exact hχ.continuous.integrable_of_hasCompactSupport hχc
  simp only [Pi.zero_apply, integral_zero_measure, sub_zero]
  rw [← integral_sum_measure hint, hsum, hμ'_def, integral_smul_measure,
    ENNReal.toReal_ofReal h2π.le, smul_eq_mul]
  field_simp

/-- Theorem 17 (strong form): comparison of the radii of `μ` and of `ν = c₂ μ`. -/
private theorem theorem17_strong_rescale {μ ν : Measure ℂ} {A₀ : ℝ} (hA₀0 : 0 < A₀)
    (hρν : ∀ z, A₀⁻¹ * massRadius μ z ≤ massRadius ν z ∧
      massRadius ν z ≤ A₀ * massRadius μ z) :
    ∀ z, massRadius μ z ≤ A₀ * massRadius ν z := fun z ↦ by
  have h := (hρν z).1
  rw [inv_mul_le_iff₀ hA₀0] at h
  exact h

/-- Theorem 17 (strong form): each cell `R_k` carries as many zeros as its `μ'`-mass. -/
private theorem theorem17_strong_hkey {μ' : Measure ℂ} {N : ℕ} {Z : ℕ → Finset ℂ}
    {Rb : ℕ → Set ℂ} (hZcard : ∀ k, (Z k).card = N)
    (hZdisj : Pairwise (Function.onFun Disjoint Z))
    (hRdisj : Pairwise (Function.onFun Disjoint Rb)) (hRm : ∀ k, MeasurableSet (Rb k))
    (hRmass : ∀ k, μ' (Rb k) = ENNReal.ofReal (N : ℝ)) (I : Set ℕ) :
    Measure.count (⋃ k ∈ I, (Z k : Set ℂ)) = μ' (⋃ k ∈ I, Rb k) := by
  rw [measure_biUnion I.to_countable (fun k _ l _ hkl ↦ Finset.disjoint_coe.2 (hZdisj hkl))
      (fun k _ ↦ (Z k).measurableSet),
    measure_biUnion I.to_countable (fun k _ l _ hkl ↦ hRdisj hkl) (fun k _ ↦ hRm k)]
  refine tsum_congr fun k ↦ ?_
  rw [Measure.count_apply_finset, hZcard, hRmass, ENNReal.ofReal_natCast]

/-- Theorem 17 (strong form): the counting function of the zero set of a continuous `g`. -/
private theorem theorem17_strong_count_eq {μ : Measure ℂ} {g : ℂ → ℂ} (hg : Continuous g)
    (z : ℂ) (t : ℝ) :
    (countRho μ {w | g w = 0} z t : ℝ≥0∞) =
      Measure.count ({w | g w = 0} ∩ rhoClosedBall μ z t) := by
  have hm : MeasurableSet ({w | g w = 0} ∩ rhoClosedBall μ z t) :=
    (isClosed_eq hg continuous_const).measurableSet.inter measurableSet_closedBall
  rw [Measure.count_apply hm]
  rfl

/-- Theorem 17 (strong form), conclusion: the multiplier `g` with zero set `atomSet Z` is a
multiplier for `μ`, its zeros avoid `Λ₀`, and `Z(g) ∪ Λ₀` is separated. -/
private theorem theorem17_strong_finish {φ : ℂ → ℝ} {μ ν : Measure ℂ} {g : ℂ → ℂ} {Λ₀ : Set ℂ}
    {Z : ℕ → Finset ℂ} {Cg Rg A₀ c₀ : ℝ} (hρ : ∀ z, 0 < massRadius μ z) (hCg : 0 < Cg)
    (hA₀0 : 0 < A₀) (hc₀ : 0 < c₀)
    (hρν : ∀ z, A₀⁻¹ * massRadius μ z ≤ massRadius ν z ∧ massRadius ν z ≤ A₀ * massRadius μ z)
    (hν : ∀ z, 0 < massRadius ν z) (hgd : Differentiable ℂ g)
    (hZset : {w | g w = 0} = atomSet Z)
    (hgdense : ∀ z, ∃ w ∈ atomSet Z, dist z w ≤ Rg * massRadius ν z)
    (hgb : ∀ z, Cg⁻¹ * (Real.exp (φ z) * (infDist z (atomSet Z) / massRadius ν z)) ≤ ‖g z‖ ∧
      ‖g z‖ ≤ Cg * (Real.exp (φ z) * (infDist z (atomSet Z) / massRadius ν z)))
    (hZΛ₀ : ∀ k, Disjoint (Z k : Set ℂ) Λ₀)
    (hZsep : IsRhoSeparatedWith ν c₀ (Λ₀ ∪ ⋃ k, (Z k : Set ℂ))) :
    IsMultiplierWith φ μ (Cg * A₀) (max Rg 0 * A₀ + 1) (c₀ / A₀) g ∧
      Disjoint {w | g w = 0} Λ₀ ∧ IsRhoSeparatedWith μ (c₀ / A₀) ({w | g w = 0} ∪ Λ₀) := by
  have hatom : atomSet Z ⊆ Λ₀ ∪ ⋃ k, (Z k : Set ℂ) := subset_union_right
  have hsepμ : IsRhoSeparatedWith μ (c₀ / A₀) (Λ₀ ∪ ⋃ k, (Z k : Set ℂ)) :=
    IsRhoSeparatedWith.of_massRadius_le hZsep hc₀.le hA₀0
      (theorem17_strong_rescale hA₀0 hρν)
  have hfields := theorem17_strong_fields (φ := φ) (S := atomSet Z) hρ hCg hA₀0 hρν hν
    hgdense hgb
  refine ⟨⟨hgd, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hZset]
    exact hsepμ.mono le_rfl hatom
  · intro z
    obtain ⟨w, hw, hwz⟩ := hfields.1 z
    exact ⟨w, show w ∈ {w | g w = 0} by rw [hZset]; exact hw, hwz⟩
  · intro z
    rw [hZset]
    exact hfields.2.1 z
  · intro z
    rw [hZset]
    exact hfields.2.2 z
  · rw [hZset]
    exact disjoint_iUnion_left.2 hZΛ₀
  · rw [hZset]
    exact hsepμ.mono le_rfl (union_subset hatom subset_union_left)

/-- **Theorem 17, uniform strong form.**  Given `δ₀ > 0`, with constants depending only on
`(Cd, δ₀)`: for every set `Λ₀` that is `ρ`-separated with constant `δ₀` there is a multiplier `g`
for `φ` whose zeros avoid `Λ₀`, such that `Z(g) ∪ Λ₀` is `ρ`-separated with constant `δ`
(depending only on `Cd, δ₀`), and whose zeros satisfy the counting bound
`(1/2π) μ(D^{t - ε(t)}(z)) ≤ #(Z(g) ∩ D̄^t(z)) ≤ (1/2π) μ(D^{t + ε(t)}(z))` with
`ε(t) = C₁ (1 + t)^κ`, `κ < 1`.

Proof: the cells `R_k` of a quasi-square partition for `μ'` are filled with the zeros given by
Lemma 15 (avoiding `Λ₀`), these zeros form balanced cells, and the multiplier comes from
`multiplier_of_balancedCells`; the counting bound compares unions of cells with discs
(Corollary 10). -/
theorem theorem17_strong (Cd : ℝ≥0) (δ₀ : ℝ) (hδ₀ : 0 < δ₀) :
    ∃ (C R δ C₁ κ : ℝ), 0 < C ∧ 0 < R ∧ 0 < δ ∧ 0 < C₁ ∧ 0 < κ ∧ κ < 1 ∧
      ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ Λ₀ : Set ℂ, IsRhoSeparatedWith μ δ₀ Λ₀ →
      ∃ g : ℂ → ℂ, IsMultiplierWith φ μ C R δ g ∧ Disjoint {w | g w = 0} Λ₀ ∧
        IsRhoSeparatedWith μ δ ({w | g w = 0} ∪ Λ₀) ∧
        ∀ (z : ℂ) (t : ℝ), 0 ≤ t →
          ENNReal.ofReal (1 / (2 * Real.pi)) * μ (rhoBall μ z (t - C₁ * (1 + t) ^ κ)) ≤
              (countRho μ {w | g w = 0} z t : ℝ≥0∞) ∧
            (countRho μ {w | g w = 0} z t : ℝ≥0∞) ≤
              ENNReal.ofReal (1 / (2 * Real.pi)) * μ (rhoBall μ z (t + C₁ * (1 + t) ^ κ)) := by
  /- Constants, in the order of their dependencies. -/
  obtain ⟨L, a, A, -, ha, hA, hpart⟩ := remark3 Cd
  obtain ⟨m₀, hm₀⟩ := multiplier_of_balancedCells Cd a ha
  set m := max m₀ 1
  obtain ⟨N, hN1, hl15⟩ := lemma15 Cd m
  obtain ⟨B, -, hl15B⟩ := hl15 A 1
  set B' := max A B
  have hB' : 0 < B' := lt_max_of_lt_left hA
  have hN : (0 : ℝ) < N := by exact_mod_cast hN1
  set c₂ : ℝ := (N : ℝ)⁻¹ * (1 / (2 * Real.pi))
  have hc₂ : 0 < c₂ := by positivity
  obtain ⟨A₀, hA₀, hcmp⟩ := massRadius_smul_comparison Cd c₂ hc₂
  have hA₀0 : 0 < A₀ := by linarith
  set δ := min a (δ₀ / A₀)
  have hδ : 0 < δ := lt_min ha (div_pos hδ₀ hA₀0)
  obtain ⟨c₀, hc₀, hl15c⟩ := hl15B δ N hδ
  obtain ⟨E, hE⟩ := isBalancedCells_of_partition Cd N
  obtain ⟨Cg, Rg, hCg, hmult⟩ := hm₀ m (le_max_left _ _) B' (max (N : ℝ) 0) E c₀ A hc₀
  obtain ⟨A₁, δ₁, hA₁, hδ₁, hδ₁1, hcor⟩ := corollary10 Cd (B' * A₀)
  set κ := 1 - δ₁
  have hκ0 : 0 < κ := by linarith
  set C₁ := 1 + 2 ^ κ * A₁
  refine ⟨Cg * A₀, max Rg 0 * A₀ + 1, c₀ / A₀, C₁, κ, by positivity, by positivity,
    by positivity, by positivity, hκ0, by linarith, ?_⟩
  /- The construction for a given weight. -/
  intro φ μ hφ hd Λ₀ hΛ₀
  have hμ := hφ.isDoublingMeasure hd
  have hρ := hμ.massRadius_pos
  have h2π : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  set μ' := ENNReal.ofReal (1 / (2 * Real.pi)) • μ with hμ'_def
  have hμ' : IsDoublingMeasure μ' Cd :=
    hμ.smul (ENNReal.ofReal_pos.2 h2π).ne' ENNReal.ofReal_ne_top
  obtain ⟨R, hR⟩ := hpart μ' hμ' N hN
  set ν := ENNReal.ofReal (N : ℝ)⁻¹ • μ' with hν_def
  have hν : IsDoublingMeasure ν Cd :=
    hμ'.smul (ENNReal.ofReal_pos.2 (inv_pos.2 hN)).ne' ENNReal.ofReal_ne_top
  have hν_eq : ν = ENNReal.ofReal c₂ • μ := by
    rw [hν_def, hμ'_def, smul_smul, ← ENNReal.ofReal_mul (inv_pos.2 hN).le]
  have hρν : ∀ z, A₀⁻¹ * massRadius μ z ≤ massRadius ν z ∧
      massRadius ν z ≤ A₀ * massRadius μ z := fun z ↦ by
    rw [hν_eq]
    exact hcmp μ hμ z
  set c : ℕ → ℂ := fun k ↦ (R k).centre
  have hΛ₀ν : IsRhoSeparatedWith ν δ Λ₀ :=
    (IsRhoSeparatedWith.of_massRadius_le hΛ₀ hδ₀.le hA₀0 fun z ↦ (hρν z).2).mono
      (min_le_right _ _) subset_rfl
  obtain ⟨Z, hZcard, hZdist, hZmom, hZdisj, hZΛ₀, hZsep⟩ :=
    hl15c ν hν c (fun k ↦ μ'.restrict (R k).toSet) (fun _ ↦ ∅) (fun _ ↦ N) Λ₀
      (fun k l hkl ↦ (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (le_max_of_le_left (massRadius_nonneg ν _))).trans (hR.separated k l hkl))
      (fun k ↦ by
        rw [Measure.restrict_apply' (Box.measurableSet_toSet _)]
        exact measure_mono_null (fun x hx ↦ hx.1 (hR.subset_closedBall k hx.2)) measure_empty)
      (fun k ↦ by
        rw [Measure.restrict_apply_univ, hR.measure_eq k, Finset.card_empty, add_zero,
          ENNReal.ofReal_natCast])
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ by simp [hN.le])
      (fun _ w hw ↦ absurd hw (Finset.notMem_empty w)) hΛ₀ν
  have hμ'ν : μ' ≤ ENNReal.ofReal N • ν := le_of_eq (by
    rw [hν_def, smul_smul, ← ENNReal.ofReal_mul hN.le, mul_inv_cancel₀ hN.ne',
      ENNReal.ofReal_one, one_smul])
  have hZB' : ∀ k, ∀ w ∈ Z k, dist w (c k) ≤ B' * massRadius ν (c k) := fun k w hw ↦
    (hZdist k w hw).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (massRadius_nonneg ν _))
  have hcells := hE μ' ν hν hμ'ν N L a A B' R hR (le_max_left _ _) m Z (le_max_right _ _) hZB'
    hZdisj (fun k j hj ↦ by
      rw [hZmom k j hj]
      simp)
  have := hμ'.isLocallyFiniteMeasure
  have hlap := theorem17_strong_hlap (Rb := fun k ↦ (R k).toSet) h2π hμ'_def hR.sum_restrict
  obtain ⟨g, hgd, hgZ, hgdense, hgb⟩ := hmult ν hν φ μ hφ.weight c _ 0 Z hcells
    (fun z ↦ by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hR.iUnion_eq.symm ▸ mem_univ z :
        z ∈ ⋃ k, (R k).toSet)
      exact ⟨k, hR.subset_closedBall k hk⟩)
    (fun k ↦ Finset.card_pos.1 (by rw [hZcard k]; exact hN1))
    (hZsep.mono le_rfl subset_union_right) hlap
  have hZset : {w | g w = 0} = atomSet Z := hgZ
  obtain ⟨hmul, hdisj, hsep⟩ := theorem17_strong_finish hρ hCg hA₀0 hc₀ hρν hν.massRadius_pos hgd
    hZset hgdense hgb hZΛ₀ hZsep
  refine ⟨g, hmul, hdisj, hsep, ?_⟩
  have hkey := theorem17_strong_hkey (Rb := fun k ↦ (R k).toSet) hZcard hZdisj
    hR.pairwise_disjoint (fun k ↦ Box.measurableSet_toSet _) hR.measure_eq
  have hRB : ∀ k, (R k).toSet ⊆ closedBall (c k) (B' * massRadius ν (c k)) := fun k ↦
    (hR.subset_closedBall k).trans (closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (massRadius_nonneg ν _)))
  exact fun z t ht ↦ theorem17_strong_count hρ hκ0 hA₁ rfl hkey
    (theorem17_strong_count_eq hgd.continuous) hZset hμ'_def hB' (fun z ↦ (hρν z).2) hRB hZB'
    hR.iUnion_eq (hcor μ hμ) z t ht

/-- **Multipliers with the counting bound** (nets, Lemma 37): a multiplier whose zero set `Z`
satisfies, for every `θ > 0` and `t ≥ t₀(θ)`,
`(1/2π) μ(D^{(1-θ)t}(z)) ≤ #(Z ∩ D̄^t(z)) ≤ (1/2π) μ(D^{(1+θ)t}(z))`. -/
theorem theorem17_counting {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) :
    ∃ (g : ℂ → ℂ) (C R δ : ℝ), 0 < C ∧ 0 < δ ∧ IsMultiplierWith φ μ C R δ g ∧
      ∀ θ : ℝ, 0 < θ → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t → ∀ z : ℂ,
        criticalDensity * μ (rhoBall μ z ((1 - θ) * t)) ≤ (countRho μ {w | g w = 0} z t : ℝ≥0∞) ∧
          (countRho μ {w | g w = 0} z t : ℝ≥0∞) ≤
            criticalDensity * μ (rhoBall μ z ((1 + θ) * t)) := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨C, R, δ, C₁, κ, hC, -, hδ, hC₁, hκ, hκ1, H⟩ := theorem17_strong Cd 1 one_pos
  obtain ⟨g, hg, -, -, hcount⟩ := H φ μ hφ hd ∅ (fun a ha ↦ ha.elim)
  refine ⟨g, C, R, δ, hC, hδ, hg, fun θ hθ ↦ ?_⟩
  have hκ' : 0 < 1 - κ := by linarith
  set t₀ : ℝ := max 1 ((2 ^ κ * C₁ / θ) ^ (1 / (1 - κ)))
  refine ⟨t₀, lt_of_lt_of_le one_pos (le_max_left _ _), fun t ht z ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := by linarith
  have hε : C₁ * (1 + t) ^ κ ≤ θ * t := by
    have ha : (1 + t) ^ κ ≤ 2 ^ κ * t ^ κ := by
      rw [← Real.mul_rpow (by norm_num) ht0.le]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hκ.le
    have hb : 2 ^ κ * C₁ / θ ≤ t ^ (1 - κ) := by
      calc 2 ^ κ * C₁ / θ = ((2 ^ κ * C₁ / θ) ^ (1 / (1 - κ))) ^ (1 - κ) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hκ'.ne', Real.rpow_one]
        _ ≤ t ^ (1 - κ) :=
            Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans ht) hκ'.le
    have hc : t ^ (1 - κ) * t ^ κ = t := by
      rw [← Real.rpow_add ht0]
      simp
    have hb' : 2 ^ κ * C₁ ≤ θ * t ^ (1 - κ) := by
      rw [div_le_iff₀ hθ] at hb
      linarith
    calc C₁ * (1 + t) ^ κ ≤ C₁ * (2 ^ κ * t ^ κ) := mul_le_mul_of_nonneg_left ha hC₁.le
      _ = (2 ^ κ * C₁) * t ^ κ := by ring
      _ ≤ (θ * t ^ (1 - κ)) * t ^ κ := mul_le_mul_of_nonneg_right hb' (by positivity)
      _ = θ * t := by rw [mul_assoc, hc]
  obtain ⟨h1, h2⟩ := hcount z t ht0.le
  refine ⟨le_trans ?_ h1, h2.trans ?_⟩
  · exact mul_le_mul' le_rfl (measure_rhoBall_mono_radius μ z (by linarith))
  · exact mul_le_mul' le_rfl (measure_rhoBall_mono_radius μ z (by linarith))

/-- Geometry of moving one zero, first inequality: `|z - w| d(z, Z) ≤ G₀ |z - a| d(z, Z̃)`. -/
private theorem infDist_replace_left {μ : Measure ℂ} {Z : Set ℂ} {a w : ℂ} {δ K G₀ : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (hG2 : 2 ≤ G₀) (hGδ : 6 * K ≤ G₀ * δ) (ha : a ∈ Z)
    (hsep : IsRhoSeparatedWith μ δ Z) (hwa : dist w a ≤ K * massRadius μ a) (z : ℂ) :
    dist z w * infDist z Z ≤ G₀ * dist z a * infDist z (insert w (Z \ {a})) := by
  set s := massRadius μ a
  set D := dist z a
  set Dw := dist z w with hDw_def
  set Z' := insert w (Z \ {a}) with hZ'_def
  have hD0 : 0 ≤ D := dist_nonneg
  have hDw0 : 0 ≤ Dw := dist_nonneg
  have hs0 : 0 ≤ s := massRadius_nonneg μ a
  have hd_le : infDist z Z ≤ D := infDist_le_dist_of_mem ha
  have hd0 : 0 ≤ infDist z Z := infDist_nonneg
  have hd'_le : infDist z Z' ≤ Dw := infDist_le_dist_of_mem (mem_insert w _)
  have hd'0 : 0 ≤ infDist z Z' := infDist_nonneg
  have htri1 : Dw ≤ D + K * s := by
    have := dist_triangle z a w
    rw [dist_comm a w] at this
    linarith
  have hconvU : ∀ x, δ * s ≤ 2 * x → 3 * K * s ≤ G₀ * x := by
    intro x hx
    refine le_of_mul_le_mul_left ?_ hδ
    calc δ * (3 * K * s) = 3 * K * (δ * s) := by ring
      _ ≤ 3 * K * (2 * x) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = (6 * K) * x := by ring
      _ ≤ (G₀ * δ) * x := by
          refine mul_le_mul_of_nonneg_right hGδ ?_
          nlinarith
      _ = δ * (G₀ * x) := by ring
  rcases hD0.eq_or_lt with hD | hD
  · have h0 : infDist z Z = 0 := le_antisymm (by rw [hD]; exact hd_le) hd0
    rw [h0, ← hD]
    simp
  have key : ∀ y ∈ Z', Dw * infDist z Z ≤ G₀ * D * dist z y := by
    intro y hy
    rcases hy with rfl | ⟨hyZ, hya⟩
    · calc Dw * infDist z Z ≤ Dw * D := mul_le_mul_of_nonneg_left hd_le hDw0
        _ ≤ G₀ * D * Dw := by nlinarith [mul_nonneg hD0 hDw0]
    · have hya' : y ≠ a := hya
      have hdy : infDist z Z ≤ dist z y := infDist_le_dist_of_mem hyZ
      have hsepy : δ * s ≤ dist y a :=
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le).trans (hsep y hyZ a ha hya')
      have htri3 : dist y a ≤ dist z y + D := by
        have := dist_triangle y z a
        rw [dist_comm y z] at this
        linarith
      have hzy0 : 0 ≤ dist z y := dist_nonneg
      by_cases hfar : 2 * K * s ≤ D
      · have hDw2 : Dw ≤ 2 * D := by linarith
        calc Dw * infDist z Z ≤ (2 * D) * dist z y := mul_le_mul hDw2 hdy hd0 (by linarith)
          _ ≤ G₀ * D * dist z y := by
              refine mul_le_mul_of_nonneg_right ?_ hzy0
              nlinarith
      · have hDw : Dw ≤ 3 * K * s := by linarith
        by_cases hy2 : δ * s ≤ 2 * dist z y
        · calc Dw * infDist z Z ≤ (3 * K * s) * D := mul_le_mul hDw hd_le hd0 (by positivity)
            _ ≤ (G₀ * dist z y) * D := mul_le_mul_of_nonneg_right (hconvU _ hy2) hD0
            _ = G₀ * D * dist z y := by ring
        · have hDbig : δ * s ≤ 2 * D := by linarith
          calc Dw * infDist z Z ≤ (3 * K * s) * dist z y :=
                mul_le_mul hDw hdy hd0 (by positivity)
            _ ≤ (G₀ * D) * dist z y := mul_le_mul_of_nonneg_right (hconvU _ hDbig) hzy0
  have hne : Z'.Nonempty := ⟨w, mem_insert w _⟩
  have h1 : Dw * infDist z Z / (G₀ * D) ≤ infDist z Z' := by
    rw [le_infDist hne]
    intro y hy
    rw [div_le_iff₀ (by positivity)]
    linarith [key y hy]
  rw [div_le_iff₀ (by positivity)] at h1
  linarith

/-- Geometry of moving one zero, second inequality: `|z - a| d(z, Z̃) ≤ G₀ |z - w| d(z, Z)`. -/
private theorem infDist_replace_right {μ : Measure ℂ} {Z : Set ℂ} {a w : ℂ} {δ' K Λ G₀ : ℝ}
    (hδ' : 0 < δ') (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) (hG2 : 2 ≤ G₀) (hGδ' : 4 * K * Λ ≤ G₀ * δ')
    (ha : a ∈ Z) (hsep' : IsRhoSeparatedWith μ δ' (insert w (Z \ {a})))
    (hwZ : w ∈ Z → w = a) (hwa : dist w a ≤ K * massRadius μ a)
    (hρw : massRadius μ a ≤ Λ * massRadius μ w) (z : ℂ) :
    dist z a * infDist z (insert w (Z \ {a})) ≤ G₀ * dist z w * infDist z Z := by
  set s := massRadius μ a
  set D := dist z a
  set Dw := dist z w
  set Z' := insert w (Z \ {a})
  have hD0 : 0 ≤ D := dist_nonneg
  have hDw0 : 0 ≤ Dw := dist_nonneg
  have hs0 : 0 ≤ s := massRadius_nonneg μ a
  have hd'_le : infDist z Z' ≤ Dw := infDist_le_dist_of_mem (mem_insert w _)
  have hd'0 : 0 ≤ infDist z Z' := infDist_nonneg
  have htri2 : D ≤ Dw + K * s := by
    have := dist_triangle z w a
    linarith
  have hconvL : ∀ x, 0 ≤ x → δ' * s ≤ 2 * Λ * x → 2 * K * s ≤ G₀ * x := by
    intro x hx0 hx
    refine le_of_mul_le_mul_left ?_ hδ'
    calc δ' * (2 * K * s) = 2 * K * (δ' * s) := by ring
      _ ≤ 2 * K * (2 * Λ * x) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = (4 * K * Λ) * x := by ring
      _ ≤ (G₀ * δ') * x := mul_le_mul_of_nonneg_right hGδ' hx0
      _ = δ' * (G₀ * x) := by ring
  rcases hDw0.eq_or_lt with hDw | hDw
  · have h0 : infDist z Z' = 0 := le_antisymm (by rw [hDw]; exact hd'_le) hd'0
    rw [h0, ← hDw]
    simp
  have key : ∀ y ∈ Z, D * infDist z Z' ≤ G₀ * Dw * dist z y := by
    intro y hy
    by_cases hya : y = a
    · rw [hya]
      calc D * infDist z Z' ≤ D * Dw := mul_le_mul_of_nonneg_left hd'_le hD0
        _ ≤ G₀ * Dw * D := by nlinarith [mul_nonneg hD0 hDw0]
    · have hyZ' : y ∈ Z' := mem_insert_of_mem _ ⟨hy, hya⟩
      have hdy : infDist z Z' ≤ dist z y := infDist_le_dist_of_mem hyZ'
      have hyw : y ≠ w := fun h ↦ hya (h ▸ hwZ (h ▸ hy))
      have hsepy : δ' * s ≤ Λ * dist y w := by
        have h1 : δ' * massRadius μ w ≤ dist y w :=
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hδ'.le).trans
            (hsep' y hyZ' w (mem_insert w _) hyw)
        calc δ' * s ≤ δ' * (Λ * massRadius μ w) := mul_le_mul_of_nonneg_left hρw hδ'.le
          _ = Λ * (δ' * massRadius μ w) := by ring
          _ ≤ Λ * dist y w := mul_le_mul_of_nonneg_left h1 hΛ
      have htri3 : dist y w ≤ dist z y + Dw := by
        have := dist_triangle y z w
        rw [dist_comm y z] at this
        linarith
      have hzy0 : 0 ≤ dist z y := dist_nonneg
      by_cases hfar : 2 * K * s ≤ D
      · have hD2 : D ≤ 2 * Dw := by linarith
        calc D * infDist z Z' ≤ (2 * Dw) * dist z y := mul_le_mul hD2 hdy hd'0 (by linarith)
          _ ≤ G₀ * Dw * dist z y := by
              refine mul_le_mul_of_nonneg_right ?_ hzy0
              nlinarith
      · by_cases hy2 : δ' * s ≤ 2 * Λ * dist z y
        · calc D * infDist z Z' ≤ (2 * K * s) * Dw :=
                mul_le_mul (by linarith) hd'_le hd'0 (by positivity)
            _ ≤ (G₀ * dist z y) * Dw := mul_le_mul_of_nonneg_right (hconvL _ hzy0 hy2) hDw0
            _ = G₀ * Dw * dist z y := by ring
        · have hDwbig : δ' * s ≤ 2 * Λ * Dw := by nlinarith
          calc D * infDist z Z' ≤ (2 * K * s) * dist z y :=
                mul_le_mul (by linarith) hdy hd'0 (by positivity)
            _ ≤ (G₀ * Dw) * dist z y := mul_le_mul_of_nonneg_right (hconvL _ hDw0 hDwbig) hzy0
  have hne : Z.Nonempty := ⟨a, ha⟩
  have h1 : D * infDist z Z' / (G₀ * Dw) ≤ infDist z Z := by
    rw [le_infDist hne]
    intro y hy
    rw [div_le_iff₀ (by positivity)]
    linarith [key y hy]
  rw [div_le_iff₀ (by positivity)] at h1
  linarith

/-- **Geometry of moving one zero**: if `a ∈ Z` is moved to `w` with `|w - a| ≤ K ρ(a)`, then
`|z - w| d(z, Z) ≤ G₀ |z - a| d(z, Z̃)` and `|z - a| d(z, Z̃) ≤ G₀ |z - w| d(z, Z)`, with
`Z̃ = (Z \ {a}) ∪ {w}`. -/
private theorem infDist_replace_point_bounds {μ : Measure ℂ} {Z : Set ℂ} {a w : ℂ}
    {δ δ' K Λ G₀ : ℝ}
    (hδ : 0 < δ) (hδ' : 0 < δ') (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) (hG2 : 2 ≤ G₀)
    (hGδ : 6 * K ≤ G₀ * δ) (hGδ' : 4 * K * Λ ≤ G₀ * δ') (ha : a ∈ Z)
    (hsep : IsRhoSeparatedWith μ δ Z) (hsep' : IsRhoSeparatedWith μ δ' (insert w (Z \ {a})))
    (hwZ : w ∈ Z → w = a) (hwa : dist w a ≤ K * massRadius μ a)
    (hρw : massRadius μ a ≤ Λ * massRadius μ w) (z : ℂ) :
    dist z w * infDist z Z ≤ G₀ * dist z a * infDist z (insert w (Z \ {a})) ∧
      dist z a * infDist z (insert w (Z \ {a})) ≤ G₀ * dist z w * infDist z Z :=
  ⟨infDist_replace_left hδ hK hG2 hGδ ha hsep hwa z,
    infDist_replace_right hδ' hK hΛ hG2 hGδ' ha hsep' hwZ hwa hρw z⟩

/-- Moving one zero: `g̃(z) |z - a| = |z - w| |g(z)|` with `g̃ = (z - w) · dslope g a`. -/
private theorem replace_zero_hoff {g : ℂ → ℂ} {a w : ℂ} (ha : g a = 0) (z : ℂ) :
    ‖(z - w) * dslope g a z‖ * dist z a = dist z w * ‖g z‖ := by
  rw [M09.eq_sub_mul_dslope ha z, norm_mul, norm_mul, dist_eq_norm, dist_eq_norm]
  ring

/-- Moving one zero: the lower bound for `g̃` off `a`. -/
private theorem replace_zero_hlow {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ G₀ : ℝ} {g : ℂ → ℂ}
    {a w : ℂ} {Z' : Set ℂ} (hg : IsMultiplierWith φ μ C R δ g) (hρ : ∀ z, 0 < massRadius μ z)
    (hC : 0 < C) (hG0 : 0 < G₀) (ha : g a = 0)
    (hgeom : ∀ z, dist z a * infDist z Z' ≤ G₀ * dist z w * infDist z {z | g z = 0}) (z : ℂ)
    (hza : z ≠ a) :
    (max C 1 * G₀)⁻¹ * (Real.exp (φ z) * (infDist z Z' / massRadius μ z)) ≤
      ‖(z - w) * dslope g a z‖ := by
  have hCinv : (max C 1 * G₀)⁻¹ * G₀ ≤ C⁻¹ := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hG0.ne', mul_one]
    exact inv_anti₀ hC (le_max_left _ _)
  have hC'' : 0 < max C 1 * G₀ := mul_pos (lt_max_of_lt_right one_pos) hG0
  have hD : 0 < dist z a := dist_pos.2 hza
  have hE : 0 ≤ Real.exp (φ z) / massRadius μ z := (div_pos (Real.exp_pos _) (hρ z)).le
  have h1 := hg.le_norm z
  have hL := hgeom z
  refine le_of_mul_le_mul_right ?_ hD
  rw [replace_zero_hoff ha z]
  calc (max C 1 * G₀)⁻¹ * (Real.exp (φ z) * (infDist z Z' / massRadius μ z)) * dist z a
      = (max C 1 * G₀)⁻¹ * (Real.exp (φ z) / massRadius μ z) * (dist z a * infDist z Z') := by
        ring
    _ ≤ (max C 1 * G₀)⁻¹ * (Real.exp (φ z) / massRadius μ z) * (G₀ * dist z w *
          infDist z {z | g z = 0}) :=
        mul_le_mul_of_nonneg_left hL (mul_nonneg (inv_nonneg.2 hC''.le) hE)
    _ = ((max C 1 * G₀)⁻¹ * G₀) * (dist z w * (Real.exp (φ z) / massRadius μ z) *
          infDist z {z | g z = 0}) := by ring
    _ ≤ C⁻¹ * (dist z w * (Real.exp (φ z) / massRadius μ z) * infDist z {z | g z = 0}) :=
        mul_le_mul_of_nonneg_right hCinv (mul_nonneg (mul_nonneg dist_nonneg hE) infDist_nonneg)
    _ = dist z w * (C⁻¹ * (Real.exp (φ z) * (infDist z {z | g z = 0} / massRadius μ z))) := by
        ring
    _ ≤ dist z w * ‖g z‖ := mul_le_mul_of_nonneg_left h1 dist_nonneg

/-- Moving one zero: the upper bound for `g̃` off `a`. -/
private theorem replace_zero_hup {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ G₀ : ℝ} {g : ℂ → ℂ}
    {a w : ℂ} {Z' : Set ℂ} (hg : IsMultiplierWith φ μ C R δ g) (hρ : ∀ z, 0 < massRadius μ z)
    (hC : 0 < C) (hG0 : 0 < G₀) (ha : g a = 0)
    (hgeom : ∀ z, dist z w * infDist z {z | g z = 0} ≤ G₀ * dist z a * infDist z Z') (z : ℂ)
    (hza : z ≠ a) :
    ‖(z - w) * dslope g a z‖ ≤
      max C 1 * G₀ * (Real.exp (φ z) * (infDist z Z' / massRadius μ z)) := by
  have hCG : C * G₀ ≤ max C 1 * G₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) hG0.le
  have hD : 0 < dist z a := dist_pos.2 hza
  have hE : 0 ≤ Real.exp (φ z) / massRadius μ z := (div_pos (Real.exp_pos _) (hρ z)).le
  have h2 := hg.norm_le z
  have hU := hgeom z
  refine le_of_mul_le_mul_right ?_ hD
  rw [replace_zero_hoff ha z]
  calc dist z w * ‖g z‖ ≤ dist z w * (C * (Real.exp (φ z) * (infDist z {z | g z = 0} /
        massRadius μ z))) := mul_le_mul_of_nonneg_left h2 dist_nonneg
    _ = C * (Real.exp (φ z) / massRadius μ z) * (dist z w * infDist z {z | g z = 0}) := by ring
    _ ≤ C * (Real.exp (φ z) / massRadius μ z) * (G₀ * dist z a * infDist z Z') :=
        mul_le_mul_of_nonneg_left hU (mul_nonneg hC.le hE)
    _ = (C * G₀) * ((Real.exp (φ z) / massRadius μ z) * infDist z Z' * dist z a) := by ring
    _ ≤ (max C 1 * G₀) * ((Real.exp (φ z) / massRadius μ z) * infDist z Z' * dist z a) :=
        mul_le_mul_of_nonneg_right hCG (mul_nonneg (mul_nonneg hE infDist_nonneg) hD.le)
    _ = max C 1 * G₀ * (Real.exp (φ z) * (infDist z Z' / massRadius μ z)) * dist z a := by ring

/-- Moving one zero: the zero set of `(z - w) · dslope g a`. -/
private theorem replace_zero_mem {g : ℂ → ℂ} {a w : ℂ} (ha : g a = 0) (hderiv : deriv g a ≠ 0)
    (x : ℂ) : (x - w) * dslope g a x = 0 ↔ x ∈ insert w ({z | g z = 0} \ {a}) := by
  rw [mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      by_cases hxa : x = a
      · rw [hxa, dslope_same] at h
        exact absurd h hderiv
      · refine ⟨?_, hxa⟩
        change g x = 0
        rw [M09.eq_sub_mul_dslope ha x, h, mul_zero]
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · right
      have h1' : g x = 0 := h1
      have h2' : x ≠ a := h2
      rw [M09.eq_sub_mul_dslope ha x] at h1'
      exact (mul_eq_zero.1 h1').resolve_left (sub_ne_zero.2 h2')

/-- **Moving one zero of a multiplier.**  If `g` is a multiplier, `a` a zero of `g`, `w` a point
with `|w - a| ≤ K ρ(a)` that is not another zero of `g`, and `(Z(g) \ {a}) ∪ {w}` is separated
with constant `δ'`, then `(z - w) · (g(z)/(z - a))` is a multiplier, with constants depending
only on `Cd, C, R, δ, K, δ'`. -/
theorem IsMultiplierWith.replace_zero (Cd : ℝ≥0) (C R δ K δ' : ℝ) (hδ : 0 < δ) (hδ' : 0 < δ') :
    ∃ C' R' : ℝ, 0 < C' ∧ 0 < R' ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ g : ℂ → ℂ, IsMultiplierWith φ μ C R δ g →
      ∀ a w : ℂ, g a = 0 → dist w a ≤ K * massRadius μ a → (g w = 0 → w = a) →
        IsRhoSeparatedWith μ δ' (insert w ({z | g z = 0} \ {a})) →
        IsMultiplierWith φ μ C' R' δ' (fun z ↦ (z - w) * dslope g a z) := by
  obtain ⟨A₃, γ, hA₃, -, hc3⟩ := corollary3 Cd
  set Kp := max K 0
  set Rp := max R 0
  set Λ := A₃ * max K 1 ^ γ
  have hΛ : 0 < Λ := by positivity
  set G₀ := max 2 (max (6 * Kp / δ) (4 * Kp * Λ / δ'))
  have hG2 : 2 ≤ G₀ := le_max_left _ _
  have hGδ : 6 * Kp ≤ G₀ * δ := by
    have : 6 * Kp / δ ≤ G₀ := (le_max_left _ _).trans (le_max_right _ _)
    rwa [div_le_iff₀ hδ] at this
  have hGδ' : 4 * Kp * Λ ≤ G₀ * δ' := by
    have : 4 * Kp * Λ / δ' ≤ G₀ := (le_max_right _ _).trans (le_max_right _ _)
    rwa [div_le_iff₀ hδ'] at this
  have hG0 : 0 < G₀ := by linarith
  have hRp0 : 0 ≤ Rp := le_max_right _ _
  have hKp0 : 0 ≤ Kp := le_max_right _ _
  refine ⟨max C 1 * G₀, Rp + Kp * (1 + Rp) + 1, by positivity, by positivity, ?_⟩
  intro φ μ hφ hd g hg a w ha hwa hw hsep
  have hμ := hφ.isDoublingMeasure hd
  have hρ := hμ.massRadius_pos
  have hC := hg.const_pos hμ hδ
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  set s := massRadius μ a with hs_def
  have hs := hρ a
  have hK : 0 ≤ K := by nlinarith [dist_nonneg (x := w) (y := a)]
  have hKK : Kp = K := max_eq_left hK
  rw [hKK] at hGδ hGδ'
  have hρw : s ≤ Λ * massRadius μ w := by
    have hdist : dist a w ≤ max K 1 * s := by
      rw [dist_comm]
      exact hwa.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le)
    have h := (hc3 μ hμ a w (max K 1) (le_max_right _ _) hdist).2
    rwa [div_le_iff₀ (hρ w)] at h
  set Z := {z | g z = 0}
  set Z' := insert w (Z \ {a})
  have hds := M09.differentiable_dslope hg.differentiable a
  have hderiv : deriv g a ≠ 0 := by
    have h := (hg.norm_deriv_bounds hφ hδ ha).1
    have : 0 < C⁻¹ * (Real.exp (φ a) / s) := by positivity
    exact norm_pos_iff.1 (this.trans_le h)
  have hmem := replace_zero_mem (w := w) ha hderiv
  have hzero : {x | (fun z ↦ (z - w) * dslope g a z) x = 0} = Z' := Set.ext hmem
  have hwZ : w ∈ Z → w = a := hw
  have hgeom := infDist_replace_point_bounds (Z := Z) hδ hδ' hK hΛ.le hG2 hGδ hGδ'
    (show a ∈ Z from ha) hg.separated hsep hwZ hwa hρw
  have hcont : Continuous fun z ↦ Real.exp (φ z) * (infDist z Z' / massRadius μ z) :=
    (Real.continuous_exp.comp hφc).mul
      ((continuous_infDist_pt _).div hμ.continuous_massRadius fun z ↦ (hρ z).ne')
  have hgt : Continuous fun z ↦ ‖(z - w) * dslope g a z‖ :=
    ((continuous_id.sub continuous_const).mul hds.continuous).norm
  have hlow := replace_zero_hlow hg hρ hC hG0 ha (fun z ↦ (hgeom z).2)
  have hup := replace_zero_hup hg hρ hC hG0 ha (fun z ↦ (hgeom z).1)
  refine ⟨(differentiable_id.sub_const w).mul hds, ?_, ?_, ?_, ?_⟩
  · rw [hzero]
    exact hsep
  · intro z
    obtain ⟨b, hb, hbz⟩ := hg.dense z
    have hρz := hρ z
    have hR : R ≤ Rp := le_max_left _ _
    by_cases hba : b = a
    · refine ⟨w, (hmem w).2 (mem_insert w _), ?_⟩
      rw [hba] at hbz
      have h1 : s ≤ massRadius μ z + dist z a := by
        have := massRadius_le_add_dist μ a z
        rw [dist_comm] at this
        linarith
      have h2 := dist_triangle z a w
      rw [dist_comm a w] at h2
      have hKs : K * s ≤ Kp * ((1 + Rp) * massRadius μ z) := by
        rw [hKK]
        refine mul_le_mul_of_nonneg_left ?_ hK
        nlinarith
      nlinarith
    · refine ⟨b, (hmem b).2 (mem_insert_of_mem _ ⟨hb, hba⟩), hbz.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (by nlinarith) hρz.le
  · intro z
    show (max C 1 * G₀)⁻¹ * (Real.exp (φ z) * (infDist z {x | (x - w) * dslope g a x = 0} /
      massRadius μ z)) ≤ ‖(z - w) * dslope g a z‖
    rw [show {x | (x - w) * dslope g a x = 0} = Z' from Set.ext hmem]
    exact M09.le_of_forall_notMem_countable
      (f₁ := fun z ↦ (max C 1 * G₀)⁻¹ * (Real.exp (φ z) * (infDist z Z' / massRadius μ z)))
      (continuous_const.mul hcont) hgt (countable_singleton a) (fun z hz ↦ hlow z hz) z
  · intro z
    show ‖(z - w) * dslope g a z‖ ≤ max C 1 * G₀ * (Real.exp (φ z) *
      (infDist z {x | (x - w) * dslope g a x = 0} / massRadius μ z))
    rw [show {x | (x - w) * dslope g a x = 0} = Z' from Set.ext hmem]
    exact M09.le_of_forall_notMem_countable
      (f₂ := fun z ↦ max C 1 * G₀ * (Real.exp (φ z) * (infDist z Z' / massRadius μ z)))
      hgt (continuous_const.mul hcont) (countable_singleton a) (fun z hz ↦ hup z hz) z


/-- **Theorem 17, uniform form with a prescribed zero**: constants depending only on `Cd`. -/
theorem theorem17_uniform (Cd : ℝ≥0) :
    ∃ C R δ : ℝ, 0 < C ∧ 0 < R ∧ 0 < δ ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ z₀ : ℂ, ∃ g : ℂ → ℂ, IsMultiplierWith φ μ C R δ g ∧ g z₀ = 0 := by
  obtain ⟨C, R, δ, C₁, κ, -, hR, hδ, -, -, -, H⟩ := theorem17_strong Cd 1 one_pos
  obtain ⟨A₃, γ, -, -, hc3⟩ := corollary3 Cd
  set K := R * (A₃ * max R 1 ^ γ)
  set δ' := δ / (2 + δ) with hδ'_def
  have hδ' : 0 < δ' := by positivity
  obtain ⟨C', R', hC', hR', H'⟩ := IsMultiplierWith.replace_zero Cd C R δ K δ' hδ hδ'
  refine ⟨C', R', δ', hC', hR', hδ', fun φ μ hφ hd z₀ ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  have hρ := hμ.massRadius_pos
  obtain ⟨g₀, hg₀, -, -, -⟩ := H φ μ hφ hd ∅ (fun a ha ↦ ha.elim)
  set Z := {w | g₀ w = 0}
  have hZc : IsClosed Z := isClosed_eq hg₀.differentiable.continuous continuous_const
  obtain ⟨b, hb, hbz⟩ := hg₀.dense z₀
  obtain ⟨a, ha, haz⟩ := hZc.exists_infDist_eq_dist ⟨b, hb⟩ z₀
  have hmin : ∀ y ∈ Z, dist z₀ a ≤ dist z₀ y := fun y hy ↦ haz ▸ infDist_le_dist_of_mem hy
  have hza : dist z₀ a ≤ R * massRadius μ z₀ := (hmin b hb).trans hbz
  have hρz : massRadius μ z₀ ≤ A₃ * max R 1 ^ γ * massRadius μ a := by
    have hdist : dist z₀ a ≤ max R 1 * massRadius μ z₀ :=
      hza.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hρ z₀).le)
    have h := (hc3 μ hμ z₀ a (max R 1) (le_max_right _ _) hdist).2
    rwa [div_le_iff₀ (hρ a)] at h
  have hwa : dist z₀ a ≤ K * massRadius μ a := by
    calc dist z₀ a ≤ R * massRadius μ z₀ := hza
      _ ≤ R * (A₃ * max R 1 ^ γ * massRadius μ a) := mul_le_mul_of_nonneg_left hρz hR.le
      _ = K * massRadius μ a := by ring
  have hw : g₀ z₀ = 0 → z₀ = a := fun h ↦ by
    have := hmin z₀ h
    rw [dist_self] at this
    exact dist_le_zero.1 this
  have hsep : IsRhoSeparatedWith μ δ' (insert z₀ (Z \ {a})) := by
    have hsepZ := hg₀.separated
    have hδδ' : δ' ≤ δ := div_le_self hδ.le (by linarith)
    have hz₀b : ∀ b ∈ Z \ {a}, δ' * max (massRadius μ z₀) (massRadius μ b) ≤ dist z₀ b := by
      rintro b ⟨hbZ, hba⟩
      have hba' : b ≠ a := hba
      have h1 := hsepZ b hbZ a ha hba'
      have h4 := hmin b hbZ
      have h2 : dist b a ≤ 2 * dist z₀ b := by
        have := dist_triangle b z₀ a
        rw [dist_comm b z₀] at this
        linarith
      have h3 : massRadius μ z₀ ≤ massRadius μ a + dist z₀ a := massRadius_le_add_dist μ z₀ a
      have h5 : max (massRadius μ z₀) (massRadius μ b) ≤
          max (massRadius μ b) (massRadius μ a) + dist z₀ b := by
        apply max_le
        · linarith [le_max_right (massRadius μ b) (massRadius μ a)]
        · linarith [le_max_left (massRadius μ b) (massRadius μ a), dist_nonneg (x := z₀) (y := b)]
      have h6 := mul_le_mul_of_nonneg_left h5 hδ.le
      rw [hδ'_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [dist_nonneg (x := z₀) (y := b)]
    intro x hx y hy hxy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hz₀b y hy
    · rw [max_comm, dist_comm]
      exact hz₀b x hx
    · exact (mul_le_mul_of_nonneg_right hδδ' (le_max_of_le_left (massRadius_nonneg μ x))).trans
        (hsepZ x hx.1 y hy.1 hxy)
  exact ⟨_, H' φ μ hφ hd g₀ hg₀ a z₀ ha hwa hw hsep, by simp⟩

/-- **Theorem 17** (paper, p. 880): the multiplier.  There is an entire `g`, vanishing at a
prescribed `z₀`, whose zero set `Z` is `ρ`-separated and `ρ`-dense (every `z` is within
`R ρ(z)` of `Z`; equivalently `sup_z d_φ(z, Z) < ∞`), with `|g(z)| ≃ e^{φ(z)} d(z, Z)/ρ(z)`
(equivalently `≃ e^{φ(z)} d_φ(z, Z)`, by Lemma 4(a)). -/
theorem theorem17 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (z₀ : ℂ) :
    ∃ (g : ℂ → ℂ) (R C : ℝ), Differentiable ℂ g ∧ g z₀ = 0 ∧ 0 < C ∧
      IsRhoSeparated μ {w | g w = 0} ∧
      (∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z) ∧
      ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖ ∧
        ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨C, R, δ, hC, -, hδ, H⟩ := theorem17_uniform Cd
  obtain ⟨g, hg, hz₀⟩ := H φ μ hφ hd z₀
  exact ⟨g, R, C, hg.differentiable, hz₀, hC, ⟨δ, hδ, hg.separated⟩, hg.dense,
    fun z ↦ ⟨hg.le_norm z, hg.norm_le z⟩⟩

end MMO
