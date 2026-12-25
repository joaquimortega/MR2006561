/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Inclusions
import MarcoMassanedaOrtega.Corona

/-!
# M14 — Nets (paper, §4.5, pp. 901–902)

Blueprint: `blueprint/M14_Inclusions.md`, §4.7.

* `IsNet φ μ Λ`: `Λ` is the zero set of a multiplier (`IsMultiplierWith`, Theorem 17, M09) and
  its counting function satisfies the bound obtained in the proof of Lemma 37,
  `(1/2π) μ(D^{(1-θ)t}(z)) ≤ #(Λ ∩ D̄^t(z)) ≤ (1/2π) μ(D^{(1+θ)t}(z))` for `t ≥ t₀(θ)`.
* `exists_isNet` (from the counting form of Theorem 17 of M09), **Lemma 37** (`lemma37`).
* Multipliers: the dual family `g/((z - λ) g'(λ))` (`IsMultiplierWith.exists_dualFamily`, with
  `|g'(λ)| ≃ e^{φ(λ)}/ρ(λ)` from M09's `IsMultiplierWith.norm_deriv_bounds`), the representation
  `h(z) = ∑_λ h(λ) P_z(λ) g_λ(z)` for `h ∈ F^∞_{(1-ε)φ}` and the resulting pointwise domination
  (`IsMultiplierWith.norm_le_tsum`).
* **Lemma 38** (`lemma38`), and its multiplier form (`IsMultiplierWith.isInterpolating`,
  `IsMultiplierWith.isSampling`), for general doubling weights.  The sampling half is proved
  without weak limits (Lagrange-type representation, maximum principle and Liouville).
* Packaged forms: `lemma38_int` (used by M17: the conclusion of `theorem17` unpacked) and
  `exists_net` (nets for regular weights; no consumer, M18 uses the unpacked lemmas).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-- `Λ` is a *net* associated to the weight `(φ, μ)` (paper, Lemma 37, p. 901): `Λ` is the zero
set of a multiplier for `(φ, μ)` (M09's `IsMultiplierWith`, with `0 < C` and separation constant
`0 < δ`), and for every `θ > 0` there is `t₀` with
`(1/2π) μ(D^{(1-θ)t}(z)) ≤ #(Λ ∩ D̄^t(z)) ≤ (1/2π) μ(D^{(1+θ)t}(z))` for all `z` and `t ≥ t₀`.
(This is the counting bound `(1/2π) μ(D^{t-ε(t)}) ≤ n(z, tρ(z)) ≤ (1/2π) μ(D^{t+ε(t)})`,
`ε(t) = o(t)`, obtained in the proof of Lemma 37 for the multiplier constructed in the proof of
Theorem 17.) -/
structure IsNet (φ : ℂ → ℝ) (μ : Measure ℂ) (Λ : Set ℂ) : Prop where
  exists_multiplier : ∃ (g : ℂ → ℂ) (C R δ : ℝ), 0 < C ∧ 0 < δ ∧
    IsMultiplierWith φ μ C R δ g ∧ {w | g w = 0} = Λ
  counting : ∀ θ : ℝ, 0 < θ → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t → ∀ z : ℂ,
    criticalDensity * μ (rhoBall μ z ((1 - θ) * t)) ≤ (countRho μ Λ z t : ℝ≥0∞) ∧
      (countRho μ Λ z t : ℝ≥0∞) ≤ criticalDensity * μ (rhoBall μ z ((1 + θ) * t))

/-- Nets exist (the multiplier constructed in the proof of Theorem 17, with the counting bound of
the proof of Lemma 37; from the counting form of Theorem 17 of M09). -/
theorem exists_isNet {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) :
    ∃ Λ : Set ℂ, IsNet φ μ Λ := by
  obtain ⟨g, C, R, δ, hC, hδ, hg, hcount⟩ := theorem17_counting hφ
  exact ⟨_, ⟨⟨g, C, R, δ, hC, hδ, hg, rfl⟩, hcount⟩⟩

/-- **Lemma 37** (paper, p. 901): a net associated to `φ` has `D⁺_{Δφ}(Λ) = D⁻_{Δφ}(Λ) = 1/2π`. -/
theorem lemma37 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hΛ : IsNet φ μ Λ) :
    upperDensity μ Λ = criticalDensity ∧ lowerDensity μ Λ = criticalDensity := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have key : ∀ η : ℝ, 0 < η → upperDensity μ Λ ≤ ENNReal.ofReal (1 + η) * criticalDensity ∧
      criticalDensity ≤ ENNReal.ofReal (1 + η) * lowerDensity μ Λ := by
    intro η hη
    obtain ⟨θ, hθ, hratio⟩ := lemma11_ratio Cd η hη
    set θ₁ := θ / (1 + θ) with hθ₁def
    have hθ₁ : 0 < θ₁ := by positivity
    have hθ₁le : θ₁ ≤ θ := div_le_self hθ.le (by linarith)
    have h1θ₁ : 1 - θ₁ = 1 / (1 + θ) := by rw [hθ₁def]; field_simp; ring
    have h1θ₁pos : 0 < 1 - θ₁ := by rw [h1θ₁]; positivity
    obtain ⟨t₀, ht₀, hcnt⟩ := hΛ.counting θ₁ hθ₁
    have hη0 : ENNReal.ofReal (1 + η) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
    have hq : ∀ t, t₀ ≤ t → ∀ z, densityQuot μ Λ t z ≤ ENNReal.ofReal (1 + η) * criticalDensity ∧
        (ENNReal.ofReal (1 + η))⁻¹ * criticalDensity ≤ densityQuot μ Λ t z := by
      intro t ht z
      have ht0 : 0 < t := by linarith
      have hD0 : μ (rhoBall μ z t) ≠ 0 :=
        (hμ.measure_ball_pos z (mul_pos ht0 (hμ.massRadius_pos z))).ne'
      have hDt : μ (rhoBall μ z t) ≠ ∞ := (hμ.measure_ball_lt_top _ _).ne
      have hdq : densityQuot μ Λ t z = (countRho μ Λ z t : ℝ≥0∞) / μ (rhoBall μ z t) := rfl
      obtain ⟨hlow, hup⟩ := hcnt t ht z
      constructor
      · have h1 : μ (rhoBall μ z ((1 + θ₁) * t)) ≤ ENNReal.ofReal (1 + η) * μ (rhoBall μ z t) :=
          hratio μ hμ z t ((1 + θ₁) * t) ht0 (by nlinarith)
        rw [hdq]
        apply ENNReal.div_le_of_le_mul
        calc (countRho μ Λ z t : ℝ≥0∞) ≤ criticalDensity * μ (rhoBall μ z ((1 + θ₁) * t)) := hup
          _ ≤ criticalDensity * (ENNReal.ofReal (1 + η) * μ (rhoBall μ z t)) := by gcongr
          _ = ENNReal.ofReal (1 + η) * criticalDensity * μ (rhoBall μ z t) := by ring
      · have h1 : μ (rhoBall μ z t) ≤ ENNReal.ofReal (1 + η) * μ (rhoBall μ z ((1 - θ₁) * t)) :=
          hratio μ hμ z ((1 - θ₁) * t) t (by positivity) (by
            rw [h1θ₁, ← mul_assoc, mul_one_div_cancel (by linarith), one_mul])
        rw [hdq, ENNReal.le_div_iff_mul_le (Or.inl hD0) (Or.inl hDt), mul_assoc,
          ENNReal.inv_mul_le_iff hη0 ENNReal.ofReal_ne_top]
        calc criticalDensity * μ (rhoBall μ z t)
            ≤ criticalDensity * (ENNReal.ofReal (1 + η) * μ (rhoBall μ z ((1 - θ₁) * t))) := by
              gcongr
          _ = ENNReal.ofReal (1 + η) * (criticalDensity * μ (rhoBall μ z ((1 - θ₁) * t))) := by
              ring
          _ ≤ ENNReal.ofReal (1 + η) * (countRho μ Λ z t : ℝ≥0∞) := by gcongr
    constructor
    · refine Filter.limsup_le_of_le (h := Filter.eventually_atTop.2 ⟨t₀, fun t ht ↦ ?_⟩)
      exact iSup_le fun z ↦ (hq t ht z).1
    · have : (ENNReal.ofReal (1 + η))⁻¹ * criticalDensity ≤ lowerDensity μ Λ :=
        Filter.le_liminf_of_le (h := Filter.eventually_atTop.2 ⟨t₀, fun t ht ↦
          le_iInf fun z ↦ (hq t ht z).2⟩)
      rwa [ENNReal.inv_mul_le_iff hη0 ENNReal.ofReal_ne_top] at this
  have hlim : ∀ x : ℝ≥0∞, Tendsto (fun η : ℝ ↦ ENNReal.ofReal (1 + η) * x) (𝓝[>] 0) (𝓝 x) := by
    intro x
    have h0 : Tendsto (fun η : ℝ ↦ 1 + η) (𝓝[>] 0) (𝓝 1) := by
      have h : Tendsto (fun η : ℝ ↦ 1 + η) (𝓝 0) (𝓝 (1 + 0)) :=
        ((continuous_const (y := (1 : ℝ))).add continuous_id).tendsto (0 : ℝ)
      rw [add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (1 + η)) (𝓝[>] 0) (𝓝 1) := by
      simpa using ENNReal.tendsto_ofReal h0
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero)
  have hup : upperDensity μ Λ ≤ criticalDensity :=
    ge_of_tendsto (hlim _) (eventually_nhdsWithin_of_forall fun η hη ↦ (key η hη).1)
  have hlow : criticalDensity ≤ lowerDensity μ Λ :=
    ge_of_tendsto (hlim _) (eventually_nhdsWithin_of_forall fun η hη ↦ (key η hη).2)
  have hlu : lowerDensity μ Λ ≤ upperDensity μ Λ :=
    (Filter.liminf_le_liminf (Eventually.of_forall fun r ↦ iInf_le_iSup)).trans
      Filter.liminf_le_limsup
  exact ⟨le_antisymm hup (hlow.trans hlu), le_antisymm (hlu.trans hup) hlow⟩

/-! ## Multipliers: dual family, representation -/

/-- The explicit dual functions `g_a = dslope g a / g'(a) = g/((z - a) g'(a))` of a multiplier and
their properties (proof of Lemma 38, §4.7.2 of the blueprint). -/
private theorem dual_props {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hφ : IsDoublingWeight φ μ) (hC : 0 < C) (hδ : 0 < δ) :
    (∀ a, g a = 0 → deriv g a ≠ 0) ∧
    (∀ a, g a = 0 → ‖deriv g a‖⁻¹ ≤ C * massRadius μ a * Real.exp (-φ a)) ∧
    (∀ a, Differentiable ℂ fun z ↦ dslope g a z / deriv g a) ∧
    (∀ a, g a = 0 → ∀ z, z ≠ a → dslope g a z / deriv g a = g z / ((z - a) * deriv g a)) ∧
    (∀ a, g a = 0 → ∀ b, g b = 0 → dslope g a b / deriv g a = if a = b then 1 else 0) ∧
    ∀ a, g a = 0 → ∀ z, ‖dslope g a z / deriv g a‖ ≤
      (1 + 2 * C ^ 2 * max 1 R) * Real.exp (φ z - φ a) := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hρ : ∀ z, 0 < massRadius μ z := hμ.massRadius_pos
  have hlow : ∀ a, g a = 0 → 0 < C⁻¹ * (Real.exp (φ a) / massRadius μ a) := fun a _ ↦ by
    have := hρ a; positivity
  have hne : ∀ a, g a = 0 → deriv g a ≠ 0 := fun a ha h ↦ by
    have := (hg.norm_deriv_bounds hφ hδ ha).1
    rw [h, norm_zero] at this
    linarith [hlow a ha]
  have hinv : ∀ a, g a = 0 → ‖deriv g a‖⁻¹ ≤ C * massRadius μ a * Real.exp (-φ a) := by
    intro a ha
    have h1 := (hg.norm_deriv_bounds hφ hδ ha).1
    calc ‖deriv g a‖⁻¹ ≤ (C⁻¹ * (Real.exp (φ a) / massRadius μ a))⁻¹ :=
          inv_anti₀ (hlow a ha) h1
      _ = C * massRadius μ a * Real.exp (-φ a) := by
          rw [Real.exp_neg]; have := hρ a; field_simp
  have hform : ∀ a, g a = 0 → ∀ z, z ≠ a →
      dslope g a z / deriv g a = g z / ((z - a) * deriv g a) := by
    intro a ha z hz
    rw [dslope_of_ne _ hz, slope_def_field, ha, sub_zero, div_div]
  refine ⟨hne, hinv, fun a ↦ ?_, hform, fun a ha b hb ↦ ?_, fun a ha z ↦ ?_⟩
  · exact (differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2
      hg.differentiable.differentiableOn)).div_const _
  · by_cases hab : a = b
    · subst hab
      rw [dslope_same, div_self (hne a ha)]; simp
    · rw [hform a ha b (Ne.symm hab), hb, zero_div]; simp [hab]
  · have hM1 : (1 : ℝ) ≤ 1 + 2 * C ^ 2 * max 1 R := le_add_of_nonneg_right (by positivity)
    by_cases hza : z = a
    · subst hza
      rw [dslope_same, div_self (hne z ha), norm_one, sub_self, Real.exp_zero, mul_one]
      exact hM1
    · rw [hform a ha z hza, norm_div, norm_mul]
      set d := dist z a
      have hd0 : 0 < d := dist_pos.2 hza
      have hdn : ‖z - a‖ = d := (dist_eq_norm z a).symm
      rw [hdn]
      set I := infDist z {w | g w = 0}
      have hI0 : 0 ≤ I := infDist_nonneg
      have hρz := hρ z
      have hρa := hρ a
      -- `I ρ(a) ≤ 2 max(1, R) ρ(z) d`
      have hkey : I * massRadius μ a ≤ 2 * max 1 R * massRadius μ z * d := by
        by_cases hclose : d < massRadius μ a / 2
        · have h1 : I ≤ d := infDist_le_dist_of_mem (show a ∈ {w | g w = 0} from ha)
          have h2 := massRadius_le_add_dist μ a z
          rw [dist_comm] at h2
          have h3 : massRadius μ a ≤ 2 * massRadius μ z := by linarith
          calc I * massRadius μ a ≤ d * (2 * massRadius μ z) := by gcongr
            _ = 2 * 1 * massRadius μ z * d := by ring
            _ ≤ 2 * max 1 R * massRadius μ z * d := by gcongr; exact le_max_left _ _
        · push Not at hclose
          obtain ⟨w, hw, hwz⟩ := hg.dense z
          have h1 : I ≤ max 1 R * massRadius μ z :=
            (infDist_le_dist_of_mem (show w ∈ {w | g w = 0} from hw)).trans
              (hwz.trans (by gcongr; exact le_max_right _ _))
          calc I * massRadius μ a ≤ (max 1 R * massRadius μ z) * (2 * d) := by
                gcongr; linarith
            _ = 2 * max 1 R * massRadius μ z * d := by ring
      have hgd : 0 < ‖deriv g a‖ := norm_pos_iff.2 (hne a ha)
      calc ‖g z‖ / (d * ‖deriv g a‖) = ‖g z‖ * ‖deriv g a‖⁻¹ / d := by
            field_simp
        _ ≤ (C * (Real.exp (φ z) * (I / massRadius μ z))) *
              (C * massRadius μ a * Real.exp (-φ a)) / d := by
            gcongr
            · exact hg.norm_le z
            · exact hinv a ha
        _ = C ^ 2 * Real.exp (φ z - φ a) * (I * massRadius μ a / (massRadius μ z * d)) := by
            rw [Real.exp_sub, Real.exp_neg]; field_simp
        _ ≤ C ^ 2 * Real.exp (φ z - φ a) * (2 * max 1 R) := by
            gcongr
            rw [div_le_iff₀ (by positivity)]
            linarith
        _ ≤ (1 + 2 * C ^ 2 * max 1 R) * Real.exp (φ z - φ a) := by
            have := Real.exp_pos (φ z - φ a)
            nlinarith

/-- **The dual family of a multiplier** (proof of Lemma 38): `g_λ(z) = g(z)/((z - λ) g'(λ))` is
entire, `g_λ(λ') = δ_{λλ'}` on `Z(g)`, and `|g_λ(z)| ≤ M e^{φ(z) - φ(λ)}`. -/
theorem IsMultiplierWith.exists_dualFamily {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ}
    {g : ℂ → ℂ} (hg : IsMultiplierWith φ μ C R δ g) (hφ : IsDoublingWeight φ μ) (hC : 0 < C)
    (hδ : 0 < δ) :
    ∃ (M : ℝ) (f : ℂ → ℂ → ℂ), 0 < M ∧ (∀ a, g a = 0 → Differentiable ℂ (f a)) ∧
      (∀ a, g a = 0 → ∀ b, g b = 0 → f a b = if a = b then 1 else 0) ∧
      ∀ a, g a = 0 → ∀ z, ‖f a z‖ ≤ M * Real.exp (φ z - φ a) := by
  obtain ⟨-, -, hd, -, hδ', hM⟩ := dual_props hg hφ hC hδ
  exact ⟨_, fun a z ↦ dslope g a z / deriv g a, by positivity, fun a _ ↦ hd a, hδ', hM⟩

/-- Norm-lemma helper: the decay weights `b_z(ζ) = 1/(1 + (|ζ - z|/ρ(z))^{m'})` are summable on a
separated set (with `(1 + x)`-weight as well), with explicit bounds on the sums. -/
private theorem normLeTsum_decay {μ : Measure ℂ} {Z : Set ℂ} {z : ℂ} {m' k : ℕ} {C₆ : ℝ}
    {x bz : ℂ → ℝ} (hx : ∀ ζ, x ζ = dist ζ z / massRadius μ z) (hρz0 : 0 < massRadius μ z)
    (hbz : ∀ ζ, bz ζ = 1 / (1 + x ζ ^ m')) (hkm' : k + 1 ≤ m') (hC₆ : 0 < C₆)
    (hwsumE : ∑' a : Z, ENNReal.ofReal ((1 + qdist μ z a) ^ (-(k : ℝ))) ≤ ENNReal.ofReal C₆) :
    (∀ ζ, 0 ≤ x ζ) ∧ (∀ ζ, 0 ≤ bz ζ) ∧ (∀ ζ, bz ζ ≤ 1) ∧ Summable (fun a : Z ↦ bz a) ∧
      Summable (fun a : Z ↦ (1 + x a) * bz a) ∧ ∑' a : Z, bz a ≤ 2 ^ m' * C₆ ∧
      ∑' a : Z, (1 + x a) * bz a ≤ 2 ^ m' * C₆ := by
  have hx0 : ∀ ζ, 0 ≤ x ζ := fun ζ ↦ by rw [hx]; exact div_nonneg dist_nonneg hρz0.le
  have hbz0 : ∀ ζ, 0 ≤ bz ζ := fun ζ ↦ by have := hx0 ζ; rw [hbz]; positivity
  have hbz1 : ∀ ζ, bz ζ ≤ 1 := fun ζ ↦ by
    rw [hbz, div_le_one (by have := hx0 ζ; positivity)]
    have := pow_nonneg (hx0 ζ) m'; linarith
  set wz : ℂ → ℝ := fun a ↦ (1 + qdist μ z a) ^ (-(k : ℝ))
  have hwz0 : ∀ a, 0 ≤ wz a := fun a ↦
    Real.rpow_nonneg (by have := qdist_nonneg μ z a; linarith) _
  have hwsum : Summable fun a : Z ↦ wz a :=
    Incl.summable_of_tsum_ofReal_ne_top (fun a ↦ hwz0 _)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hwsumE)
  have hwtsum : ∑' a : Z, wz a ≤ C₆ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun a ↦ hwz0 _) hwsum] at hwsumE
    exact (ENNReal.ofReal_le_ofReal_iff hC₆.le).1 hwsumE
  have hxq : ∀ a, qdist μ z a = x a := fun a ↦ by rw [hx, qdist, dist_comm]
  have hB2 : ∀ a, (1 + x a) * bz a ≤ 2 ^ m' * wz a := by
    intro a
    have h1 := Incl.inv_one_add_pow_le (hx0 a) m'
    have hb : 1 ≤ 1 + x a := le_add_of_nonneg_right (hx0 a)
    rw [hbz a]
    calc (1 + x a) * (1 / (1 + x a ^ m'))
        ≤ (1 + x a) * (2 ^ m' * (1 + x a) ^ (-(m' : ℝ))) := by gcongr
      _ = 2 ^ m' * ((1 + x a) ^ (1 : ℝ) * (1 + x a) ^ (-(m' : ℝ))) := by
          rw [Real.rpow_one]; ring
      _ = 2 ^ m' * (1 + x a) ^ (1 + -(m' : ℝ)) := by
          rw [Real.rpow_add (by linarith)]
      _ ≤ 2 ^ m' * wz a := by
          change 2 ^ m' * (1 + x a) ^ (1 + -(m' : ℝ)) ≤ 2 ^ m' * (1 + qdist μ z a) ^ (-(k : ℝ))
          rw [hxq]
          gcongr
          have : ((k + 1 : ℕ) : ℝ) ≤ m' := by exact_mod_cast hkm'
          push_cast at this; linarith
  have hB1 : ∀ a, bz a ≤ 2 ^ m' * wz a := fun a ↦
    (le_mul_of_one_le_left (hbz0 a) (le_add_of_nonneg_right (hx0 a))).trans (hB2 a)
  have hbsum : Summable fun a : Z ↦ bz a :=
    Summable.of_nonneg_of_le (fun a ↦ hbz0 _) (fun a ↦ hB1 a) (hwsum.mul_left _)
  have hxbsum : Summable fun a : Z ↦ (1 + x a) * bz a :=
    Summable.of_nonneg_of_le (fun a ↦ mul_nonneg (by linarith [hx0 a]) (hbz0 _))
      (fun a ↦ hB2 a) (hwsum.mul_left _)
  refine ⟨hx0, hbz0, hbz1, hbsum, hxbsum, ?_, ?_⟩
  · exact (hbsum.tsum_le_tsum (fun a : Z ↦ hB1 a) (hwsum.mul_left _)).trans
      (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hwtsum (by positivity))
  · exact (hxbsum.tsum_le_tsum (fun a : Z ↦ hB2 a) (hwsum.mul_left _)).trans
      (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hwtsum (by positivity))

/-- Norm-lemma helper: a function of finite `F^∞` norm is bounded by `H e^{(1-ε)φ}`. -/
private theorem normLeTsum_bound_h {φ : ℂ → ℝ} {μ : Measure ℂ} {ε : ℝ} {h : ℂ → ℂ}
    (hh : MemFock (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • μ) ∞ h) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ ζ, ‖h ζ‖ ≤ H * Real.exp ((1 - ε) * φ ζ) := by
  refine ⟨(fockNorm (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • μ) ∞ h).toReal,
    ENNReal.toReal_nonneg, fun ζ ↦ ?_⟩
  set H := (fockNorm (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • μ) ∞ h).toReal
  have h1 : ENNReal.ofReal (‖h ζ‖ * Real.exp (-((1 - ε) * φ ζ))) ≤
      fockNorm (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • μ) ∞ h := by
    rw [fockNorm_top]
    exact le_iSup (fun ζ ↦ ENNReal.ofReal (‖h ζ‖ * Real.exp (-((1 - ε) * φ ζ)))) ζ
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hh.2.ne).1 h1
  calc ‖h ζ‖ = ‖h ζ‖ * Real.exp (-((1 - ε) * φ ζ)) * Real.exp ((1 - ε) * φ ζ) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ H * Real.exp ((1 - ε) * φ ζ) := by gcongr

/-- Norm-lemma helper: the series `L(ζ) = ∑_{λ ∈ Z} u(λ) f_λ(ζ)` is entire and interpolates `u`
on `Z`. -/
private theorem normLeTsum_series {φ : ℂ → ℝ} {Z : Set ℂ} {u : ℂ → ℂ} {f : ℂ → ℂ → ℂ}
    {bz : ℂ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hφc : Continuous φ) (hfd : ∀ a ∈ Z, Differentiable ℂ (f a))
    (hfδ : ∀ a ∈ Z, ∀ b ∈ Z, f a b = if a = b then 1 else 0) (hbz0 : ∀ ζ, 0 ≤ bz ζ)
    (hbsum : Summable fun a : Z ↦ bz a)
    (hT2 : ∀ a ∈ Z, ∀ ζ, ‖u a * f a ζ‖ ≤ K * Real.exp (φ ζ) * bz a) :
    Differentiable ℂ (fun ζ ↦ ∑' a : Z, u a * f a ζ) ∧
      ∀ b ∈ Z, ∑' a : Z, u a * f a b = u b := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · refine Incl.differentiable_tsum (fun a : Z ↦ (hfd a a.property).const_mul (u a)) fun ζ₀ ↦ ?_
    obtain ⟨Kb, hKb⟩ := (isCompact_closedBall ζ₀ 1).exists_bound_of_continuousOn
      hφc.continuousOn
    refine ⟨1, one_pos, fun a : Z ↦ K * Real.exp Kb * bz a, hbsum.mul_left _,
      fun a ζ hζ ↦ (hT2 a a.property ζ).trans ?_⟩
    have : φ ζ ≤ Kb := (le_abs_self _).trans
      (by simpa [Real.norm_eq_abs] using hKb ζ (ball_subset_closedBall hζ))
    change K * Real.exp (φ ζ) * bz a ≤ K * Real.exp Kb * bz a
    have := hbz0 a
    gcongr
  · rw [tsum_eq_single (⟨b, hb⟩ : Z)]
    · simp only [hfδ b hb b hb, ↓reduceIte, mul_one]
    · intro a ha
      have : (a : ℂ) ≠ b := fun h ↦ ha (Subtype.ext h)
      simp only [hfδ a a.property b hb, this, ↓reduceIte, mul_zero]

/-- Norm-lemma helper: a point at distance `< c₀ ρ(ζ)` from `Z` is within `δ ρ(a)/2` of some
`a ∈ Z`. -/
private theorem normLeTsum_notF {μ : Measure ℂ} {Z : Set ℂ} {δ c₀ : ℝ} (hδ : 0 < δ)
    (hc₀0 : 0 < c₀) (hc₀δ : c₀ * (2 + δ) = δ) (hZne : Z.Nonempty) {ζ : ℂ}
    (hζ : ¬ c₀ * massRadius μ ζ ≤ infDist ζ Z) :
    ∃ a ∈ Z, dist ζ a < δ * massRadius μ a / 2 := by
  have h1 : infDist ζ Z < c₀ * massRadius μ ζ := lt_of_not_ge hζ
  obtain ⟨a, ha, hd⟩ := (infDist_lt_iff hZne).1 h1
  refine ⟨a, ha, ?_⟩
  have h2 := massRadius_le_add_dist μ ζ a
  have h3 : dist ζ a < c₀ * (massRadius μ a + dist ζ a) :=
    hd.trans_le (mul_le_mul_of_nonneg_left (by linarith) hc₀0.le)
  have h4 : dist ζ a * (2 + δ) < δ * (massRadius μ a + dist ζ a) := by
    calc dist ζ a * (2 + δ) < c₀ * (massRadius μ a + dist ζ a) * (2 + δ) :=
          mul_lt_mul_of_pos_right h3 (by linarith)
      _ = δ * (massRadius μ a + dist ζ a) := by rw [mul_right_comm, hc₀δ]
  linarith

/-- Norm-lemma helper: the circles of radius `δ ρ(a)/2` around the points of `Z` lie in `F`. -/
private theorem normLeTsum_sphere {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hδ : 0 < δ) (hρ : ∀ z, 0 < massRadius μ z) {c₀ : ℝ}
    (hc₀ : c₀ = δ / (2 + δ)) (hZne : {w | g w = 0}.Nonempty) {a : ℂ} (ha : g a = 0) {w : ℂ}
    (hw : w ∈ sphere a (δ * massRadius μ a / 2)) :
    c₀ * massRadius μ w ≤ infDist w {w | g w = 0} := by
  have hc₀0 : 0 < c₀ := by rw [hc₀]; positivity
  rw [mem_sphere] at hw
  have hρa := hρ a
  have h1 : δ * massRadius μ a / 2 ≤ infDist w {w | g w = 0} := by
    rw [le_infDist hZne]
    intro b hb
    by_cases hba : b = a
    · rw [hba, hw]
    · have h2 := hg.separated a ha b hb (fun h ↦ hba h.symm)
      have h3 : δ * massRadius μ a ≤ dist a b :=
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hδ.le).trans h2
      have h4 := dist_triangle a w b
      rw [dist_comm a w, hw] at h4
      linarith
  have h5 : massRadius μ w ≤ massRadius μ a + δ * massRadius μ a / 2 := by
    have := massRadius_le_add_dist μ w a; rwa [hw] at this
  calc c₀ * massRadius μ w ≤ c₀ * (massRadius μ a + δ * massRadius μ a / 2) := by gcongr
    _ = δ * massRadius μ a / 2 := by rw [hc₀]; field_simp
    _ ≤ infDist w {w | g w = 0} := h1

/-- Norm-lemma helper: `F` contains points arbitrarily far from `z`. -/
private theorem normLeTsum_far {μ : Measure ℂ} {Z : Set ℂ} {δ : ℝ} {z : ℂ} {F : Set ℂ}
    (hδ : 0 < δ) (hρ : ∀ z, 0 < massRadius μ z)
    (hnotF : ∀ ζ ∉ F, ∃ a ∈ Z, dist ζ a < δ * massRadius μ a / 2)
    (hsph : ∀ a ∈ Z, ∀ w ∈ sphere a (δ * massRadius μ a / 2), w ∈ F) :
    ∀ D : ℝ, 0 < D → ∃ ζ ∈ F, D < dist ζ z := by
  intro D hD
  set ζ₁ := z + ((D + 1 : ℝ) : ℂ) with hζ₁def
  have hζ₁ : dist ζ₁ z = D + 1 := by
    rw [dist_eq_norm, hζ₁def, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  by_cases h₁ : ζ₁ ∈ F
  · exact ⟨ζ₁, h₁, by rw [hζ₁]; linarith⟩
  · obtain ⟨a, ha, hd⟩ := hnotF ζ₁ h₁
    have hr : 0 < δ * massRadius μ a / 2 := by have := hρ a; positivity
    refine ⟨a + ((δ * massRadius μ a / 2 : ℝ) : ℂ), hsph a ha _ ?_, ?_⟩
    · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr]
    · have h1 : -dist ζ₁ a ≤ (a - ζ₁).re := by
        have := Complex.abs_re_le_norm (a - ζ₁)
        rw [← dist_eq_norm, dist_comm] at this
        linarith [(abs_le.1 this).1]
      have h3 : (a + ((δ * massRadius μ a / 2 : ℝ) : ℂ) - z).re =
          (a - ζ₁).re + δ * massRadius μ a / 2 + (D + 1) := by
        simp only [hζ₁def, Complex.sub_re, Complex.add_re, Complex.ofReal_re]; ring
      calc D < (a + ((δ * massRadius μ a / 2 : ℝ) : ℂ) - z).re := by rw [h3]; linarith
        _ ≤ ‖a + ((δ * massRadius μ a / 2 : ℝ) : ℂ) - z‖ := Complex.re_le_norm _
        _ = dist (a + ((δ * massRadius μ a / 2 : ℝ) : ℂ)) z := (dist_eq_norm _ _).symm

/-- Norm-lemma helper (maximum principle and Liouville): an entire `Q`, bounded on `F` and
decaying like `1/|ζ - z|` there, vanishes at `z`. -/
private theorem normLeTsum_Q_zero {μ : Measure ℂ} {Z : Set ℂ} {δ MQ K₂ : ℝ} {z : ℂ}
    {F : Set ℂ} {Q : ℂ → ℂ} (hδ : 0 < δ) (hK₂ : 0 ≤ K₂) (hρ : ∀ z, 0 < massRadius μ z)
    (hQd : Differentiable ℂ Q) (hnotF : ∀ ζ ∉ F, ∃ a ∈ Z, dist ζ a < δ * massRadius μ a / 2)
    (hsph : ∀ a ∈ Z, ∀ w ∈ sphere a (δ * massRadius μ a / 2), w ∈ F)
    (hQbF : ∀ ζ ∈ F, ‖Q ζ‖ ≤ MQ)
    (hQdec : ∀ ζ ∈ F, 0 < dist ζ z → ‖Q ζ‖ ≤ K₂ * (massRadius μ z / dist ζ z)) :
    Q z = 0 := by
  have hρz0 := hρ z
  have hQbdd : ∀ ζ, ‖Q ζ‖ ≤ MQ := by
    intro ζ
    by_cases hζ : ζ ∈ F
    · exact hQbF ζ hζ
    · obtain ⟨a, ha, hd⟩ := hnotF ζ hζ
      have hr : 0 < δ * massRadius μ a / 2 := by have := hρ a; positivity
      exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hQd.diffContOnCl
        (fun w hw ↦ by rw [frontier_ball a hr.ne'] at hw; exact hQbF w (hsph a ha w hw))
        (subset_closure (mem_ball.2 hd))
  have hconst : ∀ ζ, Q ζ = Q z := fun ζ ↦
    hQd.apply_eq_apply_of_bounded
      (isBounded_iff_forall_norm_le.2 ⟨MQ, by rintro _ ⟨ζ, rfl⟩; exact hQbdd ζ⟩) ζ z
  have hfar := normLeTsum_far (z := z) hδ hρ hnotF hsph
  by_contra hq
  have hq0 : 0 < ‖Q z‖ := norm_pos_iff.2 hq
  obtain ⟨ζ, hζ, hD⟩ := hfar ((K₂ * massRadius μ z + 1) / ‖Q z‖) (by positivity)
  have hD0 : 0 < dist ζ z := lt_trans (by positivity) hD
  have h1 := hQdec ζ hζ hD0
  rw [hconst ζ] at h1
  have h2 : ‖Q z‖ * dist ζ z ≤ K₂ * massRadius μ z := by
    calc ‖Q z‖ * dist ζ z ≤ K₂ * (massRadius μ z / dist ζ z) * dist ζ z := by gcongr
      _ = K₂ * massRadius μ z := by field_simp
  rw [div_lt_iff₀ hq0] at hD
  have := mul_comm (dist ζ z) ‖Q z‖
  linarith

/-- Norm-lemma helper: for `ζ` at distance `≥ c₀ ρ(ζ)` from `Z` and `a ∈ Z`: `ρ(a)/|ζ - a|` is
bounded by `1/c₀ + 1`. -/
private theorem normLeTsum_G1 {μ : Measure ℂ} {Z : Set ℂ} {c₀ : ℝ} (hρ : ∀ z, 0 < massRadius μ z)
    (hc₀0 : 0 < c₀) {ζ : ℂ} (hζ : c₀ * massRadius μ ζ ≤ infDist ζ Z) {a : ℂ} (ha : a ∈ Z) :
    0 < dist ζ a ∧ massRadius μ a / dist ζ a ≤ 1 / c₀ + 1 := by
  have hFZ : c₀ * massRadius μ ζ ≤ dist ζ a := le_trans hζ (infDist_le_dist_of_mem ha)
  have hd : 0 < dist ζ a := lt_of_lt_of_le (by have := hρ ζ; positivity) hFZ
  refine ⟨hd, ?_⟩
  have h1 := massRadius_le_add_dist μ a ζ
  have h3 : massRadius μ ζ ≤ dist ζ a / c₀ := by rw [le_div_iff₀ hc₀0]; linarith
  rw [dist_comm a ζ] at h1
  rw [div_le_iff₀ hd]
  calc massRadius μ a ≤ massRadius μ ζ + dist ζ a := h1
    _ ≤ dist ζ a / c₀ + dist ζ a := by linarith
    _ = (1 / c₀ + 1) * dist ζ a := by ring

/-- Norm-lemma helper: the refined bound for `ρ(a)/|ζ - a|` with decay in `|a - z|`. -/
private theorem normLeTsum_G2 {μ : Measure ℂ} {K₁ : ℝ} {z ζ a : ℂ} (hρz0 : 0 < massRadius μ z)
    (hK₁ : 1 ≤ K₁) (hD : 0 < dist ζ z) (hG1 : massRadius μ a / dist ζ a ≤ K₁) :
    massRadius μ a / dist ζ a ≤
      2 * K₁ * (1 + dist a z / massRadius μ z) * (massRadius μ z / dist ζ z) := by
  set ρz := massRadius μ z
  set xa := dist a z / ρz
  have hxa : xa * ρz = dist a z := div_mul_cancel₀ _ hρz0.ne'
  have h1 : massRadius μ a ≤ ρz * (1 + xa) := by
    calc massRadius μ a ≤ ρz + dist a z := massRadius_le_add_dist μ a z
      _ = ρz * (1 + xa) := by rw [← hxa]; ring
  have hxa0 : 0 ≤ xa := by positivity
  by_cases hc : dist a z ≤ dist ζ z / 2
  · have h2 : dist ζ z / 2 ≤ dist ζ a := by have := dist_triangle ζ a z; linarith
    calc massRadius μ a / dist ζ a ≤ ρz * (1 + xa) / (dist ζ z / 2) :=
          div_le_div₀ (by positivity) h1 (by positivity) h2
      _ = 2 * 1 * (1 + xa) * (ρz / dist ζ z) := by field_simp
      _ ≤ 2 * K₁ * (1 + xa) * (ρz / dist ζ z) := by gcongr
  · push Not at hc
    have h2 : 1 ≤ 2 * (1 + xa) * (ρz / dist ζ z) := by
      have : 2 * (1 + xa) * (ρz / dist ζ z) = 2 * (ρz + dist a z) / dist ζ z := by
        rw [← hxa]; ring
      rw [this, le_div_iff₀ hD]; linarith
    calc massRadius μ a / dist ζ a ≤ K₁ := hG1
      _ = K₁ * 1 := (mul_one _).symm
      _ ≤ K₁ * (2 * (1 + xa) * (ρz / dist ζ z)) := by gcongr
      _ = 2 * K₁ * (1 + xa) * (ρz / dist ζ z) := by ring

/-- Norm-lemma helper: bound for the dual functions `f_a(ζ) = g(ζ)/((ζ - a) g'(a))`. -/
private theorem normLeTsum_fz {μ : Measure ℂ} {φ : ℂ → ℝ} {C : ℝ} {g : ℂ → ℂ} {f : ℂ → ℂ → ℂ}
    {ζ a : ℂ} (hinv : ‖deriv g a‖⁻¹ ≤ C * massRadius μ a * Real.exp (-φ a))
    (hform : f a ζ = g ζ / ((ζ - a) * deriv g a)) (hd : 0 < dist ζ a) :
    ‖f a ζ‖ ≤ ‖g ζ‖ * (C * massRadius μ a * Real.exp (-φ a)) / dist ζ a := by
  rw [hform, norm_div, norm_mul, ← dist_eq_norm]
  calc ‖g ζ‖ / (dist ζ a * ‖deriv g a‖) = ‖g ζ‖ * ‖deriv g a‖⁻¹ / dist ζ a := by
        field_simp
    _ ≤ ‖g ζ‖ * (C * massRadius μ a * Real.exp (-φ a)) / dist ζ a := by
        gcongr

/-- Norm-lemma helper: bounds for the sums `S(ζ) = ∑_{a ∈ Z} b_z(a) ρ(a)/|ζ - a|`. -/
private theorem normLeTsum_S {μ : Measure ℂ} {Z : Set ℂ} {z ζ : ℂ} {bz x : ℂ → ℝ}
    {K₁ C₆' : ℝ} (hρ : ∀ z, 0 < massRadius μ z) (hbz0 : ∀ ζ, 0 ≤ bz ζ)
    (hbsum : Summable fun a : Z ↦ bz a) (hxbsum : Summable fun a : Z ↦ (1 + x a) * bz a)
    (hbtsum : ∑' a : Z, bz a ≤ C₆') (hxbtsum : ∑' a : Z, (1 + x a) * bz a ≤ C₆')
    (hK₁0 : 0 ≤ K₁) (hG1 : ∀ a ∈ Z, massRadius μ a / dist ζ a ≤ K₁)
    (hG2 : 0 < dist ζ z → ∀ a ∈ Z, massRadius μ a / dist ζ a ≤
      2 * K₁ * (1 + x a) * (massRadius μ z / dist ζ z)) :
    Summable (fun a : Z ↦ bz a * (massRadius μ a / dist ζ a)) ∧
      ∑' a : Z, bz a * (massRadius μ a / dist ζ a) ≤ K₁ * C₆' ∧
      (0 < dist ζ z → ∑' a : Z, bz a * (massRadius μ a / dist ζ a) ≤
        2 * K₁ * C₆' * (massRadius μ z / dist ζ z)) := by
  have hle1 : ∀ a : Z, bz a * (massRadius μ a / dist ζ a) ≤ K₁ * bz a := fun a ↦
    (mul_le_mul_of_nonneg_left (hG1 a a.property) (hbz0 _)).trans_eq (mul_comm _ _)
  have hSsum : Summable fun a : Z ↦ bz a * (massRadius μ a / dist ζ a) :=
    Summable.of_nonneg_of_le
      (fun a ↦ mul_nonneg (hbz0 _) (div_nonneg (hρ a).le dist_nonneg)) hle1
      (hbsum.mul_left K₁)
  refine ⟨hSsum, (hSsum.tsum_le_tsum hle1 (hbsum.mul_left K₁)).trans
    (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hbtsum hK₁0), fun hD ↦ ?_⟩
  have hle : ∀ a : Z, bz a * (massRadius μ a / dist ζ a) ≤
      2 * K₁ * (massRadius μ z / dist ζ z) * ((1 + x a) * bz a) := fun a ↦
    (mul_le_mul_of_nonneg_left (hG2 hD a a.property) (hbz0 _)).trans_eq (by ring)
  have hρz := hρ z
  calc ∑' a : Z, bz a * (massRadius μ a / dist ζ a)
      ≤ ∑' a : Z, 2 * K₁ * (massRadius μ z / dist ζ z) * ((1 + x a) * bz a) :=
        hSsum.tsum_le_tsum hle (hxbsum.mul_left _)
    _ = 2 * K₁ * (massRadius μ z / dist ζ z) * ∑' a : Z, (1 + x a) * bz a := tsum_mul_left
    _ ≤ 2 * K₁ * (massRadius μ z / dist ζ z) * C₆' := by gcongr
    _ = _ := by ring

/-- Norm-lemma helper: the series `L` is bounded by `|g(ζ)|` times the sum `S(ζ)`. -/
private theorem normLeTsum_L_bound {μ : Measure ℂ} {φ : ℂ → ℝ} {Z : Set ℂ} {u : ℂ → ℂ}
    {f : ℂ → ℂ → ℂ} {bz : ℂ → ℝ} {K₀ C G : ℝ} {ζ : ℂ} (hK₀0 : 0 ≤ K₀)
    (hbz0 : ∀ ζ, 0 ≤ bz ζ) (hu : ∀ a ∈ Z, ‖u a‖ ≤ K₀ * Real.exp (φ a) * bz a)
    (hfz : ∀ a ∈ Z, ‖f a ζ‖ ≤ G * (C * massRadius μ a * Real.exp (-φ a)) / dist ζ a)
    (hsumT : Summable fun a : Z ↦ ‖u a * f a ζ‖)
    (hSsum : Summable fun a : Z ↦ bz a * (massRadius μ a / dist ζ a)) :
    ‖∑' a : Z, u a * f a ζ‖ ≤ G * (K₀ * C * ∑' a : Z, bz a * (massRadius μ a / dist ζ a)) := by
  have hT3 : ∀ a ∈ Z, ‖u a * f a ζ‖ ≤ G * (K₀ * C * (bz a * (massRadius μ a / dist ζ a))) := by
    intro a ha
    rw [norm_mul]
    calc ‖u a‖ * ‖f a ζ‖ ≤ (K₀ * Real.exp (φ a) * bz a) *
          (G * (C * massRadius μ a * Real.exp (-φ a)) / dist ζ a) :=
          mul_le_mul (hu a ha) (hfz a ha) (norm_nonneg _)
            (mul_nonneg (mul_nonneg hK₀0 (Real.exp_pos _).le) (hbz0 _))
      _ = G * (K₀ * C * (bz a * (massRadius μ a / dist ζ a))) *
            (Real.exp (φ a) * Real.exp (-φ a)) := by ring
      _ = G * (K₀ * C * (bz a * (massRadius μ a / dist ζ a))) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  calc ‖∑' a : Z, u a * f a ζ‖ ≤ ∑' a : Z, ‖u a * f a ζ‖ := norm_tsum_le_tsum_norm hsumT
    _ ≤ ∑' a : Z, G * (K₀ * C * (bz a * (massRadius μ a / dist ζ a))) :=
        hsumT.tsum_le_tsum (fun a ↦ hT3 a a.property) ((hSsum.mul_left (K₀ * C)).mul_left _)
    _ = _ := by rw [tsum_mul_left, tsum_mul_left]

/-- Norm-lemma helper: the pointwise bound for `Q = (h P - L)/g` on `F`. -/
private theorem normLeTsum_QF {C c₀ K₀ bz S E : ℝ} {Q Gv hv Pv L : ℂ} (hC : 0 < C)
    (hc₀0 : 0 < c₀) (hK₀0 : 0 ≤ K₀) (hbz0 : 0 ≤ bz) (hg0 : 0 < ‖Gv‖)
    (hFg : C⁻¹ * c₀ * E ≤ ‖Gv‖) (hΦQ : hv * Pv - L = Q * Gv)
    (hhP : ‖hv‖ * ‖Pv‖ ≤ K₀ * E * bz) (hLF : ‖L‖ ≤ ‖Gv‖ * (K₀ * C * S)) :
    ‖Q‖ ≤ K₀ * C * (bz / c₀ + S) := by
  have hexp : E ≤ C * ‖Gv‖ / c₀ := by
    rw [le_div_iff₀ hc₀0]
    calc E * c₀ = C * (C⁻¹ * c₀ * E) := by field_simp
      _ ≤ C * ‖Gv‖ := by gcongr
  have h1 : ‖Q‖ * ‖Gv‖ ≤ K₀ * C * (bz / c₀ + S) * ‖Gv‖ := by
    calc ‖Q‖ * ‖Gv‖ = ‖hv * Pv - L‖ := by rw [hΦQ, norm_mul]
      _ ≤ ‖hv‖ * ‖Pv‖ + ‖L‖ := by rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ K₀ * E * bz + ‖Gv‖ * (K₀ * C * S) := add_le_add hhP hLF
      _ ≤ K₀ * (C * ‖Gv‖ / c₀) * bz + ‖Gv‖ * (K₀ * C * S) := by gcongr
      _ = K₀ * C * (bz / c₀ + S) * ‖Gv‖ := by ring
  exact le_of_mul_le_mul_right h1 hg0

/-- Norm-lemma helper: the peak function inherits the bound `C_p e^{ε(φ - φ(z))} b_z`. -/
private theorem normLeTsum_Pbound {φ : ℂ → ℝ} {ε C₁₈ Cp : ℝ} {z : ℂ} {P : ℂ → ℂ}
    {x bz : ℂ → ℝ} {m' : ℕ} (hCp : C₁₈ ≤ Cp) (hx0 : ∀ ζ, 0 ≤ x ζ)
    (hbz : ∀ ζ, bz ζ = 1 / (1 + x ζ ^ m'))
    (hPb : ∀ ζ, ‖P ζ‖ ≤ C₁₈ * Real.exp (ε * (φ ζ - φ z)) / (1 + x ζ ^ m')) (ζ : ℂ) :
    ‖P ζ‖ ≤ Cp * Real.exp (ε * (φ ζ - φ z)) * bz ζ := by
  have hD : 0 < 1 + x ζ ^ m' := by have := hx0 ζ; positivity
  calc ‖P ζ‖ ≤ C₁₈ * Real.exp (ε * (φ ζ - φ z)) / (1 + x ζ ^ m') := hPb ζ
    _ ≤ Cp * Real.exp (ε * (φ ζ - φ z)) / (1 + x ζ ^ m') :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCp (Real.exp_pos _).le) hD.le
    _ = _ := by rw [hbz]; ring

/-- Norm-lemma helper: `|h(ζ)| |P(ζ)| ≤ K₀ e^{φ(ζ)} b_z(ζ)`. -/
private theorem normLeTsum_hhP {φ : ℂ → ℝ} {ε H Cp : ℝ} {z : ℂ} {h P : ℂ → ℂ} {bz : ℂ → ℝ}
    (hH0 : 0 ≤ H) (hhH : ∀ ζ, ‖h ζ‖ ≤ H * Real.exp ((1 - ε) * φ ζ))
    (hPb' : ∀ ζ, ‖P ζ‖ ≤ Cp * Real.exp (ε * (φ ζ - φ z)) * bz ζ) (ζ : ℂ) :
    ‖h ζ‖ * ‖P ζ‖ ≤ H * Cp * Real.exp (-(ε * φ z)) * Real.exp (φ ζ) * bz ζ := by
  calc ‖h ζ‖ * ‖P ζ‖ ≤ (H * Real.exp ((1 - ε) * φ ζ)) *
        (Cp * Real.exp (ε * (φ ζ - φ z)) * bz ζ) :=
        mul_le_mul (hhH ζ) (hPb' ζ) (norm_nonneg _) (by positivity)
    _ = H * Cp * (Real.exp ((1 - ε) * φ ζ) * Real.exp (ε * (φ ζ - φ z))) * bz ζ := by ring
    _ = H * Cp * Real.exp (-(ε * φ z)) * Real.exp (φ ζ) * bz ζ := by
        have he : Real.exp ((1 - ε) * φ ζ) * Real.exp (ε * (φ ζ - φ z)) =
            Real.exp (-(ε * φ z)) * Real.exp (φ ζ) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [he]; ring

/-- Norm-lemma helper: the terms of the interpolation series are dominated by `b_z(a)`. -/
private theorem normLeTsum_T2 {φ : ℂ → ℝ} {K₀ M : ℝ} {h P : ℂ → ℂ} {f : ℂ → ℂ → ℂ}
    {bz : ℂ → ℝ} {a : ℂ} (hK₀0 : 0 ≤ K₀) (hbz0 : ∀ ζ, 0 ≤ bz ζ)
    (hhP : ∀ ζ, ‖h ζ‖ * ‖P ζ‖ ≤ K₀ * Real.exp (φ ζ) * bz ζ) (ζ : ℂ)
    (hfM : ‖f a ζ‖ ≤ M * Real.exp (φ ζ - φ a)) :
    ‖h a * P a * f a ζ‖ ≤ K₀ * M * Real.exp (φ ζ) * bz a := by
  rw [norm_mul, norm_mul]
  calc ‖h a‖ * ‖P a‖ * ‖f a ζ‖ ≤ (K₀ * Real.exp (φ a) * bz a) *
        (M * Real.exp (φ ζ - φ a)) :=
        mul_le_mul (hhP a) hfM (norm_nonneg _)
          (mul_nonneg (mul_nonneg hK₀0 (Real.exp_pos _).le) (hbz0 _))
    _ = K₀ * M * (Real.exp (φ a) * Real.exp (φ ζ - φ a)) * bz a := by ring
    _ = K₀ * M * Real.exp (φ ζ) * bz a := by rw [← Real.exp_add]; ring_nf

/-- Norm-lemma helper: `‖Q‖` is bounded on `F`. -/
private theorem normLeTsum_Qbdd {K₀ C c₀ K₁ C₆' b S q : ℝ} (hc₀0 : 0 < c₀) (hb : b ≤ 1)
    (hS : S ≤ K₁ * C₆') (hK₀C : 0 ≤ K₀ * C)
    (hq : q ≤ K₀ * C * (b / c₀ + S)) : q ≤ K₀ * C * (1 / c₀ + K₁ * C₆') := by
  refine hq.trans ?_
  have h1 : b / c₀ ≤ 1 / c₀ := div_le_div_of_nonneg_right hb hc₀0.le
  gcongr

/-- Norm-lemma helper: `‖Q‖` decays on `F`. -/
private theorem normLeTsum_Qdec {K₀ C c₀ K₁ C₆' b S q r : ℝ} (hc₀0 : 0 < c₀) (hb : b ≤ r)
    (hS : S ≤ 2 * K₁ * C₆' * r) (hK₀C : 0 ≤ K₀ * C)
    (hq : q ≤ K₀ * C * (b / c₀ + S)) : q ≤ K₀ * C * (1 / c₀ + 2 * K₁ * C₆') * r := by
  refine hq.trans ?_
  have h2 : b / c₀ ≤ r / c₀ := div_le_div_of_nonneg_right hb hc₀0.le
  calc K₀ * C * (b / c₀ + S) ≤ K₀ * C * (r / c₀ + 2 * K₁ * C₆' * r) := by gcongr
    _ = _ := by ring

/-- Norm-lemma helper: lower bound `|g| ≥ C⁻¹ c₀ e^φ` on `F`, in particular `g ≠ 0` there. -/
private theorem normLeTsum_Fg {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ c₀ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hC : 0 < C) (hρ : ∀ z, 0 < massRadius μ z)
    (hc₀0 : 0 < c₀) {ζ : ℂ} (hζ : c₀ * massRadius μ ζ ≤ infDist ζ {w | g w = 0}) :
    C⁻¹ * c₀ * Real.exp (φ ζ) ≤ ‖g ζ‖ ∧ 0 < ‖g ζ‖ := by
  have hρζ := hρ ζ
  have h1 : c₀ ≤ infDist ζ {w | g w = 0} / massRadius μ ζ := by
    rw [le_div_iff₀ hρζ]; exact hζ
  have h : C⁻¹ * c₀ * Real.exp (φ ζ) ≤ ‖g ζ‖ := by
    calc C⁻¹ * c₀ * Real.exp (φ ζ) = C⁻¹ * (Real.exp (φ ζ) * c₀) := by ring
      _ ≤ C⁻¹ * (Real.exp (φ ζ) * (infDist ζ {w | g w = 0} / massRadius μ ζ)) := by gcongr
      _ ≤ ‖g ζ‖ := hg.le_norm ζ
  exact ⟨h, lt_of_lt_of_le (by positivity) h⟩

/-- Norm-lemma helper: the final estimate, from the representation `h(z) = ∑ h(λ) P(λ) f_λ(z)`. -/
private theorem normLeTsum_final {φ : ℂ → ℝ} {μ : Measure ℂ} {Z : Set ℂ} {ε Cp M H : ℝ}
    {z : ℂ} {m m' : ℕ} {h P : ℂ → ℂ} {f : ℂ → ℂ → ℂ} {x bz : ℂ → ℝ} (hCp : 0 ≤ Cp)
    (hM : 0 ≤ M) (hmm' : m ≤ m') (hx : ∀ ζ, x ζ = dist ζ z / massRadius μ z)
    (hx0 : ∀ ζ, 0 ≤ x ζ) (hbz : ∀ ζ, bz ζ = 1 / (1 + x ζ ^ m')) (hbz0 : ∀ ζ, 0 ≤ bz ζ)
    (hbsum : Summable fun a : Z ↦ bz a)
    (hhH : ∀ ζ, ‖h ζ‖ ≤ H * Real.exp ((1 - ε) * φ ζ))
    (hPb' : ∀ ζ, ‖P ζ‖ ≤ Cp * Real.exp (ε * (φ ζ - φ z)) * bz ζ)
    (hfM : ∀ a ∈ Z, ‖f a z‖ ≤ M * Real.exp (φ z - φ a))
    (hsumT : Summable fun a : Z ↦ ‖h a * P a * f a z‖)
    (hrep : h z = ∑' a : Z, h a * P a * f a z) :
    ENNReal.ofReal (‖h z‖ * Real.exp (-((1 - ε) * φ z))) ≤ ENNReal.ofReal (2 * Cp * M + 1) *
      ∑' a : Z, ENNReal.ofReal
        (‖h a‖ * Real.exp (-((1 - ε) * φ a)) / (1 + (dist (a : ℂ) z / massRadius μ z) ^ m)) := by
  have hαH : ∀ a, ‖h a‖ * Real.exp (-((1 - ε) * φ a)) ≤ H := fun a ↦ by
    calc ‖h a‖ * Real.exp (-((1 - ε) * φ a))
        ≤ H * Real.exp ((1 - ε) * φ a) * Real.exp (-((1 - ε) * φ a)) := by gcongr; exact hhH a
      _ = H := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hc : ∀ a ∈ Z, ‖h a * P a * f a z‖ * Real.exp (-((1 - ε) * φ z)) ≤
      Cp * M * (‖h a‖ * Real.exp (-((1 - ε) * φ a)) * bz a) := by
    intro a ha
    rw [norm_mul, norm_mul]
    calc ‖h a‖ * ‖P a‖ * ‖f a z‖ * Real.exp (-((1 - ε) * φ z))
        ≤ ‖h a‖ * (Cp * Real.exp (ε * (φ a - φ z)) * bz a) * (M * Real.exp (φ z - φ a)) *
            Real.exp (-((1 - ε) * φ z)) := by
          have := hbz0 a
          gcongr
          · exact hPb' a
          · exact hfM a ha
      _ = Cp * M * (‖h a‖ * bz a) * (Real.exp (ε * (φ a - φ z)) * Real.exp (φ z - φ a) *
            Real.exp (-((1 - ε) * φ z))) := by ring
      _ = Cp * M * (‖h a‖ * Real.exp (-((1 - ε) * φ a)) * bz a) := by
          have he : Real.exp (ε * (φ a - φ z)) * Real.exp (φ z - φ a) *
              Real.exp (-((1 - ε) * φ z)) = Real.exp (-((1 - ε) * φ a)) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          rw [he]; ring
  have hcsum : Summable fun a : Z ↦ Cp * M * (‖h a‖ * Real.exp (-((1 - ε) * φ a)) * bz a) :=
    Summable.of_nonneg_of_le (fun a ↦ by have := hbz0 a; positivity)
      (fun a ↦ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hαH a) (hbz0 _))
        (by positivity))
      ((hbsum.mul_left H).mul_left (Cp * M))
  have hreal : ‖h z‖ * Real.exp (-((1 - ε) * φ z)) ≤
      ∑' a : Z, Cp * M * (‖h a‖ * Real.exp (-((1 - ε) * φ a)) * bz a) := by
    rw [hrep]
    calc ‖∑' a : Z, h a * P a * f a z‖ * Real.exp (-((1 - ε) * φ z))
        ≤ (∑' a : Z, ‖h a * P a * f a z‖) * Real.exp (-((1 - ε) * φ z)) := by
          gcongr; exact norm_tsum_le_tsum_norm hsumT
      _ = ∑' a : Z, ‖h a * P a * f a z‖ * Real.exp (-((1 - ε) * φ z)) := tsum_mul_right.symm
      _ ≤ _ := (hsumT.mul_right _).tsum_le_tsum (fun a ↦ hc a a.property) hcsum
  calc ENNReal.ofReal (‖h z‖ * Real.exp (-((1 - ε) * φ z)))
      ≤ ENNReal.ofReal (∑' a : Z, Cp * M * (‖h a‖ * Real.exp (-((1 - ε) * φ a)) * bz a)) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ∑' a : Z, ENNReal.ofReal (Cp * M * (‖h a‖ * Real.exp (-((1 - ε) * φ a)) * bz a)) :=
        ENNReal.ofReal_tsum_of_nonneg (fun a ↦ by have := hbz0 a; positivity) hcsum
    _ ≤ ∑' a : Z, ENNReal.ofReal (2 * Cp * M + 1) * ENNReal.ofReal
          (‖h a‖ * Real.exp (-((1 - ε) * φ a)) /
            (1 + (dist (a : ℂ) z / massRadius μ z) ^ m)) := by
        refine tsum_le_tsum fun a ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hE := Incl.inv_one_add_pow_le_of_le (hx0 a) hmm'
        have hxa := hx0 a
        rw [← hx a]
        rw [hbz a]
        calc Cp * M * (‖h a‖ * Real.exp (-((1 - ε) * φ a)) * (1 / (1 + x a ^ m')))
            ≤ Cp * M * (‖h a‖ * Real.exp (-((1 - ε) * φ a)) * (2 / (1 + x a ^ m))) := by
              gcongr
          _ = 2 * Cp * M * (‖h a‖ * Real.exp (-((1 - ε) * φ a)) * (1 / (1 + x a ^ m))) := by
              ring
          _ ≤ (2 * Cp * M + 1) * (‖h a‖ * Real.exp (-((1 - ε) * φ a)) *
                (1 / (1 + x a ^ m))) := by
              gcongr; linarith
          _ = _ := by rw [mul_one_div]
    _ = _ := ENNReal.tsum_mul_left

/-- Norm-lemma helper: at a point `ζ` of `F`, the series `L` and the sum `S(ζ)` satisfy
`|L(ζ)| ≤ |g(ζ)| K₀ C S(ζ)` and `S` is bounded, resp. decays like `ρ(z)/|ζ - z|`. -/
private theorem normLeTsum_LS {φ : ℂ → ℝ} {μ : Measure ℂ} {C c₀ K₀ C₆' : ℝ} {g : ℂ → ℂ}
    {z ζ : ℂ} {h P : ℂ → ℂ} {f : ℂ → ℂ → ℂ} {x bz : ℂ → ℝ}
    (hρ : ∀ z, 0 < massRadius μ z) (hc₀0 : 0 < c₀)
    (hinv : ∀ a, g a = 0 → ‖deriv g a‖⁻¹ ≤ C * massRadius μ a * Real.exp (-φ a))
    (hform : ∀ a, g a = 0 → ∀ ζ, ζ ≠ a → f a ζ = g ζ / ((ζ - a) * deriv g a))
    (hx : ∀ ζ, x ζ = dist ζ z / massRadius μ z) (hbz0 : ∀ ζ, 0 ≤ bz ζ)
    (hbsum : Summable fun a : {w | g w = 0} ↦ bz a)
    (hxbsum : Summable fun a : {w | g w = 0} ↦ (1 + x a) * bz a)
    (hbtsum : ∑' a : {w | g w = 0}, bz a ≤ C₆')
    (hxbtsum : ∑' a : {w | g w = 0}, (1 + x a) * bz a ≤ C₆') (hK₀0 : 0 ≤ K₀)
    (hhP : ∀ ζ, ‖h ζ‖ * ‖P ζ‖ ≤ K₀ * Real.exp (φ ζ) * bz ζ)
    (hsumT : Summable fun a : {w | g w = 0} ↦ ‖h a * P a * f a ζ‖)
    (hζ : c₀ * massRadius μ ζ ≤ infDist ζ {w | g w = 0}) :
    ‖∑' a : {w | g w = 0}, h a * P a * f a ζ‖ ≤
        ‖g ζ‖ * (K₀ * C * ∑' a : {w | g w = 0}, bz a * (massRadius μ a / dist ζ a)) ∧
      ∑' a : {w | g w = 0}, bz a * (massRadius μ a / dist ζ a) ≤ (1 / c₀ + 1) * C₆' ∧
      (0 < dist ζ z → ∑' a : {w | g w = 0}, bz a * (massRadius μ a / dist ζ a) ≤
        2 * (1 / c₀ + 1) * C₆' * (massRadius μ z / dist ζ z)) := by
  have hρz0 := hρ z
  have hK₁1 : 1 ≤ 1 / c₀ + 1 := le_add_of_nonneg_left (by positivity)
  have hK₁0 : 0 ≤ 1 / c₀ + 1 := by positivity
  have hG1 : ∀ a ∈ {w | g w = 0}, massRadius μ a / dist ζ a ≤ 1 / c₀ + 1 :=
    fun a ha ↦ (normLeTsum_G1 hρ hc₀0 hζ ha).2
  have hS := normLeTsum_S (z := z) hρ hbz0 hbsum hxbsum hbtsum hxbtsum hK₁0 hG1
    (fun hD a ha ↦ by
      have := normLeTsum_G2 (z := z) hρz0 hK₁1 hD (hG1 a ha)
      rwa [← hx] at this)
  refine ⟨?_, hS.2.1, hS.2.2⟩
  have hfz : ∀ a ∈ {w | g w = 0}, ‖f a ζ‖ ≤
      ‖g ζ‖ * (C * massRadius μ a * Real.exp (-φ a)) / dist ζ a := fun a ha ↦
    normLeTsum_fz (hinv a ha) (hform a ha ζ (dist_pos.1 (normLeTsum_G1 hρ hc₀0 hζ ha).1))
      (normLeTsum_G1 hρ hc₀0 hζ ha).1
  have hu : ∀ a ∈ {w | g w = 0}, ‖h a * P a‖ ≤ K₀ * Real.exp (φ a) * bz a := fun a _ ↦
    (norm_mul (h a) (P a)).le.trans (hhP a)
  exact normLeTsum_L_bound (u := fun a ↦ h a * P a) (f := f) (G := ‖g ζ‖) hK₀0 hbz0 hu hfz
    hsumT hS.1

/-- Norm-lemma helper: the entire function `Q = (h P - L)/g` vanishes at `z`
(estimates on `F`, then the maximum principle and Liouville's theorem). -/
private theorem normLeTsum_Q_vanish {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ c₀ K₀ C₆' : ℝ}
    {g : ℂ → ℂ} {z : ℂ} {m' : ℕ} {h P : ℂ → ℂ} {f : ℂ → ℂ → ℂ} {x bz : ℂ → ℝ} {Q : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hC : 0 < C) (hδ : 0 < δ)
    (hρ : ∀ z, 0 < massRadius μ z) (hc₀ : c₀ = δ / (2 + δ)) (hm'1 : 1 ≤ m')
    (hinv : ∀ a, g a = 0 → ‖deriv g a‖⁻¹ ≤ C * massRadius μ a * Real.exp (-φ a))
    (hform : ∀ a, g a = 0 → ∀ ζ, ζ ≠ a → f a ζ = g ζ / ((ζ - a) * deriv g a))
    (hx : ∀ ζ, x ζ = dist ζ z / massRadius μ z)
    (hbz : ∀ ζ, bz ζ = 1 / (1 + x ζ ^ m')) (hbz0 : ∀ ζ, 0 ≤ bz ζ) (hbz1 : ∀ ζ, bz ζ ≤ 1)
    (hbsum : Summable fun a : {w | g w = 0} ↦ bz a)
    (hxbsum : Summable fun a : {w | g w = 0} ↦ (1 + x a) * bz a)
    (hbtsum : ∑' a : {w | g w = 0}, bz a ≤ C₆')
    (hxbtsum : ∑' a : {w | g w = 0}, (1 + x a) * bz a ≤ C₆') (hC₆' : 0 ≤ C₆')
    (hK₀0 : 0 ≤ K₀)
    (hhP : ∀ ζ, ‖h ζ‖ * ‖P ζ‖ ≤ K₀ * Real.exp (φ ζ) * bz ζ)
    (hsumT : ∀ ζ, Summable fun a : {w | g w = 0} ↦ ‖h a * P a * f a ζ‖)
    (hQd : Differentiable ℂ Q)
    (hΦQ : ∀ ζ, h ζ * P ζ - ∑' a : {w | g w = 0}, h a * P a * f a ζ = Q ζ * g ζ) :
    Q z = 0 := by
  have hc₀0 : 0 < c₀ := by rw [hc₀]; positivity
  have hc₀δ : c₀ * (2 + δ) = δ := by rw [hc₀]; field_simp
  have hρz0 := hρ z
  have hZne : {w | g w = 0}.Nonempty := by obtain ⟨w, hw, -⟩ := hg.dense 0; exact ⟨w, hw⟩
  set F := {ζ : ℂ | c₀ * massRadius μ ζ ≤ infDist ζ {w | g w = 0}}
  have hnotF : ∀ ζ ∉ F, ∃ a ∈ {w | g w = 0}, dist ζ a < δ * massRadius μ a / 2 :=
    fun ζ hζ ↦ normLeTsum_notF hδ hc₀0 hc₀δ hZne hζ
  have hsph : ∀ a ∈ {w | g w = 0}, ∀ w ∈ sphere a (δ * massRadius μ a / 2), w ∈ F :=
    fun a ha w hw ↦ normLeTsum_sphere hg hδ hρ hc₀ hZne ha hw
  have hK₀C : 0 ≤ K₀ * C := mul_nonneg hK₀0 hC.le
  have hQF : ∀ ζ ∈ F, ‖Q ζ‖ ≤ K₀ * C * (bz ζ / c₀ +
      ∑' a : {w | g w = 0}, bz a * (massRadius μ a / dist ζ a)) := by
    intro ζ hζ
    obtain ⟨hFg, hg0⟩ := normLeTsum_Fg hg hC hρ hc₀0 hζ
    obtain ⟨hL, -, -⟩ := normLeTsum_LS hρ hc₀0 hinv hform hx hbz0 hbsum hxbsum hbtsum
      hxbtsum hK₀0 hhP (hsumT ζ) hζ
    exact normLeTsum_QF hC hc₀0 hK₀0 (hbz0 ζ) hg0 hFg (hΦQ ζ) (hhP ζ) hL
  have hQbF : ∀ ζ ∈ F, ‖Q ζ‖ ≤ K₀ * C * (1 / c₀ + (1 / c₀ + 1) * C₆') := fun ζ hζ ↦
    normLeTsum_Qbdd hc₀0 (hbz1 ζ) (normLeTsum_LS hρ hc₀0 hinv hform hx hbz0 hbsum hxbsum
      hbtsum hxbtsum hK₀0 hhP (hsumT ζ) hζ).2.1 hK₀C (hQF ζ hζ)
  have hQdec : ∀ ζ ∈ F, 0 < dist ζ z → ‖Q ζ‖ ≤
      K₀ * C * (1 / c₀ + 2 * (1 / c₀ + 1) * C₆') * (massRadius μ z / dist ζ z) := by
    intro ζ hζ hD
    have hxζ : 0 < x ζ := by rw [hx]; exact div_pos hD hρz0
    have hb : bz ζ ≤ massRadius μ z / dist ζ z := by
      calc bz ζ ≤ 1 / x ζ := by rw [hbz]; exact Incl.inv_one_add_pow_le_inv hxζ hm'1
        _ = massRadius μ z / dist ζ z := by rw [hx, one_div_div]
    exact normLeTsum_Qdec hc₀0 hb ((normLeTsum_LS hρ hc₀0 hinv hform hx hbz0 hbsum hxbsum
      hbtsum hxbtsum hK₀0 hhP (hsumT ζ) hζ).2.2 hD) hK₀C (hQF ζ hζ)
  exact normLeTsum_Q_zero hδ (by positivity) hρ hQd hnotF hsph hQbF hQdec

/-- **Pointwise domination on the zero set of a multiplier** (proof of Lemma 38, sampling part).
For `ε > 0` and `m ∈ ℕ` there is `C' > 0` such that every `h ∈ F^∞_{(1-ε)φ}` satisfies
`|h(z)| e^{-(1-ε)φ(z)} ≤ C' ∑_{λ ∈ Z(g)} |h(λ)| e^{-(1-ε)φ(λ)} / (1 + (|λ - z|/ρ(z))^m)`.
(From `h(z) = ∑_λ h(λ) P_z(λ) g(z)/((z - λ) g'(λ))`, `P_z` the peak function of Theorem 18 for
`ε`, which follows from the maximum principle and Liouville's theorem.) -/
theorem IsMultiplierWith.norm_le_tsum {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hφ : IsDoublingWeight φ μ) (hC : 0 < C) (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ h : ℂ → ℂ,
      MemFock (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • μ) ∞ h →
      ∀ z : ℂ, ENNReal.ofReal (‖h z‖ * Real.exp (-((1 - ε) * φ z))) ≤ ENNReal.ofReal C' *
        ∑' a : {w | g w = 0}, ENNReal.ofReal
          (‖h a‖ * Real.exp (-((1 - ε) * φ a)) / (1 + (dist (a : ℂ) z / massRadius μ z) ^ m)) := by
  classical
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hρ : ∀ z, 0 < massRadius μ z := hμ.massRadius_pos
  obtain ⟨hne, hinv, hfd, hform, hfδ, hfM⟩ := dual_props hg hφ hC hδ
  set M := 1 + 2 * C ^ 2 * max 1 R
  set Z := {w | g w = 0}
  set f : ℂ → ℂ → ℂ := fun a z ↦ dslope g a z / deriv g a
  obtain ⟨m₆, -, h6⟩ := lemma6 Cd δ hδ
  set k := ⌈m₆⌉₊
  obtain ⟨C₆, hC₆, h6m⟩ := h6 k (Nat.le_ceil _)
  set m' := max m (k + 1)
  have hmm' : m ≤ m' := le_max_left _ _
  have hkm' : k + 1 ≤ m' := le_max_right _ _
  obtain ⟨C₁₈, hP⟩ := theorem18 φ μ hφ ε hε m'
  set Cp := max C₁₈ 0
  have hCp : 0 ≤ Cp := le_max_right _ _
  set c₀ := δ / (2 + δ) with hc₀
  refine ⟨2 * Cp * M + 1, by positivity, fun h hh z ↦ ?_⟩
  obtain ⟨P, hPd, hP1, hPb⟩ := hP z
  have hρz0 : 0 < massRadius μ z := hρ z
  set x : ℂ → ℝ := fun ζ ↦ dist ζ z / massRadius μ z
  set bz : ℂ → ℝ := fun ζ ↦ 1 / (1 + x ζ ^ m')
  obtain ⟨hx0, hbz0, hbz1, hbsum, hxbsum, hbtsum, hxbtsum⟩ := normLeTsum_decay (x := x)
    (bz := bz) (fun _ ↦ rfl) hρz0 (fun _ ↦ rfl) hkm' hC₆ (h6m μ hμ Z hg.separated z).1
  obtain ⟨H, hH0, hhH⟩ := normLeTsum_bound_h hh
  have hPb' := normLeTsum_Pbound (le_max_left C₁₈ 0) hx0 (fun _ ↦ rfl) (fun ζ ↦ hPb ζ)
  set K₀ := H * Cp * Real.exp (-(ε * φ z))
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hhP := normLeTsum_hhP (z := z) hH0 hhH hPb'
  have hT2 : ∀ a ∈ Z, ∀ ζ, ‖h a * P a * f a ζ‖ ≤ K₀ * M * Real.exp (φ ζ) * bz a :=
    fun a ha ζ ↦ normLeTsum_T2 hK₀0 hbz0 hhP ζ (hfM a ha ζ)
  have hsumT : ∀ ζ, Summable fun a : Z ↦ ‖h a * P a * f a ζ‖ := fun ζ ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ hT2 a a.property ζ) (hbsum.mul_left _)
  obtain ⟨hLd, hLZ⟩ := normLeTsum_series (mul_nonneg hK₀0 (by positivity))
    (continuousOn_univ.1 hφ.weight.continuousOn) (fun a _ ↦ hfd a)
    (fun a ha b hb ↦ hfδ a ha b hb) hbz0 hbsum hT2
  set L : ℂ → ℂ := fun ζ ↦ ∑' a : Z, h a * P a * f a ζ
  have hΦZ : ∀ a, g a = 0 → h a * P a - L a = 0 := fun a ha ↦ by
    rw [sub_eq_zero]; exact (hLZ a ha).symm
  obtain ⟨Q, hQd, hΦQ⟩ := exists_differentiable_eq_mul_of_simple_zeros
    ((hh.1.mul hPd).sub hLd) hg.differentiable hne hΦZ
  have hΦQ' : ∀ ζ, h ζ * P ζ - L ζ = Q ζ * g ζ := hΦQ
  have hQz : Q z = 0 := normLeTsum_Q_vanish hg hC hδ hρ hc₀ (le_trans (by omega) hkm')
    (fun a ha ↦ hinv a ha) (fun a ha ζ hζ ↦ hform a ha ζ hζ) (fun _ ↦ rfl) (fun _ ↦ rfl)
    hbz0 hbz1 hbsum hxbsum hbtsum hxbtsum (by positivity) hK₀0 hhP hsumT hQd hΦQ'
  have hΦz : h z * P z - L z = 0 := by rw [hΦQ' z, hQz, zero_mul]
  rw [hP1, mul_one, sub_eq_zero] at hΦz
  exact normLeTsum_final hCp (by positivity) hmm' (fun _ ↦ rfl) hx0 (fun _ ↦ rfl) hbz0 hbsum
    hhH hPb' (fun a ha ↦ hfM a ha z) (hsumT z) hΦz

/-- **Lemma 38, interpolation, for zero sets of multipliers**:
`Z(g) ∈ Int F^p_{(1+ε)φ}` for every `ε > 0` and `p ∈ [1, ∞]`. -/
theorem IsMultiplierWith.isInterpolating {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hφ : IsDoublingWeight φ μ) (hC : 0 < C) (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsInterpolating (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p {w | g w = 0} := by
  obtain ⟨M, f, -, hfd, hfδ, hfM⟩ := hg.exists_dualFamily hφ hC hδ
  exact isInterpolating_of_dualFamily hφ (hg.isRhoSeparated hδ) (fun a ha ↦ hfd a ha)
    (fun a ha b hb ↦ hfδ a ha b hb) (fun a ha z ↦ hfM a ha z) hε hp

/-- **Lemma 38, interpolation part, in the form of the conclusion of `theorem17`** (used by M17,
Theorem 41): the zero set of an entire `g` with `ρ`-separated, `ρ`-dense zeros and
`|g| ≃ e^{φ} d(·, Z(g))/ρ` is in `Int F^p_{(1+ε)φ}` for every `ε > 0` and `p ∈ [1, ∞]`. -/
theorem lemma38_int {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    {R C : ℝ} (hg : Differentiable ℂ g) (hC : 0 < C) (hsep : IsRhoSeparated μ {w | g w = 0})
    (hdense : ∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z)
    (hbd : ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖ ∧
      ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)))
    {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsInterpolating (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p {w | g w = 0} := by
  obtain ⟨δ, hδ, hδsep⟩ := (isRhoSeparated_iff μ _).1 hsep
  exact IsMultiplierWith.isInterpolating (R := R)
    ⟨hg, hδsep, hdense, fun z ↦ (hbd z).1, fun z ↦ (hbd z).2⟩ hφ hC hδ hε hp

/-- **Lemma 38, sampling, for zero sets of multipliers**:
`Z(g) ∈ Samp F^p_{(1-ε)φ}` for every `0 < ε < 1` and `p ∈ [1, ∞]`. -/
theorem IsMultiplierWith.isSampling {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hφ : IsDoublingWeight φ μ) (hC : 0 < C) (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsSampling (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • μ) p {w | g w = 0} := by
  have hc : (0 : ℝ) < 1 - ε := by linarith
  have hφ' := hφ.const_mul hc
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hsep' : IsRhoSeparated (ENNReal.ofReal (1 - ε) • μ) {w | g w = 0} :=
    (isRhoSeparated_smul_iff hμ hc _).2 (hg.isRhoSeparated hδ)
  obtain ⟨A, hA1, hA⟩ := massRadius_smul_comparison Cd (1 - ε) hc
  refine isSampling_of_forall_le_tsum hφ' hsep' (fun m ↦ ?_) hp
  obtain ⟨C', hC', hdom⟩ := hg.norm_le_tsum hφ hC hδ hε m
  refine ⟨C' * A ^ m, fun h hh z ↦ (hdom h hh z).trans ?_⟩
  rw [ENNReal.ofReal_mul hC'.le, mul_assoc]
  refine mul_le_mul_right ?_ (ENNReal.ofReal C')
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 := Incl.inv_one_add_div_pow_le hA1 (hμ.massRadius_pos z) (hA μ hμ z).1
    (dist_nonneg (x := (a : ℂ)) (y := z)) m
  calc ‖h a‖ * Real.exp (-((1 - ε) * φ a)) / (1 + (dist (a : ℂ) z / massRadius μ z) ^ m)
      = ‖h a‖ * Real.exp (-((1 - ε) * φ a)) *
          (1 / (1 + (dist (a : ℂ) z / massRadius μ z) ^ m)) := by rw [mul_one_div]
    _ ≤ ‖h a‖ * Real.exp (-((1 - ε) * φ a)) *
          (A ^ m / (1 + (dist (a : ℂ) z / massRadius (ENNReal.ofReal (1 - ε) • μ) z) ^ m)) := by
        gcongr
    _ = _ := by ring

/-- **Lemma 38** (paper, p. 901): a net `Λ` associated to `φ` is in `Int F^p_{(1+ε)φ}` and,
for `ε < 1`, in `Samp F^p_{(1-ε)φ}`, for all `ε > 0` and `1 ≤ p ≤ ∞`.  (The paper says "for all
`ε > 0`"; for `ε ≥ 1` the weight `(1-ε)φ` is not a doubling weight.) -/
theorem lemma38 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hΛ : IsNet φ μ Λ) {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsInterpolating (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p Λ ∧
      (ε < 1 → IsSampling (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • μ) p Λ) := by
  obtain ⟨g, C, R, δ, hC, hδ, hg, rfl⟩ := hΛ.exists_multiplier
  exact ⟨hg.isInterpolating hφ hC hδ hε hp, fun hε1 ↦ hg.isSampling hφ hC hδ hε hε1 hp⟩

/-- **Nets for regular weights, packaged** (Theorem 17 + Lemma 37 + Lemma 38, sampling part):
there is a `ρ`-separated `S` with `D⁺_{Δφ}(S) = D⁻_{Δφ}(S) = 1/2π`
and `S ∈ Samp F^p_{(1-ε)φ}` for all `0 < ε < 1` and `p ∈ [1, ∞]`.  (Only the doubling-weight
part of `IsRegularWeight` is used.) -/
theorem exists_net {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K) :
    ∃ S : Set ℂ, IsRhoSeparated (densityMeasure w) S ∧
      upperDensity (densityMeasure w) S = criticalDensity ∧
      lowerDensity (densityMeasure w) S = criticalDensity ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ p : ℝ≥0∞, 1 ≤ p →
        IsSampling (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • densityMeasure w) p S := by
  obtain ⟨S, hS⟩ := exists_isNet hφ.doublingWeight
  obtain ⟨g, C, R, δ, -, hδ, hg, hgS⟩ := hS.exists_multiplier
  have h37 := lemma37 hφ.doublingWeight hS
  exact ⟨S, hgS ▸ hg.isRhoSeparated hδ, h37.1, h37.2,
    fun ε hε hε1 p hp ↦ (lemma38 hφ.doublingWeight hS hε hp).2 hε1⟩

end MMO
