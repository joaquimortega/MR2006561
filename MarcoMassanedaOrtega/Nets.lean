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
      set d := dist z a with hd
      have hd0 : 0 < d := dist_pos.2 hza
      have hdn : ‖z - a‖ = d := (dist_eq_norm z a).symm
      rw [hdn]
      set I := infDist z {w | g w = 0} with hI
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
          (‖h a‖ * Real.exp (-((1 - ε) * φ a)) / (1 + (dist (a : ℂ) z / massRadius μ z) ^ m)) :=
  sorry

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
  refine ENNReal.tsum_le_tsum fun a ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 := Incl.inv_one_add_div_pow_le hA1 (hμ.massRadius_pos z) (hA μ hμ z).1
    (dist_nonneg (x := (a : ℂ)) (y := z)) m
  have h2 : 0 ≤ ‖h a‖ * Real.exp (-((1 - ε) * φ a)) := by positivity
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
  obtain ⟨g, C, R, δ, hC, hδ, hg, hgS⟩ := hS.exists_multiplier
  have h37 := lemma37 hφ.doublingWeight hS
  exact ⟨S, hgS ▸ hg.isRhoSeparated hδ, h37.1, h37.2,
    fun ε hε hε1 p hp ↦ (lemma38 hφ.doublingWeight hS hε hp).2 hε1⟩

end MMO
