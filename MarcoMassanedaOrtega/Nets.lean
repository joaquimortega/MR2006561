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
          (‖h a‖ * Real.exp (-((1 - ε) * φ a)) / (1 + (dist (a : ℂ) z / massRadius μ z) ^ m)) := by
  classical
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hρ : ∀ z, 0 < massRadius μ z := hμ.massRadius_pos
  obtain ⟨hne, hinv, hfd, hform, hfδ, hfM⟩ := dual_props hg hφ hC hδ
  set M := 1 + 2 * C ^ 2 * max 1 R with hMdef
  have hM0 : 0 < M := by positivity
  set Z := {w | g w = 0} with hZ
  set f : ℂ → ℂ → ℂ := fun a z ↦ dslope g a z / deriv g a with hf
  have hZne : Z.Nonempty := by obtain ⟨w, hw, -⟩ := hg.dense 0; exact ⟨w, hw⟩
  obtain ⟨m₆, -, h6⟩ := lemma6 Cd δ hδ
  set k := ⌈m₆⌉₊ with hk
  obtain ⟨C₆, hC₆, h6m⟩ := h6 k (Nat.le_ceil _)
  set m' := max m (k + 1) with hm'
  have hmm' : m ≤ m' := le_max_left _ _
  have hkm' : k + 1 ≤ m' := le_max_right _ _
  obtain ⟨C₁₈, hP⟩ := theorem18 φ μ hφ ε hε m'
  set Cp := max C₁₈ 0 with hCp
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  set c₀ := δ / (2 + δ) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hc₀δ : c₀ * (2 + δ) = δ := by rw [hc₀]; field_simp
  refine ⟨2 * Cp * M + 1, by positivity, fun h hh z ↦ ?_⟩
  obtain ⟨P, hPd, hP1, hPb⟩ := hP z
  set ρz := massRadius μ z with hρz
  have hρz0 : 0 < ρz := hρ z
  -- the decay `b(ζ) = 1/(1 + (|ζ - z|/ρ(z))^{m'})`
  set x : ℂ → ℝ := fun ζ ↦ dist ζ z / ρz with hx
  have hx0 : ∀ ζ, 0 ≤ x ζ := fun ζ ↦ div_nonneg dist_nonneg hρz0.le
  set bz : ℂ → ℝ := fun ζ ↦ 1 / (1 + x ζ ^ m') with hbz
  have hbz0 : ∀ ζ, 0 ≤ bz ζ := fun ζ ↦ by have := hx0 ζ; positivity
  have hbz1 : ∀ ζ, bz ζ ≤ 1 := fun ζ ↦ by
    rw [hbz, div_le_one (by have := hx0 ζ; positivity)]
    have := pow_nonneg (hx0 ζ) m'; linarith
  -- sums over `Z` (Lemma 6)
  set wz : ℂ → ℝ := fun a ↦ (1 + qdist μ z a) ^ (-(k : ℝ)) with hwz
  have hwz0 : ∀ a, 0 ≤ wz a := fun a ↦
    Real.rpow_nonneg (by have := qdist_nonneg μ z a; linarith) _
  have hwsumE := (h6m μ hμ Z hg.separated z).1
  have hwsum : Summable fun a : Z ↦ wz a :=
    Incl.summable_of_tsum_ofReal_ne_top (fun a ↦ hwz0 _)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hwsumE)
  have hwtsum : ∑' a : Z, wz a ≤ C₆ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun a ↦ hwz0 _) hwsum] at hwsumE
    exact (ENNReal.ofReal_le_ofReal_iff hC₆.le).1 hwsumE
  have hxq : ∀ a, qdist μ z a = x a := fun a ↦ by rw [qdist, dist_comm]
  have hB2 : ∀ a, (1 + x a) * bz a ≤ 2 ^ m' * wz a := by
    intro a
    have h1 := Incl.inv_one_add_pow_le (hx0 a) m'
    have hb : 1 ≤ 1 + x a := le_add_of_nonneg_right (hx0 a)
    calc (1 + x a) * bz a ≤ (1 + x a) * (2 ^ m' * (1 + x a) ^ (-(m' : ℝ))) := by
          gcongr
      _ = 2 ^ m' * ((1 + x a) ^ (1 : ℝ) * (1 + x a) ^ (-(m' : ℝ))) := by
          rw [Real.rpow_one]; ring
      _ = 2 ^ m' * (1 + x a) ^ (1 + -(m' : ℝ)) := by
          rw [Real.rpow_add (by linarith)]
      _ ≤ 2 ^ m' * wz a := by
          show 2 ^ m' * (1 + x a) ^ (1 + -(m' : ℝ)) ≤ 2 ^ m' * (1 + qdist μ z a) ^ (-(k : ℝ))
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
  set C₆' := 2 ^ m' * C₆ with hC₆'
  have hbtsum : ∑' a : Z, bz a ≤ C₆' :=
    (hbsum.tsum_le_tsum (fun a : Z ↦ hB1 a) (hwsum.mul_left _)).trans
      (by rw [tsum_mul_left, hC₆']; exact mul_le_mul_of_nonneg_left hwtsum (by positivity))
  have hxbtsum : ∑' a : Z, (1 + x a) * bz a ≤ C₆' :=
    (hxbsum.tsum_le_tsum (fun a : Z ↦ hB2 a) (hwsum.mul_left _)).trans
      (by rw [tsum_mul_left, hC₆']; exact mul_le_mul_of_nonneg_left hwtsum (by positivity))
  -- the bound on `h`
  set H := (fockNorm (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • μ) ∞ h).toReal with hH
  have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
  have hhH : ∀ ζ, ‖h ζ‖ ≤ H * Real.exp ((1 - ε) * φ ζ) := fun ζ ↦ by
    have h1 : ENNReal.ofReal (‖h ζ‖ * Real.exp (-((1 - ε) * φ ζ))) ≤
        fockNorm (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • μ) ∞ h := by
      rw [fockNorm_top]
      exact le_iSup (fun ζ ↦ ENNReal.ofReal (‖h ζ‖ * Real.exp (-((1 - ε) * φ ζ)))) ζ
    have h2 := (ENNReal.ofReal_le_iff_le_toReal hh.2.ne).1 h1
    calc ‖h ζ‖ = ‖h ζ‖ * Real.exp (-((1 - ε) * φ ζ)) * Real.exp ((1 - ε) * φ ζ) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ H * Real.exp ((1 - ε) * φ ζ) := by gcongr
  have hPb' : ∀ ζ, ‖P ζ‖ ≤ Cp * Real.exp (ε * (φ ζ - φ z)) * bz ζ := fun ζ ↦ by
    have hD : 0 < 1 + x ζ ^ m' := by have := hx0 ζ; positivity
    calc ‖P ζ‖ ≤ C₁₈ * Real.exp (ε * (φ ζ - φ z)) / (1 + (dist ζ z / massRadius μ z) ^ m') :=
          hPb ζ
      _ ≤ Cp * Real.exp (ε * (φ ζ - φ z)) / (1 + x ζ ^ m') :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) hD.le
      _ = _ := by rw [hbz]; ring
  set K₀ := H * Cp * Real.exp (-(ε * φ z)) with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hhP : ∀ ζ, ‖h ζ‖ * ‖P ζ‖ ≤ K₀ * Real.exp (φ ζ) * bz ζ := fun ζ ↦ by
    calc ‖h ζ‖ * ‖P ζ‖ ≤ (H * Real.exp ((1 - ε) * φ ζ)) *
          (Cp * Real.exp (ε * (φ ζ - φ z)) * bz ζ) :=
          mul_le_mul (hhH ζ) (hPb' ζ) (norm_nonneg _) (by positivity)
      _ = H * Cp * (Real.exp ((1 - ε) * φ ζ) * Real.exp (ε * (φ ζ - φ z))) * bz ζ := by ring
      _ = K₀ * Real.exp (φ ζ) * bz ζ := by
          have he : Real.exp ((1 - ε) * φ ζ) * Real.exp (ε * (φ ζ - φ z)) =
              Real.exp (-(ε * φ z)) * Real.exp (φ ζ) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          rw [he, hK₀]; ring
  set u : ℂ → ℂ := fun a ↦ h a * P a with hu
  have hT2 : ∀ a ∈ Z, ∀ ζ, ‖u a * f a ζ‖ ≤ K₀ * M * Real.exp (φ ζ) * bz a := by
    intro a ha ζ
    rw [norm_mul, hu, norm_mul]
    calc ‖h a‖ * ‖P a‖ * ‖f a ζ‖ ≤ (K₀ * Real.exp (φ a) * bz a) *
          (M * Real.exp (φ ζ - φ a)) :=
          mul_le_mul (hhP a) (hfM a ha ζ) (norm_nonneg _)
            (mul_nonneg (mul_nonneg hK₀0 (Real.exp_pos _).le) (hbz0 _))
      _ = K₀ * M * (Real.exp (φ a) * Real.exp (φ ζ - φ a)) * bz a := by ring
      _ = K₀ * M * Real.exp (φ ζ) * bz a := by rw [← Real.exp_add]; ring_nf
  have hsumT : ∀ ζ, Summable fun a : Z ↦ ‖u a * f a ζ‖ := fun ζ ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ hT2 a a.2 ζ) (hbsum.mul_left _)
  set L : ℂ → ℂ := fun ζ ↦ ∑' a : Z, u a * f a ζ with hL
  have hLd : Differentiable ℂ L := by
    refine Incl.differentiable_tsum (fun a ↦ (hfd a).const_mul (u a)) fun ζ₀ ↦ ?_
    obtain ⟨Kb, hKb⟩ := (isCompact_closedBall ζ₀ 1).exists_bound_of_continuousOn
      (continuousOn_univ.1 hφ.weight.continuousOn).continuousOn
    refine ⟨1, one_pos, fun a : Z ↦ K₀ * M * Real.exp Kb * bz a, hbsum.mul_left _,
      fun a ζ hζ ↦ (hT2 a a.2 ζ).trans ?_⟩
    have : φ ζ ≤ Kb := (le_abs_self _).trans
      (by simpa [Real.norm_eq_abs] using hKb ζ (ball_subset_closedBall hζ))
    show K₀ * M * Real.exp (φ ζ) * bz a ≤ K₀ * M * Real.exp Kb * bz a
    have := hbz0 a
    gcongr
  have hLZ : ∀ b ∈ Z, L b = u b := by
    intro b hb
    simp only [hL]
    rw [tsum_eq_single (⟨b, hb⟩ : Z)]
    · simp only [hf, hfδ b hb b hb, ↓reduceIte, mul_one]
    · intro a ha
      have : (a : ℂ) ≠ b := fun h ↦ ha (Subtype.ext h)
      simp only [hf, hfδ a a.2 b hb, this, ↓reduceIte, mul_zero]
  set Φ : ℂ → ℂ := fun ζ ↦ h ζ * P ζ - L ζ with hΦ
  have hΦd : Differentiable ℂ Φ := (hh.1.mul hPd).sub hLd
  have hΦZ : ∀ a, g a = 0 → Φ a = 0 := fun a ha ↦ by
    simp only [hΦ, hLZ a ha, hu, sub_self]
  obtain ⟨Q, hQd, hΦQ⟩ := exists_differentiable_eq_mul_of_simple_zeros hΦd
    hg.differentiable hne hΦZ
  -- the set `F` of points at distance `≥ c₀ ρ` from `Z`
  set F := {ζ : ℂ | c₀ * massRadius μ ζ ≤ infDist ζ Z} with hFdef
  have hFZ : ∀ ζ ∈ F, ∀ a ∈ Z, c₀ * massRadius μ ζ ≤ dist ζ a := fun ζ hζ a ha ↦
    le_trans hζ (infDist_le_dist_of_mem ha)
  have hFpos : ∀ ζ ∈ F, ∀ a ∈ Z, 0 < dist ζ a := fun ζ hζ a ha ↦
    lt_of_lt_of_le (by have := hρ ζ; positivity) (hFZ ζ hζ a ha)
  have hFne : ∀ ζ ∈ F, ∀ a ∈ Z, ζ ≠ a := fun ζ hζ a ha h ↦ by
    have := hFpos ζ hζ a ha; rw [h, dist_self] at this; exact lt_irrefl _ this
  have hFg : ∀ ζ ∈ F, C⁻¹ * c₀ * Real.exp (φ ζ) ≤ ‖g ζ‖ := by
    intro ζ hζ
    have hρζ := hρ ζ
    have h1 : c₀ ≤ infDist ζ Z / massRadius μ ζ := by rw [le_div_iff₀ hρζ]; exact hζ
    calc C⁻¹ * c₀ * Real.exp (φ ζ) = C⁻¹ * (Real.exp (φ ζ) * c₀) := by ring
      _ ≤ C⁻¹ * (Real.exp (φ ζ) * (infDist ζ Z / massRadius μ ζ)) := by gcongr
      _ ≤ ‖g ζ‖ := hg.le_norm ζ
  have hFg0 : ∀ ζ ∈ F, 0 < ‖g ζ‖ := fun ζ hζ ↦ lt_of_lt_of_le (by positivity) (hFg ζ hζ)
  set K₁ := 1 / c₀ + 1 with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hG1 : ∀ ζ ∈ F, ∀ a ∈ Z, massRadius μ a / dist ζ a ≤ K₁ := by
    intro ζ hζ a ha
    have hd := hFpos ζ hζ a ha
    have h1 := massRadius_le_add_dist μ a ζ
    have h2 := hFZ ζ hζ a ha
    have h3 : massRadius μ ζ ≤ dist ζ a / c₀ := by rw [le_div_iff₀ hc₀0]; linarith
    rw [dist_comm a ζ] at h1
    rw [div_le_iff₀ hd]
    calc massRadius μ a ≤ massRadius μ ζ + dist ζ a := h1
      _ ≤ dist ζ a / c₀ + dist ζ a := by linarith
      _ = K₁ * dist ζ a := by rw [hK₁]; ring
  have hG2 : ∀ ζ ∈ F, 0 < dist ζ z → ∀ a ∈ Z,
      massRadius μ a / dist ζ a ≤ 2 * K₁ * (1 + x a) * (ρz / dist ζ z) := by
    intro ζ hζ hD a ha
    have hd := hFpos ζ hζ a ha
    have hxa : x a * ρz = dist a z := by
      show dist a z / ρz * ρz = dist a z
      exact div_mul_cancel₀ _ hρz0.ne'
    have h1 : massRadius μ a ≤ ρz * (1 + x a) := by
      calc massRadius μ a ≤ ρz + dist a z := massRadius_le_add_dist μ a z
        _ = ρz * (1 + x a) := by rw [← hxa]; ring
    have hxa0 := hx0 a
    by_cases hc : dist a z ≤ dist ζ z / 2
    · have h2 : dist ζ z / 2 ≤ dist ζ a := by have := dist_triangle ζ a z; linarith
      calc massRadius μ a / dist ζ a ≤ ρz * (1 + x a) / (dist ζ z / 2) :=
            div_le_div₀ (by positivity) h1 (by positivity) h2
        _ = 2 * 1 * (1 + x a) * (ρz / dist ζ z) := by field_simp
        _ ≤ 2 * K₁ * (1 + x a) * (ρz / dist ζ z) := by
            gcongr; rw [hK₁]; exact le_add_of_nonneg_left (by positivity)
    · push Not at hc
      have h2 : 1 ≤ 2 * (1 + x a) * (ρz / dist ζ z) := by
        have : 2 * (1 + x a) * (ρz / dist ζ z) = 2 * (ρz + dist a z) / dist ζ z := by
          rw [← hxa]; ring
        rw [this, le_div_iff₀ hD]; linarith
      calc massRadius μ a / dist ζ a ≤ K₁ := hG1 ζ hζ a ha
        _ = K₁ * 1 := (mul_one _).symm
        _ ≤ K₁ * (2 * (1 + x a) * (ρz / dist ζ z)) := by gcongr
        _ = 2 * K₁ * (1 + x a) * (ρz / dist ζ z) := by ring
  -- the terms of the series at points of `F`
  have hT3 : ∀ ζ ∈ F, ∀ a ∈ Z, ‖u a * f a ζ‖ ≤
      ‖g ζ‖ * (K₀ * C * (bz a * (massRadius μ a / dist ζ a))) := by
    intro ζ hζ a ha
    have hd := hFpos ζ hζ a ha
    have hg' : 0 < ‖deriv g a‖ := norm_pos_iff.2 (hne a ha)
    have hfz : ‖f a ζ‖ ≤ ‖g ζ‖ * (C * massRadius μ a * Real.exp (-φ a)) / dist ζ a := by
      simp only [hf]
      rw [hform a ha ζ (hFne ζ hζ a ha), norm_div, norm_mul, ← dist_eq_norm]
      calc ‖g ζ‖ / (dist ζ a * ‖deriv g a‖) = ‖g ζ‖ * ‖deriv g a‖⁻¹ / dist ζ a := by
            field_simp
        _ ≤ ‖g ζ‖ * (C * massRadius μ a * Real.exp (-φ a)) / dist ζ a := by
            gcongr; exact hinv a ha
    rw [norm_mul]
    calc ‖u a‖ * ‖f a ζ‖ ≤ (K₀ * Real.exp (φ a) * bz a) *
          (‖g ζ‖ * (C * massRadius μ a * Real.exp (-φ a)) / dist ζ a) :=
          mul_le_mul (by rw [hu, norm_mul]; exact hhP a) hfz (norm_nonneg _)
            (mul_nonneg (mul_nonneg hK₀0 (Real.exp_pos _).le) (hbz0 _))
      _ = ‖g ζ‖ * (K₀ * C * (bz a * (massRadius μ a / dist ζ a))) *
            (Real.exp (φ a) * Real.exp (-φ a)) := by ring
      _ = ‖g ζ‖ * (K₀ * C * (bz a * (massRadius μ a / dist ζ a))) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  set S : ℂ → ℝ := fun ζ ↦ ∑' a : Z, bz a * (massRadius μ a / dist ζ a) with hS
  have hSsum : ∀ ζ ∈ F, Summable fun a : Z ↦ bz a * (massRadius μ a / dist ζ a) :=
    fun ζ hζ ↦ Summable.of_nonneg_of_le
      (fun a ↦ mul_nonneg (hbz0 _) (div_nonneg (hρ a).le dist_nonneg))
      (fun a ↦ (mul_le_mul_of_nonneg_left (hG1 ζ hζ a a.2) (hbz0 _)).trans_eq (mul_comm _ _))
      (hbsum.mul_left K₁)
  have hSF : ∀ ζ ∈ F, S ζ ≤ K₁ * C₆' := fun ζ hζ ↦
    ((hSsum ζ hζ).tsum_le_tsum
      (fun a : Z ↦ (mul_le_mul_of_nonneg_left (hG1 ζ hζ a a.2) (hbz0 _)).trans_eq (mul_comm _ _))
      (hbsum.mul_left K₁)).trans
      (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hbtsum hK₁0)
  have hSdec : ∀ ζ ∈ F, 0 < dist ζ z → S ζ ≤ 2 * K₁ * C₆' * (ρz / dist ζ z) := by
    intro ζ hζ hD
    have hle : ∀ a : Z, bz a * (massRadius μ a / dist ζ a) ≤
        2 * K₁ * (ρz / dist ζ z) * ((1 + x a) * bz a) := fun a ↦
      (mul_le_mul_of_nonneg_left (hG2 ζ hζ hD a a.2) (hbz0 _)).trans_eq (by ring)
    calc S ζ ≤ ∑' a : Z, 2 * K₁ * (ρz / dist ζ z) * ((1 + x a) * bz a) :=
          (hSsum ζ hζ).tsum_le_tsum hle (hxbsum.mul_left _)
      _ = 2 * K₁ * (ρz / dist ζ z) * ∑' a : Z, (1 + x a) * bz a := tsum_mul_left
      _ ≤ 2 * K₁ * (ρz / dist ζ z) * C₆' := by gcongr
      _ = _ := by ring
  have hLF : ∀ ζ ∈ F, ‖L ζ‖ ≤ ‖g ζ‖ * (K₀ * C * S ζ) := by
    intro ζ hζ
    calc ‖L ζ‖ ≤ ∑' a : Z, ‖u a * f a ζ‖ := norm_tsum_le_tsum_norm (hsumT ζ)
      _ ≤ ∑' a : Z, ‖g ζ‖ * (K₀ * C * (bz a * (massRadius μ a / dist ζ a))) :=
          (hsumT ζ).tsum_le_tsum (fun a ↦ hT3 ζ hζ a a.2)
            (((hSsum ζ hζ).mul_left (K₀ * C)).mul_left _)
      _ = ‖g ζ‖ * (K₀ * C * S ζ) := by rw [tsum_mul_left, tsum_mul_left]
  have hQF : ∀ ζ ∈ F, ‖Q ζ‖ ≤ K₀ * C * (bz ζ / c₀ + S ζ) := by
    intro ζ hζ
    have hg0 := hFg0 ζ hζ
    have hexp : Real.exp (φ ζ) ≤ C * ‖g ζ‖ / c₀ := by
      have h1 := hFg ζ hζ
      rw [le_div_iff₀ hc₀0]
      calc Real.exp (φ ζ) * c₀ = C * (C⁻¹ * c₀ * Real.exp (φ ζ)) := by field_simp
        _ ≤ C * ‖g ζ‖ := by gcongr
    have h1 : ‖Q ζ‖ * ‖g ζ‖ ≤ K₀ * C * (bz ζ / c₀ + S ζ) * ‖g ζ‖ := by
      calc ‖Q ζ‖ * ‖g ζ‖ = ‖Φ ζ‖ := by rw [hΦQ ζ, norm_mul]
        _ ≤ ‖h ζ‖ * ‖P ζ‖ + ‖L ζ‖ := by
            simp only [hΦ]; rw [← norm_mul]; exact norm_sub_le _ _
        _ ≤ K₀ * Real.exp (φ ζ) * bz ζ + ‖g ζ‖ * (K₀ * C * S ζ) :=
            add_le_add (hhP ζ) (hLF ζ hζ)
        _ ≤ K₀ * (C * ‖g ζ‖ / c₀) * bz ζ + ‖g ζ‖ * (K₀ * C * S ζ) := by
            have := hbz0 ζ
            gcongr
        _ = K₀ * C * (bz ζ / c₀ + S ζ) * ‖g ζ‖ := by ring
    exact le_of_mul_le_mul_right h1 hg0
  have hK₀C : 0 ≤ K₀ * C := mul_nonneg hK₀0 hC.le
  set MQ := K₀ * C * (1 / c₀ + K₁ * C₆') with hMQ
  have hQbF : ∀ ζ ∈ F, ‖Q ζ‖ ≤ MQ := fun ζ hζ ↦ (hQF ζ hζ).trans (by
    have h1 : bz ζ / c₀ ≤ 1 / c₀ := div_le_div_of_nonneg_right (hbz1 ζ) hc₀0.le
    have h2 := hSF ζ hζ
    rw [hMQ]
    gcongr)
  set K₂ := K₀ * C * (1 / c₀ + 2 * K₁ * C₆') with hK₂
  have hm'1 : 1 ≤ m' := le_trans (by omega) hkm'
  have hQdec : ∀ ζ ∈ F, 0 < dist ζ z → ‖Q ζ‖ ≤ K₂ * (ρz / dist ζ z) := by
    intro ζ hζ hD
    have hxζ : 0 < x ζ := div_pos hD hρz0
    have hb : bz ζ ≤ ρz / dist ζ z := by
      calc bz ζ ≤ 1 / x ζ := Incl.inv_one_add_pow_le_inv hxζ hm'1
        _ = ρz / dist ζ z := by show 1 / (dist ζ z / ρz) = ρz / dist ζ z; rw [one_div_div]
    calc ‖Q ζ‖ ≤ K₀ * C * (bz ζ / c₀ + S ζ) := hQF ζ hζ
      _ ≤ K₀ * C * ((ρz / dist ζ z) / c₀ + 2 * K₁ * C₆' * (ρz / dist ζ z)) := by
          have h1 := hSdec ζ hζ hD
          have h2 : bz ζ / c₀ ≤ (ρz / dist ζ z) / c₀ := div_le_div_of_nonneg_right hb hc₀0.le
          gcongr
      _ = K₂ * (ρz / dist ζ z) := by rw [hK₂]; ring
  -- points off `F` are close to `Z`; the circles around the points of `Z` lie in `F`
  have hnotF : ∀ ζ ∉ F, ∃ a ∈ Z, dist ζ a < δ * massRadius μ a / 2 := by
    intro ζ hζ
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
  have hsph : ∀ a ∈ Z, ∀ w ∈ sphere a (δ * massRadius μ a / 2), w ∈ F := by
    intro a ha w hw
    rw [mem_sphere] at hw
    have hρa := hρ a
    have h1 : δ * massRadius μ a / 2 ≤ infDist w Z := by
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
    show c₀ * massRadius μ w ≤ infDist w Z
    calc c₀ * massRadius μ w ≤ c₀ * (massRadius μ a + δ * massRadius μ a / 2) := by gcongr
      _ = δ * massRadius μ a / 2 := by rw [hc₀]; field_simp
      _ ≤ infDist w Z := h1
  -- maximum principle and Liouville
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
  -- `F` contains points arbitrarily far from `z`
  have hfar : ∀ D : ℝ, 0 < D → ∃ ζ ∈ F, D < dist ζ z := by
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
  have hQz : Q z = 0 := by
    by_contra hq
    have hq0 : 0 < ‖Q z‖ := norm_pos_iff.2 hq
    have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
    obtain ⟨ζ, hζ, hD⟩ := hfar ((K₂ * ρz + 1) / ‖Q z‖) (by positivity)
    have hD0 : 0 < dist ζ z := lt_trans (by positivity) hD
    have h1 := hQdec ζ hζ hD0
    rw [hconst ζ] at h1
    have h2 : ‖Q z‖ * dist ζ z ≤ K₂ * ρz := by
      calc ‖Q z‖ * dist ζ z ≤ K₂ * (ρz / dist ζ z) * dist ζ z := by gcongr
        _ = K₂ * ρz := by field_simp
    rw [div_lt_iff₀ hq0] at hD
    have := mul_comm (dist ζ z) ‖Q z‖
    linarith
  -- the representation `h(z) = ∑ h(λ) P_z(λ) g_λ(z)` and the estimate
  have hrep : h z = L z := by
    have hΦz : Φ z = 0 := by rw [hΦQ z, hQz, zero_mul]
    simp only [hΦ, hP1, mul_one] at hΦz
    exact sub_eq_zero.1 hΦz
  have hαH : ∀ a, ‖h a‖ * Real.exp (-((1 - ε) * φ a)) ≤ H := fun a ↦ by
    calc ‖h a‖ * Real.exp (-((1 - ε) * φ a))
        ≤ H * Real.exp ((1 - ε) * φ a) * Real.exp (-((1 - ε) * φ a)) := by gcongr; exact hhH a
      _ = H := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hc : ∀ a ∈ Z, ‖u a * f a z‖ * Real.exp (-((1 - ε) * φ z)) ≤
      Cp * M * (‖h a‖ * Real.exp (-((1 - ε) * φ a)) * bz a) := by
    intro a ha
    rw [norm_mul, hu, norm_mul]
    calc ‖h a‖ * ‖P a‖ * ‖f a z‖ * Real.exp (-((1 - ε) * φ z))
        ≤ ‖h a‖ * (Cp * Real.exp (ε * (φ a - φ z)) * bz a) * (M * Real.exp (φ z - φ a)) *
            Real.exp (-((1 - ε) * φ z)) := by
          have := hbz0 a
          gcongr
          · exact hPb' a
          · exact hfM a ha z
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
    calc ‖L z‖ * Real.exp (-((1 - ε) * φ z))
        ≤ (∑' a : Z, ‖u a * f a z‖) * Real.exp (-((1 - ε) * φ z)) := by
          gcongr; exact norm_tsum_le_tsum_norm (hsumT z)
      _ = ∑' a : Z, ‖u a * f a z‖ * Real.exp (-((1 - ε) * φ z)) := tsum_mul_right.symm
      _ ≤ _ := ((hsumT z).mul_right _).tsum_le_tsum (fun a ↦ hc a a.2) hcsum
  calc ENNReal.ofReal (‖h z‖ * Real.exp (-((1 - ε) * φ z)))
      ≤ ENNReal.ofReal (∑' a : Z, Cp * M * (‖h a‖ * Real.exp (-((1 - ε) * φ a)) * bz a)) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ∑' a : Z, ENNReal.ofReal (Cp * M * (‖h a‖ * Real.exp (-((1 - ε) * φ a)) * bz a)) :=
        ENNReal.ofReal_tsum_of_nonneg (fun a ↦ by have := hbz0 a; positivity) hcsum
    _ ≤ ∑' a : Z, ENNReal.ofReal (2 * Cp * M + 1) * ENNReal.ofReal
          (‖h a‖ * Real.exp (-((1 - ε) * φ a)) / (1 + (dist (a : ℂ) z / ρz) ^ m)) := by
        refine ENNReal.tsum_le_tsum fun a ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hE := Incl.inv_one_add_pow_le_of_le (hx0 a) hmm'
        have hα0 : 0 ≤ ‖h a‖ * Real.exp (-((1 - ε) * φ a)) := by positivity
        have hxm : 0 ≤ 1 / (1 + x a ^ m) := by have := hx0 a; positivity
        calc Cp * M * (‖h a‖ * Real.exp (-((1 - ε) * φ a)) * bz a)
            ≤ Cp * M * (‖h a‖ * Real.exp (-((1 - ε) * φ a)) * (2 / (1 + x a ^ m))) := by
              gcongr
          _ = 2 * Cp * M * (‖h a‖ * Real.exp (-((1 - ε) * φ a)) * (1 / (1 + x a ^ m))) := by
              ring
          _ ≤ (2 * Cp * M + 1) * (‖h a‖ * Real.exp (-((1 - ε) * φ a)) * (1 / (1 + x a ^ m))) := by
              gcongr; linarith
          _ = _ := by rw [mul_one_div]
    _ = _ := ENNReal.tsum_mul_left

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
