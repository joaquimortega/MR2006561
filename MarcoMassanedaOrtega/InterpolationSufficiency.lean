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

All statements are proved in the blueprint; proofs here are `sorry`.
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
  have hρ := massRadius_nonneg μ z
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
  set ρ := massRadius μ z with hρdef
  have hsρ : 0 < s * ρ := by linarith
  have hαsρ : 0 < α * (s * ρ) := by rw [← mul_assoc]; linarith
  have hα0 : 0 < α := pos_of_mul_pos_left hαsρ hsρ.le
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
    have h5 : (L * (s * ρ)) ^ 2 = L ^ 2 * (s * ρ) ^ 2 := by ring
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
  have h2 : 0 ≤ η * dist z ζ := mul_nonneg hη dist_nonneg
  show dist z ζ < τ z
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
          have h1η : 0 < 1 - η := by linarith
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
  set ρr := massRadius (ENNReal.ofReal (Real.exp (-r)) • μ) with hρr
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
  have h3 : 0 ≤ 1 / r := by positivity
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

/-- **Theorem 43** (p. 906).  Let `μ` be doubling and `ν` a positive measure with
`ν(D^r(z)) ≤ (1-ε) μ(D^r(z))` for all `r ≥ r₀` and all `z` (17).  There is `s₀` such that
`ν(R^s_α(z)) ≤ (1 - ε/2) μ(R^s_α(z))` for all `s ≥ s₀`, all ratios `α ∈ [L⁻¹, L]` and all `z`.
(`s₀` depends only on `Cd`, `L`, `ε`, `r₀`.  The paper takes `L = e`, `e` from Theorem 8(b).) -/
theorem theorem43 (Cd : ℝ≥0) (L : ℝ) (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) (r₀ : ℝ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ μ ν : Measure ℂ, IsDoublingMeasure μ Cd →
      (∀ r : ℝ, r₀ ≤ r → ∀ z : ℂ, ν (rhoBall μ z r) ≤ ENNReal.ofReal (1 - ε) * μ (rhoBall μ z r)) →
      ∀ s : ℝ, s₀ ≤ s → ∀ α : ℝ, L⁻¹ ≤ α → α ≤ L → ∀ z : ℂ,
        ν (rhoRect μ z α s) ≤ ENNReal.ofReal (1 - ε / 2) * μ (rhoRect μ z α s) := sorry

/-- **The upper density in quasi-squares** (Theorem 43 for the counting measure of `Λ`): if
`D⁺_μ(Λ) < θ`, then `#(Λ ∩ R^s_α(z)) ≤ θ μ(R^s_α(z))` for all large `s`, all `α ∈ [L⁻¹, L]`
and all `z`. -/
theorem encard_inter_rhoRect_le {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} {θ : ℝ≥0∞} (hD : upperDensity μ Λ < θ) {L : ℝ} (hL : 1 ≤ L) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∀ α : ℝ, L⁻¹ ≤ α → α ≤ L → ∀ z : ℂ,
      ((Λ ∩ rhoRect μ z α s).encard : ℝ≥0∞) ≤ θ * μ (rhoRect μ z α s) := sorry

/-! ## Theorem 41 -/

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
            (infDist z {w | g w = 0} / massRadius (ENNReal.ofReal (1 - ε) • μ) z)) := sorry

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
        simp only [hG, Set.indicator_of_mem a.2]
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
