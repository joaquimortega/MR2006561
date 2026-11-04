import MarcoMassanedaOrtega.Integrals
import MarcoMassanedaOrtega.Bridge

/-!
# M11 — Scaled translations and invariance (paper, §3.4, pp. 886–888)

See `blueprint/M11_Translations.md`.

* `tau x s z = x + s z` is the scaled translation, for an **arbitrary** scale `s > 0` (the paper
  only uses `s = ρ_φ(x)`); `pullback μ x s = (τ_{x,s}⁻¹)_* μ` is the Laplacian of `φ ∘ τ_{x,s}`,
  and `pullbackDensity w x s = s² w ∘ τ_{x,s}` its density.  Identity (11) holds for every `s`:
  `ρ_{μ_{x,s}}(z) = ρ_μ(τ_{x,s} z)/s` (`massRadius_pullback`).
* `kappa q`, `potK q` are the kernel `κ` and the operator `K` of p. 886, with the sign of the
  Taylor polynomial corrected (NOTEBOOK, B7); `translatedWeight q w x s = K[w_{x,s}] - K[w_{x,s}](0)`
  is the paper's `φ_x` (for `s = ρ(x)`).
* Lemma 22 and Lemma 23 are stated for any weight `ψ` and any entire `H` with
  `Re H = φ ∘ τ_{x,s} - ψ`.  This covers both `φ_x` and `(1 + ε) φ_x` (with `(1 + ε) H`): §4
  (Lemma 29, Theorem 36(b)) must translate `(1 + ε) φ` with the scale `ρ_φ(x)` of `φ`, not with
  `ρ_{(1+ε)φ}(x)` (NOTEBOOK).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Scaled translations and pull-back measures -/

/-- The scaled translation `τ_{x,s}(z) = x + s z` (paper, p. 887, with `s = ρ_φ(x)`). -/
def tau (x : ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  x + (s : ℂ) * z

/-- The inverse scaled translation `τ_{x,s}⁻¹(ζ) = (ζ - x)/s`. -/
def tauInv (x : ℂ) (s : ℝ) (ζ : ℂ) : ℂ :=
  (ζ - x) / (s : ℂ)

theorem tau_tauInv (x : ℂ) {s : ℝ} (hs : s ≠ 0) (ζ : ℂ) : tau x s (tauInv x s ζ) = ζ := by
  have : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  simp only [tau, tauInv]
  field_simp
  ring

theorem tauInv_tau (x : ℂ) {s : ℝ} (hs : s ≠ 0) (z : ℂ) : tauInv x s (tau x s z) = z := by
  have : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  simp only [tau, tauInv]
  field_simp
  ring

theorem dist_tau (x : ℂ) {s : ℝ} (hs : 0 < s) (z w : ℂ) :
    dist (tau x s z) (tau x s w) = s * dist z w := by
  simp only [tau, dist_eq_norm]
  rw [show x + (s : ℂ) * z - (x + (s : ℂ) * w) = (s : ℂ) * (z - w) by ring, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hs.le]

theorem continuous_tau (x : ℂ) (s : ℝ) : Continuous (tau x s) := by
  unfold tau; fun_prop

theorem continuous_tauInv (x : ℂ) (s : ℝ) : Continuous (tauInv x s) := by
  unfold tauInv; fun_prop

/-- `τ_{x,s}` as a homeomorphism of `ℂ` (`s ≠ 0`). -/
def tauHomeomorph (x : ℂ) {s : ℝ} (hs : s ≠ 0) : ℂ ≃ₜ ℂ where
  toFun := tau x s
  invFun := tauInv x s
  left_inv := tauInv_tau x hs
  right_inv := tau_tauInv x hs
  continuous_toFun := continuous_tau x s
  continuous_invFun := continuous_tauInv x s

theorem measurableEmbedding_tau (x : ℂ) {s : ℝ} (hs : s ≠ 0) : MeasurableEmbedding (tau x s) :=
  (tauHomeomorph x hs).measurableEmbedding

theorem measurableEmbedding_tauInv (x : ℂ) {s : ℝ} (hs : s ≠ 0) :
    MeasurableEmbedding (tauInv x s) :=
  (tauHomeomorph x hs).symm.measurableEmbedding

theorem tau_surjective (x : ℂ) {s : ℝ} (hs : s ≠ 0) : Function.Surjective (tau x s) :=
  fun ζ ↦ ⟨tauInv x s ζ, tau_tauInv x hs ζ⟩

theorem tau_injective (x : ℂ) {s : ℝ} (hs : s ≠ 0) : Function.Injective (tau x s) :=
  Function.LeftInverse.injective (tauInv_tau x hs)

theorem tau_zero (x : ℂ) (s : ℝ) : tau x s 0 = x := by simp [tau]

theorem preimage_tauInv (x : ℂ) {s : ℝ} (hs : s ≠ 0) (E : Set ℂ) :
    tauInv x s ⁻¹' E = tau x s '' E := by
  ext ζ
  refine ⟨fun h ↦ ⟨tauInv x s ζ, h, tau_tauInv x hs ζ⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  simpa [mem_preimage, tauInv_tau x hs] using hz

theorem preimage_tau_ball (x : ℂ) {s : ℝ} (hs : 0 < s) (z : ℂ) (r : ℝ) :
    tau x s ⁻¹' ball (tau x s z) (s * r) = ball z r := by
  ext w
  simp only [mem_preimage, mem_ball, dist_tau x hs]
  exact mul_lt_mul_iff_right₀ hs

theorem preimage_tau_closedBall (x : ℂ) {s : ℝ} (hs : 0 < s) (z : ℂ) (r : ℝ) :
    tau x s ⁻¹' closedBall (tau x s z) (s * r) = closedBall z r := by
  ext w
  simp only [mem_preimage, mem_closedBall, dist_tau x hs]
  exact mul_le_mul_iff_right₀ hs

theorem image_tau_ball (x : ℂ) {s : ℝ} (hs : 0 < s) (z : ℂ) (r : ℝ) :
    tau x s '' ball z r = ball (tau x s z) (s * r) := by
  rw [← preimage_tau_ball x hs z r, image_preimage_eq _ (tau_surjective x hs.ne')]

/-- The pull-back `μ_{x,s} = (τ_{x,s}⁻¹)_* μ`, i.e. `μ_{x,s}(E) = μ(τ_{x,s}(E))`.  If `Δφ = μ`
then `Δ(φ ∘ τ_{x,s}) = μ_{x,s}` (`IsSubharmonicWeight.comp_tau`). -/
def pullback (μ : Measure ℂ) (x : ℂ) (s : ℝ) : Measure ℂ :=
  Measure.map (tauInv x s) μ

/-- The density `w_{x,s}(z) = s² w(x + s z)` of the pull-back of `w dm` (paper, p. 887). -/
def pullbackDensity (w : ℂ → ℝ) (x : ℂ) (s : ℝ) (z : ℂ) : ℝ :=
  s ^ 2 * w (tau x s z)

theorem pullback_apply (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) (E : Set ℂ) :
    pullback μ x s E = μ (tau x s '' E) := by
  rw [pullback, (measurableEmbedding_tauInv x hs.ne').map_apply, preimage_tauInv x hs.ne']

theorem pullback_ball (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) (z : ℂ) (r : ℝ) :
    pullback μ x s (ball z r) = μ (ball (tau x s z) (s * r)) := by
  rw [pullback_apply μ x hs, image_tau_ball x hs]

theorem pullback_smul (μ : Measure ℂ) (x : ℂ) (s : ℝ) (c : ℝ≥0∞) :
    pullback (c • μ) x s = c • pullback μ x s :=
  Measure.map_smul c (continuous_tauInv x s).measurable.aemeasurable

theorem pullback_ne_zero {μ : Measure ℂ} (hμ : μ ≠ 0) (x : ℂ) (s : ℝ) : pullback μ x s ≠ 0 :=
  (Measure.map_eq_zero_iff (continuous_tauInv x s).measurable.aemeasurable).not.2 hμ

/-- Lebesgue measure under `τ_{x,s}`: `τ_* m = s⁻² m`. -/
theorem map_tau_volume (x : ℂ) {s : ℝ} (hs : s ≠ 0) :
    Measure.map (tau x s) (volume : Measure ℂ) = ENNReal.ofReal ((s ^ 2)⁻¹) • volume := by
  have h1 : tau x s = (fun z ↦ x + z) ∘ (fun z : ℂ ↦ s • z) := by
    ext z; simp [tau, Complex.real_smul]
  rw [h1, ← Measure.map_map (measurable_const_add x) (measurable_const_smul s),
    Measure.map_addHaar_smul volume hs, Complex.finrank_real_complex,
    Measure.map_smul _ (measurable_const_add x).aemeasurable, map_add_left_eq_self,
    abs_of_nonneg (by positivity)]

/-- Change of variables `ζ = τ_{x,s}(z)` for nonnegative functions (no measurability needed). -/
theorem lintegral_comp_tau (x : ℂ) {s : ℝ} (hs : s ≠ 0) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, g (tau x s z) = ENNReal.ofReal ((s ^ 2)⁻¹) * ∫⁻ ζ, g ζ := by
  rw [← (measurableEmbedding_tau x hs).lintegral_map, map_tau_volume x hs, lintegral_smul_measure,
    smul_eq_mul]

/-- Change of variables `ζ = τ_{x,s}(z)` for Bochner integrals. -/
theorem integral_comp_tau (x : ℂ) {s : ℝ} (hs : s ≠ 0) (g : ℂ → ℝ) :
    ∫ z, g (tau x s z) = (s ^ 2)⁻¹ * ∫ ζ, g ζ := by
  rw [← (measurableEmbedding_tau x hs).integral_map, map_tau_volume x hs, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem pullback_densityMeasure (w : ℂ → ℝ) (x : ℂ) {s : ℝ} (hs : 0 < s) :
    pullback (densityMeasure w) x s = densityMeasure (pullbackDensity w x s) := by
  ext E hE
  have hE' : MeasurableSet (tau x s '' E) := by
    rw [← preimage_tauInv x hs.ne']; exact (continuous_tauInv x s).measurable hE
  rw [pullback_apply _ x hs, densityMeasure, densityMeasure, withDensity_apply _ hE',
    withDensity_apply _ hE, ← lintegral_indicator hE', ← lintegral_indicator hE]
  have key : ∀ z, E.indicator (fun z ↦ ENNReal.ofReal (pullbackDensity w x s z)) z =
      ENNReal.ofReal (s ^ 2) *
        (tau x s '' E).indicator (fun ζ ↦ ENNReal.ofReal (w ζ)) (tau x s z) := by
    intro z
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz, indicator_of_mem (mem_image_of_mem _ hz), pullbackDensity,
        ENNReal.ofReal_mul (by positivity)]
    · have : tau x s z ∉ tau x s '' E := fun h ↦ hz ((tau_injective x hs.ne').mem_set_image.1 h)
      rw [indicator_of_notMem hz, indicator_of_notMem this, mul_zero]
  rw [lintegral_congr key, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_comp_tau x hs.ne', ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

open scoped Pointwise in
/-- **Identity (11)** (p. 887), for every measure and every scale:
`ρ_{μ_{x,s}}(z) = ρ_μ(x + s z)/s`. -/
theorem massRadius_pullback (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) (z : ℂ) :
    massRadius (pullback μ x s) z = massRadius μ (tau x s z) / s := by
  have hset : {r : ℝ | 0 < r ∧ 1 ≤ pullback μ x s (ball z r)} =
      s⁻¹ • {R : ℝ | 0 < R ∧ 1 ≤ μ (ball (tau x s z) R)} := by
    ext r
    rw [Set.mem_inv_smul_set_iff₀ hs.ne']
    change (0 < r ∧ 1 ≤ pullback μ x s (ball z r)) ↔
      (0 < s * r ∧ 1 ≤ μ (ball (tau x s z) (s * r)))
    rw [pullback_ball μ x hs, mul_pos_iff_of_pos_left hs]
  rw [massRadius, hset, Real.sInf_smul_of_nonneg (inv_nonneg.2 hs.le), smul_eq_mul, massRadius,
    div_eq_inv_mul]

/-- With the standard scale `s = ρ(x)`: `ρ_{μ_x}(0) = 1` (Lemma 22(a)). -/
theorem massRadius_pullback_self_zero {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    (x : ℂ) : massRadius (pullback μ x (massRadius μ x)) 0 = 1 := by
  have hρ := hμ.massRadius_pos x
  rw [massRadius_pullback μ x hρ, tau_zero, div_self hρ.ne']

theorem IsDoublingWith.pullback {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingWith μ Cd) (x : ℂ)
    {s : ℝ} (hs : 0 < s) : IsDoublingWith (pullback μ x s) Cd := by
  intro z r hr
  rw [pullback_ball _ x hs, pullback_ball _ x hs, show s * (2 * r) = 2 * (s * r) by ring]
  exact h _ _ (mul_pos hs hr)

theorem IsDoublingMeasure.pullback {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd)
    (x : ℂ) {s : ℝ} (hs : 0 < s) : IsDoublingMeasure (pullback μ x s) Cd := by
  refine ⟨h.doublingWith.pullback x hs, pullback_ne_zero h.ne_zero x s, fun z r ↦ ?_⟩
  rw [pullback_ball _ x hs]
  exact h.measure_ball_lt_top _ _

theorem contDiff_tauInv (x : ℂ) (s : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (tauInv x s) :=
  (contDiff_id.sub contDiff_const).div_const _

/-- **Chain rule for the Laplacian**: `Δ(g ∘ τ_{x,s}) = s² (Δg) ∘ τ_{x,s}`. -/
theorem laplacian_comp_tau {g : ℂ → ℝ} (hg : ContDiff ℝ 2 g) (x : ℂ) (s : ℝ) (z : ℂ) :
    Laplacian.laplacian (fun w ↦ g (tau x s w)) z =
      s ^ 2 * Laplacian.laplacian g (tau x s z) := by
  have hg1 : ContDiff ℝ 2 (fun w ↦ g (x + w)) := hg.comp (contDiff_const.add contDiff_id)
  have hL : (fun w : ℂ ↦ g (tau x s w)) =
      (fun w ↦ g (x + w)) ∘ (s • ContinuousLinearMap.id ℝ ℂ) := by
    ext w; simp [tau, Complex.real_smul]
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, hL]
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hg1 _ le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h1 : (fun i : Fin 2 ↦ (s • ContinuousLinearMap.id ℝ ℂ) (![(1 : ℂ), 1] i)) =
      fun i ↦ s • ![(1 : ℂ), 1] i := by
    ext i; simp
  have h2 : (fun i : Fin 2 ↦ (s • ContinuousLinearMap.id ℝ ℂ) (![I, I] i)) =
      fun i ↦ s • ![I, I] i := by
    ext i; simp
  rw [h1, h2, ContinuousMultilinearMap.map_smul_univ, ContinuousMultilinearMap.map_smul_univ,
    iteratedFDeriv_comp_add_left]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have e : x + (s • ContinuousLinearMap.id ℝ ℂ) z = tau x s z := by
    simp [tau, Complex.real_smul]
  rw [e]
  ring

/-- `Δ(φ ∘ τ_{x,s}) = μ_{x,s}`. -/
theorem IsSubharmonicWeight.comp_tau {φ : ℂ → ℝ} {μ : Measure ℂ}
    (h : IsSubharmonicWeight univ φ μ) (x : ℂ) {s : ℝ} (hs : 0 < s) :
    IsSubharmonicWeight univ (fun z ↦ φ (tau x s z)) (pullback μ x s) := by
  have hφc : Continuous φ := continuousOn_univ.1 h.continuousOn
  refine ⟨(hφc.comp (continuous_tau x s)).continuousOn, fun K _ hK ↦ ?_, by simp, ?_⟩
  · rw [pullback_apply μ x hs]
    exact h.finite_of_compact _ (subset_univ _) (hK.image (continuous_tau x s))
  · intro χ hχ hc _
    set χ' : ℂ → ℝ := fun ζ ↦ χ (tauInv x s ζ) with hχ'
    have hχ'c : ContDiff ℝ (⊤ : ℕ∞) χ' := hχ.comp (contDiff_tauInv x s)
    have hχ'cs : HasCompactSupport χ' := hc.comp_homeomorph (tauHomeomorph x hs.ne').symm
    have hχeq : χ = fun z ↦ χ' (tau x s z) := by ext z; simp [hχ', tauInv_tau x hs.ne']
    have hΔ : ∀ z, Laplacian.laplacian χ z = s ^ 2 * Laplacian.laplacian χ' (tau x s z) := by
      intro z
      conv_lhs => rw [hχeq]
      exact laplacian_comp_tau (hχ'c.of_le (WithTop.coe_le_coe.2 le_top)) x s z
    calc ∫ z, φ (tau x s z) * Laplacian.laplacian χ z
        = ∫ z, s ^ 2 * (φ (tau x s z) * Laplacian.laplacian χ' (tau x s z)) := by
          congr 1; ext z; rw [hΔ]; ring
      _ = s ^ 2 * ((s ^ 2)⁻¹ * ∫ ζ, φ ζ * Laplacian.laplacian χ' ζ) := by
          rw [integral_const_mul,
            integral_comp_tau x hs.ne' (fun ζ ↦ φ ζ * Laplacian.laplacian χ' ζ)]
      _ = ∫ ζ, χ' ζ ∂μ := by
          rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
          exact h.laplacian_eq χ' hχ'c hχ'cs (subset_univ _)
      _ = ∫ z, χ z ∂(pullback μ x s) := by
          rw [pullback, (measurableEmbedding_tauInv x hs.ne').integral_map]

theorem IsDoublingWeight.comp_tau {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDoublingWeight φ μ)
    (x : ℂ) {s : ℝ} (hs : 0 < s) :
    IsDoublingWeight (fun z ↦ φ (tau x s z)) (pullback μ x s) := by
  obtain ⟨Cd, hCd⟩ := h.doubling
  exact ⟨h.weight.comp_tau x hs, ⟨Cd, hCd.pullback x hs⟩, pullback_ne_zero h.ne_zero x s⟩

/-! ## Invariance of the regular class -/

/-- **The regular class is invariant under scaled translations, with the same constants**
(blueprint M00 §3.2), for every scale `s > 0`. -/
theorem IsRegularWeight.comp_tau {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (h : IsRegularWeight φ w Cd K) (x : ℂ) {s : ℝ} (hs : 0 < s) :
    IsRegularWeight (fun z ↦ φ (tau x s z)) (pullbackDensity w x s) Cd K := sorry

/-- The regular class only depends on the density: any weight with Laplacian `w dm` is regular. -/
theorem IsRegularWeight.of_isSubharmonicWeight {φ ψ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (h : IsRegularWeight φ w Cd K) (hψ : IsSubharmonicWeight univ ψ (densityMeasure w)) :
    IsRegularWeight ψ w Cd K := sorry

/-- **Multiples of regular weights** (the weights `(1 + ε) φ` of §4): uniformly for
`c ∈ [c₀⁻¹, c₀]`, `c φ` is regular with density `c w`, the same doubling constant and a constant
`K'` depending only on `Cd, K, c₀`. -/
theorem exists_isRegularWeight_const_mul (Cd : ℝ≥0) (K c₀ : ℝ) (hc₀ : 1 ≤ c₀) :
    ∃ K' : ℝ, ∀ (φ w : ℂ → ℝ) (c : ℝ), c₀⁻¹ ≤ c → c ≤ c₀ → IsRegularWeight φ w Cd K →
      IsRegularWeight (fun z ↦ c * φ z) (fun z ↦ c * w z) Cd K' := sorry

/-- The measure with density `c w` is `c` times the measure with density `w` (`c ≥ 0`; no
measurability of `w` needed). -/
theorem densityMeasure_const_mul (w : ℂ → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    densityMeasure (fun z ↦ c * w z) = ENNReal.ofReal c • densityMeasure w := sorry

/-- A positive multiple of a regular weight is regular (same `Cd`, a constant `K'` depending on
`c`; see `exists_isRegularWeight_const_mul` for the uniform version). -/
theorem IsRegularWeight.const_mul {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) {c : ℝ} (hc : 0 < c) :
    ∃ K' : ℝ, IsRegularWeight (fun z ↦ c * φ z) (fun z ↦ c * w z) Cd K' := sorry

/-- **Uniform polynomial growth** of the densities of normalised regular weights (p. 886,
"`Δψ(z) ≲ |z|^{2η}`"): the exponent depends only on `Cd`, the constant on `Cd, K` and the
normalisation `ρ(0) ≥ C₀⁻¹`. -/
theorem exists_density_growth (Cd : ℝ≥0) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ (K C₀ : ℝ), 0 < C₀ → ∃ B : ℝ, 0 < B ∧ ∀ φ w : ℂ → ℝ,
      IsRegularWeight φ w Cd K → C₀⁻¹ ≤ massRadius (densityMeasure w) 0 →
        ∀ z, w z ≤ B * (1 + ‖z‖) ^ a := sorry

/-! ## The kernel `κ` and the operator `K` (p. 886) -/

/-- The kernel `κ_q` of p. 886, with the sign of the Taylor polynomial corrected (NOTEBOOK, B7):
for `|ζ| ≥ 1`, `κ_q(z, ζ) = (2π)⁻¹ (log |1 - z/ζ| - Re P_q(z/ζ))` where
`P_q(x) = -∑_{j=1}^q x^j/j` is the Taylor polynomial of degree `q` of `log (1 - x)`, written
`logTaylor (q+1) (-x)`; for `|ζ| < 1` we use `(2π)⁻¹ log |z - ζ|` (the paper's
`(2π)⁻¹ log |1 - z/ζ|` differs by a function of `ζ` alone, which cancels in `translatedWeight`). -/
def kappa (q : ℕ) (z ζ : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (if 1 ≤ ‖ζ‖ then Real.log ‖1 - z / ζ‖ - (logTaylor (q + 1) (-(z / ζ))).re
    else Real.log ‖z - ζ‖)

/-- The operator `K[f](z) = ∫ κ_q(z, ζ) f(ζ) dm(ζ)` (p. 886). -/
def potK (q : ℕ) (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∫ ζ, kappa q z ζ * f ζ

/-- Far-field bound of the kernel (the corrected form of the bound in the proof of Lemma 24,
NOTEBOOK B8): `|κ_q(z, ζ)| ≤ (|z|/|ζ|)^{q+1}` for `|ζ| ≥ max(1, 2|z|)`. -/
theorem abs_kappa_le (q : ℕ) {z ζ : ℂ} (hζ : 1 ≤ ‖ζ‖) (hz : 2 * ‖z‖ ≤ ‖ζ‖) :
    |kappa q z ζ| ≤ (‖z‖ / ‖ζ‖) ^ (q + 1) := sorry

theorem integrable_kappa_mul {q : ℕ} {f : ℂ → ℝ} {a B : ℝ} (hf : Continuous f)
    (hfB : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ a) (hq : a + 1 < q) (z : ℂ) :
    Integrable (fun ζ ↦ kappa q z ζ * f ζ) := sorry

theorem continuous_potK {q : ℕ} {f : ℂ → ℝ} {a B : ℝ} (hf : Continuous f)
    (hfB : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ a) (hq : a + 1 < q) : Continuous (potK q f) := sorry

/-- **`ΔK[f] = f`** in the sense of distributions (p. 887, "This operator solves the Poisson
equation"). -/
theorem integral_potK_mul_laplacian {q : ℕ} {f : ℂ → ℝ} {a B : ℝ} (hf : Continuous f)
    (hfB : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ a) (hq : a + 1 < q) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∫ z, potK q f z * Laplacian.laplacian χ z = ∫ z, χ z * f z := sorry

theorem isSubharmonicWeight_potK {q : ℕ} {f : ℂ → ℝ} {a B : ℝ} (hf : Continuous f)
    (hfB : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ a) (hq : a + 1 < q) (hf0 : ∀ ζ, 0 ≤ f ζ) :
    IsSubharmonicWeight univ (potK q f) (densityMeasure f) := sorry

theorem potK_const_mul (q : ℕ) (c : ℝ) (f : ℂ → ℝ) :
    potK q (fun ζ ↦ c * f ζ) = fun z ↦ c * potK q f z := sorry

/-- **Continuity of `K`** (used in Lemma 24, M12): locally uniform convergence of the densities,
with a uniform growth bound, gives locally uniform convergence of the potentials.  (The limit `f`
is then continuous with the same growth bound, unless `l = ⊥`, where the claim is trivial.) -/
theorem tendstoLocallyUniformly_potK {ι : Type*} {l : Filter ι} {q : ℕ} {F : ι → ℂ → ℝ}
    {f : ℂ → ℝ} {a B : ℝ} (hF : ∀ i, Continuous (F i))
    (hFB : ∀ i ζ, |F i ζ| ≤ B * (1 + ‖ζ‖) ^ a)
    (hq : a + 1 < q) (hlim : TendstoLocallyUniformly F f l) :
    TendstoLocallyUniformly (fun i ↦ potK q (F i)) (potK q f) l := sorry

/-! ## The translated weights `φ_x` (p. 887) -/

/-- The translated weight `φ_{x,s} = K[w_{x,s}] - K[w_{x,s}](0)`, where `w_{x,s}` is the density of
`Δ(φ ∘ τ_{x,s})`.  For `s = ρ(x)` this is the paper's `φ_x` (p. 887). -/
def translatedWeight (q : ℕ) (w : ℂ → ℝ) (x : ℂ) (s : ℝ) (z : ℂ) : ℝ :=
  potK q (pullbackDensity w x s) z - potK q (pullbackDensity w x s) 0

theorem translatedWeight_zero (q : ℕ) (w : ℂ → ℝ) (x : ℂ) (s : ℝ) :
    translatedWeight q w x s 0 = 0 := sorry

/-- Linearity: the translated weight of `c φ` (density `c w`) is `c φ_{x,s}`.  This is how the
weights `(1 + ε) φ_x` of Lemma 29 and Theorem 36(b) arise. -/
theorem translatedWeight_const_mul (q : ℕ) (c : ℝ) (w : ℂ → ℝ) (x : ℂ) (s : ℝ) :
    translatedWeight q (fun z ↦ c * w z) x s = fun z ↦ c * translatedWeight q w x s z := sorry

/-- **Lemma 22(a)** (p. 887), for every scale `s > 0` and with the regular class: `φ_{x,s}` is a
regular weight with the same constants `Cd, K` and density `w_{x,s}`, `φ_{x,s}(0) = 0`,
`ρ_{φ_{x,s}}(0) = ρ_φ(x)/s` (`= 1` for `s = ρ(x)`), and `h_{x,s} = φ ∘ τ_{x,s} - φ_{x,s}` is
harmonic.  The degree `q₀` of the kernel depends only on `Cd`. -/
theorem lemma22a (Cd : ℝ≥0) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ (K : ℝ) (φ w : ℂ → ℝ) (x : ℂ) (s : ℝ),
      IsRegularWeight φ w Cd K → 0 < s →
        IsRegularWeight (translatedWeight q w x s) (pullbackDensity w x s) Cd K ∧
          translatedWeight q w x s 0 = 0 ∧
          massRadius (densityMeasure (pullbackDensity w x s)) 0 =
            massRadius (densityMeasure w) x / s ∧
          InnerProductSpace.HarmonicOnNhd
            (fun z ↦ φ (tau x s z) - translatedWeight q w x s z) univ := sorry

/-- **The kernel degree**: a degree `q` that works for every regular weight with doubling constant
`Cd` (`kernelDegree_spec`).  Downstream modules (M12–M18) use the standard translated weight
`stdTranslatedWeight Cd w x` with this degree. -/
def kernelDegree (Cd : ℝ≥0) : ℕ :=
  Classical.choose (lemma22a Cd)

theorem kernelDegree_spec (Cd : ℝ≥0) (K : ℝ) (φ w : ℂ → ℝ) (x : ℂ) (s : ℝ)
    (h : IsRegularWeight φ w Cd K) (hs : 0 < s) :
    IsRegularWeight (translatedWeight (kernelDegree Cd) w x s) (pullbackDensity w x s) Cd K ∧
      translatedWeight (kernelDegree Cd) w x s 0 = 0 ∧
      massRadius (densityMeasure (pullbackDensity w x s)) 0 =
        massRadius (densityMeasure w) x / s ∧
      InnerProductSpace.HarmonicOnNhd
        (fun z ↦ φ (tau x s z) - translatedWeight (kernelDegree Cd) w x s z) univ := sorry

/-- The standard translated weight `φ_x` of p. 887: scale `s = ρ(x)` and degree `kernelDegree Cd`.
Its Laplacian has density `pullbackDensity w x (ρ(x))` and `ρ_{φ_x}(0) = 1`. -/
def stdTranslatedWeight (Cd : ℝ≥0) (w : ℂ → ℝ) (x : ℂ) : ℂ → ℝ :=
  translatedWeight (kernelDegree Cd) w x (massRadius (densityMeasure w) x)

/-- A harmonic function on `ℂ` is the real part of an entire function (the `H_x` of p. 887). -/
theorem exists_differentiable_re_eq {h : ℂ → ℝ} (hh : InnerProductSpace.HarmonicOnNhd h univ) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ z, (H z).re = h z := sorry

/-! ## The translation operator `T_x` and Lemma 22(b) -/

/-- The scaled translation operator `T f = (f ∘ τ_{x,s}) e^{-H}` (p. 887). -/
def transOp (x : ℂ) (s : ℝ) (H : ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f (tau x s z) * Complex.exp (-H z)

/-- The inverse of `transOp`: `g ↦ (g ∘ τ_{x,s}⁻¹) e^{H ∘ τ_{x,s}⁻¹}`. -/
def transOpInv (x : ℂ) (s : ℝ) (H : ℂ → ℂ) (g : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  g (tauInv x s ζ) * Complex.exp (H (tauInv x s ζ))

theorem transOp_transOpInv (x : ℂ) {s : ℝ} (hs : s ≠ 0) (H g : ℂ → ℂ) :
    transOp x s H (transOpInv x s H g) = g := sorry

theorem transOpInv_transOp (x : ℂ) {s : ℝ} (hs : s ≠ 0) (H f : ℂ → ℂ) :
    transOpInv x s H (transOp x s H f) = f := sorry

/-- **Lemma 22(b)** (p. 887): `T` is an isometry `F^p_φ → F^p_ψ` for every `p` and every scale,
whenever `Re H = φ ∘ τ_{x,s} - ψ` and the measure of the target is the pull-back `μ_{x,s}`. -/
theorem lemma22b {φ ψ : ℂ → ℝ} (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) {H : ℂ → ℂ}
    (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    fockNorm ψ (pullback μ x s) p (transOp x s H f) = fockNorm φ μ p f := sorry

theorem lemma22b_memFock {φ ψ : ℂ → ℝ} (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s)
    {H : ℂ → ℂ} (hHd : Differentiable ℂ H) (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z)
    (p : ℝ≥0∞) (f : ℂ → ℂ) :
    MemFock ψ (pullback μ x s) p (transOp x s H f) ↔ MemFock φ μ p f := sorry

/-- The identity `‖f|Λ‖_{ℓ^p_φ(Λ)} = ‖T f|Λ_x‖_{ℓ^p_{φ_x}(Λ_x)}` (proof of Lemma 23(b)), with
`Λ_{x,s} = τ_{x,s}⁻¹(Λ)`. -/
theorem seqNorm_transOp {φ ψ : ℂ → ℝ} (x : ℂ) {s : ℝ} (hs : 0 < s) {H : ℂ → ℂ}
    (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z) (p : ℝ≥0∞) (Λ : Set ℂ) (v : ℂ → ℂ) :
    seqNorm ψ p (tau x s ⁻¹' Λ) (transOp x s H v) = seqNorm φ p Λ v := sorry

/-! ## Lemma 23 -/

/-- **Lemma 23(a)** (p. 888), with the same separation constant. -/
theorem lemma23a_with (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) (δ : ℝ) (Λ : Set ℂ) :
    IsRhoSeparatedWith (pullback μ x s) δ (tau x s ⁻¹' Λ) ↔ IsRhoSeparatedWith μ δ Λ := sorry

theorem lemma23a (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) (Λ : Set ℂ) :
    IsRhoSeparated (pullback μ x s) (tau x s ⁻¹' Λ) ↔ IsRhoSeparated μ Λ := sorry

theorem isFiniteUnionRhoSeparated_pullback_iff (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s)
    (Λ : Set ℂ) :
    IsFiniteUnionRhoSeparated (pullback μ x s) (tau x s ⁻¹' Λ) ↔
      IsFiniteUnionRhoSeparated μ Λ := sorry

/-- **Lemma 23(b), sampling, with the same constant** (p. 888). -/
theorem lemma23b_sampling_with {φ ψ : ℂ → ℝ} (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s)
    {H : ℂ → ℂ} (hHd : Differentiable ℂ H) (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z)
    (p : ℝ≥0∞) (Λ : Set ℂ) (C : ℝ≥0) :
    IsSamplingWith ψ (pullback μ x s) p (tau x s ⁻¹' Λ) C ↔ IsSamplingWith φ μ p Λ C := sorry

theorem lemma23b_sampling {φ ψ : ℂ → ℝ} (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s)
    {H : ℂ → ℂ} (hHd : Differentiable ℂ H) (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z)
    (p : ℝ≥0∞) (Λ : Set ℂ) :
    IsSampling ψ (pullback μ x s) p (tau x s ⁻¹' Λ) ↔ IsSampling φ μ p Λ := sorry

/-- **Lemma 23(b), interpolation, with the same constant `M`** (p. 888). -/
theorem lemma23b_interpolating_with {φ ψ : ℂ → ℝ} (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s)
    {H : ℂ → ℂ} (hHd : Differentiable ℂ H) (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z)
    (p : ℝ≥0∞) (Λ : Set ℂ) (M : ℝ≥0) :
    IsInterpolatingWith ψ (pullback μ x s) p (tau x s ⁻¹' Λ) M ↔
      IsInterpolatingWith φ μ p Λ M := sorry

theorem lemma23b_interpolating {φ ψ : ℂ → ℝ} (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s)
    {H : ℂ → ℂ} (hHd : Differentiable ℂ H) (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z)
    (p : ℝ≥0∞) (Λ : Set ℂ) :
    IsInterpolating ψ (pullback μ x s) p (tau x s ⁻¹' Λ) ↔ IsInterpolating φ μ p Λ := sorry

/-- The identity `D_{Δφ}(z, r, Λ) = D_{Δφ_x}(τ_x⁻¹(z), r, Λ_x)` (proof of Lemma 23(c)), for every
scale. -/
theorem densityQuot_pullback (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) (Λ : Set ℂ) (r : ℝ)
    (z : ℂ) : densityQuot (pullback μ x s) (tau x s ⁻¹' Λ) r z = densityQuot μ Λ r (tau x s z) :=
  sorry

/-- **Lemma 23(c)** (p. 888): the densities are invariant. -/
theorem lemma23c (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) (Λ : Set ℂ) :
    upperDensity (pullback μ x s) (tau x s ⁻¹' Λ) = upperDensity μ Λ ∧
      lowerDensity (pullback μ x s) (tau x s ⁻¹' Λ) = lowerDensity μ Λ := sorry

end MMO
