/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Regularization

/-!
# M20 — Generalised weighted spaces (paper, §2.3, pp. 863 and 879): Lemma 16 and `weightedSpace`

See `blueprint/M20_WeightedSpaces.md`.

The introduction (p. 863) considers `{f : ∫ |f|^p e^{-pφ} ρ^α dm < ∞}` and displays
`e^{-pψ} ≃ e^{-pφ} ρ^α`; with the norm `∫ |f|^p e^{-pψ} ρ_ψ^{-2}` of `F^p_ψ` the correct
requirement is `e^{-pψ} ρ_ψ^{-2} ≃ e^{-pφ} ρ^α` (NOTEBOOK).  §2.3 uses `ρ^{αp-2}` instead and
`ψ = φ - α log ρ'`, which is consistent.  Here: `ψ = φ̃ - ((α + 2)/p) log ρ'`, with `φ̃` the
regularised weight of Theorem 14 and `ρ'` from Lemma 16 applied to `Δφ̃`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## The Laplacian of `log w` -/

/-- `D²(log w)(v, v) = D²w(v, v)/w - (Dw(v))²/w²` for a positive `C²` function `w`. -/
private theorem iteratedFDeriv_two_log_apply {w : ℂ → ℝ} (hw : ContDiff ℝ 2 w)
    (hpos : ∀ x, 0 < w x) (z v : ℂ) :
    iteratedFDeriv ℝ 2 (fun x ↦ Real.log (w x)) z ![v, v] =
      iteratedFDeriv ℝ 2 w z ![v, v] / w z - (fderiv ℝ w z v) ^ 2 / w z ^ 2 := by
  have hd : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hD : fderiv ℝ (fun x ↦ Real.log (w x)) = fun x ↦ (w x)⁻¹ • fderiv ℝ w x := by
    funext x
    exact ((hd x).hasFDerivAt.log (hpos x).ne').fderiv
  have hdd : Differentiable ℝ (fderiv ℝ w) :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hinv : HasFDerivAt (fun x ↦ (w x)⁻¹) ((-(w z ^ 2)⁻¹) • fderiv ℝ w z) z :=
    (hasDerivAt_inv (hpos z).ne').comp_hasFDerivAt z (hd z).hasFDerivAt
  have hprod := hinv.fun_smul (hdd z).hasFDerivAt
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hD, hprod.fderiv]
  have hw0 := (hpos z).ne'
  simp
  field_simp
  ring

/-- `|Δ log w| ≤ 2(‖D²w‖/w + ‖Dw‖²/w²)` for a positive `C²` function `w`. -/
private theorem abs_laplacian_log_le {w : ℂ → ℝ} (hw : ContDiff ℝ 2 w) (hpos : ∀ x, 0 < w x)
    (z : ℂ) :
    |Laplacian.laplacian (fun x ↦ Real.log (w x)) z| ≤
      2 * (‖iteratedFDeriv ℝ 2 w z‖ / w z + ‖fderiv ℝ w z‖ ^ 2 / w z ^ 2) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only
  rw [iteratedFDeriv_two_log_apply hw hpos, iteratedFDeriv_two_log_apply hw hpos]
  have h1 : ∀ v : ℂ, ‖v‖ = 1 → |iteratedFDeriv ℝ 2 w z ![v, v]| ≤ ‖iteratedFDeriv ℝ 2 w z‖ := by
    intro v hv
    refine ((iteratedFDeriv ℝ 2 w z).le_opNorm _).trans ?_
    simp [Fin.prod_univ_two, hv]
  have h2 : ∀ v : ℂ, ‖v‖ = 1 → |fderiv ℝ w z v| ≤ ‖fderiv ℝ w z‖ := by
    intro v hv
    refine ((fderiv ℝ w z).le_opNorm _).trans ?_
    simp [hv]
  have hw0 := hpos z
  have key : ∀ v : ℂ, ‖v‖ = 1 →
      |iteratedFDeriv ℝ 2 w z ![v, v] / w z - (fderiv ℝ w z v) ^ 2 / w z ^ 2| ≤
        ‖iteratedFDeriv ℝ 2 w z‖ / w z + ‖fderiv ℝ w z‖ ^ 2 / w z ^ 2 := by
    intro v hv
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hw0]
      exact div_le_div_of_nonneg_right (h1 v hv) hw0.le
    · rw [abs_div, abs_of_pos (pow_pos hw0 2), abs_pow]
      gcongr
      exact h2 v hv
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add (key 1 (by simp)) (key I (by simp))
    _ = _ := by ring

/-! ## Lemma 16 -/

/-- `ρ'^2 = w⁻¹` for `ρ' = exp(-½ log w)`. -/
private theorem exp_neg_half_log_sq {x : ℝ} (hx : 0 < x) :
    Real.exp (-(1 / 2) * Real.log x) ^ 2 = x⁻¹ := by
  rw [← Real.exp_natCast_mul, ← Real.exp_log (inv_pos.2 hx), Real.log_inv]
  congr 1
  push_cast
  ring

/-- Two-sided comparison between `ρ' = exp(-½ log w)` and the radius `ρ_r` when
`K⁻¹/ρ_r² ≤ w ≤ K/ρ_r²`. -/
private theorem lemma16_two_sided {K w ρr : ℝ} (hK1 : 1 ≤ K) (hρr : 0 < ρr) (hwz : 0 < w)
    (hw1 : K⁻¹ / ρr ^ 2 ≤ w) (hw2 : w ≤ K / ρr ^ 2) :
    Real.exp (-(1 / 2) * Real.log w) ≤ K * ρr ∧ ρr ≤ K * Real.exp (-(1 / 2) * Real.log w) := by
  have hK0 : 0 < K := one_pos.trans_le hK1
  set ρ' := Real.exp (-(1 / 2) * Real.log w)
  have hρ'0 : 0 < ρ' := Real.exp_pos _
  have hsq : ρ' ^ 2 = w⁻¹ := exp_neg_half_log_sq hwz
  -- `ρ' ≤ K ρ_r` and `ρ_r ≤ K ρ'`
  have h1 : ρ' ≤ K * ρr := by
    refine (sq_le_sq₀ hρ'0.le (mul_pos hK0 hρr).le).1 ?_
    rw [hsq]
    calc w⁻¹ ≤ (K⁻¹ / ρr ^ 2)⁻¹ :=
          inv_anti₀ (div_pos (inv_pos.2 hK0) (pow_pos hρr 2)) hw1
      _ = K * ρr ^ 2 := by rw [inv_div, div_inv_eq_mul, mul_comm]
      _ ≤ K ^ 2 * ρr ^ 2 := by gcongr; nlinarith
      _ = (K * ρr) ^ 2 := by ring
  have h2 : ρr ≤ K * ρ' := by
    refine (sq_le_sq₀ hρr.le (mul_pos hK0 hρ'0).le).1 ?_
    have h3 : w * ρr ^ 2 ≤ K := (le_div_iff₀ (pow_pos hρr 2)).1 hw2
    calc ρr ^ 2 ≤ K * w⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hwz]; linarith
      _ ≤ K ^ 2 * w⁻¹ := by gcongr; nlinarith
      _ = (K * ρ') ^ 2 := by rw [mul_pow, hsq]
  exact ⟨h1, h2⟩

/-- The radius of `r⁻¹ μ` is at least `T` times the radius of `μ`, when `μ(D^T(z)) ≤ A T^{1/γ}`
and `r = 2 A T^{1/γ}`. -/
private theorem lemma16_hlow {μ : Measure ℂ} {Cd : ℝ≥0} {r T A γ : ℝ}
    (hμr : IsDoublingMeasure (ENNReal.ofReal r⁻¹ • μ) Cd) (hr : r = 2 * A * T ^ (1 / γ))
    (hr0 : 0 < r) (hA : 0 < A) (hT1 : 1 ≤ T) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hball : ∀ z, μ (rhoBall μ z T) ≤ ENNReal.ofReal (A * max (T ^ γ) (T ^ (1 / γ)))) (z : ℂ) :
    T * massRadius μ z ≤ massRadius (ENNReal.ofReal r⁻¹ • μ) z := by
  have hb := hball z
  have hmax : max (T ^ γ) (T ^ (1 / γ)) = T ^ (1 / γ) := by
    refine max_eq_right (Real.rpow_le_rpow_of_exponent_le hT1 ?_)
    rw [le_div_iff₀ hγ]
    nlinarith
  rw [hmax] at hb
  have h1 : (ENNReal.ofReal r⁻¹ • μ) (ball z (T * massRadius μ z)) < 1 := by
    calc (ENNReal.ofReal r⁻¹ • μ) (ball z (T * massRadius μ z))
        = ENNReal.ofReal r⁻¹ * μ (rhoBall μ z T) := by
          rw [smul_apply, smul_eq_mul]; rfl
      _ ≤ ENNReal.ofReal r⁻¹ * ENNReal.ofReal (A * T ^ (1 / γ)) := by gcongr
      _ = ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul (inv_pos.2 hr0).le]
          congr 1
          rw [hr]
          field_simp
      _ < 1 := by rw [ENNReal.ofReal_lt_one]; norm_num
  exact ((hμr.measure_ball_lt_one_iff z).1 h1).le

/-- **Lemma 16** (p. 879): for every `ε > 0` there is a smooth `ρ' ≃ ρ_μ` with
`|Δ log ρ'| ≤ ε/ρ_μ²`; the comparison constant depends only on `Cd` and `ε`. -/
theorem lemma16 (Cd : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∃ ρ' : ℂ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ρ' ∧ (∀ z, 0 < ρ' z) ∧
      (∀ z, ρ' z ≤ C * massRadius μ z ∧ massRadius μ z ≤ C * ρ' z) ∧
      ∀ z, |Laplacian.laplacian (fun ζ ↦ Real.log (ρ' ζ)) z| ≤ ε / massRadius μ z ^ 2 := by
  obtain ⟨K, hK1, hK⟩ := smoothedDens_bounds Cd
  obtain ⟨CD, hCD, hD⟩ := smoothedDens_deriv_bounds Cd
  obtain ⟨γ, A, hγ, hγ1, hA, hball⟩ := measure_rhoBall_bounds Cd
  have hK0 : 0 < K := one_pos.trans_le hK1
  set C₁ := CD * K + CD ^ 2 * K ^ 2 with hC₁def
  have hC₁ : 0 ≤ C₁ := add_nonneg (mul_nonneg hCD.le hK0.le) (by positivity)
  set T := max 1 (C₁ / ε)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 < T := one_pos.trans_le hT1
  have hTγ : 0 < T ^ (1 / γ) := Real.rpow_pos_of_pos hT0 _
  set r := 2 * A * T ^ (1 / γ) with hrdef
  have hr : 0 < r := mul_pos (mul_pos two_pos hA) hTγ
  obtain ⟨A', hA'1, hA'⟩ := massRadius_smul_comparison Cd r⁻¹ (inv_pos.2 hr)
  refine ⟨K * A', one_le_mul_of_one_le_of_one_le hK1 hA'1, fun μ hμ ↦ ?_⟩
  set μr := ENNReal.ofReal r⁻¹ • μ
  have hμr : IsDoublingMeasure μr Cd :=
    hμ.smul (ENNReal.ofReal_pos.2 (inv_pos.2 hr)).ne' ENNReal.ofReal_ne_top
  set w := smoothedDens μr
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := contDiff_smoothedDens hμr
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_cast)
  have hwpos : ∀ x, 0 < w x := fun x ↦
    lt_of_lt_of_le (div_pos (inv_pos.2 hK0) (pow_pos (hμr.massRadius_pos x) 2)) (hK μr hμr x).1
  -- `ρ_r ≥ T ρ`
  have hlow : ∀ z, T * massRadius μ z ≤ massRadius μr z := fun z ↦
    lemma16_hlow hμr hrdef hr hA hT1 hγ hγ1 (fun z ↦ (hball μ hμ z T hT0).2) z
  refine ⟨fun z ↦ Real.exp (-(1 / 2) * Real.log (w z)),
    Real.contDiff_exp.comp (contDiff_const.mul (hw.log fun x ↦ (hwpos x).ne')),
    fun z ↦ Real.exp_pos _, fun z ↦ ?_, fun z ↦ ?_⟩
  · have hρr := hμr.massRadius_pos z
    obtain ⟨hw1, hw2⟩ := hK μr hμr z
    obtain ⟨hA1, hA2⟩ := hA' μ hμ z
    set ρ' := Real.exp (-(1 / 2) * Real.log (w z)) with hρ'def
    obtain ⟨h1, h2⟩ := lemma16_two_sided hK1 hρr (hwpos z) hw1 hw2
    constructor
    · calc ρ' ≤ K * massRadius μr z := h1
        _ ≤ K * (A' * massRadius μ z) := by gcongr
        _ = K * A' * massRadius μ z := by ring
    · calc massRadius μ z ≤ A' * massRadius μr z := by
            rwa [inv_mul_le_iff₀ (by positivity)] at hA1
        _ ≤ A' * (K * ρ') := by gcongr
        _ = K * A' * ρ' := by ring
  · have hρ := hμ.massRadius_pos z
    have hρr := hμr.massRadius_pos z
    have hfun : (fun ζ ↦ Real.log (Real.exp (-(1 / 2) * Real.log (w ζ)))) =
        (-(1 / 2) : ℝ) • (fun ζ ↦ Real.log (w ζ)) := by
      funext ζ
      simp only [Real.log_exp, Pi.smul_apply, smul_eq_mul]
    change |Laplacian.laplacian (fun ζ ↦ Real.log (Real.exp (-(1 / 2) * Real.log (w ζ)))) z| ≤ _
    rw [hfun, InnerProductSpace.laplacian_smul _ (hw2.log fun x ↦ (hwpos x).ne').contDiffAt,
      smul_eq_mul, abs_mul]
    have hL := abs_laplacian_log_le hw2 hwpos z
    obtain ⟨hD1, hD2⟩ := hD μr hμr z
    obtain ⟨hw1, -⟩ := hK μr hμr z
    have hKρ : 0 < K⁻¹ / massRadius μr z ^ 2 := div_pos (inv_pos.2 hK0) (pow_pos hρr 2)
    have e1 : ‖iteratedFDeriv ℝ 2 w z‖ / w z ≤ CD * K / massRadius μr z ^ 2 := by
      calc _ ≤ (CD / massRadius μr z ^ 4) / (K⁻¹ / massRadius μr z ^ 2) :=
            div_le_div₀ (by positivity) hD2 hKρ hw1
        _ = _ := by field_simp
    have e2 : ‖fderiv ℝ w z‖ ^ 2 / w z ^ 2 ≤ CD ^ 2 * K ^ 2 / massRadius μr z ^ 2 := by
      calc _ ≤ (CD / massRadius μr z ^ 3) ^ 2 / (K⁻¹ / massRadius μr z ^ 2) ^ 2 :=
            div_le_div₀ (by positivity) (by gcongr) (pow_pos hKρ 2) (by gcongr)
        _ = _ := by field_simp
    have e3 : C₁ / massRadius μr z ^ 2 ≤ ε / massRadius μ z ^ 2 := by
      have hTρ := hlow z
      have hC₁T : C₁ / T ^ 2 ≤ ε := by
        rw [div_le_iff₀ (pow_pos hT0 2)]
        have : C₁ ≤ ε * T := by
          rw [← div_le_iff₀' hε]
          exact le_max_right _ _
        nlinarith
      calc C₁ / massRadius μr z ^ 2 ≤ C₁ / (T * massRadius μ z) ^ 2 := by gcongr
        _ = C₁ / T ^ 2 / massRadius μ z ^ 2 := by rw [mul_pow, div_div]
        _ ≤ ε / massRadius μ z ^ 2 := by gcongr
    calc |(-(1 / 2) : ℝ)| * |Laplacian.laplacian (fun ζ ↦ Real.log (w ζ)) z|
        ≤ 1 / 2 * (2 * (CD * K / massRadius μr z ^ 2 +
            CD ^ 2 * K ^ 2 / massRadius μr z ^ 2)) := by
          rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          gcongr
          exact hL.trans (by gcongr)
      _ = C₁ / massRadius μr z ^ 2 := by rw [hC₁def]; ring
      _ ≤ ε / massRadius μ z ^ 2 := e3

/-! ## The claim after Lemma 16 -/

/-- `w' ≤ a w` pointwise gives `w' dm ≤ a (w dm)`. -/
private theorem densityMeasure_le_smul {w w' : ℂ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ z, w' z ≤ a * w z) : densityMeasure w' ≤ ENNReal.ofReal a • densityMeasure w := by
  unfold densityMeasure
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_mono (Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul ha]
  exact ENNReal.ofReal_le_ofReal (h z)

/-- `a w ≤ w'` pointwise gives `a (w dm) ≤ w' dm`. -/
private theorem smul_densityMeasure_le {w w' : ℂ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ z, a * w z ≤ w' z) : ENNReal.ofReal a • densityMeasure w ≤ densityMeasure w' := by
  unfold densityMeasure
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_mono (Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul ha]
  exact ENNReal.ofReal_le_ofReal (h z)

/-- **The claim after Lemma 16** (p. 879), corrected (NOTEBOOK, B33): for a regular weight `φ`
(density `w`) and any `β ∈ ℝ`, `ε > 0`, there is a smooth `ρ' ≃ ρ` such that `φ - β log ρ'` is a
weight with Laplacian `w' dm`, `(1 - ε) w ≤ w' ≤ (1 + ε) w`.  (The paper's
`(1 ∓ αε) Δφ` needs `|α|` and a constant `K`, since only `Δφ ≃ ρ⁻²` holds.) -/
theorem lemma16_weight (Cd : ℝ≥0) (K β ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ φ w : ℂ → ℝ, IsRegularWeight φ w Cd K → ∃ ρ' w' : ℂ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ρ' ∧ (∀ z, 0 < ρ' z) ∧
      (∀ z, ρ' z ≤ C * massRadius (densityMeasure w) z ∧
        massRadius (densityMeasure w) z ≤ C * ρ' z) ∧
      IsSubharmonicWeight univ (fun z ↦ φ z - β * Real.log (ρ' z)) (densityMeasure w') ∧
      ∀ z, (1 - ε) * w z ≤ w' z ∧ w' z ≤ (1 + ε) * w z := by
  set K₁ := max K 1
  have hK₁ : 0 < K₁ := one_pos.trans_le (le_max_right _ _)
  set ε₁ := min ε (1 / 2)
  have hε₁ : 0 < ε₁ := lt_min hε (by norm_num)
  have hε₁ε : ε₁ ≤ ε := min_le_left _ _
  have hβ1 : 0 < 1 + |β| := by positivity
  set ε' := ε₁ / ((1 + |β|) * K₁) with hε'def
  have hε' : 0 < ε' := div_pos hε₁ (mul_pos hβ1 hK₁)
  obtain ⟨C, hC1, hC⟩ := lemma16 Cd ε' hε'
  refine ⟨C, hC1, fun φ w h ↦ ?_⟩
  have hμ : IsDoublingMeasure (densityMeasure w) Cd :=
    h.doublingWeight.isDoublingMeasure h.doublingWith
  have hφ := h.doublingWeight.weight
  have hK : 0 < K := one_pos.trans_le h.one_le
  obtain ⟨ρ', hρ'c, hρ'0, hcomp, hlap⟩ := hC _ hμ
  set L := Laplacian.laplacian (fun ζ ↦ Real.log (ρ' ζ))
  have hlogc : ContDiff ℝ (⊤ : ℕ∞) (fun ζ ↦ Real.log (ρ' ζ)) :=
    hρ'c.log fun x ↦ (hρ'0 x).ne'
  have hlog2 : ContDiff ℝ 2 (fun ζ ↦ Real.log (ρ' ζ)) := hlogc.of_le (by norm_cast)
  have hLc : Continuous L := OC.continuous_laplacian hlog2
  have hw0 : ∀ z, 0 ≤ w z := fun z ↦
    (div_pos (inv_pos.2 hK) (pow_pos (hμ.massRadius_pos z) 2)).le.trans (h.le_density z)
  -- `|β Δ log ρ'| ≤ ε₁ w`
  have hbound : ∀ z, |β * L z| ≤ ε₁ * w z := by
    intro z
    have hρ := hμ.massRadius_pos z
    have h1 : 1 / massRadius (densityMeasure w) z ^ 2 ≤ K * w z := by
      have := h.le_density z
      rw [div_le_iff₀ (pow_pos hρ 2)] at this
      rw [div_le_iff₀ (pow_pos hρ 2)]
      calc (1 : ℝ) = K * K⁻¹ := (mul_inv_cancel₀ hK.ne').symm
        _ ≤ K * (w z * massRadius (densityMeasure w) z ^ 2) := by gcongr
        _ = _ := by ring
    have h2 : |β| * ε' * K ≤ ε₁ := by
      rw [hε'def, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (mul_pos hβ1 hK₁)]
      have : |β| * K ≤ (1 + |β|) * K₁ :=
        mul_le_mul (by linarith) (le_max_left _ _) hK.le hβ1.le
      nlinarith [abs_nonneg β]
    calc |β * L z| = |β| * |L z| := abs_mul _ _
      _ ≤ |β| * (ε' / massRadius (densityMeasure w) z ^ 2) := by gcongr; exact hlap z
      _ = |β| * ε' * (1 / massRadius (densityMeasure w) z ^ 2) := by ring
      _ ≤ |β| * ε' * (K * w z) := by gcongr
      _ = (|β| * ε' * K) * w z := by ring
      _ ≤ ε₁ * w z := by gcongr; exact hw0 z
  have hsand : ∀ z, (1 - ε) * w z ≤ w z - β * L z ∧ w z - β * L z ≤ (1 + ε) * w z := by
    intro z
    have h1 := abs_le.1 (hbound z)
    have h2 : ε₁ * w z ≤ ε * w z := mul_le_mul_of_nonneg_right hε₁ε (hw0 z)
    constructor <;> nlinarith [h1.1, h1.2]
  have hw'0 : ∀ z, 0 ≤ w z - β * L z := by
    intro z
    have h1 := abs_le.1 (hbound z)
    have h2 : ε₁ * w z ≤ 1 / 2 * w z := mul_le_mul_of_nonneg_right (min_le_right _ _) (hw0 z)
    nlinarith [h1.1, h1.2, hw0 z]
  have hw'c : Continuous (fun z ↦ w z - β * L z) := h.continuous.sub (continuous_const.mul hLc)
  refine ⟨ρ', fun z ↦ w z - β * L z, hρ'c, hρ'0, hcomp, ?_, hsand⟩
  refine ⟨hφ.continuousOn.sub (continuous_const.mul hlogc.continuous).continuousOn,
    fun S _ hS ↦ ?_, by simp, fun χ hχ hc _ ↦ ?_⟩
  · have hle : densityMeasure (fun z ↦ w z - β * L z) ≤
        ENNReal.ofReal (1 + ε) • densityMeasure w :=
      densityMeasure_le_smul (by linarith) fun z ↦ (hsand z).2
    calc densityMeasure (fun z ↦ w z - β * L z) S ≤ (ENNReal.ofReal (1 + ε) • densityMeasure w) S :=
          Measure.le_iff'.1 hle S
      _ < ∞ := by
          rw [smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hφ.finite_of_compact S (subset_univ _) hS)
  · have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_cast)
    have hΔc := OC.continuous_laplacian hχ2
    have hΔs := OC.hasCompactSupport_laplacian hc
    have hi1 : Integrable (fun z ↦ φ z * Laplacian.laplacian χ z) :=
      (isSubharmonicWeight_iff_oc.1 hφ).integrable_mul isOpen_univ hΔc hΔs (subset_univ _)
    have hi2 : Integrable (fun z ↦ β * Real.log (ρ' z) * Laplacian.laplacian χ z) :=
      ((continuous_const.mul hlogc.continuous).mul hΔc).integrable_of_hasCompactSupport
        hΔs.mul_left
    have hi3 : Integrable (fun z ↦ χ z * w z) :=
      (hχ.continuous.mul h.continuous).integrable_of_hasCompactSupport hc.mul_right
    have hi4 : Integrable (fun z ↦ χ z * (β * L z)) :=
      (hχ.continuous.mul (continuous_const.mul hLc)).integrable_of_hasCompactSupport hc.mul_right
    have hIP := OC.integral_mul_laplacian_of_contDiffOn isOpen_univ hlog2.contDiffOn hχ2 hc
      (subset_univ _)
    change ∫ z, (φ z - β * Real.log (ρ' z)) * Laplacian.laplacian χ z = _
    rw [integral_densityMeasure hw'c.measurable hw'0]
    simp_rw [sub_mul, mul_sub]
    rw [integral_sub hi1 hi2, integral_sub hi3 hi4, hφ.laplacian_eq χ hχ hc (subset_univ _),
      integral_densityMeasure h.continuous.measurable hw0]
    congr 1
    calc ∫ z, β * Real.log (ρ' z) * Laplacian.laplacian χ z
        = β * ∫ z, Real.log (ρ' z) * Laplacian.laplacian χ z := by
          rw [← integral_const_mul]; congr 1; ext z; ring
      _ = β * ∫ z, L z * χ z := by rw [hIP]
      _ = ∫ z, χ z * (β * L z) := by
          rw [← integral_const_mul]; congr 1; ext z; ring

/-! ## Generalised weighted spaces -/

/-- `a ≤ L b` and `b ≤ L a` give `|log a - log b| ≤ log L`. -/
private theorem abs_log_sub_log_le {a b L : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : a ≤ L * b)
    (h2 : b ≤ L * a) : |Real.log a - Real.log b| ≤ Real.log L := by
  have hL : 0 < L := by
    by_contra hL
    have : L * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hL) hb.le
    linarith
  have e1 := Real.log_le_log ha h1
  have e2 := Real.log_le_log hb h2
  rw [Real.log_mul hL.ne' hb.ne'] at e1
  rw [Real.log_mul hL.ne' ha.ne'] at e2
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- A measure squeezed between two positive multiples of a nonzero measure is nonzero. -/
private theorem ne_zero_of_smul_le {μ ν : Measure ℂ} (hμ : μ ≠ 0) {a : ℝ} (ha : 0 < a)
    (h : ENNReal.ofReal a • μ ≤ ν) : ν ≠ 0 := by
  intro h0
  rw [h0] at h
  have h1 : ENNReal.ofReal a • μ = 0 := le_antisymm h (Measure.zero_le _)
  apply hμ
  rw [← Measure.measure_univ_eq_zero] at h1 ⊢
  rw [smul_apply, smul_eq_mul, mul_eq_zero] at h1
  exact h1.resolve_left (ENNReal.ofReal_pos.mpr ha).ne'

/-- Transitivity of two-sided comparisons: `x ≍_C y` and `y ≍_D z` give `x ≍_{D C} z`. -/
private theorem two_sided_trans {x y z C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h1 : x ≤ C * y ∧ y ≤ C * x) (h2 : y ≤ D * z ∧ z ≤ D * y) :
    x ≤ D * C * z ∧ z ≤ D * C * x := by
  constructor
  · calc x ≤ C * y := h1.1
      _ ≤ C * (D * z) := by gcongr; exact h2.1
      _ = D * C * z := by ring
  · calc z ≤ D * y := h2.2
      _ ≤ D * (C * x) := by gcongr; exact h1.2
      _ = D * C * x := by ring

/-- **§2.3, generalized weighted spaces** (paper, pp. 863 and 879, with the normalisation
corrected, NOTEBOOK): for `α ∈ ℝ` and `1 ≤ p < ∞` there is a weight `ψ` with doubling Laplacian
`ν`, `ρ_ν ≃ ρ_μ` and `e^{-pψ} ρ_ν⁻² ≃ e^{-pφ} ρ_μ^α`; hence
`{f entire : ∫ |f|^p e^{-pφ} ρ^α dm < ∞} = F^p_ψ` with equivalent norms. -/
theorem weightedSpace (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (α p : ℝ)
    (hp : 1 ≤ p) :
    ∃ (ψ : ℂ → ℝ) (ν : Measure ℂ) (C : ℝ), 0 < C ∧ IsDoublingWeight ψ ν ∧
      (∀ z, C⁻¹ * massRadius μ z ≤ massRadius ν z ∧ massRadius ν z ≤ C * massRadius μ z) ∧
      ∀ z, C⁻¹ * (Real.exp (-p * φ z) * massRadius μ z ^ α) ≤
          Real.exp (-p * ψ z) * (massRadius ν z ^ 2)⁻¹ ∧
        Real.exp (-p * ψ z) * (massRadius ν z ^ 2)⁻¹ ≤
          C * (Real.exp (-p * φ z) * massRadius μ z ^ α) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ : IsDoublingMeasure μ Cd := hφ.isDoublingMeasure hd
  -- regularise
  obtain ⟨Cd', K', C₁, _, -, hreg⟩ := theorem14_regular Cd
  obtain ⟨hR, hcomp, -⟩ := hreg φ μ hφ hd
  set φ₁ : ℂ → ℝ := fun z ↦ φ z + smoothingPot μ z
  set ν₁ := densityMeasure (smoothedDens μ)
  have hν₁ : IsDoublingMeasure ν₁ Cd' := hR.doublingWeight.isDoublingMeasure hR.doublingWith
  -- perturb
  set β := (α + 2) / p with hβdef
  obtain ⟨C₂, hC₂1, hC₂⟩ := lemma16_weight Cd' K' β (1 / 2) (by norm_num)
  obtain ⟨ρ', w', -, hρ'0, hρ'comp, hψ, hw'⟩ := hC₂ _ _ hR
  set ψ : ℂ → ℝ := fun z ↦ φ₁ z - β * Real.log (ρ' z) with hψdef
  set ν := densityMeasure w'
  -- `ν` is comparable to `ν₁`, hence doubling
  have h1 : ENNReal.ofReal (1 / 2) • ν₁ ≤ ν :=
    smul_densityMeasure_le (by norm_num) fun z ↦ by have := (hw' z).1; norm_num at this ⊢; linarith
  have h2 : ν ≤ ENNReal.ofReal (3 / 2) • ν₁ :=
    densityMeasure_le_smul (by norm_num) fun z ↦ by have := (hw' z).2; norm_num at this ⊢; linarith
  have hνd := isDoublingWith_of_comparable_measure hR.doublingWith (by norm_num) h1 h2
  have hψw : IsDoublingWeight ψ ν :=
    ⟨hψ, ⟨_, hνd⟩, ne_zero_of_smul_le hR.doublingWeight.ne_zero (by norm_num) h1⟩
  have hν : IsDoublingMeasure ν _ := hψw.isDoublingMeasure hνd
  -- radii
  obtain ⟨C₃, hC₃1, hC₃⟩ := massRadius_comparison_of_comparable_measure Cd' (1 / 2) (3 / 2)
    (by norm_num)
  have hC₁1 := hcomp.one_le
  set L' := C₁ * C₃
  set L := C₁ * C₂
  have hL'1 : 1 ≤ L' := one_le_mul_of_one_le_of_one_le hC₁1 hC₃1
  have hrad : ∀ z, massRadius ν z ≤ L' * massRadius μ z ∧ massRadius μ z ≤ L' * massRadius ν z :=
    fun z ↦ two_sided_trans (zero_le_one.trans hC₃1) (zero_le_one.trans hC₁1)
      (hC₃ ν₁ ν hν₁ h1 h2 z) ⟨hcomp.massRadius_le z, hcomp.le_massRadius z⟩
  have hρ' : ∀ z, ρ' z ≤ L * massRadius μ z ∧ massRadius μ z ≤ L * ρ' z :=
    fun z ↦ two_sided_trans (zero_le_one.trans hC₂1) (zero_le_one.trans hC₁1) (hρ'comp z)
      ⟨hcomp.massRadius_le z, hcomp.le_massRadius z⟩
  -- the constant
  set M := p * C₁ + |α + 2| * Real.log L + 2 * Real.log L' with hMdef
  refine ⟨ψ, ν, max L' (Real.exp M), lt_of_lt_of_le one_pos (hL'1.trans (le_max_left _ _)), hψw,
    fun z ↦ ?_, fun z ↦ ?_⟩
  · have hC0 : 0 < max L' (Real.exp M) := lt_of_lt_of_le one_pos (hL'1.trans (le_max_left _ _))
    obtain ⟨r1, r2⟩ := hrad z
    constructor
    · rw [inv_mul_le_iff₀ hC0]
      exact r2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (massRadius_nonneg ν z))
    · exact r1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (massRadius_nonneg μ z))
  · have hρμ := hμ.massRadius_pos z
    have hρν := hν.massRadius_pos z
    have hρ'z := hρ'0 z
    -- logarithmic form
    set X := -p * φ z + α * Real.log (massRadius μ z) with hXdef
    set Y := -p * ψ z - 2 * Real.log (massRadius ν z) with hYdef
    have eX : Real.exp (-p * φ z) * massRadius μ z ^ α = Real.exp X := by
      rw [Real.rpow_def_of_pos hρμ, ← Real.exp_add, hXdef]
      ring_nf
    have eY : Real.exp (-p * ψ z) * (massRadius ν z ^ 2)⁻¹ = Real.exp Y := by
      rw [hYdef, sub_eq_add_neg, Real.exp_add, ← Real.rpow_natCast, Real.rpow_def_of_pos hρν,
        ← Real.exp_neg]
      congr 2
      push_cast
      ring
    have hpβ : p * β = α + 2 := by rw [hβdef]; field_simp
    have hYX : Y - X = p * (φ z - φ₁ z) + (α + 2) * (Real.log (ρ' z) - Real.log (massRadius μ z))
        - 2 * (Real.log (massRadius ν z) - Real.log (massRadius μ z)) := by
      rw [hYdef, hXdef, hψdef]
      linear_combination Real.log (ρ' z) * hpβ
    have hD : |Y - X| ≤ M := by
      rw [hYX, hMdef]
      have k1 : |φ z - φ₁ z| ≤ C₁ := hcomp.abs_sub_le z
      have k2 := abs_log_sub_log_le hρ'z hρμ (hρ' z).1 (hρ' z).2
      have k3 := abs_log_sub_log_le hρν hρμ (hrad z).1 (hrad z).2
      calc |p * (φ z - φ₁ z) + (α + 2) * (Real.log (ρ' z) - Real.log (massRadius μ z))
            - 2 * (Real.log (massRadius ν z) - Real.log (massRadius μ z))|
          ≤ |p * (φ z - φ₁ z)| + |(α + 2) * (Real.log (ρ' z) - Real.log (massRadius μ z))|
            + |2 * (Real.log (massRadius ν z) - Real.log (massRadius μ z))| :=
            (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
        _ ≤ p * C₁ + |α + 2| * Real.log L + 2 * Real.log L' := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp0, abs_two]
            gcongr
    rw [eX, eY]
    have hM : Real.exp M ≤ max L' (Real.exp M) := le_max_right _ _
    obtain ⟨d1, d2⟩ := abs_le.1 hD
    constructor
    · calc (max L' (Real.exp M))⁻¹ * Real.exp X ≤ (Real.exp M)⁻¹ * Real.exp X := by
            gcongr
        _ = Real.exp (X - M) := by rw [Real.exp_sub]; field_simp
        _ ≤ Real.exp Y := Real.exp_le_exp.2 (by linarith)
    · calc Real.exp Y ≤ Real.exp (M + X) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp M * Real.exp X := Real.exp_add _ _
        _ ≤ max L' (Real.exp M) * Real.exp X := by gcongr

/-- Comparison of weighted `L^p` norms (for arbitrary `g₁, g₂`, measurable or not): if the
densities are positive and measurable, `‖g₁‖^p d₁ ≤ C ‖g₂‖^p d₂` pointwise and `g₁` is
`AEStronglyMeasurable` whenever `g₂` is, then `‖g₁‖_{L^p(d₁ dm)} ≤ C^{1/p} ‖g₂‖_{L^p(d₂ dm)}`. -/
private theorem eLpNorm_withDensity_le {p : ℝ} (hp : 0 < p) {g₁ g₂ : ℂ → ℂ} {d₁ d₂ : ℂ → ℝ}
    (hd₁ : Measurable d₁) (hd₂ : Measurable d₂) (hd₂0 : ∀ z, 0 < d₂ z)
    (hmeas : AEStronglyMeasurable g₂ volume → AEStronglyMeasurable g₁ volume) {C : ℝ}
    (hC : 0 < C) (h : ∀ z, ‖g₁ z‖ ^ p * d₁ z ≤ C * (‖g₂ z‖ ^ p * d₂ z)) :
    eLpNorm g₁ (ENNReal.ofReal p) (volume.withDensity fun z ↦ ENNReal.ofReal (d₁ z)) ≤
      ENNReal.ofReal C ^ (1 / p) *
        eLpNorm g₂ (ENNReal.ofReal p) (volume.withDensity fun z ↦ ENNReal.ofReal (d₂ z)) := by
  by_cases hg₂ : AEStronglyMeasurable g₂ volume
  · have hg₁ := hmeas hg₂
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
        (hg₁.mono_ac (withDensity_absolutelyContinuous _ _)),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
        (hg₂.mono_ac (withDensity_absolutelyContinuous _ _)), ENNReal.toReal_ofReal hp.le,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ hd₁.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ hd₂.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hint : ∫⁻ z, ((fun z ↦ ENNReal.ofReal (d₁ z)) * fun z ↦ ‖g₁ z‖ₑ ^ p) z ≤
        ENNReal.ofReal C * ∫⁻ z, ((fun z ↦ ENNReal.ofReal (d₂ z)) * fun z ↦ ‖g₂ z‖ₑ ^ p) z := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun z ↦ ?_
      simp only [Pi.mul_apply]
      rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
        ← ENNReal.ofReal_mul (hd₂0 z).le, ← ENNReal.ofReal_mul hC.le]
      by_cases hd₁0 : 0 ≤ d₁ z
      · rw [← ENNReal.ofReal_mul hd₁0]
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [h z]
      · rw [ENNReal.ofReal_of_nonpos (not_le.1 hd₁0).le, zero_mul]
        exact zero_le
    calc (∫⁻ z, ((fun z ↦ ENNReal.ofReal (d₁ z)) * fun z ↦ ‖g₁ z‖ₑ ^ p) z) ^ (1 / p)
        ≤ (ENNReal.ofReal C *
            ∫⁻ z, ((fun z ↦ ENNReal.ofReal (d₂ z)) * fun z ↦ ‖g₂ z‖ₑ ^ p) z) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hint (by positivity)
      _ = _ := ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
  · have hg₂' : ¬AEStronglyMeasurable g₂ (volume.withDensity fun z ↦ ENNReal.ofReal (d₂ z)) :=
      fun h' ↦ hg₂ (h'.mono_ac (withDensity_absolutelyContinuous' hd₂.ennreal_ofReal.aemeasurable
        (ae_of_all _ fun z ↦ (ENNReal.ofReal_pos.2 (hd₂0 z)).ne')))
    rw [eLpNorm_of_not_aestronglyMeasurable hg₂', ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hC) ENNReal.ofReal_ne_top).ne'

/-- `‖f e^{-ψ}‖^p = ‖f‖^p e^{-pψ}`. -/
private theorem norm_mul_exp_rpow (f : ℂ) (x p : ℝ) :
    ‖f * (Real.exp (-x) : ℂ)‖ ^ p = ‖f‖ ^ p * Real.exp (-p * x) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
  ring_nf

/-- **The weighted space is a Fock space** (p. 863): with `ψ, ν` as in `weightedSpace`,
`(∫ |f|^p e^{-pφ} ρ^α dm)^{1/p} ≃ ‖f‖_{F^p_ψ}` for every `f`. -/
theorem weightedSpace_fockNorm (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ)
    (α p : ℝ) (hp : 1 ≤ p) :
    ∃ (ψ : ℂ → ℝ) (ν : Measure ℂ) (C : ℝ), 0 < C ∧ IsDoublingWeight ψ ν ∧
      (∀ z, C⁻¹ * massRadius μ z ≤ massRadius ν z ∧ massRadius ν z ≤ C * massRadius μ z) ∧
      ∀ f : ℂ → ℂ,
        fockNorm ψ ν (ENNReal.ofReal p) f ≤ ENNReal.ofReal C *
          eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) (ENNReal.ofReal p)
            (volume.withDensity fun z ↦ ENNReal.ofReal (massRadius μ z ^ α)) ∧
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) (ENNReal.ofReal p)
            (volume.withDensity fun z ↦ ENNReal.ofReal (massRadius μ z ^ α)) ≤
          ENNReal.ofReal C * fockNorm ψ ν (ENNReal.ofReal p) f := by
  obtain ⟨ψ, ν, C, hC, hψ, hrad, hpt⟩ := weightedSpace φ μ hφ α p hp
  have hp0 : 0 < p := one_pos.trans_le hp
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ : IsDoublingMeasure μ Cd := hφ.isDoublingMeasure hd
  obtain ⟨Cd', hd'⟩ := hψ.doubling
  have hν : IsDoublingMeasure ν Cd' := hψ.isDoublingMeasure hd'
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hψc : Continuous ψ := continuousOn_univ.1 hψ.weight.continuousOn
  set C' := max C 1
  have hC' : 0 < C' := one_pos.trans_le (le_max_right _ _)
  -- the constant `C^{1/p} ≤ C'`
  have hCC' : ENNReal.ofReal C ^ (1 / p) ≤ ENNReal.ofReal C' := by
    have h1 : 1 ≤ ENNReal.ofReal C' := ENNReal.one_le_ofReal.2 (le_max_right _ _)
    calc ENNReal.ofReal C ^ (1 / p) ≤ ENNReal.ofReal C' ^ (1 / p) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_max_left _ _)) (by positivity)
      _ ≤ ENNReal.ofReal C' ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le h1 ((div_le_one hp0).2 hp)
      _ = ENNReal.ofReal C' := ENNReal.rpow_one _
  -- the densities
  have hd₁ : Measurable fun z ↦ (massRadius ν z ^ 2)⁻¹ :=
    ((continuous_massRadius_any ν).measurable.pow_const 2).inv
  have hd₂ : Measurable fun z ↦ massRadius μ z ^ α :=
    (continuous_massRadius_any μ).measurable.pow_const α
  have hd₁0 : ∀ z, 0 < (massRadius ν z ^ 2)⁻¹ := fun z ↦
    inv_pos.2 (pow_pos (hν.massRadius_pos z) 2)
  have hd₂0 : ∀ z, 0 < massRadius μ z ^ α := fun z ↦
    Real.rpow_pos_of_pos (hμ.massRadius_pos z) α
  -- `f e^{-ψ}` and `f e^{-φ}` are measurable together
  have hm : ∀ {a b : ℂ → ℝ}, Continuous a → Continuous b → ∀ f : ℂ → ℂ,
      AEStronglyMeasurable (fun z ↦ f z * (Real.exp (-a z) : ℂ)) volume →
        AEStronglyMeasurable (fun z ↦ f z * (Real.exp (-b z) : ℂ)) volume := by
    intro a b ha hb f hf
    have heq : (fun z ↦ f z * (Real.exp (-b z) : ℂ)) =
        fun z ↦ f z * (Real.exp (-a z) : ℂ) * (Real.exp (a z - b z) : ℂ) := by
      funext z
      rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 3
      ring
    rw [heq]
    exact hf.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (ha.sub hb))).aestronglyMeasurable
  refine ⟨ψ, ν, C', hC', hψ, fun z ↦ ?_, fun f ↦ ?_⟩
  · obtain ⟨r1, r2⟩ := hrad z
    have hρμ := massRadius_nonneg μ z
    constructor
    · calc C'⁻¹ * massRadius μ z ≤ C⁻¹ * massRadius μ z := by
            gcongr; exact le_max_left _ _
        _ ≤ _ := r1
    · calc massRadius ν z ≤ C * massRadius μ z := r2
        _ ≤ C' * massRadius μ z := by gcongr; exact le_max_left _ _
  have hfock : fockNorm ψ ν (ENNReal.ofReal p) f =
      eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) (ENNReal.ofReal p)
        (volume.withDensity fun z ↦ ENNReal.ofReal ((massRadius ν z ^ 2)⁻¹)) := by
    simp only [fockNorm, ENNReal.ofReal_ne_top, ↓reduceIte, sigmaMeasure]
  rw [hfock]
  constructor
  · refine (eLpNorm_withDensity_le hp0 hd₁ hd₂ hd₂0 (hm hφc hψc f) hC fun z ↦ ?_).trans
      (by gcongr)
    rw [norm_mul_exp_rpow, norm_mul_exp_rpow]
    have := (hpt z).2
    calc ‖f z‖ ^ p * Real.exp (-p * ψ z) * (massRadius ν z ^ 2)⁻¹
        = ‖f z‖ ^ p * (Real.exp (-p * ψ z) * (massRadius ν z ^ 2)⁻¹) := by ring
      _ ≤ ‖f z‖ ^ p * (C * (Real.exp (-p * φ z) * massRadius μ z ^ α)) := by gcongr
      _ = _ := by ring
  · refine (eLpNorm_withDensity_le hp0 hd₂ hd₁ hd₁0 (hm hψc hφc f) hC fun z ↦ ?_).trans
      (by gcongr)
    rw [norm_mul_exp_rpow, norm_mul_exp_rpow]
    have := (hpt z).1
    rw [inv_mul_le_iff₀ hC] at this
    calc ‖f z‖ ^ p * Real.exp (-p * φ z) * massRadius μ z ^ α
        = ‖f z‖ ^ p * (Real.exp (-p * φ z) * massRadius μ z ^ α) := by ring
      _ ≤ ‖f z‖ ^ p * (C * (Real.exp (-p * ψ z) * (massRadius ν z ^ 2)⁻¹)) := by gcongr
      _ = _ := by ring

end MMO
