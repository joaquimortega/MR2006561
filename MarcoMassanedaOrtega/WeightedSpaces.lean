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
  rw [← Real.exp_nat_mul, ← Real.exp_log (inv_pos.2 hx), Real.log_inv]
  congr 1
  push_cast
  ring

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
  set T := max 1 (C₁ / ε) with hTdef
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 < T := one_pos.trans_le hT1
  have hTγ : 0 < T ^ (1 / γ) := Real.rpow_pos_of_pos hT0 _
  set r := 2 * A * T ^ (1 / γ) with hrdef
  have hr : 0 < r := mul_pos (mul_pos two_pos hA) hTγ
  obtain ⟨A', hA'1, hA'⟩ := massRadius_smul_comparison Cd r⁻¹ (inv_pos.2 hr)
  refine ⟨K * A', one_le_mul_of_one_le_of_one_le hK1 hA'1, fun μ hμ ↦ ?_⟩
  set μr := ENNReal.ofReal r⁻¹ • μ with hμrdef
  have hμr : IsDoublingMeasure μr Cd :=
    hμ.smul (ENNReal.ofReal_pos.2 (inv_pos.2 hr)).ne' ENNReal.ofReal_ne_top
  set w := smoothedDens μr with hwdef
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := contDiff_smoothedDens hμr
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_cast)
  have hwpos : ∀ x, 0 < w x := fun x ↦
    lt_of_lt_of_le (div_pos (inv_pos.2 hK0) (pow_pos (hμr.massRadius_pos x) 2)) (hK μr hμr x).1
  -- `ρ_r ≥ T ρ`
  have hlow : ∀ z, T * massRadius μ z ≤ massRadius μr z := by
    intro z
    have hb := (hball μ hμ z T hT0).2
    have hmax : max (T ^ γ) (T ^ (1 / γ)) = T ^ (1 / γ) := by
      refine max_eq_right (Real.rpow_le_rpow_of_exponent_le hT1 ?_)
      rw [le_div_iff₀ hγ]
      nlinarith
    rw [hmax] at hb
    have h1 : μr (ball z (T * massRadius μ z)) < 1 := by
      calc μr (ball z (T * massRadius μ z))
          = ENNReal.ofReal r⁻¹ * μ (rhoBall μ z T) := by
            rw [hμrdef, Measure.smul_apply, smul_eq_mul]; rfl
        _ ≤ ENNReal.ofReal r⁻¹ * ENNReal.ofReal (A * T ^ (1 / γ)) := by gcongr
        _ = ENNReal.ofReal (1 / 2) := by
            rw [← ENNReal.ofReal_mul (inv_pos.2 hr).le]
            congr 1
            rw [hrdef]
            field_simp
        _ < 1 := by rw [ENNReal.ofReal_lt_one]; norm_num
    exact ((hμr.measure_ball_lt_one_iff z).1 h1).le
  refine ⟨fun z ↦ Real.exp (-(1 / 2) * Real.log (w z)),
    Real.contDiff_exp.comp (contDiff_const.mul (hw.log fun x ↦ (hwpos x).ne')),
    fun z ↦ Real.exp_pos _, fun z ↦ ?_, fun z ↦ ?_⟩
  · have hρr := hμr.massRadius_pos z
    obtain ⟨hw1, hw2⟩ := hK μr hμr z
    obtain ⟨hA1, hA2⟩ := hA' μ hμ z
    set ρ' := Real.exp (-(1 / 2) * Real.log (w z)) with hρ'def
    have hρ'0 : 0 < ρ' := Real.exp_pos _
    have hsq : ρ' ^ 2 = (w z)⁻¹ := exp_neg_half_log_sq (hwpos z)
    have hwz := hwpos z
    -- `ρ' ≤ K ρ_r` and `ρ_r ≤ K ρ'`
    have h1 : ρ' ≤ K * massRadius μr z := by
      refine (sq_le_sq₀ hρ'0.le (mul_pos hK0 hρr).le).1 ?_
      rw [hsq]
      calc (w z)⁻¹ ≤ (K⁻¹ / massRadius μr z ^ 2)⁻¹ :=
            inv_anti₀ (div_pos (inv_pos.2 hK0) (pow_pos hρr 2)) hw1
        _ = K * massRadius μr z ^ 2 := by rw [inv_div, div_inv_eq_mul, mul_comm]
        _ ≤ K ^ 2 * massRadius μr z ^ 2 := by gcongr; nlinarith
        _ = (K * massRadius μr z) ^ 2 := by ring
    have h2 : massRadius μr z ≤ K * ρ' := by
      refine (sq_le_sq₀ hρr.le (mul_pos hK0 hρ'0).le).1 ?_
      have h3 : w z * massRadius μr z ^ 2 ≤ K := (le_div_iff₀ (pow_pos hρr 2)).1 hw2
      calc massRadius μr z ^ 2 ≤ K * (w z)⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ hwz]; linarith
        _ ≤ K ^ 2 * (w z)⁻¹ := by gcongr; nlinarith
        _ = (K * ρ') ^ 2 := by rw [mul_pow, hsq]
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
    show |Laplacian.laplacian (fun ζ ↦ Real.log (Real.exp (-(1 / 2) * Real.log (w ζ)))) z| ≤ _
    rw [hfun, InnerProductSpace.laplacian_smul _ (hw2.log fun x ↦ (hwpos x).ne').contDiffAt,
      smul_eq_mul, abs_mul]
    have hL := abs_laplacian_log_le hw2 hwpos z
    obtain ⟨hD1, hD2⟩ := hD μr hμr z
    obtain ⟨hw1, -⟩ := hK μr hμr z
    have hwz := hwpos z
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
  set K₁ := max K 1 with hK₁def
  have hK₁ : 0 < K₁ := one_pos.trans_le (le_max_right _ _)
  set ε₁ := min ε (1 / 2) with hε₁def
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
  set L := Laplacian.laplacian (fun ζ ↦ Real.log (ρ' ζ)) with hLdef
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
          rw [Measure.smul_apply, smul_eq_mul]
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
    show ∫ z, (φ z - β * Real.log (ρ' z)) * Laplacian.laplacian χ z = _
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
          C * (Real.exp (-p * φ z) * massRadius μ z ^ α) := sorry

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
          ENNReal.ofReal C * fockNorm ψ ν (ENNReal.ofReal p) f := sorry

end MMO
