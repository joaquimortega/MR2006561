/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Local

/-!
# M14, auxiliary: elementary estimates shared by `Inclusions.lean` and `Nets.lean`

Blueprint: `blueprint/M14_Inclusions.md`, §3 and §6.  All names live in the namespace
`MMO.Incl`.

* (E') `1/(1 + x^m) ≤ 2^m (1 + x)^{-m}` (`inv_one_add_pow_le`), (E'') `1/(1 + x^{m'}) ≤
  2/(1 + x^m)` for `m ≤ m'` (`inv_one_add_pow_le_of_le`), change of the radius function in the
  decay (`inv_one_add_div_pow_le`).
* Hölder for weighted sums in `ℝ≥0∞`: `(∑ A b)^q ≤ (∑ b)^{q-1} ∑ A^q b`
  (`tsum_mul_rpow_le`), and its integrated form (`lintegral_tsum_rpow_le`).
* Holomorphy of a locally uniformly dominated series (`differentiable_tsum`).
* `fockNorm` of a continuous function as a `σ`-integral (`fockNorm_eq_lintegral_sigma`);
  `seqNorm` only depends on the values on `Λ` (`seqNorm_congr`); the `ℓ^p` norm of a
  Kronecker delta (`seqNorm_indicator`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

namespace Incl

/-! ## Elementary inequalities -/

/-- **(E')** `1/(1 + x^m) ≤ 2^m (1 + x)^{-m}` for `x ≥ 0`. -/
theorem inv_one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    1 / (1 + x ^ m) ≤ 2 ^ m * (1 + x) ^ (-(m : ℝ)) := by
  rw [Real.rpow_neg (by linarith), Real.rpow_natCast, ← div_eq_mul_inv]
  have h1 : (1 + x) ^ m ≤ 2 ^ m * (1 + x ^ m) := by
    calc (1 + x) ^ m ≤ (2 * max 1 x) ^ m := by
          gcongr
          linarith [le_max_left 1 x, le_max_right 1 x]
      _ = 2 ^ m * max 1 x ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (1 + x ^ m) := by
          gcongr
          rcases le_total 1 x with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hx m]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- **(E'')** `1/(1 + x^{m'}) ≤ 2/(1 + x^m)` for `x ≥ 0` and `m ≤ m'`. -/
theorem inv_one_add_pow_le_of_le {x : ℝ} (hx : 0 ≤ x) {m m' : ℕ} (hmm : m ≤ m') :
    1 / (1 + x ^ m') ≤ 2 / (1 + x ^ m) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rcases le_total x 1 with h | h
  · have : x ^ m ≤ 1 := pow_le_one₀ hx h
    nlinarith [pow_nonneg hx m']
  · have : x ^ m ≤ x ^ m' := pow_le_pow_right₀ h hmm
    nlinarith [pow_nonneg hx m]

/-- Change of the radius function in the decay: if `A ≥ 1`, `ρ₁ > 0` and `A⁻¹ ρ₁ ≤ ρ₂`, then
`1/(1 + (d/ρ₁)^m) ≤ A^m/(1 + (d/ρ₂)^m)` for `d ≥ 0`. -/
theorem inv_one_add_div_pow_le {A ρ₁ ρ₂ d : ℝ} (hA : 1 ≤ A) (hρ₁ : 0 < ρ₁)
    (hρ : A⁻¹ * ρ₁ ≤ ρ₂) (hd : 0 ≤ d) (m : ℕ) :
    1 / (1 + (d / ρ₁) ^ m) ≤ A ^ m / (1 + (d / ρ₂) ^ m) := by
  have hA0 : 0 < A := one_pos.trans_le hA
  have hρ₂ : 0 < ρ₂ := lt_of_lt_of_le (by positivity) hρ
  have hρ' : ρ₁ ≤ A * ρ₂ := by rw [inv_mul_le_iff₀ hA0] at hρ; exact hρ
  have h1 : d / ρ₂ ≤ A * (d / ρ₁) := by
    calc d / ρ₂ = A * d / (A * ρ₂) := by field_simp
      _ ≤ A * d / ρ₁ := div_le_div_of_nonneg_left (by positivity) hρ₁ hρ'
      _ = A * (d / ρ₁) := by ring
  have h2 : (d / ρ₂) ^ m ≤ A ^ m * (d / ρ₁) ^ m := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 m
  have hAm : 1 ≤ A ^ m := one_le_pow₀ hA
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_nonneg (div_nonneg hd hρ₁.le) m]

/-- `1/(1 + x^m) ≤ 1/x` for `x > 0`, `m ≥ 1`. -/
theorem inv_one_add_pow_le_inv {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 ≤ m) :
    1 / (1 + x ^ m) ≤ 1 / x := by
  rw [div_le_div_iff₀ (by positivity) hx, one_mul, one_mul]
  rcases le_total x 1 with h | h
  · linarith [pow_nonneg hx.le m]
  · have : x ≤ x ^ m := by
      calc x = x ^ 1 := (pow_one x).symm
        _ ≤ x ^ m := pow_le_pow_right₀ h hm
    linarith

/-! ## Hölder for weighted sums -/

/-- **Hölder for weighted sums**: `(∑ A b)^q ≤ (∑ b)^{q-1} ∑ A^q b` in `ℝ≥0∞`, `q ≥ 1`. -/
theorem tsum_mul_rpow_le {ι : Type*} (A b : ι → ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) :
    (∑' i, A i * b i) ^ q ≤ (∑' i, b i) ^ (q - 1) * ∑' i, A i ^ q * b i := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp
  set q' := q / (q - 1) with hq'
  have hpq : q.HolderConjugate q' := (Real.holderConjugate_iff_eq_conjExponent hq1).2 rfl
  have hq0 : 0 < q := by linarith
  have hq'0 : 0 < q' := hpq.symm.pos
  have hfin : ∀ s : Finset ι, ∑ i ∈ s, A i * b i ≤
      (∑' i, A i ^ q * b i) ^ (1 / q) * (∑' i, b i) ^ (1 / q') := by
    intro s
    have h := ENNReal.inner_le_Lp_mul_Lq s (fun i ↦ A i * b i ^ (1 / q))
      (fun i ↦ b i ^ (1 / q')) hpq
    have e1 : ∀ i, A i * b i ^ (1 / q) * b i ^ (1 / q') = A i * b i := by
      intro i
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
        hpq.one_div_add_one_div, div_one, ENNReal.rpow_one]
    have e2 : ∀ i, (A i * b i ^ (1 / q)) ^ q = A i ^ q * b i := by
      intro i
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
        ENNReal.rpow_one]
    have e3 : ∀ i, (b i ^ (1 / q')) ^ q' = b i := by
      intro i
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq'0.ne', ENNReal.rpow_one]
    simp only [e1, e2, e3] at h
    refine h.trans ?_
    gcongr
    · exact sum_le_tsum s
    · exact sum_le_tsum s
  have h1 : ∑' i, A i * b i ≤ (∑' i, A i ^ q * b i) ^ (1 / q) * (∑' i, b i) ^ (1 / q') := by
    rw [tsum_eq_iSup_sum]
    exact iSup_le hfin
  calc (∑' i, A i * b i) ^ q
      ≤ ((∑' i, A i ^ q * b i) ^ (1 / q) * (∑' i, b i) ^ (1 / q')) ^ q :=
        ENNReal.rpow_le_rpow h1 hq0.le
    _ = (∑' i, b i) ^ (q - 1) * ∑' i, A i ^ q * b i := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq0.ne', ENNReal.rpow_one, mul_comm]
        congr 2
        rw [hq']
        field_simp

/-- **Integrated Hölder** (proofs of `synthesis` and `isSampling_of_forall_le_tsum`): if
`G ≤ K₀ ∑ A_i β_i`, `∑_i β_i ≤ K₁` pointwise and `∫ β_i dν ≤ K₂`, then
`(∫ G^q dν)^{1/q} ≤ K₀ max(K₁, 1) max(K₂, 1) (∑ A_i^q)^{1/q}`. -/
theorem lintegral_tsum_rpow_le {ι : Type*} [Countable ι] {ν : Measure ℂ} {q : ℝ} (hq : 1 ≤ q)
    (A : ι → ℝ≥0∞) (β : ι → ℂ → ℝ≥0∞) (hβ : ∀ i, Measurable (β i)) {K₀ K₁ K₂ : ℝ}
    (hK₀ : 0 ≤ K₀) (hK₁ : ∀ z, ∑' i, β i z ≤ ENNReal.ofReal K₁)
    (hK₂ : ∀ i, ∫⁻ z, β i z ∂ν ≤ ENNReal.ofReal K₂) (G : ℂ → ℝ≥0∞)
    (hG : ∀ z, G z ≤ ENNReal.ofReal K₀ * ∑' i, A i * β i z) :
    (∫⁻ z, G z ^ q ∂ν) ^ (1 / q) ≤
      ENNReal.ofReal (K₀ * max K₁ 1 * max K₂ 1) * (∑' i, A i ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  set k₀ := ENNReal.ofReal K₀
  set k₁ := ENNReal.ofReal (max K₁ 1)
  set k₂ := ENNReal.ofReal (max K₂ 1)
  have hk₁ : ∀ z, ∑' i, β i z ≤ k₁ := fun z ↦
    (hK₁ z).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hk₂ : ∀ i, ∫⁻ z, β i z ∂ν ≤ k₂ := fun i ↦
    (hK₂ i).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hk₁1 : 1 ≤ k₁ := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hk₂1 : 1 ≤ k₂ := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hk₁t : k₁ ≠ ∞ := ENNReal.ofReal_ne_top
  have hpt : ∀ z, G z ^ q ≤ k₀ ^ q * (k₁ ^ (q - 1) * ∑' i, A i ^ q * β i z) := by
    intro z
    calc G z ^ q ≤ (k₀ * ∑' i, A i * β i z) ^ q := ENNReal.rpow_le_rpow (hG z) hq0.le
      _ = k₀ ^ q * (∑' i, A i * β i z) ^ q := ENNReal.mul_rpow_of_nonneg _ _ hq0.le
      _ ≤ k₀ ^ q * ((∑' i, β i z) ^ (q - 1) * ∑' i, A i ^ q * β i z) := by
          gcongr; exact tsum_mul_rpow_le _ _ hq
      _ ≤ k₀ ^ q * (k₁ ^ (q - 1) * ∑' i, A i ^ q * β i z) := by
          gcongr k₀ ^ q * (?_ * _)
          exact ENNReal.rpow_le_rpow (hk₁ z) (by linarith)
  have hint : ∫⁻ z, G z ^ q ∂ν ≤ k₀ ^ q * k₁ ^ (q - 1) * (k₂ * ∑' i, A i ^ q) := by
    calc ∫⁻ z, G z ^ q ∂ν ≤ ∫⁻ z, k₀ ^ q * (k₁ ^ (q - 1) * ∑' i, A i ^ q * β i z) ∂ν :=
          lintegral_mono hpt
      _ = k₀ ^ q * (k₁ ^ (q - 1) * ∑' i, A i ^ q * ∫⁻ z, β i z ∂ν) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top),
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hk₁t),
            lintegral_tsum fun i ↦ ((hβ i).const_mul _).aemeasurable]
          congr 2
          refine tsum_congr fun i ↦ ?_
          rw [lintegral_const_mul _ (hβ i)]
      _ ≤ k₀ ^ q * (k₁ ^ (q - 1) * ∑' i, A i ^ q * k₂) := by
          gcongr with i; exact hk₂ i
      _ = k₀ ^ q * k₁ ^ (q - 1) * (k₂ * ∑' i, A i ^ q) := by
          rw [ENNReal.tsum_mul_right, mul_assoc, mul_comm k₂]
  have hexp : ((q - 1) * (1 / q)) ≤ 1 := by
    rw [mul_one_div, div_le_one hq0]; linarith
  calc (∫⁻ z, G z ^ q ∂ν) ^ (1 / q)
      ≤ (k₀ ^ q * k₁ ^ (q - 1) * (k₂ * ∑' i, A i ^ q)) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = k₀ * k₁ ^ ((q - 1) * (1 / q)) * (k₂ ^ (1 / q) * (∑' i, A i ^ q) ^ (1 / q)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq0.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul]
    _ ≤ k₀ * k₁ * (k₂ * (∑' i, A i ^ q) ^ (1 / q)) := by
        gcongr
        · calc k₁ ^ ((q - 1) * (1 / q)) ≤ k₁ ^ (1 : ℝ) :=
                ENNReal.rpow_le_rpow_of_exponent_le hk₁1 hexp
            _ = k₁ := ENNReal.rpow_one _
        · calc k₂ ^ (1 / q) ≤ k₂ ^ (1 : ℝ) :=
                ENNReal.rpow_le_rpow_of_exponent_le hk₂1 (by rw [div_le_one hq0]; exact hq)
            _ = k₂ := ENNReal.rpow_one _
    _ = ENNReal.ofReal (K₀ * max K₁ 1 * max K₂ 1) * (∑' i, A i ^ q) ^ (1 / q) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hK₀]
        ring

/-! ## Holomorphy of dominated series -/

/-- A series of entire functions that is locally dominated by a summable sequence is entire. -/
theorem differentiable_tsum {ι : Type*} {F : ι → ℂ → ℂ} (hF : ∀ i, Differentiable ℂ (F i))
    (hloc : ∀ z₀ : ℂ, ∃ r > 0, ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ z ∈ ball z₀ r, ‖F i z‖ ≤ u i) :
    Differentiable ℂ fun z ↦ ∑' i, F i z := by
  intro z₀
  obtain ⟨r, hr, u, hu, hle⟩ := hloc z₀
  exact (differentiableOn_tsum_of_summable_norm hu (fun i ↦ (hF i).differentiableOn) isOpen_ball
    hle).differentiableAt (ball_mem_nhds z₀ hr)

/-- Real summability from a finite `ℝ≥0∞` sum. -/
theorem summable_of_tsum_ofReal_ne_top {ι : Type*} {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (h : ∑' i, ENNReal.ofReal (b i) ≠ ∞) : Summable b := by
  have := ENNReal.summable_toReal h
  simpa [ENNReal.toReal_ofReal (hb _)] using this

/-! ## `fockNorm` and `seqNorm` -/

/-- For continuous `f` and `φ` and `0 < p < ∞`:
`‖f‖_{F^p_φ} = (∫ (|f| e^{-φ})^p dσ)^{1/p}`. -/
theorem fockNorm_eq_lintegral_sigma {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {f : ℂ → ℂ}
    (hp0 : p ≠ 0) (hpt : p ≠ ∞) (hf : Continuous f) (hφ : Continuous φ) :
    fockNorm φ μ p f = (∫⁻ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ^ p.toReal
      ∂(sigmaMeasure μ)) ^ (1 / p.toReal) := by
  have hm : Continuous fun z ↦ f z * (Real.exp (-φ z) : ℂ) :=
    hf.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφ.neg))
  rw [fockNorm_of_ne_top hpt, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
    hm.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun z ↦ ?_
  rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- `seqNorm` only depends on the values on `Λ`. -/
theorem seqNorm_congr {φ : ℂ → ℝ} {p : ℝ≥0∞} {Λ : Set ℂ} {v w : ℂ → ℂ}
    (h : ∀ a ∈ Λ, v a = w a) : seqNorm φ p Λ v = seqNorm φ p Λ w := by
  unfold seqNorm
  split_ifs
  · exact iSup_congr fun a ↦ iSup_congr fun ha ↦ by rw [h a ha]
  · congr 1
    exact tsum_congr fun a ↦ by rw [h a a.2]

/-- The `ℓ^p_φ(Λ)` norm of the Kronecker delta at `a ∈ Λ` is `e^{-φ(a)}`. -/
theorem seqNorm_indicator {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0) {Λ : Set ℂ} {a : ℂ}
    (ha : a ∈ Λ) : seqNorm φ p Λ (fun b ↦ if b = a then 1 else 0) =
      ENNReal.ofReal (Real.exp (-φ a)) := by
  unfold seqNorm
  split_ifs with htop
  · refine le_antisymm (iSup₂_le fun b _ ↦ ?_) ?_
    · by_cases hb : b = a
      · subst hb; simp
      · simp [hb]
    · refine le_trans ?_ (le_iSup₂ (f := fun b (_ : b ∈ Λ) ↦
        ENNReal.ofReal (‖(if b = a then (1 : ℂ) else 0)‖ * Real.exp (-φ b))) a ha)
      simp
  · have ht : 0 < p.toReal := ENNReal.toReal_pos hp htop
    rw [tsum_eq_single (⟨a, ha⟩ : Λ)]
    · simp only [↓reduceIte, norm_one, one_mul]
      rw [one_div, ENNReal.rpow_rpow_inv ht.ne']
    · intro b hb
      have : (b : ℂ) ≠ a := fun h ↦ hb (Subtype.ext h)
      simp [this, ENNReal.zero_rpow_of_pos ht]

end Incl

end MMO
