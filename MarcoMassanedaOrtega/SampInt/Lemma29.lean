/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.SampInt.Limits

/-!
# M13, the common core of Lemma 29 and Corollary 30

Blueprint: `blueprint/M13_SampInt.md`, §4.14.

If `Λ` is not sampling for `F^∞_{(1+ε_n)φ}` with constant `n + 1`, normalised witnesses `F_n`
peaking at `z_n` are translated with the scale of `φ` (not of `(1+ε_n)φ`, NOTEBOOK S-15) and
multiplied by `e^{-(1+ε_n)H_n}`; a subsequence converges to a nonzero bounded function of the
limit space vanishing on the limit set.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

namespace SampIntAux

/-- Normalised witnesses of the failure of the sampling inequality for `p = ∞`. -/
theorem exists_normalized_of_not_isSamplingWith {ψ : ℂ → ℝ} {ν : Measure ℂ} {Λ : Set ℂ}
    {n : ℕ} (h : ¬ IsSamplingWith ψ ν ∞ Λ ((n : ℝ≥0) + 1)) :
    ∃ (F : ℂ → ℂ) (z : ℂ), Differentiable ℂ F ∧ ‖F z‖ * Real.exp (-ψ z) = 1 ∧
      (∀ ζ, ‖F ζ‖ * Real.exp (-ψ ζ) ≤ 2) ∧
      ∀ a ∈ Λ, ‖F a‖ * Real.exp (-ψ a) ≤ 2 / ((n : ℝ) + 1) := by
  simp only [IsSamplingWith, not_forall] at h
  obtain ⟨f, hf, hnot⟩ := h
  have hlt : (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) * seqNorm ψ ∞ Λ f < fockNorm ψ ν ∞ f :=
    not_le.1 fun hle ↦ hnot ⟨fun h ↦ absurd rfl h, hle⟩
  set N := fockNorm ψ ν ∞ f with hN
  have hNtop : N ≠ ∞ := hf.2.ne
  have hN0 : N ≠ 0 := (lt_of_le_of_lt bot_le hlt).ne'
  set Nr := N.toReal
  have hNNr : N = ENNReal.ofReal Nr := (ENNReal.ofReal_toReal hNtop).symm
  have hNr0 : 0 < Nr := ENNReal.toReal_pos hN0 hNtop
  have hhalf : N / 2 < N := ENNReal.half_lt_self hN0 hNtop
  rw [hN, fockNorm_top, lt_iSup_iff] at hhalf
  obtain ⟨z, hz⟩ := hhalf
  rw [← fockNorm_top, ← hN, hNNr, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_div_of_pos two_pos] at hz
  set c := ‖f z‖ * Real.exp (-ψ z) with hc
  have hc2 : Nr / 2 < c := by
    by_contra hcon
    exact absurd hz (not_lt.2 (ENNReal.ofReal_le_ofReal (not_lt.1 hcon)))
  have hc0 : 0 < c := by linarith
  have hle : ∀ ζ, ‖f ζ‖ * Real.exp (-ψ ζ) ≤ Nr := fun ζ ↦ by
    have h1 : ENNReal.ofReal (‖f ζ‖ * Real.exp (-ψ ζ)) ≤ N := by
      rw [hN, fockNorm_top]
      exact le_iSup (fun ζ ↦ ENNReal.ofReal (‖f ζ‖ * Real.exp (-ψ ζ))) ζ
    rwa [hNNr, ENNReal.ofReal_le_ofReal_iff hNr0.le] at h1
  have hΛ : ∀ a ∈ Λ, ((n : ℝ) + 1) * (‖f a‖ * Real.exp (-ψ a)) < Nr := fun a ha ↦ by
    have h1 : ENNReal.ofReal (‖f a‖ * Real.exp (-ψ a)) ≤ seqNorm ψ ∞ Λ f := by
      simp only [seqNorm, ↓reduceIte]
      exact le_iSup₂ (f := fun a (_ : a ∈ Λ) ↦ ENNReal.ofReal (‖f a‖ * Real.exp (-ψ a))) a ha
    have h2 : ENNReal.ofReal (((n : ℝ) + 1) * (‖f a‖ * Real.exp (-ψ a))) < ENNReal.ofReal Nr := by
      rw [ENNReal.ofReal_mul (by positivity), ← hNNr]
      refine lt_of_le_of_lt ?_ hlt
      gcongr
      · rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
        push_cast
        rfl
    exact (ENNReal.ofReal_lt_ofReal_iff hNr0).1 h2
  have hnorm : ∀ ζ, ‖(c⁻¹ : ℂ) * f ζ‖ * Real.exp (-ψ ζ) = c⁻¹ * (‖f ζ‖ * Real.exp (-ψ ζ)) :=
    fun ζ ↦ by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc0.le, mul_assoc]
  refine ⟨fun ζ ↦ (c⁻¹ : ℂ) * f ζ, z, (differentiable_const _).mul hf.1, ?_, fun ζ ↦ ?_,
    fun a ha ↦ ?_⟩
  · rw [hnorm, ← hc, inv_mul_cancel₀ hc0.ne']
  · rw [hnorm, inv_mul_le_iff₀ hc0]
    linarith [hle ζ]
  · rw [hnorm, inv_mul_le_iff₀ hc0, mul_div_assoc', le_div_iff₀ (by positivity)]
    have := hΛ a ha
    nlinarith

/-- The common core of Lemma 29 and Corollary 30 (statement of
`MMO.exists_isWeakLimit_not_isUniquenessSet`). -/
theorem exists_isWeakLimit_not_isUniquenessSet_aux {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) {Λ : Set ℂ} (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hns : ∀ n : ℕ, ¬ IsSamplingWith (fun z ↦ (1 + ε n) * φ z)
      (ENNReal.ofReal (1 + ε n) • densityMeasure w) ∞ Λ ((n : ℝ≥0) + 1)) :
    ∃ (φ' w' : ℂ → ℝ) (Λ' : Set ℂ), IsWeakLimit φ w Λ φ' w' Λ' ∧
      ¬ ∀ f : ℂ → ℂ, MemFock φ' (densityMeasure w') ∞ f → (∀ a ∈ Λ', f a = 0) → f = 0 := by
  choose F z hFd hFz hF2 hFΛ using fun n ↦ exists_normalized_of_not_isSamplingWith (hns n)
  set ρ := massRadius (densityMeasure w)
  obtain ⟨ns₁, H, φ', w', hns₁, hH, hreg', hφconv, hwconv, -⟩ := lemma24 hφ z
  set τ : ℕ → ℂ → ℂ := fun k ↦ tau (z (ns₁ k)) (ρ (z (ns₁ k))) with hτ
  set a : ℕ → ℝ := fun k ↦ 1 + ε (ns₁ k) with ha
  set g : ℕ → ℂ → ℂ := fun k ζ ↦ F (ns₁ k) (τ k ζ) * cexp (-((a k : ℂ) * H k ζ)) with hg
  set ψ : ℕ → ℂ → ℝ := fun k ζ ↦
    a k * (φ (tau (z (ns₁ k)) (ρ (z (ns₁ k))) ζ) - (H k ζ).re) with hψ
  have hident : ∀ k ζ, ‖g k ζ‖ * Real.exp (-ψ k ζ) =
      ‖F (ns₁ k) (τ k ζ)‖ * Real.exp (-((1 + ε (ns₁ k)) * φ (τ k ζ))) := by
    intro k ζ
    simp only [hg, hψ, hτ, ha, norm_mul, Complex.norm_exp]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    simp only [neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    ring
  have hφ'c : Continuous φ' := continuous_of_isDoublingWeight hreg'.doublingWeight
  have hgd : ∀ k, Differentiable ℂ (g k) := fun k ↦ by
    have hτd : Differentiable ℂ (τ k) := by
      change Differentiable ℂ fun ζ ↦ z (ns₁ k) + (ρ (z (ns₁ k)) : ℂ) * ζ
      fun_prop
    exact ((hFd (ns₁ k)).comp hτd).mul
      (((differentiable_const _).mul (hH k)).neg.cexp)
  have ha1 : Tendsto a atTop (𝓝 1) := by
    have := (hε.comp hns₁.tendsto_atTop).const_add 1
    simpa using this
  have hψconv : TendstoLocallyUniformly ψ φ' atTop := tlu_mul_of_tendsto_one hφconv hφ'c ha1
  obtain ⟨ns₂, Λ', hns₂, -, hΛ'⟩ := exists_subseq_tendstoCompactwise (fun k ↦ τ k ⁻¹' Λ)
  obtain ⟨ns₃, G, hns₃, hG, hGconv, hGb⟩ := exists_subseq_tendsto_of_norm_mul_exp_le hφ'c
    (tlu_reindex hψconv hns₂.tendsto_atTop) (f := g ∘ ns₂) (fun j ↦ hgd (ns₂ j))
    (C := 2) fun j ζ ↦ by
      change ‖g (ns₂ j) ζ‖ * Real.exp (-ψ (ns₂ j) ζ) ≤ 2
      rw [hident]; exact hF2 _ _
  have hm : Tendsto (ns₂ ∘ ns₃) atTop atTop := (hns₂.comp hns₃).tendsto_atTop
  refine ⟨φ', w', Λ', ⟨fun j ↦ z (ns₁ (ns₂ (ns₃ j))), fun j ↦ H (ns₂ (ns₃ j)),
    fun j ↦ hH _, ⟨hΛ'.comp hns₃.tendsto_atTop, tlu_reindex hφconv hm,
      ?_⟩⟩, fun hU ↦ ?_⟩
  · have := hwconv
    intro u hu x
    obtain ⟨t, ht, h'⟩ := this u hu x
    exact ⟨t, ht, hm.eventually h'⟩
  -- the limit function
  have hψ' : TendstoLocallyUniformly (fun j ↦ ψ (ns₂ (ns₃ j))) φ' atTop :=
    tlu_reindex hψconv hm
  have hlimval : ∀ (b : ℕ → ℂ) (ζ : ℂ), Tendsto b atTop (𝓝 ζ) →
      Tendsto (fun j ↦ ‖g (ns₂ (ns₃ j)) (b j)‖ * Real.exp (-ψ (ns₂ (ns₃ j)) (b j))) atTop
        (𝓝 (‖G ζ‖ * Real.exp (-φ' ζ))) := fun b ζ hb ↦
    ((hGconv.tendsto_comp hG.continuous.continuousAt hb).norm).mul
      ((Real.continuous_exp.tendsto _).comp
        ((hψ'.tendsto_comp hφ'c.continuousAt hb).neg))
  have hmem : MemFock φ' (densityMeasure w') ∞ G := by
    refine ⟨hG, ?_⟩
    rw [fockNorm_top]
    exact lt_of_le_of_lt (iSup_le fun ζ ↦ ENNReal.ofReal_le_ofReal (hGb ζ))
      ENNReal.ofReal_lt_top
  have hG0 : ‖G 0‖ * Real.exp (-φ' 0) = 1 := by
    have h1 := hlimval (fun _ ↦ 0) 0 tendsto_const_nhds
    have h2 : ∀ j, ‖g (ns₂ (ns₃ j)) 0‖ * Real.exp (-ψ (ns₂ (ns₃ j)) 0) = 1 := fun j ↦ by
      rw [hident]
      simp only [hτ, tau_zero]
      exact hFz _
    simp only [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hvan : ∀ z' ∈ Λ', G z' = 0 := by
    intro z' hz'
    obtain ⟨b, hb, hbmem⟩ := (hΛ'.comp hns₃.tendsto_atTop).exists_tendsto hz'
    have hbound : Tendsto (fun j ↦ 2 / ((ns₁ (ns₂ (ns₃ j)) : ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        ((hns₁.comp (hns₂.comp hns₃)).tendsto_atTop)
      have h2 := this.const_mul 2
      rw [mul_zero] at h2
      refine h2.congr fun j ↦ ?_
      simp only [Function.comp_apply]
      ring
    have hto0 : Tendsto (fun j ↦ ‖g (ns₂ (ns₃ j)) (b j)‖ * Real.exp (-ψ (ns₂ (ns₃ j)) (b j)))
        atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun j ↦ by positivity) ?_ hbound
      filter_upwards [hbmem] with j hj
      rw [hident]
      exact hFΛ _ _ hj
    have h0 := tendsto_nhds_unique (hlimval b z' hb) hto0
    have : ‖G z'‖ = 0 := by
      have hexp := Real.exp_pos (-φ' z')
      nlinarith [norm_nonneg (G z')]
    exact norm_eq_zero.1 this
  have hG' := hU G hmem hvan
  rw [hG'] at hG0
  simp at hG0

end SampIntAux

end MMO
