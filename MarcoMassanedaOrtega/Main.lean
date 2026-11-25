/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Local
import MarcoMassanedaOrtega.Transfer
import MarcoMassanedaOrtega.Regularization
import MarcoMassanedaOrtega.SampInt
import MarcoMassanedaOrtega.NoSampInt
import MarcoMassanedaOrtega.Inclusions
import MarcoMassanedaOrtega.Nets
import MarcoMassanedaOrtega.SamplingSufficiency
import MarcoMassanedaOrtega.SamplingNecessity
import MarcoMassanedaOrtega.InterpolationSufficiency
import MarcoMassanedaOrtega.InterpolationNecessity

/-!
# M19 — Main theorems A and B (paper, p. 865)

Blueprint: `blueprint/M19_Main.md`.

The theorems are assembled directly for general doubling weights from §§4–8:
* sampling (Theorem A): Lemma 27(b),(c) (M13), Theorem 36 (M14), Theorem 39 (M16) for `(1+ε)φ`,
  the scaling `D⁻_{cμ} = c⁻¹ D⁻_μ` (M08), and the sampling sufficiency of §5 (M15) with the
  Bessel inequality for separated sequences (M07);
* interpolation (Theorem B): Lemma 27(a) (M13), `interpolation_sufficiency` (M17), and
  `interpolation_necessity` (M18, regular weights), transferred to general doubling weights
  through the regularisation (Theorem 14 and the transfer lemmas of M08).  This is the only place
  where the regular class is needed.
`theoremA`, `theoremA_top` and `theoremB` are verbatim copies of the statements in
`comparator/statements.lean`.

All declarations are proved.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## `seqNorm` and sampling: elementary facts -/

/-- A sequence containing a sampling sequence and satisfying the Bessel (Carleson) inequality is
sampling. -/
theorem IsSampling.of_subset {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ}
    (h : IsSampling φ μ p Λ') (hsub : Λ' ⊆ Λ)
    (hB : ∃ B : ℝ≥0, ∀ f, MemFock φ μ p f → seqNorm φ p Λ f ≤ B * fockNorm φ μ p f) :
    IsSampling φ μ p Λ := by
  obtain ⟨C', hC', hΛ'⟩ := h
  obtain ⟨B, hBf⟩ := hB
  refine ⟨max C' B, hC'.trans_le (le_max_left _ _), fun f hf ↦ ⟨fun _ ↦ ?_, ?_⟩⟩
  · have hC0 : ((max C' B : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
      (ENNReal.coe_pos.2 (hC'.trans_le (le_max_left _ _))).ne'
    rw [ENNReal.inv_mul_le_iff hC0 ENNReal.coe_ne_top]
    calc seqNorm φ p Λ f ≤ B * fockNorm φ μ p f := hBf f hf
      _ ≤ (max C' B : ℝ≥0) * fockNorm φ μ p f := by
        gcongr; exact le_max_right _ _
  · calc fockNorm φ μ p f ≤ C' * seqNorm φ p Λ' f := (hΛ' f hf).2
      _ ≤ (max C' B : ℝ≥0) * seqNorm φ p Λ f := by
        gcongr
        · exact le_max_left _ _
        · exact seqNorm_mono hsub f

/-- For `p = ∞` a sequence containing a sampling sequence is sampling. -/
theorem IsSampling.of_subset_top {φ : ℂ → ℝ} {μ : Measure ℂ} {Λ Λ' : Set ℂ}
    (h : IsSampling φ μ ∞ Λ') (hsub : Λ' ⊆ Λ) : IsSampling φ μ ∞ Λ := by
  obtain ⟨C, hC, hΛ'⟩ := h
  refine ⟨C, hC, fun f hf ↦ ⟨fun h ↦ (h rfl).elim, ?_⟩⟩
  calc fockNorm φ μ ∞ f ≤ C * seqNorm φ ∞ Λ' f := (hΛ' f hf).2
    _ ≤ C * seqNorm φ ∞ Λ f := by gcongr; exact seqNorm_mono hsub f

/-! ## Necessity of the density condition for sampling (strict inequality) -/

/-- The common part of the necessity in Theorem A (§4.3 (⇒), steps 3–6 of the blueprint): a
`ρ`-separated sampling sequence for `F^p_φ` has `D⁻_{Δφ}(Λ) > 1/2π`.  Theorem 36 gives
`Λ ∈ Samp F²_{(1+ε)φ}`, Theorem 39 for `((1+ε)φ, (1+ε)μ)` gives `D⁻_{(1+ε)μ}(Λ) ≥ 1/2π`, and
`D⁻_μ = (1+ε) D⁻_{(1+ε)μ}`. -/
private theorem criticalDensity_lt_lowerDensity_of_isSampling {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ} (hΛ : IsSampling φ μ p Λ)
    (hsep : IsRhoSeparated μ Λ) : criticalDensity < lowerDensity μ Λ := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨ε, hε, h36⟩ := theorem36 φ μ hφ p hp Λ hΛ hsep
  have hε₁ : (0 : ℝ) < 1 + ε := by linarith
  have h39 := theorem39 (hφ.const_mul hε₁) ((isRhoSeparated_smul_iff hμ hε₁ Λ).2 hsep)
    (h36 2 one_le_two)
  rw [lowerDensity_smul hμ hε₁ Λ] at h39
  have hle : ENNReal.ofReal (1 + ε) * criticalDensity ≤ lowerDensity μ Λ :=
    (ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.2 hε₁).ne' ENNReal.ofReal_ne_top).2 h39
  refine lt_of_lt_of_le ?_ hle
  have hπ : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  rw [criticalDensity, ← ENNReal.ofReal_mul hε₁.le, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  nlinarith

/-! ## The main theorems (verbatim from `comparator/statements.lean`) -/

/-- **Theorem A, `p < ∞`** (paper, p. 865).  A sequence `Λ` is sampling for `F^p_φ`,
`1 ≤ p < ∞`, if and only if `Λ` is a finite union of `ρ`-separated sequences and contains a
`ρ`-separated subsequence `Λ'` with `D⁻_{Δφ}(Λ') > 1/2π`. -/
theorem theoremA (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (Λ : Set ℂ) :
    IsSampling φ μ p Λ ↔
      IsFiniteUnionRhoSeparated μ Λ ∧
        ∃ Λ' ⊆ Λ, IsRhoSeparated μ Λ' ∧ criticalDensity < lowerDensity μ Λ' := by
  constructor
  · intro h
    obtain ⟨Λ', hsub, hsep', hΛ'⟩ := lemma27b hφ hp h
    exact ⟨lemma27c hφ hp hp' h, Λ', hsub, hsep',
      criticalDensity_lt_lowerDensity_of_isSampling hφ hp hΛ' hsep'⟩
  · rintro ⟨⟨n, Λs, hΛs, rfl⟩, Λ', hsub, hsep', hΛ'⟩
    choose B hB using fun i ↦ bessel_inequality hφ hp (hΛs i)
    refine (sampling_of_lowerDensity_gt hφ hsep' hΛ' hp).of_subset hsub
      ⟨∑ i, B i, fun f hf ↦ ?_⟩
    calc seqNorm φ p (⋃ i, Λs i) f ≤ ∑ i, seqNorm φ p (Λs i) f := seqNorm_iUnion_le hp Λs f
      _ ≤ ∑ i, (B i : ℝ≥0∞) * fockNorm φ μ p f := Finset.sum_le_sum fun i _ ↦ hB i f hf
      _ = ((∑ i, B i : ℝ≥0) : ℝ≥0∞) * fockNorm φ μ p f := by
        rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]

/-- **Theorem A, `p = ∞`** (paper, p. 865).  A sequence `Λ` is sampling for `F^∞_φ` if and only
if it contains a `ρ`-separated subsequence `Λ'` with `D⁻_{Δφ}(Λ') > 1/2π`. -/
theorem theoremA_top (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (Λ : Set ℂ) :
    IsSampling φ μ ∞ Λ ↔
      ∃ Λ' ⊆ Λ, IsRhoSeparated μ Λ' ∧ criticalDensity < lowerDensity μ Λ' := by
  constructor
  · intro h
    obtain ⟨Λ', hsub, hsep', hΛ'⟩ := lemma27b hφ le_top h
    exact ⟨Λ', hsub, hsep', criticalDensity_lt_lowerDensity_of_isSampling hφ le_top hΛ' hsep'⟩
  · rintro ⟨Λ', hsub, hsep', hΛ'⟩
    exact (sampling_of_lowerDensity_gt hφ hsep' hΛ' le_top).of_subset_top hsub

/-- **Theorem B** (paper, p. 865).  A sequence `Λ` is interpolating for `F^p_φ`, `p ∈ [1, ∞]`,
if and only if `Λ` is `ρ`-separated and `D⁺_{Δφ}(Λ) < 1/2π`. -/
theorem theoremB (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (Λ : Set ℂ) :
    IsInterpolating φ μ p Λ ↔ IsRhoSeparated μ Λ ∧ upperDensity μ Λ < criticalDensity := by
  constructor
  · intro h
    obtain ⟨ψ, w, Cd, K, hreg, hI, -, -, hD⟩ := exists_regularWeight_transfer φ μ hφ
    refine ⟨lemma27a hφ hp h, ?_⟩
    rw [← (hD Λ).1]
    exact interpolation_necessity hreg hp ((hI p Λ).1 h)
  · rintro ⟨hsep, hD⟩
    exact interpolation_sufficiency hφ hsep hD p hp

end MMO
