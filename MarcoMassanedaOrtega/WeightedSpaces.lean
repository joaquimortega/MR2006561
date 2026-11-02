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

/-- **Lemma 16** (p. 879): for every `ε > 0` there is a smooth `ρ' ≃ ρ_μ` with
`|Δ log ρ'| ≤ ε/ρ_μ²`; the comparison constant depends only on `Cd` and `ε`. -/
theorem lemma16 (Cd : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∃ ρ' : ℂ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ρ' ∧ (∀ z, 0 < ρ' z) ∧
      (∀ z, ρ' z ≤ C * massRadius μ z ∧ massRadius μ z ≤ C * ρ' z) ∧
      ∀ z, |Laplacian.laplacian (fun ζ ↦ Real.log (ρ' ζ)) z| ≤ ε / massRadius μ z ^ 2 := sorry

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
      ∀ z, (1 - ε) * w z ≤ w' z ∧ w' z ≤ (1 + ε) * w z := sorry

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
