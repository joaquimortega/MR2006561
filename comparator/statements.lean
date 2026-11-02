/-- **Theorem A, `p < ∞`** (paper, p. 865).  A sequence `Λ` is sampling for `F^p_φ`,
`1 ≤ p < ∞`, if and only if `Λ` is a finite union of `ρ`-separated sequences and contains a
`ρ`-separated subsequence `Λ'` with `D⁻_{Δφ}(Λ') > 1/2π`. -/
theorem theoremA (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (Λ : Set ℂ) :
    IsSampling φ μ p Λ ↔
      IsFiniteUnionRhoSeparated μ Λ ∧
        ∃ Λ' ⊆ Λ, IsRhoSeparated μ Λ' ∧ criticalDensity < lowerDensity μ Λ' := sorry

/-- **Theorem A, `p = ∞`** (paper, p. 865).  A sequence `Λ` is sampling for `F^∞_φ` if and only
if it contains a `ρ`-separated subsequence `Λ'` with `D⁻_{Δφ}(Λ') > 1/2π`. -/
theorem theoremA_top (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (Λ : Set ℂ) :
    IsSampling φ μ ∞ Λ ↔
      ∃ Λ' ⊆ Λ, IsRhoSeparated μ Λ' ∧ criticalDensity < lowerDensity μ Λ' := sorry

/-- **Theorem B** (paper, p. 865).  A sequence `Λ` is interpolating for `F^p_φ`, `p ∈ [1, ∞]`,
if and only if `Λ` is `ρ`-separated and `D⁺_{Δφ}(Λ) < 1/2π`. -/
theorem theoremB (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (Λ : Set ℂ) :
    IsInterpolating φ μ p Λ ↔ IsRhoSeparated μ Λ ∧ upperDensity μ Λ < criticalDensity := sorry

/-- **Theorem C** (paper, pp. 867 and 885).  There is a solution `u` of `∂̄u = f` with
`‖u e^{-φ}‖_{L^p(ℂ)} ≲ ‖f e^{-φ} ρ‖_{L^p(ℂ)}` for every `1 ≤ p ≤ ∞`.  The solution is given by a
linear operator, so one `u` works for all `p` at once. -/
theorem theoremC (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
      (∃ p : ℝ≥0∞, 1 ≤ p ∧
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume < ∞) →
      ∃ u : ℂ → ℂ, IsWeakDbarSol univ u f ∧ ∀ p : ℝ≥0∞, 1 ≤ p →
        eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℝ)) p volume ≤
          C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume := sorry

/-- **Theorem C, uniform form**: the constant depends only on the doubling constant of `Δφ`.
(This is what the proof gives and what §4 uses, for the translated weights `φ_x`.) -/
theorem theoremC_uniform (Cd : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
      (∃ p : ℝ≥0∞, 1 ≤ p ∧
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume < ∞) →
      ∃ u : ℂ → ℂ, IsWeakDbarSol univ u f ∧ ∀ p : ℝ≥0∞, 1 ≤ p →
        eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℝ)) p volume ≤
          C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume := sorry

/-- **Theorem 31** (paper, p. 894).  There is no sequence that is both sampling and
interpolating for `F^p_φ`, `p ∈ [1, ∞]`. -/
theorem theorem31 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (Λ : Set ℂ) :
    ¬ (IsSampling φ μ p Λ ∧ IsInterpolating φ μ p Λ) := sorry

/-- **Theorem 14 and Remark 5** (paper, p. 876): regularisation of the weight.  There is a
subharmonic `ψ` with `|ψ - φ| ≤ C` whose Laplacian `ν = w dm` is doubling, with a smooth density
`w ≃ ρ_ψ⁻² ≃ ρ_φ⁻²` and `|∇w| ≲ ρ_φ⁻³`; moreover `D^±_{Δψ}(Λ) = D^±_{Δφ}(Λ)` for every `Λ`.
(The paper also states `ψ ∈ C^∞`; we prove the smoothness of `Δψ`, which is what is used —
see NOTEBOOK.) -/
theorem theorem14 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) :
    ∃ (ψ w : ℂ → ℝ) (ν : Measure ℂ) (C : ℝ), 0 < C ∧
      ν = volume.withDensity (fun z ↦ ENNReal.ofReal (w z)) ∧ IsDoublingWeight ψ ν ∧
      ContDiff ℝ (⊤ : ℕ∞) w ∧ (∀ z, |ψ z - φ z| ≤ C) ∧
      (∀ z, C⁻¹ * massRadius μ z ≤ massRadius ν z ∧ massRadius ν z ≤ C * massRadius μ z) ∧
      (∀ z, C⁻¹ / massRadius ν z ^ 2 ≤ w z ∧ w z ≤ C / massRadius ν z ^ 2) ∧
      (∀ z, ‖fderiv ℝ w z‖ ≤ C / massRadius μ z ^ 3) ∧
      ∀ Λ : Set ℂ, upperDensity ν Λ = upperDensity μ Λ ∧ lowerDensity ν Λ = lowerDensity μ Λ :=
  sorry

/-- **Theorem 17** (paper, p. 880): the multiplier.  There is an entire `g`, vanishing at a
prescribed `z₀`, whose zero set `Z` is `ρ`-separated and `ρ`-dense (every `z` is within
`R ρ(z)` of `Z`; equivalently `sup_z d_φ(z, Z) < ∞`), with `|g(z)| ≃ e^{φ(z)} d(z, Z)/ρ(z)`
(equivalently `≃ e^{φ(z)} d_φ(z, Z)`, by Lemma 4(a)). -/
theorem theorem17 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (z₀ : ℂ) :
    ∃ (g : ℂ → ℂ) (R C : ℝ), Differentiable ℂ g ∧ g z₀ = 0 ∧ 0 < C ∧
      IsRhoSeparated μ {w | g w = 0} ∧
      (∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z) ∧
      ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖ ∧
        ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) := sorry

/-- **Theorem 18** (paper, p. 882): peak functions.  Given `ε > 0` and `m ∈ ℕ` there is `C` such
that for every `η` there is an entire `P_η` with `P_η(η) = 1` and
`|P_η(z)| ≤ C e^{ε(φ(z) - φ(η))} / (1 + (|z - η|/ρ(η))^m)`.  (The paper writes `d_φ(z, η)^m`;
by Lemma 4 the two forms are equivalent for statements quantified over all `m`.) -/
theorem theorem18 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (ε : ℝ) (hε : 0 < ε)
    (m : ℕ) :
    ∃ C : ℝ, ∀ η : ℂ, ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P η = 1 ∧
      ∀ z, ‖P z‖ ≤ C * Real.exp (ε * (φ z - φ η)) / (1 + (dist z η / massRadius μ η) ^ m) :=
  sorry

/-- **Lemma 21 and Remark 6** (paper, p. 886): for every `p ∈ [1, ∞]`,
`sup {|f(z)| : ‖f‖_{F^p_φ} ≤ 1} ≃ e^{φ(z)}`.  (For `p = 2` the left side is `√K_φ(z,z)`, so this
is Lemma 21, `K_φ(z,z) ≃ e^{2φ(z)}`.) -/
theorem remark6 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
      (∀ f : ℂ → ℂ, MemFock φ μ p f →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C * fockNorm φ μ p f) ∧
      ∃ f : ℂ → ℂ, MemFock φ μ p f ∧ fockNorm φ μ p f ≤ 1 ∧ C⁻¹ * Real.exp (φ z) ≤ ‖f z‖ :=
  sorry

/-- **Theorem 35** (paper, p. 898): `Int F^p_φ ⊆ Int F^{p'}_{(1+ε)φ}` for all `ε > 0` and
`1 ≤ p, p' ≤ ∞`.  The weight `(1+ε)φ` has Laplacian `(1+ε)μ`. -/
theorem theorem35 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (ε : ℝ) (hε : 0 < ε)
    (p p' : ℝ≥0∞) (hp : 1 ≤ p) (hp' : 1 ≤ p') (Λ : Set ℂ) (hΛ : IsInterpolating φ μ p Λ) :
    IsInterpolating (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p' Λ := sorry

/-- **Theorem 36** (paper, p. 899): if `Λ ∈ Samp F^p_φ` is `ρ`-separated, there is `ε > 0` such
that `Λ ∈ Samp F^{p'}_{(1+ε)φ}` for all `p' ∈ [1, ∞]`. -/
theorem theorem36 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (Λ : Set ℂ) (hΛ : IsSampling φ μ p Λ) (hsep : IsRhoSeparated μ Λ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p' : ℝ≥0∞, 1 ≤ p' →
      IsSampling (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p' Λ := sorry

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
