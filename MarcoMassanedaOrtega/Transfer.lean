import MarcoMassanedaOrtega.Corona

/-!
# M08 (part 2) — Transfer between comparable weights

See `blueprint/M08_Regularization.md`, §4.1.  If `|φ - ψ| ≤ C` and `ρ_μ ≃ ρ_ν`, the spaces
`F^p_φ = F^p_ψ` and `ℓ^p_φ(Λ) = ℓ^p_ψ(Λ)` coincide with equivalent norms, so `Int`, `Samp`,
`ρ`-separation and finite unions of separated sequences are the same for both weights.
The densities need more: they are unchanged by a bounded rescaling of the radius function
(`densityWith_eq_of_comparable`), and by replacing `μ` by a measure `ν` that is asymptotically
equal to `μ` on large discs (`density_eq_of_sandwich`; this uses Lemma 11 of M04, `lemma11`).
The last section restates these facts in the forms requested by M14–M19.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Comparable weights -/

/-- `(φ, μ)` and `(ψ, ν)` are *comparable with constant `C ≥ 1`*: `|φ - ψ| ≤ C` and
`C⁻¹ ρ_μ ≤ ρ_ν ≤ C ρ_μ`. -/
structure IsComparableWeight (φ : ℂ → ℝ) (μ : Measure ℂ) (ψ : ℂ → ℝ) (ν : Measure ℂ)
    (C : ℝ) : Prop where
  one_le : 1 ≤ C
  abs_sub_le : ∀ z, |φ z - ψ z| ≤ C
  massRadius_le : ∀ z, massRadius ν z ≤ C * massRadius μ z
  le_massRadius : ∀ z, massRadius μ z ≤ C * massRadius ν z

namespace IsComparableWeight

variable {φ ψ : ℂ → ℝ} {μ ν : Measure ℂ} {C : ℝ}

theorem symm (h : IsComparableWeight φ μ ψ ν C) : IsComparableWeight ψ ν φ μ C := sorry

/-- `‖f‖_{F^p_ψ} ≤ e^C C² ‖f‖_{F^p_φ}` for `p ≥ 1`. -/
theorem fockNorm_le (h : IsComparableWeight φ μ ψ ν C) {p : ℝ≥0∞} (hp : 1 ≤ p) (f : ℂ → ℂ) :
    fockNorm ψ ν p f ≤ ENNReal.ofReal (Real.exp C * C ^ 2) * fockNorm φ μ p f := sorry

/-- For every `p` (with a `p`-dependent constant). -/
theorem exists_fockNorm_le (h : IsComparableWeight φ μ ψ ν C) (p : ℝ≥0∞) :
    ∃ c : ℝ≥0, ∀ f : ℂ → ℂ, fockNorm ψ ν p f ≤ c * fockNorm φ μ p f := sorry

theorem memFock_iff (h : IsComparableWeight φ μ ψ ν C) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    MemFock ψ ν p f ↔ MemFock φ μ p f := sorry

theorem seqNorm_le (h : IsComparableWeight φ μ ψ ν C) (p : ℝ≥0∞) (Λ : Set ℂ) (v : ℂ → ℂ) :
    seqNorm ψ p Λ v ≤ ENNReal.ofReal (Real.exp C) * seqNorm φ p Λ v := sorry

theorem isSampling_iff (h : IsComparableWeight φ μ ψ ν C) (p : ℝ≥0∞) (Λ : Set ℂ) :
    IsSampling ψ ν p Λ ↔ IsSampling φ μ p Λ := sorry

theorem isInterpolating_iff (h : IsComparableWeight φ μ ψ ν C) (p : ℝ≥0∞) (Λ : Set ℂ) :
    IsInterpolating ψ ν p Λ ↔ IsInterpolating φ μ p Λ := sorry

end IsComparableWeight

/-! ## Separation only depends on `ρ` up to constants -/

theorem isRhoSeparatedWith_of_massRadius_le {μ ν : Measure ℂ} {C δ : ℝ} (hC : 0 < C)
    (h : ∀ z, massRadius ν z ≤ C * massRadius μ z) {Λ : Set ℂ} (hΛ : IsRhoSeparatedWith μ δ Λ) :
    IsRhoSeparatedWith ν (δ / C) Λ := sorry

theorem isRhoSeparated_iff_of_massRadius_le {μ ν : Measure ℂ} {C : ℝ}
    (h₁ : ∀ z, massRadius ν z ≤ C * massRadius μ z) (h₂ : ∀ z, massRadius μ z ≤ C * massRadius ν z)
    (Λ : Set ℂ) : IsRhoSeparated ν Λ ↔ IsRhoSeparated μ Λ := sorry

theorem isFiniteUnionRhoSeparated_iff_of_massRadius_le {μ ν : Measure ℂ} {C : ℝ}
    (h₁ : ∀ z, massRadius ν z ≤ C * massRadius μ z) (h₂ : ∀ z, massRadius μ z ≤ C * massRadius ν z)
    (Λ : Set ℂ) : IsFiniteUnionRhoSeparated ν Λ ↔ IsFiniteUnionRhoSeparated μ Λ := sorry

/-! ## Comparable measures -/

/-- Comparable measures `a μ ≤ ν ≤ b μ` (with `μ` doubling) have comparable mass radii, with a
constant depending only on `Cd, a, b`. -/
theorem massRadius_comparison_of_comparable_measure (Cd : ℝ≥0) (a b : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ μ ν : Measure ℂ, IsDoublingMeasure μ Cd →
      ENNReal.ofReal a • μ ≤ ν → ν ≤ ENNReal.ofReal b • μ →
        ∀ z, massRadius ν z ≤ C * massRadius μ z ∧ massRadius μ z ≤ C * massRadius ν z := sorry

/-- A measure comparable to a doubling measure is doubling. -/
theorem isDoublingWith_of_comparable_measure {μ ν : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingWith μ Cd) {a b : ℝ} (ha : 0 < a) (h₁ : ENNReal.ofReal a • μ ≤ ν) (h₂ : ν ≤ ENNReal.ofReal b • μ) :
    IsDoublingWith ν (Cd * Real.toNNReal (b / a)) := sorry

/-! ## Densities with respect to a general radius function -/

/-- The density quotient with respect to the measure `μ` and an arbitrary radius function `ρ`:
`#(Λ ∩ D̄(z, rρ(z))) / μ(D(z, rρ(z)))`. -/
def densityQuotWith (μ : Measure ℂ) (ρ : ℂ → ℝ) (Λ : Set ℂ) (r : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ((Λ ∩ closedBall z (r * ρ z)).encard : ℝ≥0∞) / μ (ball z (r * ρ z))

/-- `limsup_{r → ∞} sup_z` of `densityQuotWith`. -/
def upperDensityWith (μ : Measure ℂ) (ρ : ℂ → ℝ) (Λ : Set ℂ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ⨆ z : ℂ, densityQuotWith μ ρ Λ r z) atTop

/-- `liminf_{r → ∞} inf_z` of `densityQuotWith`. -/
def lowerDensityWith (μ : Measure ℂ) (ρ : ℂ → ℝ) (Λ : Set ℂ) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ⨅ z : ℂ, densityQuotWith μ ρ Λ r z) atTop

theorem upperDensity_eq_upperDensityWith (μ : Measure ℂ) (Λ : Set ℂ) :
    upperDensity μ Λ = upperDensityWith μ (massRadius μ) Λ := sorry

theorem lowerDensity_eq_lowerDensityWith (μ : Measure ℂ) (Λ : Set ℂ) :
    lowerDensity μ Λ = lowerDensityWith μ (massRadius μ) Λ := sorry

/-- **Bounded rescaling of the radius does not change the densities**: if
`C⁻¹ ρ ≤ ρ' ≤ C ρ` with `ρ > 0`, then `limsup_r sup_z` and `liminf_r inf_z` of the density
quotients for `ρ` and `ρ'` coincide (the measure `μ` in the denominator is the same). -/
theorem densityWith_eq_of_comparable {μ : Measure ℂ} {ρ ρ' : ℂ → ℝ} {C : ℝ} (hC : 0 < C)
    (hρ : ∀ z, 0 < ρ z) (h₁ : ∀ z, ρ' z ≤ C * ρ z) (h₂ : ∀ z, ρ z ≤ C * ρ' z) (Λ : Set ℂ) :
    upperDensityWith μ ρ' Λ = upperDensityWith μ ρ Λ ∧
      lowerDensityWith μ ρ' Λ = lowerDensityWith μ ρ Λ := sorry

/-- **Asymptotically equal measures have the same densities** (with the radius `ρ_μ`): if
`μ(D^{s-ε(s)}_μ(z)) ≤ ν(D^s_μ(z)) ≤ μ(D^{s+ε(s)}_μ(z))` with `ε(s) = o(s)`, then the densities
of `Λ` computed with `ν` and the radius `ρ_μ` equal those of `μ` (Lemma 11 of M04). -/
theorem densityWith_eq_of_sandwich {μ ν : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {ε : ℝ → ℝ} (hε : Tendsto (fun s ↦ ε s / s) atTop (𝓝 0))
    (hsand : ∀ (z : ℂ) (s : ℝ), 0 < s →
      μ (rhoBall μ z (s - ε s)) ≤ ν (rhoBall μ z s) ∧ ν (rhoBall μ z s) ≤ μ (rhoBall μ z (s + ε s)))
    (Λ : Set ℂ) :
    upperDensityWith ν (massRadius μ) Λ = upperDensity μ Λ ∧
      lowerDensityWith ν (massRadius μ) Λ = lowerDensity μ Λ := sorry

/-- **Densities of comparable doubling measures** (Remark 5 in general form): if `ρ_ν ≃ ρ_μ` and
`ν` is asymptotically equal to `μ` on large discs, then `D^±_ν(Λ) = D^±_μ(Λ)` for every `Λ`. -/
theorem density_eq_of_sandwich {μ ν : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {C : ℝ} (h₁ : ∀ z, massRadius ν z ≤ C * massRadius μ z)
    (h₂ : ∀ z, massRadius μ z ≤ C * massRadius ν z)
    {ε : ℝ → ℝ} (hε : Tendsto (fun s ↦ ε s / s) atTop (𝓝 0))
    (hsand : ∀ (z : ℂ) (s : ℝ), 0 < s →
      μ (rhoBall μ z (s - ε s)) ≤ ν (rhoBall μ z s) ∧ ν (rhoBall μ z s) ≤ μ (rhoBall μ z (s + ε s)))
    (Λ : Set ℂ) :
    upperDensity ν Λ = upperDensity μ Λ ∧ lowerDensity ν Λ = lowerDensity μ Λ := sorry

/-- **Densities for a multiple of the measure** (used in M19 for the weights `(1 ± ε) φ`):
`D^±_{cμ}(Λ) = c⁻¹ D^±_μ(Λ)`, although `ρ_{cμ} ≠ ρ_μ`. -/
theorem density_smul {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {c : ℝ}
    (hc : 0 < c) (Λ : Set ℂ) :
    upperDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * upperDensity μ Λ ∧
      lowerDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * lowerDensity μ Λ := sorry

/-! ## Corollaries in the forms used downstream (M14–M19) -/

/-- `D⁺_{cμ}(Λ) = c⁻¹ D⁺_μ(Λ)` (first half of `density_smul`). -/
theorem upperDensity_smul {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {c : ℝ}
    (hc : 0 < c) (Λ : Set ℂ) :
    upperDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * upperDensity μ Λ := sorry

/-- `D⁻_{cμ}(Λ) = c⁻¹ D⁻_μ(Λ)` (second half of `density_smul`). -/
theorem lowerDensity_smul {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {c : ℝ}
    (hc : 0 < c) (Λ : Set ℂ) :
    lowerDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * lowerDensity μ Λ := sorry

/-- Separation does not depend on a scaling of the measure (`ρ_{cμ} ≃ ρ_μ`). -/
theorem isRhoSeparated_smul_iff {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {c : ℝ} (hc : 0 < c) (Λ : Set ℂ) :
    IsRhoSeparated (ENNReal.ofReal c • μ) Λ ↔ IsRhoSeparated μ Λ := sorry

/-- Separation for comparable radius functions `C⁻¹ ρ₁ ≤ ρ₂ ≤ C ρ₁` (`C > 0` is necessary: for
`C = 0` the hypothesis only says `ρ₂ ≡ 0`). -/
theorem isRhoSeparated_iff_of_comparable {μ₁ μ₂ : Measure ℂ} {C : ℝ}
    (hρ : ∀ z, C⁻¹ * massRadius μ₁ z ≤ massRadius μ₂ z ∧ massRadius μ₂ z ≤ C * massRadius μ₁ z)
    (hC : 0 < C) (Λ : Set ℂ) : IsRhoSeparated μ₁ Λ ↔ IsRhoSeparated μ₂ Λ := sorry

/-- Sampling for comparable weights `|φ₁ - φ₂| ≤ C`, `C⁻¹ ρ₁ ≤ ρ₂ ≤ C ρ₁` (no doubling needed;
`C > 0` excludes the degenerate `ρ₂ ≡ 0`). -/
theorem isSampling_iff_of_comparable {φ₁ φ₂ : ℂ → ℝ} {μ₁ μ₂ : Measure ℂ} {C : ℝ} (hC : 0 < C)
    (hφ : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (hρ : ∀ z, C⁻¹ * massRadius μ₁ z ≤ massRadius μ₂ z ∧ massRadius μ₂ z ≤ C * massRadius μ₁ z)
    (p : ℝ≥0∞) (Λ : Set ℂ) : IsSampling φ₁ μ₁ p Λ ↔ IsSampling φ₂ μ₂ p Λ := sorry

/-- Interpolation for comparable weights (as `isSampling_iff_of_comparable`). -/
theorem isInterpolating_iff_of_comparable {φ₁ φ₂ : ℂ → ℝ} {μ₁ μ₂ : Measure ℂ} {C : ℝ}
    (hC : 0 < C) (hφ : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (hρ : ∀ z, C⁻¹ * massRadius μ₁ z ≤ massRadius μ₂ z ∧ massRadius μ₂ z ≤ C * massRadius μ₁ z)
    (p : ℝ≥0∞) (Λ : Set ℂ) : IsInterpolating φ₁ μ₁ p Λ ↔ IsInterpolating φ₂ μ₂ p Λ := sorry

end MMO
