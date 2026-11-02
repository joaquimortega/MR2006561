import MarcoMassanedaOrtega.Transfer
import MarcoMassanedaOrtega.Bridge

/-!
# M08 (part 1) — Regularisation of the weight: Theorem 14 and Remark 5 (paper, pp. 876–879)

See `blueprint/M08_Regularization.md`.

**Construction (simplification of the paper's proof, NOTEBOOK).**  Instead of discretising `μ`
(Lemma 15) and smoothing the point masses, we smooth `μ` itself at the scale of `ρ`:
`ν = ∫ k_{s(ζ)}(· - ζ) dμ(ζ)`, where `k_s = OC.bumpKernel s` is a smooth radial probability
density supported in `D(0, s)` and `s(ζ) ∈ (ρ(ζ)/4, ρ(ζ)/2]` is a *dyadic* value
(`smoothingRadius`).  The potential of `k_s - δ₀` is compactly supported (`OC.bumpPot`), so
`ψ = φ + V` with `V(z) = ∫ G_{s(ζ)}(z - ζ) dμ(ζ)` (`OC.localPot`) satisfies `Δψ = ν`, and
`0 ≤ V ≤ C` by Lemma 5(a).  No moment cancellation, no partition and no far field are needed.
Since `s` takes locally finitely many values, the density of `ν` is locally a finite sum of
convolutions of finite measures with smooth compactly supported kernels, hence `C^∞`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-- The smoothing radius `s(ζ) = 2^{⌊log₂ ρ(ζ)⌋ - 1} ∈ (ρ(ζ)/4, ρ(ζ)/2]`.  It is dyadic, so it
takes only finitely many values on each bounded set. -/
def smoothingRadius (μ : Measure ℂ) (ζ : ℂ) : ℝ :=
  (2 : ℝ) ^ (⌊Real.logb 2 (massRadius μ ζ)⌋ - 1)

/-- The density `w(x) = ∫ k_{s(ζ)}(x - ζ) dμ(ζ)` of the regularised Laplacian. -/
def smoothedDens (μ : Measure ℂ) (x : ℂ) : ℝ :=
  (OC.smoothedDensity μ (smoothingRadius μ) x).toReal

/-- The correction `V(z) = ∫ G_{s(ζ)}(z - ζ) dμ(ζ)`, with `ΔV = w dm - μ` and `0 ≤ V ≤ C`. -/
def smoothingPot (μ : Measure ℂ) (z : ℂ) : ℝ :=
  OC.localPot μ (smoothingRadius μ) z

variable {μ : Measure ℂ} {Cd : ℝ≥0}

theorem smoothingRadius_bounds (hμ : IsDoublingMeasure μ Cd) (ζ : ℂ) :
    massRadius μ ζ / 4 < smoothingRadius μ ζ ∧ smoothingRadius μ ζ ≤ massRadius μ ζ / 2 := sorry

theorem measurable_smoothingRadius (hμ : IsDoublingMeasure μ Cd) :
    Measurable (smoothingRadius μ) := sorry

/-! ## The smoothed density -/

theorem contDiff_smoothedDens (hμ : IsDoublingMeasure μ Cd) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothedDens μ) := sorry

/-- `w ≃ ρ_μ⁻²`, with constants depending only on `Cd`. -/
theorem smoothedDens_bounds (Cd : ℝ≥0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ x : ℂ,
      K⁻¹ / massRadius μ x ^ 2 ≤ smoothedDens μ x ∧ smoothedDens μ x ≤ K / massRadius μ x ^ 2 :=
  sorry

/-- `|∇w| ≲ ρ_μ⁻³` and `|∇²w| ≲ ρ_μ⁻⁴`, with constants depending only on `Cd` (the second bound
is used for Lemma 16, M20). -/
theorem smoothedDens_deriv_bounds (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ x : ℂ,
      ‖fderiv ℝ (smoothedDens μ) x‖ ≤ C / massRadius μ x ^ 3 ∧
        ‖iteratedFDeriv ℝ 2 (smoothedDens μ) x‖ ≤ C / massRadius μ x ^ 4 := sorry

/-- **Sandwich for discs**: `μ{ζ : D(ζ, s(ζ)) ⊆ D(a, t)} ≤ ν(D(a, t)) ≤ μ{ζ : D(ζ, s(ζ)) ∩ D(a, t) ≠ ∅}`,
with the two sets written as (measurable) inequalities. -/
theorem smoothed_ball_sandwich (hμ : IsDoublingMeasure μ Cd) (a : ℂ) (t : ℝ) :
    μ {ζ | dist ζ a + smoothingRadius μ ζ ≤ t} ≤ densityMeasure (smoothedDens μ) (ball a t) ∧
      densityMeasure (smoothedDens μ) (ball a t) ≤ μ {ζ | dist ζ a < t + smoothingRadius μ ζ} :=
  sorry

/-- **Asymptotic equality on large discs**: `μ(D^{s-ε(s)}(z)) ≤ ν(D^s(z)) ≤ μ(D^{s+ε(s)}(z))`
with `ε(s) = o(s)` depending only on `Cd` (here `ε(s) = (A/2)(2 + 2s)^{1-δ}`, Lemma 2). -/
theorem smoothed_rhoBall_sandwich (Cd : ℝ≥0) :
    ∃ ε : ℝ → ℝ, Tendsto (fun s ↦ ε s / s) atTop (𝓝 0) ∧ ∀ μ : Measure ℂ,
      IsDoublingMeasure μ Cd → ∀ (z : ℂ) (s : ℝ), 0 < s →
        μ (rhoBall μ z (s - ε s)) ≤ densityMeasure (smoothedDens μ) (rhoBall μ z s) ∧
          densityMeasure (smoothedDens μ) (rhoBall μ z s) ≤ μ (rhoBall μ z (s + ε s)) := sorry

/-- `ν = w dm` is doubling, with a constant depending only on `Cd`. -/
theorem isDoublingMeasure_smoothed (Cd : ℝ≥0) :
    ∃ Cd' : ℝ≥0, ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      IsDoublingMeasure (densityMeasure (smoothedDens μ)) Cd' := sorry

/-- `ρ_ν ≃ ρ_μ`, with a constant depending only on `Cd`. -/
theorem massRadius_smoothed (Cd : ℝ≥0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ,
      massRadius (densityMeasure (smoothedDens μ)) z ≤ C * massRadius μ z ∧
        massRadius μ z ≤ C * massRadius (densityMeasure (smoothedDens μ)) z := sorry

/-! ## The correction potential -/

theorem continuous_smoothingPot (hμ : IsDoublingMeasure μ Cd) : Continuous (smoothingPot μ) :=
  sorry

theorem smoothingPot_nonneg (hμ : IsDoublingMeasure μ Cd) (z : ℂ) : 0 ≤ smoothingPot μ z := sorry

/-- `V ≤ C(Cd)` (the estimate `|ψ - φ| ≤ C` of Theorem 14), by Lemma 5(a). -/
theorem smoothingPot_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ, smoothingPot μ z ≤ C :=
  sorry

/-- **`ΔV = w dm - μ`** in the sense of distributions. -/
theorem integral_smoothingPot_mul_laplacian (hμ : IsDoublingMeasure μ Cd) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∫ z, smoothingPot μ z * Laplacian.laplacian χ z =
      (∫ z, χ z * smoothedDens μ z) - ∫ z, χ z ∂μ := sorry

/-- `Δ(φ + V) = w dm`. -/
theorem isSubharmonicWeight_add_smoothingPot {φ : ℂ → ℝ} (hφ : IsSubharmonicWeight univ φ μ)
    (hμ : IsDoublingMeasure μ Cd) :
    IsSubharmonicWeight univ (fun z ↦ φ z + smoothingPot μ z) (densityMeasure (smoothedDens μ)) :=
  sorry

/-! ## Theorem 14 and Remark 5 -/

/-- **Theorem 14, uniform regular-class form**: `ψ = φ + V` is a regular weight whose constants
`Cd', K` depend only on `Cd`; `(φ, μ)` and `(ψ, w dm)` are comparable with a constant `C(Cd)`;
`w ∈ C^∞`, `|∇w| ≲ ρ_μ⁻³`; and `w dm` is asymptotically equal to `μ` on large discs. -/
theorem theorem14_regular (Cd : ℝ≥0) :
    ∃ (Cd' : ℝ≥0) (K C : ℝ) (ε : ℝ → ℝ), Tendsto (fun s ↦ ε s / s) atTop (𝓝 0) ∧
      ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
        IsRegularWeight (fun z ↦ φ z + smoothingPot μ z) (smoothedDens μ) Cd' K ∧
        IsComparableWeight φ μ (fun z ↦ φ z + smoothingPot μ z)
          (densityMeasure (smoothedDens μ)) C ∧
        ContDiff ℝ (⊤ : ℕ∞) (smoothedDens μ) ∧
        (∀ z, ‖fderiv ℝ (smoothedDens μ) z‖ ≤ C / massRadius μ z ^ 3) ∧
        ∀ (z : ℂ) (s : ℝ), 0 < s →
          μ (rhoBall μ z (s - ε s)) ≤ densityMeasure (smoothedDens μ) (rhoBall μ z s) ∧
            densityMeasure (smoothedDens μ) (rhoBall μ z s) ≤ μ (rhoBall μ z (s + ε s)) := sorry

/-- **Remark 5** (p. 876): the regularisation does not change the densities of any `Λ`. -/
theorem remark5 (hμ : IsDoublingMeasure μ Cd) (Λ : Set ℂ) :
    upperDensity (densityMeasure (smoothedDens μ)) Λ = upperDensity μ Λ ∧
      lowerDensity (densityMeasure (smoothedDens μ)) Λ = lowerDensity μ Λ := sorry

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

end MMO
