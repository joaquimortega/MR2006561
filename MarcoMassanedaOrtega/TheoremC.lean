import MarcoMassanedaOrtega.Peak

/-!
# M10 — Theorem C: `L^p` estimates for `∂̄` (paper, pp. 867 and 884–885)

Blueprint: `blueprint/M10_TheoremC.md`.

The solution is a single integral operator
`u(z) = ∫ H(z, ζ) f(ζ) / (π (z - ζ)) dm(ζ)`, where `H(·, ζ) = m_λ/m_λ(ζ)` for the cell `λ` of a
measurable partition subordinate to a cover by discs `D^r(λ)`, and `m_λ` are the peak functions
of Theorem 18 (`ε = 1`).  The kernel satisfies
`|H(z, ζ)| ≤ A e^{φ(z) - φ(ζ)} (1 + |z - ζ|/ρ(ζ))^{-M}` (`exists_dbar_kernel`), so that
`|u| e^{-φ} ≤ ∫ k(z, ζ) |f(ζ)| e^{-φ(ζ)} ρ(ζ) dm(ζ)` with
`k(z, ζ) = (1 + |z - ζ|/ρ(ζ))^{-M} / (|z - ζ| ρ(ζ))` (`rhoKernel`), whose row and column integrals
are bounded (`lintegral_rhoKernel_le`).  The Schur test (`OC.schur_test_le_max`) gives the
`L^p` bound for all `p ∈ [1, ∞]` at once; this replaces the paper's Marcinkiewicz interpolation.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-- A countable cover of `ℂ` by discs `D^r(c_n)` (Lindelöf), for a doubling measure and `r > 0`. -/
theorem exists_rhoBall_cover {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {r : ℝ}
    (hr : 0 < r) : ∃ c : ℕ → ℂ, (⋃ n, rhoBall μ (c n) r) = univ := sorry

/-- **The kernel of the solution operator** (proof of Theorem C, p. 884): for every `M ∈ ℕ` there is
`A = A(Cd, M)` and, for every doubling weight with constant `Cd`, a measurable
`H : ℂ → ℂ → ℂ`, holomorphic in the first variable, with `H(ζ, ζ) = 1` and
`|H(z, ζ)| ≤ A e^{φ(z) - φ(ζ)} (1 + |z - ζ|/ρ(ζ))^{-M}`. -/
theorem exists_dbar_kernel (Cd : ℝ≥0) (M : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∃ H : ℂ → ℂ → ℂ, Measurable (Function.uncurry H) ∧
        (∀ ζ, Differentiable ℂ (fun z ↦ H z ζ)) ∧ (∀ ζ, H ζ ζ = 1) ∧
        ∀ z ζ, ‖H z ζ‖ ≤
          A * Real.exp (φ z - φ ζ) / (1 + dist z ζ / massRadius μ ζ) ^ M := sorry

/-- The positive kernel `k(z, ζ) = (1 + |z - ζ|/ρ(ζ))^{-M} / (|z - ζ| ρ(ζ))` of the Schur test in
the proof of Theorem C (`0` on the diagonal). -/
def rhoKernel (μ : Measure ℂ) (M : ℕ) (z ζ : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (((1 + dist z ζ / massRadius μ ζ) ^ M * (dist z ζ * massRadius μ ζ))⁻¹)

theorem measurable_rhoKernel {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) (M : ℕ) :
    Measurable (Function.uncurry (rhoKernel μ M)) := sorry

/-- **Schur bounds for `rhoKernel`**: for `M` large (depending only on `Cd`) the row and column
integrals of `k` are bounded by a constant `B = B(Cd, M)`. -/
theorem lintegral_rhoKernel_le (Cd : ℝ≥0) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ B : ℝ, 0 < B ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      (∀ z, ∫⁻ ζ, rhoKernel μ M z ζ ≤ ENNReal.ofReal B) ∧
        ∀ ζ, ∫⁻ z, rhoKernel μ M z ζ ≤ ENNReal.ofReal B := sorry

/-- **The kernel operator** (the analogue of `OC.plane_kernel_operator` with the weight
`e^{-φ} ρ`): a kernel `H` as in `exists_dbar_kernel`, with `M ≥ M₀(Cd)`, gives a solution of
`∂̄u = f` with `‖u e^{-φ}‖_p ≤ C ‖f e^{-φ} ρ‖_p` for every `p ∈ [1, ∞]`. -/
theorem dbar_kernel_operator (Cd : ℝ≥0) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ A : ℝ, ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ),
      IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ H : ℂ → ℂ → ℂ, Measurable (Function.uncurry H) →
        (∀ ζ, Differentiable ℂ (fun z ↦ H z ζ)) → (∀ ζ, H ζ ζ = 1) →
        (∀ z ζ, ‖H z ζ‖ ≤ A * Real.exp (φ z - φ ζ) / (1 + dist z ζ / massRadius μ ζ) ^ M) →
      ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
        (∃ p : ℝ≥0∞, 1 ≤ p ∧
          eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume < ∞) →
        IsWeakDbarSol univ (fun z ↦ ∫ ζ, H z ζ / ((Real.pi : ℂ) * (z - ζ)) * f ζ) f ∧
          ∀ p : ℝ≥0∞, 1 ≤ p →
            eLpNorm (fun z ↦ (∫ ζ, H z ζ / ((Real.pi : ℂ) * (z - ζ)) * f ζ) *
                (Real.exp (-φ z) : ℝ)) p volume ≤
              C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume :=
  sorry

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

end MMO
