import MarcoMassanedaOrtega.Regularization
import MarcoMassanedaOrtega.Local

/-!
# M22 — Appendix: alternative construction of peak functions (paper, pp. 911–914)

Blueprint: `blueprint/M22_Appendix.md`.

The Appendix proves Theorem 18 again, without the multiplier of Theorem 17: Hörmander's weighted
`L²` estimate with a weight that has a logarithmic singularity at `η` gives an entire `f_η` with
`f_η(η) = 0`, `f_η'(η) = 1` and `|f_η| ≲ e^{φ - φ(η)} ρ(η)²/ρ`; then `P_η = f_η/(z - η)`.

This file must not import `MarcoMassanedaOrtega.Multiplier` or `MarcoMassanedaOrtega.Peak`: the
point of the Appendix is a proof of Theorem 18 independent of Theorem 17.

* `appendix_lemma`: the Lemma of the Appendix (p. 912), for a smooth regular weight, with the decay
  factor `(1 + |z - η|/ρ(η))^{-M}` added (NOTEBOOK N-168; `M = 0` is the printed statement).
* `appendix_claim`: the claim `f_η` (p. 911), for every doubling weight, with the same decay factor.
* `appendix_peak`: the peak functions of the first display (p. 911), with any decay exponent.
* `appendix_reduction`: the opening reduction (p. 911), corrected (NOTEBOOK N-167).
* `theorem18_appendix`: Theorem 18, with the statement of `theorem18`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-- The cut-off `𝒳` of the Appendix: smooth, `= 1` on `(-∞, 1]` and `= 0` on `[2, ∞)`. -/
def appendixCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - t)

/-- The function `F(z) = (z - η) 𝒳(|z - η|²/ρ(η)²) e^{H(z)}` of the Appendix (p. 911), where `H`
is holomorphic near `D̄(η, √2 ρ(η))` (Lemma 13).  Outside `D(η, √2 ρ(η))` it vanishes, whatever `H`
is there. -/
def appendixF (μ : Measure ℂ) (H : ℂ → ℂ) (η z : ℂ) : ℂ :=
  (z - η) * (appendixCutoff (‖z - η‖ ^ 2 / massRadius μ η ^ 2) : ℂ) * Complex.exp (H z)

/-- **Lemma of the Appendix** (p. 912), for a smooth regular weight, corrected (NOTEBOOK N-168):
for every `M` there is `C` such that, if `H` is holomorphic on `D^2(η)` with `H(η) = 0` and
`|φ - φ(η) - Re H| ≤ A` there (Lemma 13), then there is `u` with `∂̄u = ∂̄F` (i.e. `F - u` entire),
`u(η) = 0`, `∂u(η) = 0` (i.e. `Du(η) = 0`) and
`|u(z)| e^{-φ(z)} ρ(z) ≤ C ρ(η)² e^{-φ(η)} (1 + |z - η|/ρ(η))^{-M}`.
The paper states `M = 0`; the decay is needed for `appendix_peak` (N-168). -/
theorem appendix_lemma (Cd : ℝ≥0) (K A M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ w : ℂ → ℝ), IsRegularWeight φ w Cd K → ContDiff ℝ 2 φ →
      ∀ (η : ℂ) (H : ℂ → ℂ), DifferentiableOn ℂ H (rhoBall (densityMeasure w) η 2) → H η = 0 →
        (∀ z ∈ rhoBall (densityMeasure w) η 2, |φ z - φ η - (H z).re| ≤ A) →
        ∃ u : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) u ∧
          Differentiable ℂ (fun z ↦ appendixF (densityMeasure w) H η z - u z) ∧
          u η = 0 ∧ fderiv ℝ u η = 0 ∧
          ∀ z, ‖u z‖ * Real.exp (-φ z) * massRadius (densityMeasure w) z ≤
            C * massRadius (densityMeasure w) η ^ 2 * Real.exp (-φ η) *
              (1 + dist z η / massRadius (densityMeasure w) η) ^ (-M) :=
  sorry

/-- **The claim of the Appendix** (p. 911), corrected (NOTEBOOK N-168): for every doubling weight
and every `M` there is `C` such that for every `η` there is an entire `f_η` with `f_η(η) = 0`,
`f_η'(η) = 1` and `|f_η(z)| ≤ C e^{φ(z) - φ(η)} (ρ(η)²/ρ(z)) (1 + |z - η|/ρ(η))^{-M}`.
(`M = 0` is the printed claim.) -/
theorem appendix_claim (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℂ, ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f η = 0 ∧ deriv f η = 1 ∧
      ∀ z, ‖f z‖ ≤ C * Real.exp (φ z - φ η) * (massRadius μ η ^ 2 / massRadius μ z) *
        (1 + dist z η / massRadius μ η) ^ (-M) :=
  sorry

/-- **Peak functions of the Appendix** (first display, p. 911): for every doubling weight and every
`δ > 0` there is `C` such that for every `η` there is an entire `P_η` with `P_η(η) = 1` and
`|P_η(z)| ≤ C e^{φ(z) - φ(η)} (1 + |z - η|/ρ(η))^{-δ}`.  (The paper writes
`min {1, (ρ(η)/|z - η|)^δ}`, which is comparable, for one `δ ∈ (0, 1)`; its proof gives only
`|P_η(z)| ≲ e^{φ(z) - φ(η)} ρ(η)²/(ρ(z)|z - η|)`, which has no decay in general, N-168.) -/
theorem appendix_peak (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (δ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℂ, ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P η = 1 ∧
      ∀ z, ‖P z‖ ≤ C * Real.exp (φ z - φ η) * (1 + dist z η / massRadius μ η) ^ (-δ) :=
  sorry

/-- **The opening reduction of the Appendix** (p. 911), corrected (NOTEBOOK N-167): if peak
functions with a fixed decay `(1 + |z - η|/ρ(η))^{-δ}` exist for all the weights `cφ`, `c > 0`
(the `δ` being the same for all `c`, as for the `δ` of Lemma 2), then Theorem 18 holds: apply them
to `(ε/N)φ` and take the `N`-th power, with `Nδ ≥ m`. -/
theorem appendix_reduction (φ : ℂ → ℝ) (μ : Measure ℂ)
    (hpeak : ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ η : ℂ, ∃ P : ℂ → ℂ,
      Differentiable ℂ P ∧ P η = 1 ∧ ∀ z, ‖P z‖ ≤
        C * Real.exp (c * (φ z - φ η)) * (1 + dist z η / massRadius μ η) ^ (-δ))
    (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃ C : ℝ, ∀ η : ℂ, ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P η = 1 ∧
      ∀ z, ‖P z‖ ≤ C * Real.exp (ε * (φ z - φ η)) / (1 + (dist z η / massRadius μ η) ^ m) :=
  sorry

/-- **Theorem 18 by the Appendix** (pp. 911–914): the statement of `theorem18`, proved without the
multiplier of Theorem 17. -/
theorem theorem18_appendix (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (ε : ℝ)
    (hε : 0 < ε) (m : ℕ) :
    ∃ C : ℝ, ∀ η : ℂ, ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P η = 1 ∧
      ∀ z, ‖P z‖ ≤ C * Real.exp (ε * (φ z - φ η)) / (1 + (dist z η / massRadius μ η) ^ m) :=
  sorry

end MMO
