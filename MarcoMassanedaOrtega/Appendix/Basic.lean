import MarcoMassanedaOrtega.Regularization
import MarcoMassanedaOrtega.Local

/-!
# M22 — Appendix: definitions and tools

Blueprint: `blueprint/M22_Appendix.md` §2.2, §2.3 and §2.5 step 1.  The definitions and the
statements below are frozen: they are the interface between the two halves of the proof (the tools
here, Lemma 47 and its consequences in `Appendix.lean`).

This file must not import `MarcoMassanedaOrtega.Multiplier`, `Peak` or `TheoremC`
(`scripts/check_appendix_independence.py`).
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

/-! ## The function `F` (§2.5, step 1) -/

section F

variable {μ : Measure ℂ} {H : ℂ → ℂ} {η : ℂ}

theorem appendixF_eq_zero (hρ : 0 < massRadius μ η) {z : ℂ}
    (hz : 2 * massRadius μ η ^ 2 ≤ ‖z - η‖ ^ 2) : appendixF μ H η z = 0 :=
  sorry

theorem contDiff_appendixF (hρ : 0 < massRadius μ η)
    (hH : DifferentiableOn ℂ H (ball η (2 * massRadius μ η))) :
    ContDiff ℝ (⊤ : ℕ∞) (appendixF μ H η) :=
  sorry

/-- On `D(η, ρ(η))`, `F(z) = (z - η) e^{H(z)}`. -/
theorem appendixF_eq_of_mem_ball {z : ℂ} (hz : z ∈ ball η (massRadius μ η)) :
    appendixF μ H η z = (z - η) * Complex.exp (H z) :=
  sorry

theorem appendixF_self : appendixF μ H η η = 0 :=
  sorry

theorem hasDerivAt_appendixF_self (hρ : 0 < massRadius μ η)
    (hH : DifferentiableOn ℂ H (ball η (2 * massRadius μ η))) (hH0 : H η = 0) :
    HasDerivAt (appendixF μ H η) 1 η :=
  sorry

/-- `|F(z)| ≤ √2 ρ(η) e^{Re H(z)}` where `F(z) ≠ 0`. -/
theorem norm_appendixF_le (hρ : 0 < massRadius μ η) (z : ℂ) :
    ‖appendixF μ H η z‖ ≤ Real.sqrt 2 * massRadius μ η * Real.exp (H z).re :=
  sorry

/-- `∂̄F` is supported in the annulus `ρ(η) ≤ |z - η| ≤ √2 ρ(η)` and `|∂̄F| ≤ C₁ e^{Re H}`. -/
theorem dbar_appendixF : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (μ : Measure ℂ) (H : ℂ → ℂ) (η : ℂ),
    0 < massRadius μ η → DifferentiableOn ℂ H (ball η (2 * massRadius μ η)) → ∀ z,
      (dbar (appendixF μ H η) z ≠ 0 →
        massRadius μ η ≤ ‖z - η‖ ∧ ‖z - η‖ ^ 2 ≤ 2 * massRadius μ η ^ 2) ∧
      ‖dbar (appendixF μ H η) z‖ ≤ C₁ * Real.exp (H z).re :=
  sorry

end F

/-! ## The pointwise Laplacian of a smooth regular weight (§2.2) -/

theorem laplacian_eq_of_isRegularWeight {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (h2 : ContDiff ℝ 2 φ) (z : ℂ) :
    Laplacian.laplacian φ z = w z :=
  sorry

/-! ## The singular weight (§2.3) -/

/-- `Ψ(z) = 2φ(z) + 4 log s − (2 + N) log(1 + s²)`, `s = |z − η|/(R ρη)`: the weight `e^{−Ψ}` of
Hörmander's theorem (BOC convention, `e^{−Ψ}` = the paper's `e^{−2ψ}`). -/
def appendixWeight (φ : ℂ → ℝ) (ρη R N : ℝ) (η z : ℂ) : ℝ :=
  2 * φ z + 4 * Real.log (‖z - η‖ / (R * ρη)) -
    (2 + N) * Real.log (1 + (‖z - η‖ / (R * ρη)) ^ 2)

theorem contDiffOn_appendixWeight {φ : ℂ → ℝ} (h2 : ContDiff ℝ 2 φ) {ρη R : ℝ} (hρ : 0 < ρη)
    (hR : 0 < R) (N : ℝ) (η : ℂ) : ContDiffOn ℝ 2 (appendixWeight φ ρη R N η) {η}ᶜ :=
  sorry

/-- `lap Ψ = ½Δφ − (2+N)/((Rρη)²(1+s²)²)` off `η` (`lap = ¼Δ`). -/
theorem lap_appendixWeight {φ : ℂ → ℝ} (h2 : ContDiff ℝ 2 φ) {ρη R : ℝ} (hρ : 0 < ρη) (hR : 0 < R)
    (N : ℝ) {η z : ℂ} (hz : z ≠ η) :
    OC.lap (appendixWeight φ ρη R N η) z = Laplacian.laplacian φ z / 2 -
      (2 + N) / ((R * ρη) ^ 2 * (1 + (‖z - η‖ / (R * ρη)) ^ 2) ^ 2) :=
  sorry

/-- The choice of `R` (§2.3): for a regular weight, `w/4 ≤ lap Ψ` off `η` once `R` is large. -/
theorem exists_R_appendixWeight (Cd : ℝ≥0) (K N : ℝ) (hN : 0 ≤ N) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (φ w : ℂ → ℝ), IsRegularWeight φ w Cd K → ContDiff ℝ 2 φ →
      ∀ η z : ℂ, z ≠ η →
        w z / 4 ≤ OC.lap (appendixWeight φ (massRadius (densityMeasure w) η) R N η) z :=
  sorry

end MMO
