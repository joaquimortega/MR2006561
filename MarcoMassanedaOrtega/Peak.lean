import MarcoMassanedaOrtega.Multiplier

/-!
# M09 — Peak functions and point evaluations (paper, Theorem 18, p. 882; Lemma 21 and
Remark 6, p. 886)

Blueprint: `blueprint/M09_Multiplier.md`.

* `theorem18_strong`: uniform constants (depending on `Cd, ε, m`), decay
  `(1 + |z - η|/ρ(η))^{-m}`, and the lower bound `|P_η| ≥ c e^{ε(φ - φ(η))}` on `D^r(η)` (needed
  by Theorem C and Lemma 27; the paper derives it from Lemma 19(b)).
* `theorem18`: the main statement.
* `remark6_uniform`, `remark6`: `sup {|f(z)| : ‖f‖_{F^p_φ} ≤ 1} ≃ e^{φ(z)}`, uniformly in
  `p ∈ [1, ∞]`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-- Scaling the Laplacian: `IsDoublingWith (c • μ) Cd` for every `c`. -/
theorem isDoublingWith_smul {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingWith μ Cd) (c : ℝ≥0∞) :
    IsDoublingWith (c • μ) Cd := sorry

/-- `cφ` is a doubling weight with Laplacian `cμ`, for `c > 0` (used for `εφ` here, and for
`(1 + ε)φ` in M14). -/
theorem IsDoublingWeight.const_mul {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {c : ℝ} (hc : 0 < c) : IsDoublingWeight (fun z ↦ c * φ z) (ENNReal.ofReal c • μ) := sorry

/-- **Theorem 18, uniform strong form**: for `ε > 0` and `m ∈ ℕ` there are `C, c, r > 0`
depending only on `(Cd, ε, m)` such that for every doubling weight with constant `Cd` and every
`η` there is an entire `P` with `P(η) = 1`,
`|P(z)| ≤ C e^{ε(φ(z) - φ(η))} (1 + |z - η|/ρ(η))^{-m}` on `ℂ`, and
`|P(z)| ≥ c e^{ε(φ(z) - φ(η))}` on `D^r(η)`. -/
theorem theorem18_strong (Cd : ℝ≥0) (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃ C c r : ℝ, 0 < C ∧ 0 < c ∧ 0 < r ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ η : ℂ, ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P η = 1 ∧
        (∀ z, ‖P z‖ ≤
          C * Real.exp (ε * (φ z - φ η)) / (1 + dist z η / massRadius μ η) ^ m) ∧
        ∀ z ∈ rhoBall μ η r, c * Real.exp (ε * (φ z - φ η)) ≤ ‖P z‖ := sorry

/-- **Theorem 18** (paper, p. 882): peak functions.  Given `ε > 0` and `m ∈ ℕ` there is `C` such
that for every `η` there is an entire `P_η` with `P_η(η) = 1` and
`|P_η(z)| ≤ C e^{ε(φ(z) - φ(η))} / (1 + (|z - η|/ρ(η))^m)`.  (The paper writes `d_φ(z, η)^m`;
by Lemma 4 the two forms are equivalent for statements quantified over all `m`.) -/
theorem theorem18 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (ε : ℝ) (hε : 0 < ε)
    (m : ℕ) :
    ∃ C : ℝ, ∀ η : ℂ, ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P η = 1 ∧
      ∀ z, ‖P z‖ ≤ C * Real.exp (ε * (φ z - φ η)) / (1 + (dist z η / massRadius μ η) ^ m) :=
  sorry

/-- **Lemma 21 and Remark 6, uniform form**: one constant `C = C(Cd)` for all doubling weights
with constant `Cd`, all `p ∈ [1, ∞]` and all `z`. -/
theorem remark6_uniform (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ z : ℂ,
        (∀ f : ℂ → ℂ, MemFock φ μ p f →
          ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C * fockNorm φ μ p f) ∧
        ∃ f : ℂ → ℂ, MemFock φ μ p f ∧ fockNorm φ μ p f ≤ 1 ∧ C⁻¹ * Real.exp (φ z) ≤ ‖f z‖ :=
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

end MMO
