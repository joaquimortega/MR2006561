import MarcoMassanedaOrtega.Basic

/-!
# Provisional interface for M12/M13 (weak limits; §4.1–4.3)

**Everything in this file is PROVISIONAL.**  These are the definitions that the statements of
`WeakLimits.lean`, `SampInt.lean` and `NoSampInt.lean` need and that belong to other modules
(blueprint `M12_WeakLimits.md` and `M13_SampInt.md`, section "Interface: needed from other
modules").  They are kept minimal, so that they can be reconciled with the definitions of M11
(`Translations.lean`) and of the shared `Basic.lean` when the modules are merged.

Design (blueprint `M12_WeakLimits.md` §3.2): a *translate* of the regular weight `(φ, w)` by `x`
is any weight `φ ∘ τ_x - Re H` with `H` entire.  Its Laplacian is `w_x dm`, where
`w_x(z) = ρ(x)² w(τ_x z)`.  The paper's canonical translate `φ_x = K[w_x] - K[w_x](0)` is the
special choice `H = H_x` of M11; nothing in §4 depends on that choice.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

-- PROVISIONAL: to be provided by M11 (`Translations.lean`)
/-- The scaled translation `τ_x(z) = x + ρ(x) z` (paper, p. 887), with `ρ = ρ_μ`. -/
def scaledTransl (μ : Measure ℂ) (x z : ℂ) : ℂ :=
  x + (massRadius μ x : ℂ) * z

-- PROVISIONAL: to be provided by M11 (`Translations.lean`)
/-- The translated sequence `Λ_x = τ_x⁻¹(Λ)` (paper, p. 888). -/
def translSet (μ : Measure ℂ) (x : ℂ) (Λ : Set ℂ) : Set ℂ :=
  scaledTransl μ x ⁻¹' Λ

-- PROVISIONAL: to be provided by M11 (`Translations.lean`)
/-- The density of the Laplacian of `φ ∘ τ_x` when `Δφ = w dm`:
`w_x(z) = ρ(x)² w(τ_x z)` (paper, proof of Lemma 22). -/
def translDensity (w : ℂ → ℝ) (x : ℂ) : ℂ → ℝ :=
  fun z ↦ massRadius (densityMeasure w) x ^ 2 * w (scaledTransl (densityMeasure w) x z)

-- PROVISIONAL: to be provided by `Basic.lean` (shared; needed by M11 Lemma 23(b), M13, M14, M18)
/-- `Λ ∈ Samp F^p_φ` with the explicit sampling constant `C` (paper, (2)–(3), p. 864).
`IsSampling φ μ p Λ ↔ ∃ C, 0 < C ∧ IsSamplingWith φ μ p Λ C`. -/
def IsSamplingWith (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (Λ : Set ℂ) (C : ℝ≥0) : Prop :=
  ∀ f : ℂ → ℂ, MemFock φ μ p f →
    (p ≠ ∞ → (C : ℝ≥0∞)⁻¹ * seqNorm φ p Λ f ≤ fockNorm φ μ p f) ∧
      fockNorm φ μ p f ≤ C * seqNorm φ p Λ f

-- PROVISIONAL: to be provided by `Basic.lean` (shared; needed by M11 Lemma 23(b), M13, M14, M18)
/-- `Λ ∈ Int F^p_φ` with interpolation constant `M` (paper, (1), p. 864): every datum `v` with
`‖v‖_{ℓ^p_φ(Λ)} < ∞` is interpolated by some `f ∈ F^p_φ` with `‖f‖ ≤ M ‖v‖`.  The paper's
`M(Λ)` is the infimum of such `M`; we never use the infimum. -/
def IsInterpolatingWith (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (Λ : Set ℂ) (M : ℝ≥0) : Prop :=
  ∀ v : ℂ → ℂ, seqNorm φ p Λ v < ∞ → ∃ f : ℂ → ℂ, MemFock φ μ p f ∧ (∀ a ∈ Λ, f a = v a) ∧
    fockNorm φ μ p f ≤ M * seqNorm φ p Λ v

end MMO
