/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

N. Marco, X. Massaneda and J. Ortega-Cerdà, *Interpolating and sampling sequences for entire
functions*, Geom. Funct. Anal. **13** (2003), 862–914 (doi:10.1007/s00039-003-0434-7).

This file imports only `Mathlib` and contains every definition that appears in the statements of
the main theorems.  It is copied verbatim into `MMOChallenge.lean` (the self-contained file
checked by `comparator`), so it must stay free of project imports.

Conventions (see `blueprint/M00_Defs.md`):

* `Δ` is the *standard* Laplacian `∂²/∂x² + ∂²/∂y²`, so `Δ log |z| = 2π δ₀`.  With this
  normalisation the critical density `1/2π` of Theorems A and B is the one printed in the paper
  (for `φ = |z|²`, `Δφ = 4 dm`, and `1/2π` relative to `Δφ` is Seip's `2/π` points per unit area
  for the weight `e^{-2|z|²}`).
* Mathlib has no theory of subharmonic functions and their Riesz measures.  A weight is a pair
  `(φ, μ)`: `φ` is continuous and `Δφ = μ` in the sense of distributions
  (`IsSubharmonicWeight`, copied from the companion project MR1949832).  A subharmonic function
  whose Laplacian is doubling is automatically continuous ([Chr91, Lemma 2.8]), so assuming
  continuity loses nothing.
* Sequences are sets `Λ : Set ℂ` (the paper only uses distinct points).
* All norms, sums, counts and densities are `ℝ≥0∞`-valued (`eLpNorm`, `∑'`, `encard`), so that
  infinite quantities are `∞` and never silently become `0`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace MMO

/-! ## Calculus (copied verbatim from MR1949832, `OC.dbar`, `OC.IsWeakDbarSol`) -/

/-- The Cauchy–Riemann operator `∂̄f = ½(∂f/∂x + i ∂f/∂y)`. -/
def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)

/-- `u` solves `∂̄u = g` on the open set `Ω` in the sense of distributions: `u, g` are locally
integrable on `Ω` and `∫ u ∂̄α = -∫ g α` for every smooth `α` with compact support in `Ω`. -/
def IsWeakDbarSol (Ω : Set ℂ) (u g : ℂ → ℂ) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
    ∀ α : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) α → HasCompactSupport α → tsupport α ⊆ Ω →
      ∫ z, u z * dbar α z = -∫ z, g z * α z

/-! ## Weights (paper, §1 and §2) -/

/-- `φ` is a *continuous subharmonic weight on `Ω` with Laplacian `μ`* (copied verbatim from
MR1949832): `φ` is continuous on `Ω`, `μ` is a locally finite measure carried by `Ω`, and
`Δφ = μ` on `Ω` in the sense of distributions, `∫ φ Δχ dm = ∫ χ dμ` for every smooth real `χ`
with compact support in `Ω` (standard Laplacian). -/
structure IsSubharmonicWeight (Ω : Set ℂ) (φ : ℂ → ℝ) (μ : Measure ℂ) : Prop where
  continuousOn : ContinuousOn φ Ω
  finite_of_compact : ∀ K ⊆ Ω, IsCompact K → μ K < ∞
  carried : μ Ωᶜ = 0
  laplacian_eq : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
    ∫ z, φ z * Laplacian.laplacian χ z = ∫ z, χ z ∂μ

/-- `μ` is *doubling with constant `C`* (paper, Definition 5, p. 868):
`μ(D(z, 2r)) ≤ C μ(D(z, r))` for all `z ∈ ℂ` and `r > 0`. -/
def IsDoublingWith (μ : Measure ℂ) (C : ℝ≥0) : Prop :=
  ∀ z : ℂ, ∀ r : ℝ, 0 < r → μ (ball z (2 * r)) ≤ C * μ (ball z r)

/-- `μ` is *doubling* (paper, Definition 5, p. 868). -/
def IsDoubling (μ : Measure ℂ) : Prop :=
  ∃ C : ℝ≥0, IsDoublingWith μ C

/-- **The standing hypothesis of the paper** (p. 862): `φ` is a (nonharmonic) subharmonic function
on `ℂ` whose Laplacian `μ = Δφ` is a doubling measure.  "Nonharmonic" is `μ ≠ 0`. -/
structure IsDoublingWeight (φ : ℂ → ℝ) (μ : Measure ℂ) : Prop where
  weight : IsSubharmonicWeight univ φ μ
  doubling : IsDoubling μ
  ne_zero : μ ≠ 0

/-- The radius `ρ(z)` of the disc of `μ`-mass one centred at `z` (paper, p. 862):
`ρ(z) = inf {r > 0 : μ(D(z, r)) ≥ 1}`.  For a nonzero doubling measure `μ(D(z, ρ(z))) = 1`
(copied verbatim from MR1949832, `OC.massRadius`). -/
def massRadius (μ : Measure ℂ) (z : ℂ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ 1 ≤ μ (ball z r)}

/-! ## The spaces `F^p_φ` and `ℓ^p_φ(Λ)` (paper, p. 862 and Definitions 1, 2) -/

/-- The measure `dσ = ρ⁻² dm` (paper, p. 868). -/
def sigmaMeasure (μ : Measure ℂ) : Measure ℂ :=
  volume.withDensity fun z ↦ ENNReal.ofReal ((massRadius μ z ^ 2)⁻¹)

/-- The norm of `F^p_φ` (paper, p. 862), `p ∈ [1, ∞]`:
`‖f‖^p = ∫ |f|^p e^{-pφ} ρ⁻² dm` for `p < ∞`, and `‖f‖ = sup_z |f(z)| e^{-φ(z)}` for `p = ∞`. -/
def fockNorm (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (f : ℂ → ℂ) : ℝ≥0∞ :=
  if p = ∞ then ⨆ z : ℂ, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))
  else eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p (sigmaMeasure μ)

/-- `f ∈ F^p_φ`: `f` is entire and `‖f‖_{F^p_φ} < ∞`. -/
def MemFock (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ fockNorm φ μ p f < ∞

/-- The norm of `ℓ^p_φ(Λ)` of the values `v` on `Λ` (paper, Definition 1, p. 864):
`‖v‖^p = ∑_{λ ∈ Λ} |v_λ|^p e^{-pφ(λ)}` for `p < ∞`, and `sup_{λ ∈ Λ} |v_λ| e^{-φ(λ)}` for
`p = ∞`.  Only the values of `v` on `Λ` matter. -/
def seqNorm (φ : ℂ → ℝ) (p : ℝ≥0∞) (Λ : Set ℂ) (v : ℂ → ℂ) : ℝ≥0∞ :=
  if p = ∞ then ⨆ a ∈ Λ, ENNReal.ofReal (‖v a‖ * Real.exp (-φ a))
  else (∑' a : Λ, ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ^ p.toReal) ^ (1 / p.toReal)

/-- `Λ ∈ Int F^p_φ` (paper, Definition 1, p. 864): every `v` with `‖v‖_{ℓ^p_φ(Λ)} < ∞` is the
restriction to `Λ` of some `f ∈ F^p_φ`. -/
def IsInterpolating (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (Λ : Set ℂ) : Prop :=
  ∀ v : ℂ → ℂ, seqNorm φ p Λ v < ∞ → ∃ f : ℂ → ℂ, MemFock φ μ p f ∧ ∀ a ∈ Λ, f a = v a

/-- `Λ ∈ Samp F^p_φ` (paper, Definition 2, p. 864): there is `C > 0` such that for every
`f ∈ F^p_φ`, `C⁻¹ ‖f|Λ‖ ≤ ‖f‖ ≤ C ‖f|Λ‖` if `p < ∞`, and `‖f‖ ≤ C ‖f|Λ‖` if `p = ∞`. -/
def IsSampling (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (Λ : Set ℂ) : Prop :=
  ∃ C : ℝ≥0, 0 < C ∧ ∀ f : ℂ → ℂ, MemFock φ μ p f →
    (p ≠ ∞ → (C : ℝ≥0∞)⁻¹ * seqNorm φ p Λ f ≤ fockNorm φ μ p f) ∧
      fockNorm φ μ p f ≤ C * seqNorm φ p Λ f

/-! ## Separation and densities (paper, Definitions 3 and 4, p. 865) -/

/-- `Λ` is *`ρ`-separated* (paper, Definition 3): there is `δ > 0` with
`|λ - λ'| ≥ δ max(ρ(λ), ρ(λ'))` for `λ ≠ λ'` in `Λ`. -/
def IsRhoSeparated (μ : Measure ℂ) (Λ : Set ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b →
    δ * max (massRadius μ a) (massRadius μ b) ≤ dist a b

/-- `Λ` is a finite union of `ρ`-separated sequences. -/
def IsFiniteUnionRhoSeparated (μ : Measure ℂ) (Λ : Set ℂ) : Prop :=
  ∃ (n : ℕ) (Λs : Fin n → Set ℂ), (∀ i, IsRhoSeparated μ (Λs i)) ∧ Λ = ⋃ i, Λs i

/-- The density quotient `#(Λ ∩ D̄(z, rρ(z))) / μ(D(z, rρ(z)))` (paper, Definition 4). -/
def densityQuot (μ : Measure ℂ) (Λ : Set ℂ) (r : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ((Λ ∩ closedBall z (r * massRadius μ z)).encard : ℝ≥0∞) / μ (ball z (r * massRadius μ z))

/-- The *upper uniform density* of `Λ` with respect to `μ = Δφ` (paper, Definition 4):
`D⁺(Λ) = limsup_{r → ∞} sup_z #(Λ ∩ D̄(z, rρ(z))) / μ(D(z, rρ(z)))`. -/
def upperDensity (μ : Measure ℂ) (Λ : Set ℂ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ⨆ z : ℂ, densityQuot μ Λ r z) atTop

/-- The *lower uniform density* of `Λ` with respect to `μ = Δφ` (paper, Definition 4):
`D⁻(Λ) = liminf_{r → ∞} inf_z #(Λ ∩ D̄(z, rρ(z))) / μ(D(z, rρ(z)))`. -/
def lowerDensity (μ : Measure ℂ) (Λ : Set ℂ) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ⨅ z : ℂ, densityQuot μ Λ r z) atTop

/-- The critical density `1/2π` of Theorems A and B. -/
def criticalDensity : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (2 * Real.pi))

end MMO
