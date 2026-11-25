# M19 — Main theorems A and B

**Lean file:** `MarcoMassanedaOrtega/Main.lean` (all statements, proofs `sorry`). `theoremA`, `theoremA_top`,
`theoremB` are verbatim copies (docstring and statement) of `comparator/statements.lean`, inside `namespace MMO`.

**Paper:** Theorems A and B (p. 865); the assembly is spread over §4.4–4.5 (Theorems 35, 36), §5 (sampling
sufficiency, p. 903), §6 (p. 903: "By Lemma 27(b) and Theorem 36 it will be enough to prove the following result"),
§7 (p. 905), §8 (p. 908), and Remark 5 (p. 876: the spaces do not change under regularisation).

**Statements (Lean names):** `IsSampling.of_subset`, `IsSampling.of_subset_top`, `theoremA`, `theoremA_top`,
`theoremB`.

Theorem A and the sufficiency half of Theorem B are assembled directly for general doubling weights; only the strict
inequality in the necessity half of Theorem B goes through the regular class (M18's `interpolation_necessity`) and the
transfer of M08 (rv3 finding 7). `Main.lean` imports M07, M08, M13–M18.

**Depends on** (exact statements in §3):
- **M00** (`Defs.lean`, `Basic.lean`): `seqNorm`, `fockNorm`, `MemFock`, `IsSampling`, `IsInterpolating`,
  `IsRhoSeparated`, `IsFiniteUnionRhoSeparated`, `lowerDensity`, `upperDensity`, `criticalDensity`,
  `IsRegularWeight`, `densityMeasure`.
- **M02** (`Doubling/Basic.lean`): uses `IsDoublingWeight.exists_isDoublingMeasure` (§4), `IsDoublingWeight.const_mul`
  (§4.3).
- **M07** (`Local.lean`): uses `seqNorm_mono` (§4.1, §4.2), `seqNorm_iUnion_le` (§4.3), `bessel_inequality` (§4.3).
- **M08** (`Transfer.lean`, `Regularization.lean`): uses `isRhoSeparated_smul_iff` (§4.3), `lowerDensity_smul`
  (§4.3), `exists_regularWeight_transfer` (§4.5).
- **M13** (`SampInt.lean`): uses `lemma27a` (§4.5), `lemma27b` (§4.3, §4.4), `lemma27c` (§4.3).
- **M14** (`Inclusions.lean`): uses `theorem36` (§4.3, §4.4).
- **M15** (`SamplingSufficiency.lean`): uses `sampling_of_lowerDensity_gt` (§4.3, §4.4).
- **M16** (`SamplingNecessity.lean`): uses `theorem39` (§4.3).
- **M17** (`InterpolationSufficiency.lean`): uses `interpolation_sufficiency` (§4.5).
- **M18** (`InterpolationNecessity.lean`): uses `interpolation_necessity` (§4.5).
- **Mathlib:** `ENNReal.mul_le_mul_iff_right`, `ENNReal.inv_mul_le_iff`, `ENNReal.ofNNReal_finsetSum`,
  `Finset.sum_mul`, `ENNReal.mul_inv_cancel`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_lt_ofReal_iff`.

**Used by:** `MMOSolution.lean` / comparator (the three main theorems).

---

## 1. The paper

**Theorem A (p. 865).** "A sequence `Λ` is sampling for `F^p_φ`, `p ∈ [1,∞)`, if and only if `Λ` is a finite union of
`ρ`-separated sequences containing a `ρ`-separated subsequence `Λ'` such that `D⁻_{Δφ}(Λ') > 1/2π`. A sequence `Λ`
is sampling for `F^∞_φ` if and only if `Λ` contains a `ρ`-separated subsequence `Λ'` such that
`D⁻_{Δφ}(Λ') > 1/2π`."

**Theorem B (p. 865).** "A sequence `Λ` is interpolating for `F^p_φ`, `p ∈ [1,∞]`, if and only if `Λ` is
`ρ`-separated and `D⁺_{Δφ}(Λ) < 1/2π`."

**Remark 5 (p. 876).** "… `D⁺_{Δφ}(Λ) = D⁺_{Δψ}(Λ)` and `D⁻_{Δφ}(Λ) = D⁻_{Δψ}(Λ)` … Since the spaces of functions and
sequences considered do not change if `φ` is replaced by `ψ`, from now on we will assume that `φ ∈ C^∞(ℂ)`,
`Δφ ≃ 1/ρ²` and `|∇(Δφ)| ≲ 1/ρ³`."

**§5 (p. 903).** "We prove here the sufficiency part of Theorem A. … Assume that `D⁻_{Δφ}(Λ) > 1/2π`. By Lemma 27 we
can assume that `Λ` is `ρ`-separated, and according to Theorem 36 it will be enough to prove that `Λ ∈ Samp F^∞_φ`."

**§6 (p. 903).** "This section contains the proof of the necessity part of Theorem A. By Lemma 27(b) and Theorem 36
it will be enough to prove the following result. **Theorem 39.** Let `Λ` be `ρ`-separated. If `Λ ∈ Samp F²_φ` then
`D⁻_{Δφ}(Λ) ≥ 1/2π`."

### NOTEBOOK items (assembly)

- **[NOTEBOOK N19-1 (G)] Sufficiency in Theorem A (§5).** "Assume that `D⁻_{Δφ}(Λ) > 1/2π`. By Lemma 27 we can assume
  that `Λ` is `ρ`-separated": the hypothesis of Theorem A is on a separated subsequence `Λ'`, not on `Λ`, and
  Lemma 27(b) goes the other way (from a sampling `Λ` to a separated sampling subsequence). What is needed: §5 proves
  `Λ' ∈ Samp F^p_φ`; then `Λ ⊇ Λ'` is sampling because (right inequality) `‖f|Λ'‖ ≤ ‖f|Λ‖`, and (left inequality,
  `p < ∞`) `Λ` is a finite union of separated sequences, each satisfying the Bessel/Carleson inequality
  `‖f|Λ_i‖ ≲ ‖f‖` (Lemma 19(a) and the disjointness of the discs `D^{δ/2}(λ)`). For `p = ∞` only the right inequality
  exists. The paper does not write this step. Also §5's "according to Theorem 36" should refer to step (c) of the
  proof of Theorem 36 (`Samp F^∞_{(1+ε)φ} ⇒ Samp F^p_φ`) together with step (b); Theorem 36 as stated changes the
  weight to `(1+ε)φ` (M15's concern).
- **[NOTEBOOK N19-2 (G)] Necessity in Theorem A: from `≥` to `>`.** §6: Lemma 27(b) and Theorem 36 give
  `Λ' ∈ Samp F²_{(1+ε)φ}`, and Theorem 39 for `(1+ε)φ` gives `D⁻_{(1+ε)Δφ}(Λ') ≥ 1/2π`. The strict inequality
  `D⁻_{Δφ}(Λ') ≥ (1+ε)/2π > 1/2π` uses `D⁻_{cμ} = c⁻¹D⁻_μ`, which is not immediate because `ρ_{cμ} ≠ ρ_μ`: one needs
  that the densities do not change when `ρ` is replaced by a comparable function (M08 §4.2:
  `densityWith_eq_of_comparable`, `density_smul`).
  Implicit in the paper. (Theorem 39 itself, M16, has the coordinator's B9/B10: references to Lemmas 37/38 swapped,
  radius `t − ε(t) − ε(t − ε(t))`.)
- **[NOTEBOOK N19-3 (G)] Regularisation (Remark 5).** "The spaces of functions and sequences considered do not change":
  this covers `F^p`, `ℓ^p`, `Int`, `Samp`, `ρ`-separation and finite unions of separated sequences, all because
  `|ψ − φ| ≤ C` and `ρ_ψ ≃ ρ_φ` (Theorem 14). For `Samp` with `p < ∞` both inequalities transfer with modified
  constants. Implicit; M08's `exists_regularWeight_transfer`. In this formalization only the strict inequality of
  Theorem B (⇒) needs it.
- **[NOTEBOOK N19-4 (G)] Weight bookkeeping** in §7 (M17 N17-12: `(1+ε')(1−ε) = 1`) and §8 (M18 N18-5/N18-6: the
  reduction to `p = 2` loses `(1+η)`, harmless for `≤`).
- **[NOTEBOOK N19-5 (remark)] Theorem A for `p = ∞`** has, correctly, no "finite union" condition (e.g. `Λ = ℂ` is
  `F^∞`-sampling but not locally finite); Theorem A for `p < ∞` needs it (Lemma 27(c)).

## 2. Design decisions

1. **No regular layer for Theorem A and for Theorem B (⇐).** Every ingredient is available for general doubling
   weights: M13 `lemma27b/c`, M14 `theorem36`, M16 `theorem39`, M15 `sampling_of_lowerDensity_gt`, M07 Bessel, M08
   density scaling; M17 `interpolation_sufficiency`, M13 `lemma27a`. Only the strict inequality in Theorem B (⇒)
   uses the regular class (M18 `interpolation_necessity`, through Lemma 33 of M13), transferred with M08's
   `exists_regularWeight_transfer` (README §2.7). Regular-weight versions of the main theorems would only add
   statements to prove (rv3 finding 7).
2. **Sets, not sequences** (README §2.3). "Subsequence `Λ'`" is `Λ' ⊆ Λ`.
3. **Elementary facts** on `IsSampling` are stated here (`IsSampling.of_subset`, `IsSampling.of_subset_top`); the
   `seqNorm` API (`seqNorm_mono`, `seqNorm_iUnion_le`, M07 §4.1′) and the Bessel inequality (`bessel_inequality`,
   M07 §4.8) are M07's.
4. The density scaling `D⁻_{cμ} = c⁻¹D⁻_μ` (`lowerDensity_smul`) and `isRhoSeparated_smul_iff` are M08's (proved in
   M08 §4.2 and §4.10 from the comparable-radius lemma `densityWith_eq_of_comparable` and
   `massRadius_smul_comparison`); the strict inequality in Theorem A depends on them (N19-2).

## 3. Interface: needed from other modules

The resolved list (provider, file, sections of use) is in the header ("Depends on"). Exact statements of the
cross-module results used, identical to the scaffold:

```lean
-- M07 `Local.lean`.
theorem seqNorm_mono {φ : ℂ → ℝ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ} (h : Λ ⊆ Λ') (v : ℂ → ℂ) :
    seqNorm φ p Λ v ≤ seqNorm φ p Λ' v
theorem seqNorm_iUnion_le {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {n : ℕ} (Λs : Fin n → Set ℂ)
    (v : ℂ → ℂ) : seqNorm φ p (⋃ i, Λs i) v ≤ ∑ i, seqNorm φ p (Λs i) v
theorem bessel_inequality {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) :
    ∃ B : ℝ≥0, ∀ f : ℂ → ℂ, MemFock φ μ p f → seqNorm φ p Λ f ≤ B * fockNorm φ μ p f

-- M08 `Transfer.lean`, `Regularization.lean`.
theorem lowerDensity_smul {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {c : ℝ}
    (hc : 0 < c) (Λ : Set ℂ) :
    lowerDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * lowerDensity μ Λ
theorem isRhoSeparated_smul_iff {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {c : ℝ} (hc : 0 < c) (Λ : Set ℂ) :
    IsRhoSeparated (ENNReal.ofReal c • μ) Λ ↔ IsRhoSeparated μ Λ
theorem exists_regularWeight_transfer (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) :
    ∃ (ψ w : ℂ → ℝ) (Cd : ℝ≥0) (K : ℝ), IsRegularWeight ψ w Cd K ∧
      (∀ p Λ, IsInterpolating φ μ p Λ ↔ IsInterpolating ψ (densityMeasure w) p Λ) ∧
      (∀ p Λ, IsSampling φ μ p Λ ↔ IsSampling ψ (densityMeasure w) p Λ) ∧
      (∀ Λ, IsRhoSeparated μ Λ ↔ IsRhoSeparated (densityMeasure w) Λ) ∧
      ∀ Λ, upperDensity (densityMeasure w) Λ = upperDensity μ Λ ∧
        lowerDensity (densityMeasure w) Λ = lowerDensity μ Λ

-- M13 `SampInt.lean`.
theorem lemma27a {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsInterpolating φ μ p Λ) :
    IsRhoSeparated μ Λ
theorem lemma27c {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hp' : p ≠ ∞) (h : IsSampling φ μ p Λ) :
    IsFiniteUnionRhoSeparated μ Λ
theorem lemma27b {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsSampling φ μ p Λ) :
    ∃ Λ' ⊆ Λ, IsRhoSeparated μ Λ' ∧ IsSampling φ μ p Λ'

-- M14 `Inclusions.lean` (main statement).
theorem theorem36 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (Λ : Set ℂ) (hΛ : IsSampling φ μ p Λ) (hsep : IsRhoSeparated μ Λ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p' : ℝ≥0∞, 1 ≤ p' →
      IsSampling (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p' Λ

-- M15 `SamplingSufficiency.lean`.
theorem sampling_of_lowerDensity_gt {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) (hΛ : criticalDensity < lowerDensity μ Λ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : IsSampling φ μ p Λ

-- M16 `SamplingNecessity.lean`.
theorem theorem39 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hsep : IsRhoSeparated μ Λ) (hΛ : IsSampling φ μ 2 Λ) : criticalDensity ≤ lowerDensity μ Λ

-- M17 `InterpolationSufficiency.lean`, M18 `InterpolationNecessity.lean`.
theorem interpolation_sufficiency {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) (hD : upperDensity μ Λ < criticalDensity)
    (p : ℝ≥0∞) (hp : 1 ≤ p) : IsInterpolating φ μ p Λ
theorem interpolation_necessity {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ}
    (hΛ : IsInterpolating φ (densityMeasure w) p Λ) :
    upperDensity (densityMeasure w) Λ < criticalDensity
```

Of `exists_regularWeight_transfer` only the conjunct for `IsInterpolating` and the `upperDensity` half of the last
conjunct are used (§4.5).

## 4. Detailed proofs

Throughout, `(φ, μ)` is a doubling weight, `hμ : IsDoublingMeasure μ Cd` (`IsDoublingWeight.exists_isDoublingMeasure`),
`crit := criticalDensity = ofReal(1/2π)`. The `seqNorm` facts `seqNorm_mono`, `seqNorm_iUnion_le` are M07's
(proved in M07 §4.1′).

### 4.1 `IsSampling.of_subset`
Let `C'` be a sampling constant of `Λ'` and `B` the Bessel constant of `Λ` (`hB`); `C := max(C', B, 1) > 0`. For
`f ∈ F^p_φ`: `fockNorm f ≤ C' seqNorm Λ' f ≤ C' seqNorm Λ f ≤ C seqNorm Λ f` (`seqNorm_mono hsub f`, M07); for
`p ≠ ∞`, `seqNorm Λ f ≤ B fockNorm f ≤ C fockNorm f`, i.e. `C⁻¹ seqNorm Λ f ≤ fockNorm f` (multiply by `C⁻¹` and use
`ENNReal.mul_le_mul_iff_right` with `C ≠ 0, ∞`, or `ENNReal.inv_mul_le_iff`). ∎

### 4.2 `IsSampling.of_subset_top`
For `p = ∞` the condition `p ≠ ∞ → …` is vacuous; `fockNorm f ≤ C' seqNorm ∞ Λ' f ≤ C' seqNorm ∞ Λ f`
(`seqNorm_mono hsub f`, M07). ∎

### 4.3 `theoremA` (`1 ≤ p < ∞`, general doubling weights)

**(⇒)** Let `Λ ∈ Samp F^p_φ`.
1. `lemma27c hφ hp hp'`: `IsFiniteUnionRhoSeparated μ Λ`.
2. `lemma27b hφ hp`: `Λ' ⊆ Λ`, `ρ`-separated, `Λ' ∈ Samp F^p_φ`.
3. `theorem36 φ μ hφ p hp Λ' hΛ' hsep'`: `ε > 0` with `IsSampling ((1+ε)φ) (ofReal(1+ε) • μ) 2 Λ'` (take `p' = 2`).
4. `hε₁ : 0 < 1 + ε`; `μ₁ := ofReal(1+ε) • μ`; `((1+ε)φ, μ₁)` is a doubling weight
   (`IsDoublingWeight.const_mul hφ hε₁`); `Λ'` is `ρ_{μ₁}`-separated (`(isRhoSeparated_smul_iff hμ hε₁ Λ').2`).
5. `theorem39` for `((1+ε)φ, μ₁)`: `crit ≤ lowerDensity μ₁ Λ'`.
6. `lowerDensity_smul hμ hε₁ Λ'`: `lowerDensity μ₁ Λ' = ofReal(1+ε)⁻¹ · lowerDensity μ Λ'`, so
   `lowerDensity μ Λ' = ofReal(1+ε) · lowerDensity μ₁ Λ' ≥ ofReal(1+ε) · crit = ofReal((1+ε)/2π) > ofReal(1/2π) = crit`
   (`ENNReal.mul_inv_cancel`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_lt_ofReal_iff`; if the lower density is `∞` the
   inequality is trivial). So `crit < lowerDensity μ Λ'`.

**(⇐)** Let `Λ = ⋃ i, Λs i` (`Λs : Fin n → Set ℂ`) with every `Λs i` separated, and `Λ' ⊆ Λ` separated with
`crit < lowerDensity μ Λ'`.
1. `sampling_of_lowerDensity_gt hφ hsep' hΛ' hp`: `Λ' ∈ Samp F^p_φ`.
2. `bessel_inequality hφ hp (hΛs i)`: `B_i : ℝ≥0` for each `Λs i`; `seqNorm_iUnion_le hp Λs f` (M07) gives
   `seqNorm φ p Λ f ≤ Σ_i seqNorm φ p (Λs i) f ≤ (Σ_i B_i) fockNorm f` for `f ∈ F^p_φ` (`Finset.sum_mul`,
   `ENNReal.ofNNReal_finsetSum`).
3. `IsSampling.of_subset` with `B := Σ_i B_i`. ∎
(The case `n = 0`, `Λ = ∅`, cannot occur on this side: `lowerDensity μ ∅ = 0`.)

### 4.4 `theoremA_top`
**(⇒)** As 4.3 (⇒) steps 2–6 with `p = ∞` (`lemma27b` and `theorem36` hold for `p = ∞`; `1 ≤ ∞`).
**(⇐)** `sampling_of_lowerDensity_gt hφ` (`p = ∞`) and `IsSampling.of_subset_top`. ∎

### 4.5 `theoremB`
**(⇐)** `interpolation_sufficiency hφ hsep hD p hp` (M17). ∎
**(⇒)** Let `Λ ∈ Int F^p_φ`.
1. `lemma27a hφ hp`: `IsRhoSeparated μ Λ`.
2. `exists_regularWeight_transfer φ μ hφ`: `ψ, w, Cd', K` with `hreg : IsRegularWeight ψ w Cd' K`, (I) the
   `IsInterpolating` equivalence (second conjunct) and (D) the density equalities (last conjunct).
   By (I), `IsInterpolating ψ (densityMeasure w) p Λ`; `interpolation_necessity hreg hp` (M18) gives
   `upperDensity (densityMeasure w) Λ < crit`, and by (D) `upperDensity μ Λ = upperDensity (densityMeasure w) Λ < crit`.
∎

How the strict inequalities arise: interpolation — from the auxiliary sequence of M18 (`D⁺(Λ) ≤ 1/2π − D⁻(Γ)`), not
from a `(1±ε)` perturbation; sampling — from Theorem 36 (`Λ' ∈ Samp F²_{(1+ε)φ}`) and the scaling
`D⁻_μ = (1+ε)D⁻_{(1+ε)μ} ≥ (1+ε)/2π`. Sufficiency (M15, M17) uses the strict hypotheses through `(1−ε)` perturbations
(nets for `(1−2ε)φ`, Theorem 41's `(1−ε)φ`).

## 5. Lean statements (verbatim copy of `MarcoMassanedaOrtega/Main.lean`, proofs omitted)

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Local
import MarcoMassanedaOrtega.Transfer
import MarcoMassanedaOrtega.Regularization
import MarcoMassanedaOrtega.SampInt
import MarcoMassanedaOrtega.NoSampInt
import MarcoMassanedaOrtega.Inclusions
import MarcoMassanedaOrtega.Nets
import MarcoMassanedaOrtega.SamplingSufficiency
import MarcoMassanedaOrtega.SamplingNecessity
import MarcoMassanedaOrtega.InterpolationSufficiency
import MarcoMassanedaOrtega.InterpolationNecessity

/-!
# M19 — Main theorems A and B (paper, p. 865)

Blueprint: `blueprint/M19_Main.md`.

The theorems are assembled directly for general doubling weights from §§4–8:
* sampling (Theorem A): Lemma 27(b),(c) (M13), Theorem 36 (M14), Theorem 39 (M16) for `(1+ε)φ`,
  the scaling `D⁻_{cμ} = c⁻¹ D⁻_μ` (M08), and the sampling sufficiency of §5 (M15) with the
  Bessel inequality for separated sequences (M07);
* interpolation (Theorem B): Lemma 27(a) (M13), `interpolation_sufficiency` (M17), and
  `interpolation_necessity` (M18, regular weights), transferred to general doubling weights
  through the regularisation (Theorem 14 and the transfer lemmas of M08).  This is the only place
  where the regular class is needed.
`theoremA`, `theoremA_top` and `theoremB` are verbatim copies of the statements in
`comparator/statements.lean`.

All declarations are proved.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## `seqNorm` and sampling: elementary facts -/

/-- A sequence containing a sampling sequence and satisfying the Bessel (Carleson) inequality is
sampling. -/
theorem IsSampling.of_subset {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ}
    (h : IsSampling φ μ p Λ') (hsub : Λ' ⊆ Λ)
    (hB : ∃ B : ℝ≥0, ∀ f, MemFock φ μ p f → seqNorm φ p Λ f ≤ B * fockNorm φ μ p f) :
    IsSampling φ μ p Λ := by
  …

/-- For `p = ∞` a sequence containing a sampling sequence is sampling. -/
theorem IsSampling.of_subset_top {φ : ℂ → ℝ} {μ : Measure ℂ} {Λ Λ' : Set ℂ}
    (h : IsSampling φ μ ∞ Λ') (hsub : Λ' ⊆ Λ) : IsSampling φ μ ∞ Λ := by
  …

/-! ## Necessity of the density condition for sampling (strict inequality) -/

/-- The common part of the necessity in Theorem A (§4.3 (⇒), steps 3–6 of the blueprint): a
`ρ`-separated sampling sequence for `F^p_φ` has `D⁻_{Δφ}(Λ) > 1/2π`.  Theorem 36 gives
`Λ ∈ Samp F²_{(1+ε)φ}`, Theorem 39 for `((1+ε)φ, (1+ε)μ)` gives `D⁻_{(1+ε)μ}(Λ) ≥ 1/2π`, and
`D⁻_μ = (1+ε) D⁻_{(1+ε)μ}`. -/
private theorem criticalDensity_lt_lowerDensity_of_isSampling {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ} (hΛ : IsSampling φ μ p Λ)
    (hsep : IsRhoSeparated μ Λ) : criticalDensity < lowerDensity μ Λ := by
  …

/-! ## The main theorems (verbatim from `comparator/statements.lean`) -/

/-- **Theorem A, `p < ∞`** (paper, p. 865).  A sequence `Λ` is sampling for `F^p_φ`,
`1 ≤ p < ∞`, if and only if `Λ` is a finite union of `ρ`-separated sequences and contains a
`ρ`-separated subsequence `Λ'` with `D⁻_{Δφ}(Λ') > 1/2π`. -/
theorem theoremA (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (Λ : Set ℂ) :
    IsSampling φ μ p Λ ↔
      IsFiniteUnionRhoSeparated μ Λ ∧
        ∃ Λ' ⊆ Λ, IsRhoSeparated μ Λ' ∧ criticalDensity < lowerDensity μ Λ' := by
  …

/-- **Theorem A, `p = ∞`** (paper, p. 865).  A sequence `Λ` is sampling for `F^∞_φ` if and only
if it contains a `ρ`-separated subsequence `Λ'` with `D⁻_{Δφ}(Λ') > 1/2π`. -/
theorem theoremA_top (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (Λ : Set ℂ) :
    IsSampling φ μ ∞ Λ ↔
      ∃ Λ' ⊆ Λ, IsRhoSeparated μ Λ' ∧ criticalDensity < lowerDensity μ Λ' := by
  …

/-- **Theorem B** (paper, p. 865).  A sequence `Λ` is interpolating for `F^p_φ`, `p ∈ [1, ∞]`,
if and only if `Λ` is `ρ`-separated and `D⁺_{Δφ}(Λ) < 1/2π`. -/
theorem theoremB (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (Λ : Set ℂ) :
    IsInterpolating φ μ p Λ ↔ IsRhoSeparated μ Λ ∧ upperDensity μ Λ < criticalDensity := by
  …

end MMO
```

## 6. Implementation notes

- `seqNorm` and `fockNorm` are `if p = ∞ then … else …`: split with `split_ifs` / `by_cases hp : p = ∞` and
  `simp only [seqNorm, if_pos hp]`.
- In `theoremA` (⇒), `theorem39` is applied to the output of `theorem36` as is: its weight is
  `fun z ↦ (1 + ε) * φ z` and its measure `ENNReal.ofReal (1 + ε) • μ`, which is the form of `IsDoublingWeight.const_mul`
  (no `densityMeasure` rewriting is needed).
- `hp`, `hp'` of the main theorems are used (by `lemma27c`, `theorem36`, `bessel_inequality`, `seqNorm_iUnion_le`,
  `sampling_of_lowerDensity_gt`, `interpolation_sufficiency/necessity`); `hφ` by everything.

### 6.1 Implementation notes (formal proof, branch `impl/im-main`)

All six declarations of `Main.lean` are proved; no frozen statement changed. `IsSampling.of_subset` and
`IsSampling.of_subset_top` depend only on `propext`, `Classical.choice`, `Quot.sound`; the `sorryAx` in `theoremA`,
`theoremA_top`, `theoremB` comes from the upstream statements that are still `sorry` in the base of this branch
(M13 `lemma27a/b/c`, M14 `theorem36`, M17 `interpolation_sufficiency`, M18 `interpolation_necessity`), all used
exactly with their frozen statements. The frozen statements have no unused hypotheses.

**Auxiliary lemma** (`private`, in `Main.lean`): `criticalDensity_lt_lowerDensity_of_isSampling` — a `ρ`-separated
`Λ ∈ Samp F^p_φ` (`1 ≤ p ≤ ∞`) has `crit < D⁻_μ(Λ)`. It is steps 3–6 of §4.3 (⇒), shared by `theoremA` and
`theoremA_top` (§4.4 (⇒) is literally the same argument).

**Deviations from §4.**
- §4.1: the sampling constant is `max C' B` (not `max(C', B, 1)`): `0 < C' ≤ max C' B` already gives positivity.
  The lower inequality is `ENNReal.inv_mul_le_iff`; both monotonicity steps are `gcongr` (it reduces
  `↑B ≤ ↑(max C' B)` to `B ≤ max C' B` in `ℝ≥0`).
- §4.3 step 6: no case split on `lowerDensity μ Λ' = ∞`. From `crit ≤ ofReal(1+ε)⁻¹ · D⁻_μ(Λ')` (Theorem 39 after
  `lowerDensity_smul`) `ENNReal.mul_le_iff_le_inv` gives `ofReal(1+ε) · crit ≤ D⁻_μ(Λ')`, and
  `crit < ofReal(1+ε) · crit` is `ENNReal.ofReal_mul` + `ENNReal.ofReal_lt_ofReal_iff` + real arithmetic
  (`ENNReal.mul_inv_cancel` is not needed).
- §4.3 (⇐) step 2: the Bessel constants are obtained at once with `choose`; `ENNReal.ofNNReal_finsetSum` is the name
  in this Mathlib (`ENNReal.coe_finset_sum` is deprecated). The case `n = 0` needs no special treatment.
- §4.5: of `exists_regularWeight_transfer` only the `IsInterpolating` conjunct and the `upperDensity` equality are
  used, as planned.

No new paper issues beyond N19-1 … N19-5.
