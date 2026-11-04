# M19 — Main theorems A and B

**Lean file:** `MarcoMassanedaOrtega/Main.lean` (all statements, proofs `sorry`). `theoremA`, `theoremA_top`,
`theoremB` are verbatim copies (docstring and statement) of `comparator/statements.lean`, inside `namespace MMO`.

**Paper:** Theorems A and B (p. 865); the assembly is spread over §4.4–4.5 (Theorems 35, 36), §5 (sampling
sufficiency, p. 903), §6 (p. 903: "By Lemma 27(b) and Theorem 36 it will be enough to prove the following result"),
§7 (p. 905), §8 (p. 908), and Remark 5 (p. 876: the spaces do not change under regularisation).

**Statements (Lean names):** `seqNorm_mono`, `seqNorm_iUnion_le`, `IsSampling.of_subset`, `IsSampling.of_subset_top`,
`theoremA`, `theoremA_top`, `theoremB`.

**Revision after rv3 (2026-11-04).** The regular-weight layer is dropped (rv3 finding 7): `theoremA_regular`,
`theoremA_top_regular`, `theoremB_regular` are deleted. Theorem A and the sufficiency half of Theorem B are assembled
directly for general doubling weights; only the strict inequality in the necessity half of Theorem B goes through the
regular class (M18's `interpolation_necessity`) and the transfer of M08. `Main.lean` imports M07, M08, M13–M18.
Interfaces rewritten to the upstream names; `ENNReal.mul_le_mul_left` (does not exist) replaced by
`ENNReal.mul_le_mul_iff_right`.

**Depends on** (exact statements in §3; "exists" = on `main`, "pending" = being added by the named reviser):
- M00: `seqNorm`, `fockNorm`, `MemFock`, `IsSampling`, `IsInterpolating`, `IsRhoSeparated`,
  `IsFiniteUnionRhoSeparated`, `lowerDensity`, `upperDensity`, `criticalDensity`, `IsRegularWeight`,
  `densityMeasure`.
- M02 (exists): `IsDoublingWeight.const_mul`, `IsDoublingWeight.exists_isDoublingMeasure`, `IsDoublingMeasure.smul`.
- M07 (`Local.lean`): `bessel_inequality` (pending, M07 reviser; derivable from the existing `bessel`).
- M08 (`Transfer.lean`, `Regularization.lean`): `lowerDensity_smul`, `isRhoSeparated_smul_iff`,
  `exists_regularWeight_transfer` (pending, M08 reviser).
- M13 (`SampInt.lean`, exist): `lemma27a`, `lemma27b`, `lemma27c` (general doubling weights).
- M14 (`Inclusions.lean`, exists): `theorem36` (main statement).
- M15 (`SamplingSufficiency.lean`, exists): `sampling_of_lowerDensity_gt`.
- M16 (`SamplingNecessity.lean`, exists): `theorem39` (general doubling weights).
- M17: `interpolation_sufficiency` (general doubling weights). M18: `interpolation_necessity` (regular weights).
- **Mathlib** (checked with `#check`): `ENNReal.tsum_mono_subtype`, `ENNReal.tsum_iUnion_le` (finite index),
  `ENNReal.rpow_le_rpow`, `ENNReal.rpow_add_le_add_rpow` (`0 ≤ p ≤ 1`), `iSup_le_iSup_of_subset`, `biSup_mono`,
  `Finset.single_le_sum`, `ENNReal.toReal_mono`, `ENNReal.mul_le_mul_iff_right`, `ENNReal.ofReal_lt_ofReal_iff`,
  `ENNReal.mul_inv_cancel`, `ENNReal.ofReal_mul`, `smul_smul`.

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
  that the densities do not change when `ρ` is replaced by a comparable function (§3.1 below; M08 `density_smul`).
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
   `exists_regularWeight_transfer` (README §2.7). The former wrappers `theoremA_regular`, `theoremA_top_regular`,
   `theoremB_regular` would only add statements to prove (rv3 finding 7).
2. **Sets, not sequences** (README §2.3). "Subsequence `Λ'`" is `Λ' ⊆ Λ`.
3. **Elementary facts** on `seqNorm` and `IsSampling` are stated here (`seqNorm_mono`, `seqNorm_iUnion_le`,
   `IsSampling.of_subset`, `IsSampling.of_subset_top`); the Bessel inequality itself is M07's. The M07 reviser is
   adding a `seqNorm` API (monotone in the set, subadditive under unions); if it adds lemmas with the names
   `seqNorm_mono` or `seqNorm_iUnion_le`, the copies here must be deleted at merge (the statements are those of §5).
4. The density scaling and the comparable-radius lemma are M08's (`density_smul`); their proofs are recorded in §3.1
   because the strict inequality in Theorem A depends on them.

## 3. Interface: needed from other modules

All names are the upstream names. "exists": on `main` with exactly this statement; "pending": being added by the
named reviser with exactly this statement (as requested here).

```lean
-- M07 `Local.lean` (pending, M07 reviser): Bessel (Carleson) inequality per weight, from `bessel` (exists)
-- and `isRhoSeparated_iff`, with `B := (ofReal C).toNNReal`.
theorem bessel_inequality {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) :
    ∃ B : ℝ≥0, ∀ f : ℂ → ℂ, MemFock φ μ p f → seqNorm φ p Λ f ≤ B * fockNorm φ μ p f

-- M08 `Transfer.lean`, `Regularization.lean` (pending, M08 reviser). `lowerDensity_smul` is the second conjunct
-- of the existing `density_smul`; `isRhoSeparated_smul_iff` follows from `isRhoSeparated_iff_of_massRadius_le`
-- and `massRadius_smul_comparison`; the transfer from `theorem14_regular`, `IsComparableWeight.{isSampling_iff,
-- isInterpolating_iff}`, `remark5` and `isRhoSeparated_iff_of_massRadius_le`.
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

-- M13 `SampInt.lean` (exist).
theorem lemma27a {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsInterpolating φ μ p Λ) :
    IsRhoSeparated μ Λ
theorem lemma27c {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hp' : p ≠ ∞) (h : IsSampling φ μ p Λ) :
    IsFiniteUnionRhoSeparated μ Λ
theorem lemma27b {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsSampling φ μ p Λ) :
    ∃ Λ' ⊆ Λ, IsRhoSeparated μ Λ' ∧ IsSampling φ μ p Λ'

-- M14 `Inclusions.lean` (exists; main statement).
theorem theorem36 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (Λ : Set ℂ) (hΛ : IsSampling φ μ p Λ) (hsep : IsRhoSeparated μ Λ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p' : ℝ≥0∞, 1 ≤ p' →
      IsSampling (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p' Λ

-- M15 `SamplingSufficiency.lean` (exists).
theorem sampling_of_lowerDensity_gt {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) (hΛ : criticalDensity < lowerDensity μ Λ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : IsSampling φ μ p Λ

-- M16 `SamplingNecessity.lean` (exists).
theorem theorem39 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hsep : IsRhoSeparated μ Λ) (hΛ : IsSampling φ μ 2 Λ) : criticalDensity ≤ lowerDensity μ Λ
```

**No longer needed** (requested by earlier versions of this module): `IsRegularWeight.const_mul`,
`densityMeasure_const_mul` (M08/M11), `sampling_sufficiency` (now M15's `sampling_of_lowerDensity_gt`), the
regular-weight forms of `lemma27a/b/c` and of `theorem39`. Of `exists_regularWeight_transfer` only the conjuncts (I)
(interpolation) and the upper-density half of (D) are used; the full statement is kept as requested of M08.

**Remaining mismatches.** `bessel_inequality`, `lowerDensity_smul`, `isRhoSeparated_smul_iff`,
`exists_regularWeight_transfer` are pending (M07, M08 revisers). Possible name clash: `seqNorm_mono`,
`seqNorm_iUnion_le` (declared here) with the `seqNorm` API being added to M07 (§2.3).

### 3.1 Proof of the density scaling (for M08)

**Comparable radius functions.** Let `ν` be any measure, `Λ` any set, `ρ₁, ρ₂ : ℂ → ℝ` with
`A⁻¹ρ₁ ≤ ρ₂ ≤ Aρ₁` (`A ≥ 1`, `ρ₁ > 0`), and `Q(z, t) := #(Λ ∩ D̄(z, t))/ν(D(z, t))`. Put
`f_i(r) := ⨆_z Q(z, rρ_i(z))`. Then `limsup_{r→∞} f₁ = limsup_{r→∞} f₂` (and the same with `⨅_z` and `liminf`).
*Proof.* For each `z`, `rρ₂(z) = sρ₁(z)` with `s := rρ₂(z)/ρ₁(z) ∈ [r/A, rA]`. So
`f₂(r) ≤ U(r/A) := ⨆_{s ≥ r/A} f₁(s)`, and `limsup f₂ ≤ inf_r U(r/A) = inf_r U(r) = limsup f₁`
(`Filter.limsup_eq_iInf_iSup` on `atTop`, sets `Ici`). Swapping `ρ₁, ρ₂` gives equality. For the lower density:
`⨅_z Q(z, rρ₂(z)) ≥ L(r/A) := ⨅_{s ≥ r/A} ⨅_z Q(z, sρ₁(z))` and `liminf = sup_r L(r)`. ∎
No doubling is needed here (M08 `densityWith_eq_of_comparable`).

**`upperDensity_smul`, `lowerDensity_smul`.** With `ν := ofReal c • μ` (`c > 0`), `ρ_ν ≃ ρ_μ`
(`massRadius_smul_comparison`). `densityQuot ν Λ r z = #(…)/(ofReal c · μ(D(z, rρ_ν(z)))) =
(ofReal c)⁻¹ · Q_μ(z, rρ_ν(z))` (`ENNReal.mul_inv`, `c ≠ 0, ∞`). Pull `(ofReal c)⁻¹` out of `⨆`/`⨅` and
`limsup`/`liminf` (`ENNReal.mul_iSup`, `ENNReal.mul_iInf_of_ne`, `ENNReal.limsup_const_mul_of_ne_top`,
`ENNReal.liminf_const_mul_of_ne_top`), then apply the comparable-radius lemma with `ρ₁ = ρ_μ`, `ρ₂ = ρ_ν`. ∎

**`isRhoSeparated_smul_iff`.** If `|a−b| ≥ δ max(ρ_μ(a), ρ_μ(b))` then `|a−b| ≥ (δ/A) max(ρ_ν(a), ρ_ν(b))`, and
conversely. ∎

## 4. Detailed proofs

Throughout, `(φ, μ)` is a doubling weight, `hμ : IsDoublingMeasure μ Cd` (`IsDoublingWeight.exists_isDoublingMeasure`),
`crit := criticalDensity = ofReal(1/2π)`.

### 4.1 `seqNorm_mono` (`Λ ⊆ Λ'`, any `p`)
- `p = ∞`: `⨆_{a∈Λ} x_a ≤ ⨆_{a∈Λ'} x_a` (`iSup_le_iSup_of_subset`/`biSup_mono`), `x_a := ofReal(|v(a)|e^{−φ(a)})`.
- `p ≠ ∞`, `q := p.toReal ≥ 0`: `Σ_{a:Λ} x_a^q ≤ Σ_{a:Λ'} x_a^q` (`ENNReal.tsum_mono_subtype`) and `t ↦ t^{1/q}` is
  monotone (`ENNReal.rpow_le_rpow`, `1/q ≥ 0`; for `q = 0` the exponent is `0`). ∎

### 4.2 `seqNorm_iUnion_le` (`1 ≤ p`, `Λs : Fin n → Set ℂ`)
- `p = ∞`: every `a ∈ ⋃ Λs i` lies in some `Λs i`, so `x_a ≤ ⨆_{Λs i} x ≤ Σ_i ⨆_{Λs i} x` (`Finset.single_le_sum`);
  `iSup₂_le`.
- `p ≠ ∞`: `q := p.toReal ≥ 1` (`ENNReal.toReal_mono`, `1 ≤ p`). `Σ_{⋃Λs i} x^q ≤ Σ_i S_i` with
  `S_i := Σ_{Λs i} x^q` (`ENNReal.tsum_iUnion_le`), and `(Σ_i S_i)^{1/q} ≤ Σ_i S_i^{1/q}` by induction on `n` from
  `ENNReal.rpow_add_le_add_rpow` (`0 ≤ 1/q ≤ 1`). ∎

### 4.3 `IsSampling.of_subset`
Let `C'` be a sampling constant of `Λ'` and `B` the Bessel constant of `Λ`; `C := max(C', B, 1) > 0`. For
`f ∈ F^p_φ`: `fockNorm f ≤ C' seqNorm Λ' f ≤ C' seqNorm Λ f ≤ C seqNorm Λ f` (`seqNorm_mono`); for `p ≠ ∞`,
`seqNorm Λ f ≤ B fockNorm f ≤ C fockNorm f`, i.e. `C⁻¹ seqNorm Λ f ≤ fockNorm f` (multiply by `C⁻¹` and use
`ENNReal.mul_le_mul_iff_right` with `C ≠ 0, ∞`, or `ENNReal.inv_mul_le_iff`). ∎

### 4.4 `IsSampling.of_subset_top`
For `p = ∞` the condition `p ≠ ∞ → …` is vacuous; `fockNorm f ≤ C' seqNorm ∞ Λ' f ≤ C' seqNorm ∞ Λ f`. ∎

### 4.5 `theoremA` (`1 ≤ p < ∞`, general doubling weights)

**(⇒)** Let `Λ ∈ Samp F^p_φ`.
1. `lemma27c hφ hp hp'`: `IsFiniteUnionRhoSeparated μ Λ`.
2. `lemma27b hφ hp`: `Λ' ⊆ Λ`, `ρ`-separated, `Λ' ∈ Samp F^p_φ`.
3. `theorem36 φ μ hφ p hp Λ'`: `ε > 0` with `IsSampling ((1+ε)φ) (ofReal(1+ε) • μ) 2 Λ'` (take `p' = 2`).
4. `μ₁ := ofReal(1+ε) • μ`; `((1+ε)φ, μ₁)` is a doubling weight (`IsDoublingWeight.const_mul`); `Λ'` is
   `ρ_{μ₁}`-separated (`isRhoSeparated_smul_iff hμ (1+ε)`).
5. `theorem39` for `((1+ε)φ, μ₁)`: `crit ≤ lowerDensity μ₁ Λ'`.
6. `lowerDensity_smul hμ (1+ε)`: `lowerDensity μ₁ Λ' = ofReal(1+ε)⁻¹ · lowerDensity μ Λ'`, so
   `lowerDensity μ Λ' = ofReal(1+ε) · lowerDensity μ₁ Λ' ≥ ofReal(1+ε) · crit = ofReal((1+ε)/2π) > ofReal(1/2π) = crit`
   (`ENNReal.mul_inv_cancel`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_lt_ofReal_iff`; if the lower density is `∞` the
   inequality is trivial). So `crit < lowerDensity μ Λ'`.

**(⇐)** Let `Λ = ⋃_{i<n} Λ_i` with `Λ_i` separated, and `Λ' ⊆ Λ` separated with `crit < lowerDensity μ Λ'`.
1. `sampling_of_lowerDensity_gt hφ`: `Λ' ∈ Samp F^p_φ`.
2. `bessel_inequality hφ hp`: `B_i` for each `Λ_i`; `seqNorm_iUnion_le` gives
   `seqNorm φ p Λ f ≤ Σ_i seqNorm φ p Λ_i f ≤ (Σ_i B_i) fockNorm f` for `f ∈ F^p_φ` (`Finset.sum_mul`).
3. `IsSampling.of_subset` with `B := Σ_i B_i`. ∎
(The case `n = 0`, `Λ = ∅`, cannot occur on this side: `lowerDensity μ ∅ = 0`.)

### 4.6 `theoremA_top`
**(⇒)** As 4.5 (⇒) steps 2–6 with `p = ∞` (`lemma27b` and `theorem36` hold for `p = ∞`; `1 ≤ ∞`).
**(⇐)** `sampling_of_lowerDensity_gt hφ` (`p = ∞`) and `IsSampling.of_subset_top`. ∎

### 4.7 `theoremB`
**(⇐)** `interpolation_sufficiency hφ hsep hD p hp` (M17). ∎
**(⇒)** Let `Λ ∈ Int F^p_φ`.
1. `lemma27a hφ hp`: `IsRhoSeparated μ Λ`.
2. `exists_regularWeight_transfer φ μ hφ`: `ψ, w, Cd', K` with `hreg : IsRegularWeight ψ w Cd' K`, (I) and (D).
   By (I), `IsInterpolating ψ (densityMeasure w) p Λ`; `interpolation_necessity hreg hp` (M18) gives
   `upperDensity (densityMeasure w) Λ < crit`, and by (D) `upperDensity μ Λ = upperDensity (densityMeasure w) Λ < crit`.
∎

How the strict inequalities arise: interpolation — from the auxiliary sequence of M18 (`D⁺(Λ) ≤ 1/2π − D⁻(Γ)`), not
from a `(1±ε)` perturbation; sampling — from Theorem 36 (`Λ' ∈ Samp F²_{(1+ε)φ}`) and the scaling
`D⁻_μ = (1+ε)D⁻_{(1+ε)μ} ≥ (1+ε)/2π`. Sufficiency (M15, M17) uses the strict hypotheses through `(1−ε)` perturbations
(nets for `(1−2ε)φ`, Theorem 41's `(1−ε)φ`).

## 5. Lean statements (verbatim from the scaffold)

```lean
theorem seqNorm_mono {φ : ℂ → ℝ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ} (h : Λ ⊆ Λ') (v : ℂ → ℂ) :
    seqNorm φ p Λ v ≤ seqNorm φ p Λ' v := sorry

theorem seqNorm_iUnion_le {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {n : ℕ} (Λs : Fin n → Set ℂ)
    (v : ℂ → ℂ) : seqNorm φ p (⋃ i, Λs i) v ≤ ∑ i, seqNorm φ p (Λs i) v := sorry

theorem IsSampling.of_subset {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ}
    (h : IsSampling φ μ p Λ') (hsub : Λ' ⊆ Λ)
    (hB : ∃ B : ℝ≥0, ∀ f, MemFock φ μ p f → seqNorm φ p Λ f ≤ B * fockNorm φ μ p f) :
    IsSampling φ μ p Λ := sorry

theorem IsSampling.of_subset_top {φ : ℂ → ℝ} {μ : Measure ℂ} {Λ Λ' : Set ℂ}
    (h : IsSampling φ μ ∞ Λ') (hsub : Λ' ⊆ Λ) : IsSampling φ μ ∞ Λ := sorry

/-- **Theorem A, `p < ∞`** (paper, p. 865). … (docstring as in `comparator/statements.lean`) -/
theorem theoremA (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (Λ : Set ℂ) :
    IsSampling φ μ p Λ ↔
      IsFiniteUnionRhoSeparated μ Λ ∧
        ∃ Λ' ⊆ Λ, IsRhoSeparated μ Λ' ∧ criticalDensity < lowerDensity μ Λ' := sorry

theorem theoremA_top (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (Λ : Set ℂ) :
    IsSampling φ μ ∞ Λ ↔
      ∃ Λ' ⊆ Λ, IsRhoSeparated μ Λ' ∧ criticalDensity < lowerDensity μ Λ' := sorry

theorem theoremB (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (Λ : Set ℂ) :
    IsInterpolating φ μ p Λ ↔ IsRhoSeparated μ Λ ∧ upperDensity μ Λ < criticalDensity := sorry
```

## 6. Implementation notes

- `seqNorm` and `fockNorm` are `if p = ∞ then … else …`: split with `split_ifs` / `by_cases hp : p = ∞` and
  `simp only [seqNorm, if_pos hp]`.
- In `theoremA` (⇒), `theorem39` is applied to the output of `theorem36` as is: its weight is
  `fun z ↦ (1 + ε) * φ z` and its measure `ENNReal.ofReal (1 + ε) • μ`, which is the form of `IsDoublingWeight.const_mul`
  (no `densityMeasure` rewriting is needed any more).
- `hp`, `hp'` of the main theorems are used (by `lemma27c`, `theorem36`, `bessel_inequality`,
  `sampling_of_lowerDensity_gt`, `interpolation_sufficiency/necessity`); `hφ` by everything.
- If M08 provides the transfer as separate lemmas (not packaged), only 4.7 (⇒) changes: it needs `IsInterpolating`
  to transfer to the regular weight and `upperDensity` to be equal.
