# M19 — Main theorems A and B

**Lean file:** `MarcoMassanedaOrtega/Main.lean` (all statements, proofs `sorry`). `theoremA`, `theoremA_top`,
`theoremB` are verbatim copies (docstring and statement) of `comparator/statements.lean`, inside `namespace MMO`.

**Paper:** Theorems A and B (p. 865); the assembly is spread over §4.4–4.5 (Theorems 35, 36), §5 (sampling
sufficiency, p. 903), §6 (p. 903: "By Lemma 27(b) and Theorem 36 it will be enough to prove the following result"),
§7 (p. 905), §8 (p. 908), and Remark 5 (p. 876: the spaces do not change under regularisation).

**Statements (Lean names):** `seqNorm_mono`, `seqNorm_iUnion_le`, `IsSampling.of_subset`, `IsSampling.of_subset_top`,
`theoremA_regular`, `theoremA_top_regular`, `theoremB_regular`, `theoremA`, `theoremA_top`, `theoremB`.

**Depends on:**
- M00: `seqNorm`, `fockNorm`, `MemFock`, `IsSampling`, `IsInterpolating`, `IsRhoSeparated`,
  `IsFiniteUnionRhoSeparated`, `lowerDensity`, `upperDensity`, `criticalDensity`, `IsRegularWeight`,
  `densityMeasure`.
- Main statements (comparator): `theorem36` (M14).
- M17: `interpolation_sufficiency`. M18: `interpolation_necessity`.
- Other modules (exact statements in §3): M07 `bessel_inequality`; M08 `exists_regularWeight_transfer`,
  `lowerDensity_smul`, `isRhoSeparated_smul_iff`; M11 `IsRegularWeight.const_mul`, `densityMeasure_const_mul`;
  M13 `lemma27a`, `lemma27b`, `lemma27c`; M15 `sampling_sufficiency`; M16 `theorem39`.
- **Mathlib** (checked with `grep`): `ENNReal.tsum_mono_subtype`, `ENNReal.tsum_iUnion_le` (finite index),
  `ENNReal.rpow_le_rpow`, `ENNReal.rpow_add_le_add_rpow` (`0 ≤ p ≤ 1`), `iSup_le_iSup_of_subset`, `biSup_mono`,
  `Finset.single_le_sum`, `ENNReal.toReal_mono`, `ENNReal.mul_le_mul_left`, `ENNReal.ofReal_lt_ofReal_iff`,
  `ENNReal.inv_mul_cancel`, `ENNReal.mul_inv`, `smul_smul`, `ENNReal.ofReal_mul`, `ENNReal.limsup_const_mul_of_ne_top`,
  `ENNReal.liminf_const_mul_of_ne_top`, `ENNReal.mul_iSup`, `ENNReal.mul_iInf_of_ne`, `Filter.limsup_eq_iInf_iSup`.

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
  that the densities do not change when `ρ` is replaced by a comparable function (§3 below). Implicit in the paper.
  (Theorem 39 itself, M16, has the coordinator's B9/B10: references to Lemmas 37/38 swapped, radius
  `t − ε(t) − ε(t − ε(t))`.)
- **[NOTEBOOK N19-3 (G)] Regularisation (Remark 5).** "The spaces of functions and sequences considered do not change":
  this covers `F^p`, `ℓ^p`, `Int`, `Samp`, `ρ`-separation and finite unions of separated sequences, all because
  `|ψ − φ| ≤ C` and `ρ_ψ ≃ ρ_φ` (Theorem 14). For `Samp` with `p < ∞` both inequalities transfer with modified
  constants. Implicit; M08's `exists_regularWeight_transfer`.
- **[NOTEBOOK N19-4 (G)] Weight bookkeeping** in §7 (M17 N17-12: `(1+ε')(1−ε) = 1`) and §8 (M18 N18-5/N18-6: the
  reduction to `p = 2` loses `(1+η)`, harmless for `≤`).
- **[NOTEBOOK N19-5 (remark)] Theorem A for `p = ∞`** has, correctly, no "finite union" condition (e.g. `Λ = ℂ` is
  `F^∞`-sampling but not locally finite); Theorem A for `p < ∞` needs it (Lemma 27(c)).

## 2. Design decisions

1. **Two layers.** `theoremA_regular`, `theoremA_top_regular`, `theoremB_regular` for regular weights
   (`IsRegularWeight φ w Cd K`, `μ = densityMeasure w`), assembled from M13–M18; the main theorems for general doubling
   weights by the transfer of M08 (README §2.7).
2. **Sets, not sequences** (README §2.3). "Subsequence `Λ'`" is `Λ' ⊆ Λ`.
3. **Elementary facts** on `seqNorm` and `IsSampling` are proved here (`seqNorm_mono`, `seqNorm_iUnion_le`,
   `IsSampling.of_subset`, `IsSampling.of_subset_top`); the Bessel inequality itself is M07's.
4. The density scaling and the comparable-radius lemma are requested from M08 (§3); their proofs are given below
   because the strict inequality in Theorem A depends on them.

## 3. Interface: needed from other modules

Type-checked in a scratch file against the current scaffold.

```lean
/-- (M07, agent analytic) **Bessel (Carleson) inequality** for separated sequences. -/
theorem bessel_inequality {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) :
    ∃ B : ℝ≥0, ∀ f : ℂ → ℂ, MemFock φ μ p f → seqNorm φ p Λ f ≤ B * fockNorm φ μ p f

/-- (M08, agent regular) **Regularisation and transfer** (Theorem 14, Remark 5). -/
theorem exists_regularWeight_transfer (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) :
    ∃ (ψ w : ℂ → ℝ) (Cd : ℝ≥0) (K : ℝ), IsRegularWeight ψ w Cd K ∧
      (∀ p Λ, IsInterpolating φ μ p Λ ↔ IsInterpolating ψ (densityMeasure w) p Λ) ∧
      (∀ p Λ, IsSampling φ μ p Λ ↔ IsSampling ψ (densityMeasure w) p Λ) ∧
      (∀ Λ, IsRhoSeparated μ Λ ↔ IsRhoSeparated (densityMeasure w) Λ) ∧
      ∀ Λ, upperDensity (densityMeasure w) Λ = upperDensity μ Λ ∧
        lowerDensity (densityMeasure w) Λ = lowerDensity μ Λ

/-- (M08, agent regular) Densities of `c • μ` (also `upperDensity_smul`, see M17/M18). -/
theorem lowerDensity_smul {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {c : ℝ}
    (hc : 0 < c) (Λ : Set ℂ) :
    lowerDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * lowerDensity μ Λ
theorem isRhoSeparated_smul_iff {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {c : ℝ} (hc : 0 < c) (Λ : Set ℂ) :
    IsRhoSeparated (ENNReal.ofReal c • μ) Λ ↔ IsRhoSeparated μ Λ

/-- (M11 or M08, agent regular) -/
theorem IsRegularWeight.const_mul {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) {c : ℝ} (hc : 0 < c) :
    ∃ K' : ℝ, IsRegularWeight (fun z ↦ c * φ z) (fun z ↦ c * w z) Cd K'
theorem densityMeasure_const_mul (w : ℂ → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    densityMeasure (fun z ↦ c * w z) = ENNReal.ofReal c • densityMeasure w

/-- (M13, agent weak) **Lemma 27(a), (b), (c).** -/
theorem lemma27a {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ} (hΛ : IsInterpolating φ (densityMeasure w) p Λ) :
    IsRhoSeparated (densityMeasure w) Λ
theorem lemma27b {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ} (hΛ : IsSampling φ (densityMeasure w) p Λ) :
    ∃ Λ' ⊆ Λ, IsRhoSeparated (densityMeasure w) Λ' ∧ IsSampling φ (densityMeasure w) p Λ'
theorem lemma27c {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {Λ : Set ℂ}
    (hΛ : IsSampling φ (densityMeasure w) p Λ) : IsFiniteUnionRhoSeparated (densityMeasure w) Λ

/-- (M15, agent incl) **Sampling sufficiency** (§5, including the passage `F^∞ → F^p` of Theorem 36(b),(c)). -/
theorem sampling_sufficiency {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    {Λ : Set ℂ} (hsep : IsRhoSeparated (densityMeasure w) Λ)
    (hD : criticalDensity < lowerDensity (densityMeasure w) Λ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    IsSampling φ (densityMeasure w) p Λ

/-- (M16, agent incl) **Theorem 39.** -/
theorem theorem39 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    {Λ : Set ℂ} (hsep : IsRhoSeparated (densityMeasure w) Λ)
    (hΛ : IsSampling φ (densityMeasure w) 2 Λ) :
    criticalDensity ≤ lowerDensity (densityMeasure w) Λ
```

### 3.1 Proof of the density scaling (for M08)

**Comparable radius functions.** Let `ν` be any measure, `Λ` any set, `ρ₁, ρ₂ : ℂ → ℝ` with
`A⁻¹ρ₁ ≤ ρ₂ ≤ Aρ₁` (`A ≥ 1`, `ρ₁ > 0`), and `Q(z, t) := #(Λ ∩ D̄(z, t))/ν(D(z, t))`. Put
`f_i(r) := ⨆_z Q(z, rρ_i(z))`. Then `limsup_{r→∞} f₁ = limsup_{r→∞} f₂` (and the same with `⨅_z` and `liminf`).
*Proof.* For each `z`, `rρ₂(z) = sρ₁(z)` with `s := rρ₂(z)/ρ₁(z) ∈ [r/A, rA]`. So
`f₂(r) ≤ U(r/A) := ⨆_{s ≥ r/A} f₁(s)`, and `limsup f₂ ≤ inf_r U(r/A) = inf_r U(r) = limsup f₁`
(`Filter.limsup_eq_iInf_iSup` on `atTop`, sets `Ici`). Swapping `ρ₁, ρ₂` gives equality. For the lower density:
`⨅_z Q(z, rρ₂(z)) ≥ L(r/A) := ⨅_{s ≥ r/A} ⨅_z Q(z, sρ₁(z))` and `liminf = sup_r L(r)`. ∎
No doubling is needed here.

**`upperDensity_smul`, `lowerDensity_smul`.** With `ν := ofReal c • μ` (`c > 0`), `ρ_ν ≃ ρ_μ`
(`massRadius_smul_comparison`). `densityQuot ν Λ r z = #(…)/(ofReal c · μ(D(z, rρ_ν(z)))) =
(ofReal c)⁻¹ · Q_μ(z, rρ_ν(z))` (`ENNReal.mul_inv`, `c ≠ 0, ∞`). Pull `(ofReal c)⁻¹` out of `⨆`/`⨅` and
`limsup`/`liminf` (`ENNReal.mul_iSup`, `ENNReal.mul_iInf_of_ne`, `ENNReal.limsup_const_mul_of_ne_top`,
`ENNReal.liminf_const_mul_of_ne_top`), then apply the comparable-radius lemma with `ρ₁ = ρ_μ`, `ρ₂ = ρ_ν`. ∎

**`isRhoSeparated_smul_iff`.** If `|a−b| ≥ δ max(ρ_μ(a), ρ_μ(b))` then `|a−b| ≥ (δ/A) max(ρ_ν(a), ρ_ν(b))`, and
conversely. ∎

## 4. Detailed proofs

### 4.1 `seqNorm_mono` (`Λ ⊆ Λ'`, any `p`)
- `p = ∞`: `⨆_{a∈Λ} x_a ≤ ⨆_{a∈Λ'} x_a` (`iSup_le_iSup_of_subset`), `x_a := ofReal(|v(a)|e^{−φ(a)})`.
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
`seqNorm Λ f ≤ B fockNorm f ≤ C fockNorm f`, i.e. `C⁻¹ seqNorm Λ f ≤ fockNorm f` (`ENNReal.mul_le_mul_left`,
`C ≠ 0, ∞`). ∎

### 4.4 `IsSampling.of_subset_top`
For `p = ∞` the condition `p ≠ ∞ → …` is vacuous; `fockNorm f ≤ C' seqNorm ∞ Λ' f ≤ C' seqNorm ∞ Λ f`. ∎

### 4.5 `theoremA_regular` (`1 ≤ p < ∞`)
Write `μ := densityMeasure w`, `crit := criticalDensity = ofReal(1/2π)`.

**(⇒)** Let `Λ ∈ Samp F^p_φ`.
1. `lemma27c`: `IsFiniteUnionRhoSeparated μ Λ`.
2. `lemma27b`: `Λ' ⊆ Λ`, `ρ`-separated, `Λ' ∈ Samp F^p_φ`.
3. `theorem36` (`hφ.doublingWeight`, `p`, `hp`, `Λ'`): `ε > 0` with
   `IsSampling ((1+ε)φ) (ofReal(1+ε) • μ) 2 Λ'`.
4. `IsRegularWeight.const_mul`: `((1+ε)φ, (1+ε)w)` regular with `(Cd, K')`, and
   `densityMeasure ((1+ε)w) = ofReal(1+ε) • μ =: μ₁` (`densityMeasure_const_mul`). `Λ'` is `ρ_{μ₁}`-separated
   (`isRhoSeparated_smul_iff`, `hμ`).
5. `theorem39`: `crit ≤ lowerDensity μ₁ Λ'`.
6. `lowerDensity_smul`: `lowerDensity μ Λ' = ofReal(1+ε) · lowerDensity μ₁ Λ' ≥ ofReal(1+ε) crit
   = ofReal((1+ε)/2π) > ofReal(1/2π) = crit` (`ENNReal.ofReal_mul`, `ENNReal.ofReal_lt_ofReal_iff`). (If the lower
   density is `∞` the inequality is trivial.) So `crit < lowerDensity μ Λ'`.

**(⇐)** Let `Λ = ⋃_{i<n} Λ_i` with `Λ_i` separated, and `Λ' ⊆ Λ` separated with `crit < lowerDensity μ Λ'`.
1. `sampling_sufficiency`: `Λ' ∈ Samp F^p_φ`.
2. `bessel_inequality` (`hφ.doublingWeight`): `B_i` for each `Λ_i`; `seqNorm_iUnion_le` gives
   `seqNorm φ p Λ f ≤ Σ_i seqNorm φ p Λ_i f ≤ (Σ_i B_i) fockNorm f` for `f ∈ F^p_φ`.
3. `IsSampling.of_subset` with `B := Σ_i B_i`. ∎
(The case `n = 0`, `Λ = ∅`, cannot occur on this side: `lowerDensity μ ∅ = 0`.)

### 4.6 `theoremA_top_regular`
**(⇒)** As 4.5 (⇒) steps 2–6 with `p = ∞` (`lemma27b` and `theorem36` hold for `p = ∞`).
**(⇐)** `sampling_sufficiency` (`p = ∞`) and `IsSampling.of_subset_top`. ∎

### 4.7 `theoremB_regular`
**(⇒)** `lemma27a` and `interpolation_necessity` (M18). **(⇐)** `interpolation_sufficiency` (M17). ∎

### 4.8 The main theorems (general doubling weights)
`exists_regularWeight_transfer φ μ hφ` gives `ψ, w, Cd, K` with `IsRegularWeight ψ w Cd K` and, for
`ν := densityMeasure w`: (I) `Int` equivalences, (S) `Samp` equivalences, (Sep) separation equivalences, (D) equal
densities. Then:
- `IsFiniteUnionRhoSeparated μ Λ ↔ IsFiniteUnionRhoSeparated ν Λ`: unfold (`∃ n Λs, (∀ i, sep (Λs i)) ∧ Λ = ⋃`) and
  use (Sep) for each `Λs i`.
- `theoremA`: `IsSampling φ μ p Λ ↔ IsSampling ψ ν p Λ` (S) `↔` (`theoremA_regular`) the condition for `ν` `↔`
  the condition for `μ` (finite unions as above, (Sep) for `Λ'`, (D) for `lowerDensity`).
- `theoremA_top`: same with `theoremA_top_regular`.
- `theoremB`: (I), `theoremB_regular`, (Sep), (D). ∎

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

theorem theoremA_regular {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ∞) (Λ : Set ℂ) :
    IsSampling φ (densityMeasure w) p Λ ↔
      IsFiniteUnionRhoSeparated (densityMeasure w) Λ ∧
        ∃ Λ' ⊆ Λ, IsRhoSeparated (densityMeasure w) Λ' ∧
          criticalDensity < lowerDensity (densityMeasure w) Λ' := sorry

theorem theoremA_top_regular {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (Λ : Set ℂ) :
    IsSampling φ (densityMeasure w) ∞ Λ ↔
      ∃ Λ' ⊆ Λ, IsRhoSeparated (densityMeasure w) Λ' ∧
        criticalDensity < lowerDensity (densityMeasure w) Λ' := sorry

theorem theoremB_regular {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (Λ : Set ℂ) :
    IsInterpolating φ (densityMeasure w) p Λ ↔
      IsRhoSeparated (densityMeasure w) Λ ∧
        upperDensity (densityMeasure w) Λ < criticalDensity := sorry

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
- In `theoremA_regular` (⇒), the rewriting `densityMeasure (fun z ↦ (1+ε) * w z) = ofReal (1+ε) • densityMeasure w`
  must be done before applying `theorem39` to the output of `theorem36` (whose measure is
  `ENNReal.ofReal (1 + ε) • μ`).
- `hp`, `hp'` of the main theorems are used (by `lemma27c`, `theorem36`, `bessel_inequality`, `sampling_sufficiency`,
  `interpolation_sufficiency/necessity`); `hφ` by the transfer.
- If M08 provides the transfer as separate lemmas (not packaged), only 4.8 changes.
