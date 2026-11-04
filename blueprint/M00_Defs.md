# M00 — Definitions, main statements, conventions

**Lean files:** `MarcoMassanedaOrtega/Defs.lean` (statement-level, imports only Mathlib),
`MarcoMassanedaOrtega/Basic.lean` (shared internal definitions), `MarcoMassanedaOrtega/Bridge.lean`
(`MMO.* = OC.*`), `comparator/statements.lean` (main statements).

**Paper:** pp. 862–865 (introduction, Definitions 1–4, Theorems A, B, C), p. 868 (Definition 5, `D^r(z)`, `σ`).

---

## 1. Definitions in `Defs.lean`, with a faithfulness check

### 1.1 Weights
- `IsSubharmonicWeight Ω φ μ` (copied verbatim from MR1949832): `φ` continuous on `Ω`, `μ` locally finite and carried by
  `Ω`, `∫ φ Δχ dm = ∫ χ dμ` for test functions `χ`.
- `IsDoublingWith μ C`: `μ(D(z,2r)) ≤ C μ(D(z,r))` for all `z`, `r > 0` (Definition 5, p. 868; the paper's `C_μ` is the infimum of such `C`).
- `IsDoubling μ := ∃ C, IsDoublingWith μ C` (definitionally equal to `OC.IsDoubling`).
- `IsDoublingWeight φ μ`: `IsSubharmonicWeight univ φ μ ∧ IsDoubling μ ∧ μ ≠ 0`.

**Paper vs. Lean.** The paper takes `φ` subharmonic, "nonharmonic", with `Δφ` doubling (p. 862). Its Riesz measure `Δφ` is then a
nonzero locally finite doubling measure. The paper's `φ` is automatically continuous: locally it is a harmonic function
plus the log-potential of a doubling measure, which is Hölder continuous ([Chr91, Lemma 2.8], quoted on p. 876). So
requiring continuity is no loss (NOTEBOOK D-entry). Conversely every `IsDoublingWeight` is subharmonic (continuous with
positive distributional Laplacian).

### 1.2 `ρ`, `σ`, the spaces
- `massRadius μ z = sInf {r > 0 : μ(D(z,r)) ≥ 1}` (copied from MR1949832). For a nonzero doubling `μ`, `r ↦ μ(D(z,r))` is
  continuous and strictly increasing from `0` to `∞`, so `μ(D(z, ρ(z))) = 1` (M02 `measure_ball_massRadius`). This is the paper's `ρ`.
- `sigmaMeasure μ = ρ⁻² dm` (the paper's `dσ`, p. 868).
- `fockNorm φ μ p f`: for `p < ∞`, `eLpNorm (f e^{-φ}) p σ = (∫ |f|^p e^{-pφ} ρ⁻² dm)^{1/p}`; for `p = ∞`, `sup_z |f(z)| e^{-φ(z)}`
  (p. 862). `MemFock φ μ p f := Differentiable ℂ f ∧ fockNorm φ μ p f < ∞`.
- `seqNorm φ p Λ v`: `(∑_{λ ∈ Λ} |v_λ|^p e^{-pφ(λ)})^{1/p}`, resp. `sup_{λ∈Λ} |v_λ| e^{-φ(λ)}` (Definition 1, p. 864).

### 1.3 Interpolation, sampling, separation, densities
- `IsInterpolating φ μ p Λ` (Definition 1): every `v` with finite `ℓ^p_φ(Λ)` norm is `f|Λ` with `f ∈ F^p_φ`.
  The interpolation constant `M(Λ)` (p. 864, via the closed graph theorem) is a *lemma* (M13), not part of the definition.
- `IsSampling φ μ p Λ` (Definition 2): `∃ C > 0, ∀ f ∈ F^p_φ, (p ≠ ∞ → C⁻¹‖f|Λ‖ ≤ ‖f‖) ∧ ‖f‖ ≤ C‖f|Λ‖`.
  For `p = ∞` only the right inequality is required, exactly as printed (the left one is automatic there).
- `IsRhoSeparated μ Λ` (Definition 3): `∃ δ > 0, |λ − λ'| ≥ δ max(ρ(λ), ρ(λ'))` for `λ ≠ λ'`.
- `IsFiniteUnionRhoSeparated μ Λ`: `Λ = ⋃_{i<n} Λ_i` with each `Λ_i` `ρ`-separated (Theorem A).
- `densityQuot μ Λ r z = #(Λ ∩ D̄(z, rρ(z))) / μ(D(z, rρ(z)))` in `ℝ≥0∞` (closed disc in the numerator, open in the
  denominator, as printed); `upperDensity = limsup_{r→∞} sup_z`, `lowerDensity = liminf_{r→∞} inf_z` (Definition 4).
  The paper defines the densities only for `ρ`-separated `Λ`, but the formula makes sense for every `Λ`; in Theorems A and B
  they are only applied to separated sequences.
- `criticalDensity = 1/(2π)`.

**Normalisation check.** For `φ(z) = |z|²`: `Δφ = 4` (standard Laplacian), so `μ(D(z,r)) = 4πr²` and
`D^±_{Δφ}(Λ) > 1/2π` means "more than `2/π` points per unit area asymptotically". The space is `{f : ∫|f|^p e^{-p|z|²} < ∞}`,
i.e. Seip's Fock space with `α = 2` in the weight `e^{-α|z|²}`, whose sampling threshold is `α/π = 2/π`.
So with the standard Laplacian the printed `1/2π` is correct. (The multiplier construction uses `μ(R_p) = 2πmN` and
`log|g| = φ − (1/2π)∫ log|z−ζ| (Δφ − 2π∑δ_λ)`, consistent with `Δ log|z| = 2πδ₀`.)

## 2. Main statements (`comparator/statements.lean`)

| Lean | Paper | Notes |
|---|---|---|
| `theoremA` | Theorem A, `1 ≤ p < ∞` | as printed |
| `theoremA_top` | Theorem A, `p = ∞` | as printed |
| `theoremB` | Theorem B, `p ∈ [1, ∞]` | as printed |
| `theoremC` | Theorem C | one `u` for all `p` (the construction is linear and independent of `p`) |
| `theoremC_uniform` | Theorem C | constant depends only on `Cd` (used in §4) |
| `theorem31` | Theorem 31 | as printed |
| `theorem14` | Theorem 14 + Remark 5 | `ψ ∈ C^∞`, `Δψ = w dm` with `w ∈ C^∞`, `w ≃ ρ⁻²`, `‖∇w‖ ≲ ρ⁻³`, same densities |
| `theorem17` | Theorem 17 | `d_φ(z, Z)` replaced by `dist(z, Z)/ρ(z)` (equivalent given ρ-density of `Z`, Lemma 4(a)) |
| `theorem18` | Theorem 18 | `d_φ(z,η)^m` replaced by `(|z−η|/ρ(η))^m` |
| `remark6` | Lemma 21, Remark 6 | point evaluations; `K_φ(z,z) ≃ e^{2φ(z)}` is the case `p = 2` |
| `theorem35` | Theorem 35 | weight `(1+ε)φ` with Laplacian `(1+ε)μ` |
| `theorem36` | Theorem 36 | |
| `weightedSpace` | §2.3, Lemma 16 | normalisation of the introduction corrected (NOTEBOOK) |

Modules: `theoremA`, `theoremA_top`, `theoremB` in M19 (`Main.lean`); `theoremC`, `theoremC_uniform` in M10
(`TheoremC.lean`, which also has the internal `σ`-version `theoremC_sigma_uniform` used by M13); `theorem31` in M13;
`theorem14` in M08; `theorem17`, `theorem18`, `remark6` in M09; `theorem35`, `theorem36` in M14; `weightedSpace` in M20.
Each is a verbatim copy (name and statement) of the corresponding theorem in `comparator/statements.lean`.

## 3. Shared internal definitions (`Basic.lean`)

### 3.1 Notation
- `rhoBall μ z r = D(z, rρ(z)) = D^r(z)`, `rhoClosedBall μ z r`, `countRho μ Λ z r = #(Λ ∩ D̄^r(z)) : ℕ∞`.
- `qdist μ z ζ = |z − ζ| / ρ(z)`: replaces `d_φ` (README §2.5).
- `densityMeasure w = w dm`.
- `IsDoublingMeasure μ Cd`: doubling with constant `Cd`, `μ ≠ 0`, finite on balls. All measure-theoretic statements of §2 are
  stated for this structure (the weight `φ` plays no role there).

### 3.2 Regular weights
`IsRegularWeight φ w Cd K`:
1. `IsDoublingWeight φ (w dm)`, doubling constant `Cd`;
2. `w` continuous;
3. `K⁻¹ ρ(z)⁻² ≤ w(z) ≤ K ρ(z)⁻²`;
4. `|w(z) − w(ζ)| ≤ K |z − ζ| ρ(z)⁻³` whenever `|z − ζ| ≤ ρ(z)`.

**Why this class.** After Remark 5 (p. 876) the paper assumes `φ ∈ C^∞`, `Δφ ≃ ρ⁻²`, `|∇Δφ| ≲ ρ⁻³`. What is used:
- `Δφ ≃ ρ⁻²`, i.e. `σ ≃ μ` (Lemma 21, 27(d), 34(b), 36);
- `|∇Δφ| ≲ ρ⁻³` only in Lemma 24, through Arzelà–Ascoli on the densities of the translated weights;
- smoothness of `φ` itself only in Lemma 19(b), which we avoid (M07).

Properties 3–4 are invariant under the scaled translations `τ_x(z) = x + ρ(x) z`, with the same `K`:
`w_x(z) = ρ(x)² w(τ_x z)` and `ρ_x(z) = ρ(τ_x z)/ρ(x)` (M11). They are also preserved by locally uniform limits of the
densities, with the same `Cd, K` (M12). `C^∞` is not preserved by such limits. Theorem 14 produces a regular weight
(`w ∈ C^∞`, `|∇w| ≲ ρ⁻³` gives property 4 by the mean value theorem and Corollary 3).

## 4. Pre-agreed core API (already in the scaffold)

These files were written first so that all modules code against the same names. Module authors of M02/M03 may add
statements but must not rename these.
- `Doubling/Basic.lean` (M02): `IsDoublingWeight.isDoublingMeasure`, `IsDoublingMeasure.{one_le_const, measure_ball_pos,
  measure_closedBall_lt_top, isLocallyFiniteMeasure, measure_sphere, measure_re_eq, measure_im_eq, measure_singleton,
  continuousOn_measure_ball, strictMonoOn_measure_ball, tendsto_measure_ball_atTop, massRadius_pos, measure_ball_massRadius,
  measure_closedBall_massRadius, measure_ball_lt_one_iff, lipschitzWith_massRadius, continuous_massRadius, smul}`,
  `measure_ball_le_rpow`, `rpow_le_measure_ball`, `lemma1`, `measure_rhoBall_bounds`, `lemma2`, `corollary3`,
  `massRadius_comparison`, `remark1_five`, `massRadius_smul_comparison`.
- `Integrals.lean` (M03): `lemma5a`, `lemma5b`, `lemma5b'`, `lemma5b_sigma`, `sigma_rhoBall_bounds`, `remark2`,
  `IsRhoSeparatedWith`, `lemma6`, `corollary7`, `countRho_le`, `isRhoSeparated_iff`.
- *Changes made by M02/M03 (blueprint agent bp-core):* `IsDoublingMeasure.measure_ball_lt_one_iff` lost its
  superfluous hypothesis `(hr : 0 < r)` (it holds for every `r`; the hypothesis would be an unused variable).
  Additions: M02 `mono`, `sigmaFinite`, `measure_ball_two_pow_le`, `reverse_doubling`, `reverse_doubling_pow`,
  `measure_closedBall_eq`, `continuous_measure_ball`, `measure_rhoBall_one`, `one_le_measure_ball_iff`;
  M03 `lemma5a_offCenter`, `IsDoublingMeasure.locallyIntegrable_log_norm_sub`, `IsDoublingMeasure.sigmaMeasure_ball_lt_top`,
  `IsRhoSeparatedWith.{mono, pairwiseDisjoint, countable}`, `encard_setOf_mem_rhoBall_le`.
  New file `Foundations/NormalFamily.lean` (M01, proved) and `Metric.lean` (M21).

## 5. Template for module documents

Each `Mxx_*.md` has these sections:
1. **Header:** Lean files, paper pages, the statements covered, "Depends on" (modules and their Lean names; Mathlib lemmas
   with exact names, checked to exist by `grep` in `.lake/packages/mathlib`), "Used by".
2. **The paper:** the printed statements, quoted, with page numbers. Every problem found is marked **[NOTEBOOK]** and
   described: typo, gap, error, simplification.
3. **Design decisions:** how the statements are formalized and why, and any divergence from the printed form.
4. **Detailed proofs:** much more detailed than the paper. Every estimate has explicit constants or dependencies
   (`C = C(Cd, K, m)`), every limit and quantifier order is explicit, and every use of an upstream result names its Lean lemma.
5. **Lean statements:** a verbatim copy of the scaffold (every statement compiles with `sorry`).
6. **Implementation notes:** suggested file split, tricky points, Mathlib API.
