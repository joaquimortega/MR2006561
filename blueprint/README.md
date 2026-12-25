# Blueprint: Marco – Massaneda – Ortega-Cerdà, *Interpolating and sampling sequences for entire functions* (GAFA 2003)

**Source.** N. Marco, X. Massaneda and J. Ortega-Cerdà, Geom. Funct. Anal. **13** (2003), 862–914,
doi:10.1007/s00039-003-0434-7, MR2006561.
- **Main source** (gitignored): the printed version `literature/s00039-003-0434-7.pdf`, 53 pages = journal pp. 862–914.
  Page references `[p. 876]` are to the **journal pagination**.
- The authors' TeX source `literature/ph46.tex` (preprint of May 22, 2002) has the same numbering of
  statements as the printed version; it differs by copy-editing. It is the base of the corrected
  version in `fixed/` (not committed).
- Text extraction for searching: `literature/gafa.txt` (`pdftotext -layout`). **Do not trust it for
  formulas**: check every formula against the PDF (render pages with the `Read` tool, `pages: "N"`, where
  PDF page `N` = journal page `861 + N`).

**Lean project.** Library `MarcoMassanedaOrtega`, namespace `MMO`, Lean v4.37.0-rc2, Mathlib `a7bad5a` (the blueprint was written for v4.35.0; the final quality pass split long proofs and files and merged duplicated auxiliary lemmas; `scripts/sync_blueprint_statements.py` keeps the quoted statements in sync, and the code is authoritative).
- `MarcoMassanedaOrtega/Defs.lean`: statement-level definitions (imports only Mathlib).
- `MarcoMassanedaOrtega/Basic.lean`: shared internal definitions (`rhoBall`, `countRho`, `densityMeasure`, `IsRegularWeight`).
- `comparator/statements.lean`: the main statements (copied into `MMOChallenge.lean`).
- `OrtegaCerdaMultipliers/`: vendored subset of the companion project MR1949832 (namespace `OC`), see `VENDORED.md`;
  `MarcoMassanedaOrtega/Bridge.lean` identifies `MMO.massRadius = OC.massRadius` etc. (`rfl`).

**Companion projects** (same author, same toolchain, all at `../`):
- `../MR1340337` Berndtsson–Ortega-Cerdà 1995 (namespace `BOC`): Hörmander's estimate, Fock spaces, Montel (`BOC.exists_holomorphic_clusterPt`).
- `../MR1949832` Ortega-Cerdà 2002 (namespace `OC`): doubling measures (local), partitions into rectangles, quadrature, multipliers, potentials, `LogModulus`, Schur test, Christ's theorem (bounded `ρ`).
- `../MR1682065` Ortega-Cerdà–Seip 1999 (namespace `OCS`): Beurling's weak limits, normal families (`OCS.exists_tendstoLocallyUniformlyOn_of_ultrafilter`), Beurling's Lemma 1 (`K(Λ ∪ {x}) ≤ (1 + 2K(Λ))/ρ(x,Λ)`), Jensen-type uniqueness.

Before writing a proof from scratch, **search these projects** (`grep -rn` over `*.lean`) for a reusable lemma. Reuse is by
(a) importing the vendored `OC` files, or (b) copying a lemma into a project file with a provenance line
("copied from `../MR1682065/OrtegaCerdaSeip/Bernstein/NormalFamily.lean`, commit …, namespace `OCS` → `MMO`").

## 0. Workflow and status

1. Blueprint: one Markdown file per module (`Mxx_*.md`) with (i) a detailed proof, more detailed than the paper,
   (ii) the Lean statements, copied from the scaffold, (iii) explicit dependencies (other modules' Lean names, Mathlib lemmas).
2. Scaffold: every statement compiles, proofs `sorry` (`MarcoMassanedaOrtega/**`).
3. Independent agent review of the blueprint and of every statement (`reviews/`): faithful to the paper, true, proof complete.
4. Freeze the statements (`scripts/check_statements.py`, git tag `scaffold-reviewed`).
5. Implementation in git worktrees (`scripts/new_worktree.sh`).
6. `comparator` check of the main results against the self-contained `MMOChallenge.lean`.
7. `formalization.yaml`, `NOTEBOOK.md`, corrected TeX in `fixed/` (gitignored).

**Status (2026-11-05): complete.** All modules M01–M23 are proved: 56 Lean files (32,800 lines) plus the vendored
`OrtegaCerdaMultipliers/` subset (14,100 lines), with no `sorry`, `axiom` or `native_decide`, and a warning-free build (no linter
suppressed). The 13 main statements depend only on `propext`, `Classical.choice`, `Quot.sound` and are accepted by
`lake comparator` against `MMOChallenge.lean` (`comparator/README.md`, `comparator/last_run.log`). The statements
were frozen at the tag `scaffold-reviewed` after the reviews `reviews/rv1`–`rv8`; the only changes since are the
approved ones listed in `scripts/check_statements.py` (NOTEBOOK I-01–I-04). M22 (the Appendix) and M23 (the examples
of the introduction) were added afterwards: blueprint, reviews `rv9`, `rv10`, freeze at the tag `scaffold-reviewed-2`
(no statement changed since), implementation. Where a formal proof deviates from the blueprint, the module doc records
it in its implementation-notes section.

## 1. What is formalized

Main statements (`comparator/statements.lean`; each is a verbatim copy, name and statement, of a scaffold theorem):

| Paper | Lean | Module (file) |
|---|---|---|
| Theorem A, `1 ≤ p < ∞` (p. 865) | `MMO.theoremA` | M19 (`Main.lean`), assembled for general doubling weights |
| Theorem A, `p = ∞` | `MMO.theoremA_top` | M19 (`Main.lean`), general doubling weights |
| Theorem B, `p ∈ [1, ∞]` (p. 865) | `MMO.theoremB` | M19 (`Main.lean`), general doubling weights |
| Theorem C (pp. 867, 885) | `MMO.theoremC`, `MMO.theoremC_uniform` | M10 (`TheoremC.lean`); the `σ`-version `theoremC_sigma_uniform` (used by M13) is internal |
| Theorem 31 (p. 894) | `MMO.theorem31` | M13 (`NoSampInt.lean`) |
| Theorem 14 + Remark 5 (p. 876), including `ψ ∈ C^∞` | `MMO.theorem14` | M08 (`Regularization.lean`) |
| Theorem 17 (p. 880) | `MMO.theorem17` | M09 (`Multiplier.lean`) |
| Theorem 18 (p. 882) | `MMO.theorem18` | M09 (`Peak.lean`) |
| Lemma 21 / Remark 6 (p. 886) | `MMO.remark6` | M09 (`Peak.lean`) |
| Theorem 35 (p. 898) | `MMO.theorem35` | M14 (`Inclusions.lean`) |
| Theorem 36 (p. 899) | `MMO.theorem36` | M14 (`Inclusions.lean`) |
| §2.3, Lemma 16 (pp. 863, 879) | `MMO.weightedSpace` | M20 (`WeightedSpaces.lean`) |

Every numbered statement of the paper (Lemmas 1–47, Corollaries, Remarks, Theorems) gets a Lean counterpart in some module,
with the exceptions listed in §4.

## 2. Global design decisions (binding for every module)

1. **Weights are pairs `(φ, μ)`** (`IsDoublingWeight φ μ`): `φ` continuous, `Δφ = μ` distributionally, `μ` nonzero doubling.
2. **Standard Laplacian** `Δ = ∂²_x + ∂²_y`, `Δ log|z| = 2πδ₀`. The paper's `1/2π` is then correct (M00 §1.3).
3. **Sequences are sets** `Λ : Set ℂ`; values `v : ℂ → ℂ` (only `v|Λ` matters).
4. **`ℝ≥0∞`** for measures, norms (`fockNorm`, `seqNorm`), counts (`encard`), sums over `Λ` (`∑' a : Λ`) and densities.
   Real-valued constants are `C : ℝ` with `0 < C` (or `ℝ≥0`). Inequalities between measures are multiplicative; never use `ENNReal` subtraction in statements.
5. **No path metric `d_φ`.** The paper's `d_φ(z, ζ)` is replaced by `‖z − ζ‖ / ρ(z)` (or `/ρ(ζ)`); Lemma 4 shows they are
   comparable at bounded scale and polynomially comparable at large scale, so every statement of the form
   "`1/(1 + d_φ^m)` for all/some `m`" is equivalent to the same statement with `(1 + ‖z−ζ‖/ρ)^{-m}`. Lemma 4 itself is
   the optional module M21.
6. **Uniform constants.** §4 applies the toolbox (Lemma 19, Theorem 17, Theorem 18, Theorem C, …) to the translated weights
   `φ_{x_n}` and to `(1+ε_n)φ_{x_n}`, and needs one constant for the whole family. Therefore **every toolbox statement is uniform**:
   `∀ (Cd : ℝ≥0) (other parameters), ∃ C, ∀ φ μ, IsDoublingWeight φ μ → IsDoublingWith μ Cd → …`
   (or `∀ Cd K, ∃ C, ∀ φ w, IsRegularWeight φ w Cd K → …`). A per-weight corollary may be added for convenience.
7. **Regular weights.** From §3.4 on, the paper assumes (Remark 5) `φ ∈ C^∞`, `Δφ ≃ ρ⁻²`, `|∇Δφ| ≲ ρ⁻³`. We use instead the class
   `IsRegularWeight φ w Cd K` (`Basic.lean`): `Δφ = w dm`, `w` continuous, `K⁻¹ρ⁻² ≤ w ≤ Kρ⁻²`,
   `|w(z) − w(ζ)| ≤ K|z−ζ|ρ(z)⁻³` for `|z−ζ| ≤ ρ(z)`. It is invariant under scaled translations (same `Cd, K`) and closed
   under locally uniform limits of densities, which `C^∞` is not. Sections 3.4–8 (M11–M18) work with regular weights; the
   transfer module (M08) shows that `Int`, `Samp`, `ρ`-separation and both densities are unchanged when `φ` is replaced by its
   regularisation (Theorem 14). The results that M19 needs are stated for general doubling weights where the transfer is
   done inside the module (`theorem36`, `theorem39`, `sampling_of_lowerDensity_gt`, `interpolation_sufficiency`); only
   `interpolation_necessity` (M18) stays regular, and M19 transfers it with `exists_regularWeight_transfer` (M08).
8. **Toolbox for general weights.** §§2–3.3 (M02–M10) are proved for general doubling weights (no regularity), because they are
   needed both for the regularisation itself and for weak limits.
9. **Gradients avoided.** Lemma 19(b) (gradient of `|f|e^{-φ}`) is replaced by an oscillation estimate (M07); Theorem 18 includes the
   lower bound `|P_η| ≳ e^{φ−φ(η)}` on `D^r(η)` that Theorem C needs (M09).
10. **Statement style.** Hypotheses minimal (the linter flags unused ones and they cannot be removed after the freeze without
    approval); no `axiom`, no `native_decide`; prefer `Differentiable ℂ f` for entire functions; `IsWeakDbarSol univ u f` for `∂̄u = f`.
    External results that are not in Mathlib must be proved (or listed as open in §4); they must never enter as axioms.

## 3. Modules

| # | Doc | Lean (under `MarcoMassanedaOrtega/`) | Content | Paper |
|---|---|---|---|---|
| M00 | `M00_Defs.md` | `Defs.lean`, `Basic.lean`, `Bridge.lean` | definitions; main statements; regular class | pp. 862–865 |
| M01 | `M01_Foundations.md` | `Foundations/NormalFamily.lean` + vendored `OC` | reused API: ∂̄ calculus, Pompeiu, Weyl (∂̄ and Δ), potentials, `LogModulus`, rectangles, quadrature, Schur test; Montel and Arzelà–Ascoli (proved) | — |
| M02 | `M02_Doubling.md` | `Doubling/Basic.lean` | global doubling: Lemma 1, Remark 1 (4)–(5), Lipschitz (6), null circles/lines, `μ(D(z,ρ(z))) = 1`, Lemma 2, Corollary 3, scaling | pp. 868–869 |
| M03 | `M03_Integrals.md` | `Integrals.lean` | Lemma 5(a)(b), Remark 2, Lemma 6, Corollary 7, σ-versions, counting | pp. 870–871 |
| M04 | `M04_Corona.md` | `Corona.lean` | Lemma 9, Lemma 11, Lemma 12, Remark 4 (gauge balls, rectangles `rhoRect`) | pp. 873–875 |
| M05 | `M05_Partition.md` | `Partition.lean`, `Partition/{Coarse,Fine}.lean` | Theorem 8, Remark 3, Corollary 10 | pp. 871–873 |
| M06 | `M06_CellPotentials.md` | `CellPotentials.lean` (+ `CellPotentials/`), `Discretization.lean` (+ `Discretization/`) | Lemma 15; balanced cells, far/near field, Laplacian, multiplier via `LogModulus` (used by Theorems 17, 41) | pp. 876–877, 880–881, 906–908 |
| M07 | `M07_Local.md` | `Local.lean`, `Local/{MeanValue,LogEstimates}.lean` | Lemma 13; Lemma 19(a)(c) + oscillation; Lemma 20; weighted maximum principle; inclusions `F^p ⊆ F^q`; Bessel (`bessel`, `bessel_local`, `bessel_inequality`); `fockNorm`/`seqNorm` API (incl. `seqNorm_mono`, `seqNorm_iUnion_le`); completeness, Fatou, normal families | pp. 875, 883–885 |
| M08 | `M08_Regularization.md` | `Transfer.lean`, `Regularization.lean`, `Regularization/Kernel.lean` | transfer between comparable weights, densities with general radius functions, `D^±_{cμ} = c⁻¹D^±_μ`; Theorem 14 (by smoothing `μ`; `ψ ∈ C^∞`), Remark 5; `exists_regularWeight_transfer` | pp. 876–879 |
| M09 | `M09_Multiplier.md` | `Multiplier.lean`, `Peak.lean` | Theorem 17 (strong uniform form: avoidance, counting), Theorem 18 (with lower bound), Lemma 21/Remark 6 | pp. 880–883, 886 |
| M10 | `M10_TheoremC.md` | `TheoremC.lean` | Theorem C (Schur test): `theoremC`, `theoremC_uniform`, and the `σ`-version `theoremC_sigma_uniform` (used by M13) | pp. 884–886 |
| M11 | `M11_Translations.md` | `Translations.lean` | §3.4: `τ_x`, pull-back, (11), kernel `κ`, `K[f]`, `φ_x`, `T_x`, Lemma 22, Lemma 23 | pp. 886–888 |
| M12 | `M12_WeakLimits.md` | `WeakLimits.lean` | §3.5: Definitions 6–7, Lemma 24, Corollary 25, Lemma 26 | pp. 888–891 |
| M13 | `M13_SampInt.md` | `SampInt.lean` (+ `SampInt/`), `NoSampInt.lean` | §4.1–4.3: Lemma 27, interpolation constant, Proposition 28, Lemma 29, Corollary 30, Theorem 31, Corollary 32, Lemma 33 | pp. 891–897 |
| M14 | `M14_Inclusions.md` | `Inclusions.lean`, `Inclusions/Estimates.lean`, `Nets.lean` | §4.4–4.6: Lemma 34, Theorem 35, Theorem 36, Lemma 37, Lemma 38 | pp. 897–903 |
| M15 | `M15_SamplingSufficiency.md` | `SamplingSufficiency.lean` | §5 (Riesz–Jensen; three Jensen/zero-set lemmas copied with proofs from `../MR1682065`) | p. 903 |
| M16 | `M16_SamplingNecessity.md` | `SamplingNecessity.lean` | §6: Lemma 40 (dimension argument), Theorem 39 | pp. 903–905 |
| M17 | `M17_InterpolationSufficiency.md` | `InterpolationSufficiency.lean` | §7: Lemma 42, Theorem 43, Theorem 41 | pp. 905–908 |
| M18 | `M18_InterpolationNecessity.md` | `InterpolationNecessity.lean` | §8: Theorem 44, Lemmas 45–46 (corrected), strict inequality | pp. 908–911 |
| M19 | `M19_Main.md` | `Main.lean` | Theorems A and B for general doubling weights; `IsSampling.of_subset`, `IsSampling.of_subset_top` | p. 865 |
| M20 | `M20_WeightedSpaces.md` | `WeightedSpaces.lean` | §2.3: Lemma 16 and `weightedSpace` | pp. 863, 879–880 |
| M21 | `M21_Metric.md` | `Metric.lean` | the metric `d_φ` (polygonal paths) and Lemma 4 (corrected) | pp. 869–870 |
| M22 | `M22_Appendix.md` | `Appendix.lean`, `Appendix/{Basic,Tools,Main}.lean` + vendored `OC.hormander` | Appendix: Lemma 47 (with the decay of N-168), the claim `f_η`, peak functions, the reduction, `theorem18_appendix` (independent of M09: `scripts/check_appendix_independence.py`) | pp. 910–912 |
| M23 | `M23_Examples.md` | `Examples.lean`, `Examples/{Calculus,CalculusCutoff,CalculusLaplacian,Measure}.lean` | examples of the introduction: `|z|^β`, `|z|k(arg z)`, bounded `Δφ`, `𝓕_G`, `α = −2`; the counterexample of N-168 | pp. 862–863, 866 |

There are no provisional interface files: every statement a module uses from another module exists in the scaffold
with the form used (reconciliation rv8, `reviews/rv8_reconciliation.md`). The Lean-statements section of each module
doc M00–M21 is a verbatim copy of its scaffold files (`python3 scripts/sync_blueprint_statements.py --check`); the
docs M22 and M23 list the frozen statements by name and refer to the Lean files.

### Dependency graph

Derived from the `import` lines of the scaffold (transitive imports omitted; e.g. M13 sees M09 through M10).
Each module doc's "Depends on" header lists the names it uses from each provider.

```
Mxx ◄─ modules imported directly by its files (from the `import` lines; OC = vendored library)
M00 ◄─ Mathlib OC
M01 ◄─ M00
M02 ◄─ M00
M03 ◄─ M02
M04 ◄─ M03
M05 ◄─ M04 OC
M06 ◄─ M05 OC
M07 ◄─ M01 M03
M08 ◄─ M00 M04
M09 ◄─ M06 M07
M10 ◄─ M09
M11 ◄─ M00 M03
M12 ◄─ M01 M04 M07 M11
M13 ◄─ M10 M12
M14 ◄─ M04 M08 M09 M13
M15 ◄─ M14
M16 ◄─ M14
M17 ◄─ M06 M08 M14
M18 ◄─ M07 M08 M13 M16
M19 ◄─ M07 M08 M13 M14 M15 M16 M17 M18
M20 ◄─ M08
M21 ◄─ M02
M22 ◄─ M07 M08 OC        (not M09/M10: independence check)
M23 ◄─ M07 M20 OC
```

## 4. Not formalized / open

- In the introduction: Lyubarskiĭ's Paley–Wiener theorem `E²(G) ≅ 𝓕_G` (a cited result of [Lyu88], not a claim of the paper) and the Lutsenko–Yulmukhametov remark (stated as "plausible", not claimed). The claims about the examples themselves are formalized (M23).
- (The Appendix, formerly listed here, is formalized: M22.)
