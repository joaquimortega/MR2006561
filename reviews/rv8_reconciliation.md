# Review rv8 — Final reconciliation of blueprint and scaffold (before the freeze)

**Date:** 2026-11-04. **Base:** `main` at `47e234a`, then checkpoint `2c09531` (partial work of this audit, committed by
the coordinator after a session-limit interruption). **Scope:** `blueprint/M00…M21`, `blueprint/README.md`,
`MarcoMassanedaOrtega/**`, `comparator/statements.lean`, `MMOChallenge.lean`.

## 0. Verdict

- **No existing statement was changed or removed.** `python3 scripts/check_statements.py 47e234a` prints
  `OK: no statement changed`.
- **Three declarations were added**, all with complete proofs (§3).
- **Every cross-module name** cited in a module doc exists in the scaffold, and the doc uses it in the scaffold's
  form. The remaining unresolved tokens are listed in §6.
- **Interface sections and "Depends on" headers** are resolved dependency lists. They contain no "pending",
  "requested", "(rev.)", "†" or "provisional" items.
- **The Lean-statements section of every doc** is a verbatim copy of its scaffold files.
- **All 13 main statements** are character-identical to the scaffold (docstring and statement).
- **Build:** `lake build MarcoMassanedaOrtega` succeeds. It reports 402 declarations using `sorry`, plus the known
  vendored-library warnings and the module-system hint on `Defs.lean`.
- **The scaffold is ready to freeze.** §7 lists two optional deletions for the user to decide.

## 1. Method

**Scripts** (in the scratch directory; the reusable one is committed as `scripts/sync_blueprint_statements.py`):
1. **Declaration index.** A namespace-aware index of all `MMO` and `OC` declarations: 557 `MMO` names, structure
   fields included.
2. **Name resolution.** Every backticked identifier in every doc (about 3600) was extracted. The candidates were
   `#check`ed in one Lean file with `open MeasureTheory Metric Set Complex Filter Topology ENNReal NNReal MMO`.
   Unresolved names were matched by suffix against the index, and the rest were examined by hand.
3. **Interface code blocks.** Every ```lean block outside the statements section (124 declarations: interface
   copies, the OC statements in M01) was compared with the scaffold statement, whitespace-normalised.
4. **Import closure.** For each doc, the provider modules it cites were compared with the import closure of its
   files.
5. **Statement sections.** Each Lean-statements section was compared with its files, both by statement and by full
   text.
6. **Main statements.** Each theorem of `comparator/statements.lean` was compared with the scaffold, character for
   character, docstrings included.

**Reading the proofs.** Checking argument order, hypotheses and conclusion forms in the proofs was split into seven
clusters, each done by an agent that edited only its own docs: (M01 M02 M03 M21), (M04 M05 M06), (M07 M09 M10),
(M08 M11 M20), (M12 M13), (M14 M15 M16), (M17 M18 M19). The coordinator of this audit verified each reported
mismatch against the scaffold, made all Lean changes, and re-ran the scripts at the end.

## 2. Mismatches found and how each was resolved

### 2.1 Interface copies that differed from the scaffold
In each case the scaffold was stronger; the consumer doc was fixed.

| Doc | Item | Resolution |
|---|---|---|
| M13 §7 | Copy of `bessel_local` with an extra `IsOpen U →` (removed from the scaffold as unused) | Copy dropped; the proof now says "a set `U`". No step needs openness. |
| M18 §3, §4.7 | Copy of `lemma33_uniform` with an extra `(z₀ : ℂ)` and the locality hypothesis `dist b z₀ ≤ ρ(z₀)/ε` | Replaced by the scaffold text. The `z₀` choice and radius check were removed from the proof; NOTEBOOK N18-4 was rewritten. |
| M17 §3 | `Box.toSet_eq_rhoRect` with implicit order `{μ} {Cd}` | Scaffold order `{Cd} {μ}`. |

### 2.2 Renamed, deleted or non-existent project names
Each was replaced by the current name, or the proof was rewritten to use what exists.

**M19.** It claimed `seqNorm_mono`/`seqNorm_iUnion_le` as its own statements, with proofs in §4.1–4.2. These moved
to `Local.lean` in `47e234a`.
- M19 now cites them from M07; its §4 was renumbered.
- M07 §4.1′ now contains the proof of `seqNorm_iUnion_le`.
- The M07 header table and the "Ownership of the `seqNorm` API" paragraph were rewritten.

**Former provisional `IsMultiplier`.** It was cited as `IsMultiplier`, `.isRhoSeparated`, `.norm_deriv_bounds`,
`.isInterpolating` and `.exists_isMultiplierWith`, in M09, M14, M17 and M18. Replaced by `IsMultiplierWith.*` and
`exists_isMultiplierWith_iff` (M09). In M18 §4.5, separation now comes from `IsMultiplierWith.isRhoSeparated hg hδ`.

**M17.** `rhoRectProv`, `theorem8_partition`, `exists_nodes_signed` and `isMultiplier_of_nodes` were replaced by:
- M04 `rhoRect` (half-open) and `rhoRectOpen`;
- M05 `remark3` and `Box.toSet_eq_rhoRect`;
- M06 `isBalancedCells_of_partition` and `multiplier_of_balancedCells`.

**Other former names:**

| Doc | Former name | Now |
|---|---|---|
| M03, M18 | `corollary7_symm` | M03 `corollary7'` |
| M07, M13 | `lemma19a_local`, `lemma19c_local`, `lemma20_local`, `oscillation_local` (old requests) | `lemma19a`, `lemma20_radius`, `bessel_local`, … |
| M07, M14, M16 | `seqNorm_le_fockNorm_of_isRhoSeparated` | `bessel_inequality` |
| M13, M14, M16 | `IsInterpolating.isRhoSeparated`, `IsInterpolating.exists_const` | `lemma27a`, `IsInterpolating.exists_isInterpolatingWith` |
| M14 | `eq_zero_of_isSampling` | `IsSampling.isUniquenessSet_top` |
| M15, M19 | `sampling_sufficiency` | `sampling_of_lowerDensity_gt` |
| M19 | `theoremA_regular`, `theoremA_top_regular`, `theoremB_regular` | (dropped; history only) |
| M12 | `scaledTransl`, `translSet`, `translDensity`, `exists_potential_tendstoLocallyUniformly` (history notes) | Notes removed; M11 objects |
| M10 | `exists_plane_solution_kernel`, `OC.exists_measurable_partition` (not vendored) | Described as MR1949832 sources, not dependencies |
| M02 | `exists_one_le_measure_ball`, `measure_ball_toReal_pos`, `zero_le_massRadius` | Unnamed private helpers / `massRadius_nonneg` |

### 2.3 "Pending" items that now exist
Every item that a doc marked "pending", "(rev.)" or "†" now exists in the scaffold with the form used. The docs were
rewritten to cite each one directly, and the fallback derivations were removed.

| Provider | Names |
|---|---|
| M04 | `lemma11_ratio` |
| M07 | `bessel_inequality`, `norm_mul_exp_le_of_sphere` |
| M08 | `upperDensity_smul`, `lowerDensity_smul`, `isRhoSeparated_smul_iff`, `exists_regularWeight_transfer`, `exists_isRegularWeight_comparable`, `isSampling_iff_of_comparable`, `isRhoSeparated_iff_of_comparable` |
| M09 | `theorem17_counting` |
| M10 | `theoremC_sigma_uniform` |
| M14 | `lemma38_int` |
| M06 | `multiplier_of_balancedCells` (rv5 form) |
| M05 | `Box.toSet_eq_rhoRect` |

Consumer proofs rewritten this way: M14 §4.6 / §4.7.1, M15 §4.6, M16 §4.1 / §4.4, M17 §4.6, M18 §4.5, M19 §4.

### 2.4 Uses whose arguments or form did not match the scaffold
All fixed in the consumer doc:

**Missing or wrongly placed arguments**
- `lowerDensity_smul`, `upperDensity_smul`, `isRhoSeparated_smul_iff` take `{c} (hc : 0 < c) (Λ)`, but the docs wrote
  `… hμ (1+ε)`. Fixed in M17, M18, M19.
- `theorem43 Cd L hL ε r₀`: here `ε` is implicit. Now `… hL hε r₀` (M17).
- `lemma27a_uniform Cd p M` was missing the explicit `hp` (M13 §4.12).
- `exists_countRho_ge` was missing the explicit `hκ` (M09 §4.6).
- `contDiff_add_smoothingPot hφ.weight` was missing `hμ` (M08 §4.9).
- `countRho_le`, `lemma6`, `corollary7'`, `lemma45`, `lemma46` were called without their positivity arguments (M18
  §4.3, §4.8, §4.9).

**Unstated side conditions**
- `isBalancedCells_of_partition` concludes with `max s 0`; M17 Step 8 now says so.
- `IsDoublingMeasure.smul` needs an `ℝ≥0∞` scalar with `≠ 0` and `≠ ∞`; these side conditions are now stated (M17,
  M18).
- `massRadius_antitone_measure` needs `∃ r > 0, 1 ≤ ν(ball z r)`. The hypothesis is now supplied from
  `tendsto_measure_ball_atTop` (M09 §4.1, M06 §5.2).
- `bessel_inequality` gives `B : ℝ≥0` with no positivity. M14 now uses `max(B, 1)`; M16 does not need positivity.
- Several lemmas need `IsDoublingMeasure (densityMeasure w) Cd` for a regular weight. They now obtain it through
  `IsDoublingWeight.isDoublingMeasure h.doublingWeight h.doublingWith` (M11, M20).

**Wrong form of the conclusion or the constant**
- `theoremC_sigma_uniform` (M13 §4.10): the admissibility condition is in `L^p(σ)` for some `p₀ ≥ 1`, one `u` serves
  every `p`, and `C : ℝ≥0` is uniform in `Cd`. The proof step was rewritten to match.
- M11's `lemma23b_interpolating_with` takes `M : ℝ≥0`, not `ℝ≥0∞`, and `lemma23b_sampling_with` is stated with
  `IsSamplingWith` (M12 §4.15).
- `lemma5a_offCenter` has no hypothesis on `w`. The text now matches, and the alternative proof is gone (M07 §4.2).
- In M13, `C_B` was used for both `bessel` and `bessel_local`; the latter is now `C_BL`.

**Wrong attributions**
- M06 and M05 described Theorem 41 at scale `μ''`/`μ'` with `t = 2πN`; M17 uses `μ_p` with `t = N`. M06 §5.2
  described a prescribed-zero route that M09 does not use. Both were aligned with M17 §4.6 and M09 §4.1.
- `ρ_μ ≤ ρ_ν` is not given by `massRadius_smul_comparison`; it is `massRadius_antitone_measure` (M06 §5.2).
- `IsDoublingWeight.const_mul` is in M02, not M08 (M06 §5.3).

**Inside a module's own proof**
- M04 `lemma9_gauge`: `A := c²A₁` is `0` when `c = 0`; now `A := (max c 1)²A₁`.
- M05 §3.1: the bottom and left strips need continuity in the lower endpoint, now derived via
  `OC.rect_toReal_add_x`.
- M20 `lemma16_weight`: the constants were chosen in the wrong order; now `K₁ = max(K, 1)`, then `ε'`, then `C`.
- M08 §4.10: the counterexample for `hC` holds only for `p < ∞`.
- M01 §3: dot notation `h₁.sub` on an `MMO.IsWeakDbarSol` hypothesis does not find `OC.IsWeakDbarSol.sub`; now
  full `OC.*` names.
- M01 §5: the bare `massRadius_pos` could resolve to `OC.massRadius_pos`, which assumes bounded `ρ`. Now
  `IsDoublingMeasure.massRadius_pos`.

**Consumer lists**
- "Used by" lines corrected from the actual citations, mainly in M02, M03, M04, M05, M06, M08, M09, M11, M12, M13,
  M14 and M16. For example:
  - M12 and M16 use `lemma11`, not `lemma11_quant`/`lemma11_ratio`.
  - M18 uses `lemma40_general` and `density_le_of_countRho_le`, not `lemma40_density`, and the unpacked nets lemmas,
    not `exists_net`.
  - M19 uses `theorem36`, not `theorem35`.
  - M14 uses no M05/M06 name.
- M13 "Used by" no longer claims that M18/M19 use Theorem 31.

### 2.5 Mathlib and OC names that do not exist (or need a namespace)

| Doc | Old | New |
|---|---|---|
| M11 | `TendstoLocallyUniformly.tendsto_at` | `hlim.tendstoLocallyUniformlyOn.tendsto_at` |
| M20 | `Real.measurable_rpow_const` | `Measurable.pow_const` |
| M12 | `ENNReal.mul_le_mul` | `mul_le_mul'` |
| M12 | `TendstoLocallyUniformly.comp` (reindexing; the lemma composes in space) | Explicit pull-back |
| M07 | `integral_mul_left` | `integral_const_mul` |
| M07 | `norm_image_sub_le_of_norm_deriv_le` | `Convex.…` |
| M07 | `eLpNorm_lim_le_liminf_eLpNorm` | dropped (unused) |
| M09, M04 | `mul_le_mul_left'`, `mul_le_mul_right'` (absent in this Mathlib) | `mul_le_mul_right`, `mul_le_mul_left` / `gcongr` |
| M09 | `tendsto_rpow_div` (wrong lemma) | Explicit radius |
| M04 | `Set.subset_union_diff` | `Set.subset_sdiff_union` |
| M06 | `summable_of_finite_support` | `summable_of_ne_finset_zero` |
| M06 | `tsum_sub` | `Summable.tsum_sub` |
| M10 | `isOpen_biUnion_countable` | `TopologicalSpace.…` |
| M13 | `smoothTransition'` | `deriv Real.smoothTransition` |
| M01, M07 | `…exists_analyticOnNhd_ball_re_eq` | `InnerProductSpace.HarmonicOnNhd.…` |
| M01 | `sum_divisor_le` | `AnalyticOnNhd.sum_divisor_le` |
| M11, M20 | `laplacian_eq_iteratedFDeriv_complexPlane` | `InnerProductSpace.…` |
| M01 | `jensenKernel` | `OCS.jensenKernel` (source) |
| M17 | `exists_multiset_psum` | `OC.exists_multiset_psum` |

### 2.6 Facts needed but not provided (case (a)/(b) decisions)

**Case (a) — added to the provider, with proofs.**
- M15 used three lemmas of the companion project `../MR1682065` that are neither vendored nor imported:
  `OCS.one_le_divisor_of_eq_zero`, `OCS.sum_log_div_le_circleAverage`, `OCS.finite_inter_closedBall_of_eq_zero`.
- Mathlib has the Jensen formula only as an equality over the divisor (`AnalyticOnNhd.circleAverage_log_norm`), and
  no finiteness lemma for zeros in a disc.
- Per README policy (b) the three lemmas were copied verbatim, proofs included, into `SamplingSufficiency.lean`, with
  provenance lines (commit `3ac0194`, `OCS → MMO`). They compile without warnings. M15 §4.0 documents them.

**Case (b) — consumer proof rewritten to use what exists.**
- M07 `exists_subseq_tendstoLocallyUniformly_of_bounded` is the one-line application of M01
  `exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall`: same hypotheses, the duplicate is kept.
- M13 now uses M07's `seqNorm` API instead of private copies.
- M14, M15, M16 now use the comparable-weight transfer lemmas of M08 directly.
- M09 §4.2 now has an explicit radius.
- Helpers that are named in the docs but deliberately not in the scaffold are now labelled as private
  implementation helpers:

| Module | Helpers |
|---|---|
| M09 | `exists_eq_prod_mul` |
| M10 | `lintegral_lt_top_of_eLpNorm_sigma` |
| M11 | `tauEquiv`, `laplacian_comp_tau` |
| M04 | `IsComparableGauge.lipschitz` |
| M08 | an unnamed finiteness helper |
| M02 | two unnamed helpers |
| M06 | `kerPlane`, `taylorPlane`, `cellPot_eq_sub_poly`, `continuous_setIntegral_kerPlane`, … (optional; adapt from `../MR1949832` commit `0b811f4`, files `Multiplier/{Defs,Kernel,Potential}.lean`; the M06 proofs give the mathematics inline) |

No GAP and no WRONG-STATEMENT item was found.

## 3. Statement changes (old → new)

**None.** `check_statements.py 47e234a` reports no changed and no removed statement.

New declarations, all proved (no `sorry`), in `MarcoMassanedaOrtega/SamplingSufficiency.lean`:
- `one_le_divisor_of_eq_zero`
- `sum_log_div_le_circleAverage`
- `finite_inter_closedBall_of_eq_zero`

Other scaffold edits, none of them statement changes:

**Imports**
- `Local.lean` now imports `Foundations.NormalFamily`: M07's Montel lemma is proved from M01's.
- `Multiplier.lean` now imports `Discretization`: Theorem 17 uses M05 `remark3`, `IsQuasiSquarePartition`,
  `corollary10` and M06 `lemma15`, `isBalancedCells_of_partition`, `exists_multiplier_of_balancedCells`, …, which
  were outside the import closure of M09.
- The build passes, with no cycles and no name clashes.

**Stale docstrings fixed**
- `Local.lean`: "`seqNorm_mono` and `seqNorm_iUnion_le` are in `Main.lean`".
- `Multiplier.lean`: "the provisional `IsMultiplier`".
- `Transfer.lean`: "forms requested by M14–M19".
- `InterpolationSufficiency.lean`: "being introduced by the M04 revision".
- `Nets.lean`, `SamplingNecessity.lean`: "used by M18" for `exists_net` and `lemma40_density`.

## 4. Doc ↔ scaffold copies

New script `scripts/sync_blueprint_statements.py`. It rewrites the "Lean statements" section of every module doc as a
verbatim copy of its files, one ```lean block per file, the whole file. For the fully proved `NormalFamily.lean`
(M01) the proofs are replaced by `…`. With `--check` it reports stale sections.

- Before this audit, 11 sections differed from their files.
- Two of those were real statement-level differences:
  - M07 lacked `seqNorm_iUnion_le`;
  - M19 still had `seqNorm_mono` and `seqNorm_iUnion_le`.
- The other 9 differed in docstrings and layout: M01, M03, M09, M10, M12, M13, M17, M18, M21.
- The 20 sections other than M02's (already identical) were rewritten; `--check` now prints `OK` for all 21.

## 5. Main statements, hypothesis hygiene, README

**Main statements.**
- `make_challenge.py` regenerates `MMOChallenge.lean` and `comparator/config.json` with no diff.
- Each of the 13 theorems of `comparator/statements.lean` occurs character for character in the scaffold, docstring
  and statement: `theoremA`, `theoremA_top`, `theoremB` (`Main.lean`), `theoremC`, `theoremC_uniform`
  (`TheoremC.lean`), `theorem31` (`NoSampInt.lean`), `theorem14` (`Regularization.lean`), `theorem17`
  (`Multiplier.lean`), `theorem18`, `remark6` (`Peak.lean`), `theorem35`, `theorem36` (`Inclusions.lean`),
  `weightedSpace` (`WeightedSpaces.lean`).
- The `statements()` parser of `check_statements.py` agrees.

**Hypothesis hygiene.** Every hypothesis and explicit argument of every statement was checked against the doc's
proof.
- A script check found no binder unused in the statement type and no duplicate hypothesis.
- The cluster reviews found no hypothesis that the documented proof leaves unused, with one exception:
  - `IsDoublingMeasure.lipschitzWith_massRadius (h)` and `IsDoublingMeasure.continuous_massRadius (h)` (M02).
    The documented proofs (`LipschitzWith.of_le_add (massRadius_le_add_dist μ)`, `continuous_massRadius_any μ`)
    never use `h`.
  - Removing `h` would break dot notation for about 10 consumer docs. Instead, M02 §4.2.4 now prescribes proofs
    through `h`: `OC.lipschitzWith_massRadiusM` with `hne` from `h.tendsto_measure_ball_atTop`, then `.continuous`.
- Hypotheses that are logically redundant but used by the proofs need no action, because the linter will not fire:
  - `hC : 0 < C` in `IsMultiplierWith.{exists_dualFamily, norm_le_tsum, isInterpolating, isSampling}`;
  - `hη : 0 ≤ η` in M17's `lemma42_lipschitz` and its relatives;
  - `0 ≤ r` in `lemma9`, `hL` in `remark4`;
  - `hμ` in `measurable_smoothingRadius`;
  - `hC` in `isRhoSeparatedWith_of_massRadius_le`.

**README and M00.**
- §0: status, with 402 `sorry` declarations.
- §1: table of main statements, now with file names. `theoremA/B` are assembled for general weights in M19; the Theorem
  C row mentions the internal `theoremC_sigma_uniform`; `theorem14` includes `ψ ∈ C^∞`.
- §2.7: where the regular class is used.
- §3: module rows for M07, M08, M10, M15 and M19. The dependency graph is regenerated from the `import` lines. The old
  graph was a hand-drawn uses-graph that no longer matched the imports: e.g. M14 listed M05 but not M08, M12 listed
  M09 but not M01, and M09's use of M05/M06 was not backed by an import.
- M00 §2: the `theorem14` row was stale ("`ψ ∈ C^∞` not claimed"); a paragraph maps each main statement to its module.

## 6. Remaining unresolved tokens (all intentional)

- **Companion-project sources**, cited as sources and not imported:
  - `BOC.exists_holomorphic_clusterPt`, `BOC.hormander`, `OCS.MemBernstein.…`, `OCS.jensenKernel` (M01);
  - the three `OCS.*` provenance names (M15).
- **The private or optional helpers listed in §2.6.**
- **Notation**, not Lean names: `liminf_n`, `fockNorm_n`, `cellPot_k`, `Atoms_z`, `hSsep`, …
- **Mathlib names written relative to a namespace**, all checked to exist: `IsAddLeftInvariant.map_add_left_eq_self`,
  `circleAverage`, …

## 7. Remaining concerns (none blocks the freeze)

1. **Statements with no consumer.** `exists_net` (M14, `Nets.lean`) and `lemma40_density` (M16) were requested
   earlier by M18, but M18 no longer uses them. Both are true. Keeping them costs two implementations; deleting them
   now is the last chance to do so without an approval after the freeze. This audit kept them, because the brief
   allows no statement change unless the statement is wrong. `lemma40` (the printed Lemma 40) is also unused
   downstream, but it is a paper statement.
2. **Statements used only inside their own module** (true and proved in the blueprint; for information):
   - M03: `remark2'`, `sigma_rhoBall_bounds`.
   - M04: `lemma9_gauge`, `lemma12*`, `interval_decay`, `annular_decay_gauge`.
   - M07: `oscillation_small`, `fockNorm_le_liminf`, `memFock_complete`, …
   - M08: `isInterpolating_iff_of_comparable`, `isFiniteUnionRhoSeparated_iff_of_massRadius_le`.
   - M09: `remark6_uniform`, `theorem17_uniform`.
   - M11: several Lemma 23 variants.
3. **Duplicate.** M07 `exists_subseq_tendstoLocallyUniformly_of_bounded` duplicates M01's `…_of_bounded_closedBall`.
   It is kept, and its proof is one line.
4. **Proof sketches are not type-checked.** The argument terms written in the docs, such as `lemma26b hφ hsep hL hΛ`
   or `theorem43 Cd L hL hε r₀`, were compared with the scaffold signatures by reading, not by Lean. Implementers
   should expect minor elaboration differences, for example implicit-argument order inside `variable` blocks.
5. **Pre-existing long docstring lines.** Six files have docstring lines over 100 characters (e.g. `Transfer.lean`
   l. 86). No linter in this build flags them.
6. **Module-system hint.** `Defs.lean` still gets the hint about the module system; this is known (memory: fixable by
   `module` + `public import`, not done here).
