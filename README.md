# Interpolating and sampling sequences for entire functions — Lean 4 formalization

A complete Lean 4 / Mathlib formalization of

> N. Marco, X. Massaneda and J. Ortega-Cerdà, *Interpolating and sampling sequences for entire functions*,
> Geom. Funct. Anal. **13** (2003), 862–914, doi:10.1007/s00039-003-0434-7, MR2006561.

For a subharmonic weight `φ` on `ℂ` whose Laplacian is a doubling measure, the paper characterises the sampling and
interpolating sequences of the generalized Fock spaces `F^p_φ` by Beurling-type densities adapted to `Δφ`
(Theorems A and B), and proves weighted `L^p` estimates for `∂̄` (Theorem C).

## Status

- **Complete**: every numbered result of the paper is proved, and so are the Appendix (an alternative proof of
  Theorem 18 via Hörmander's `L²` estimate, `theorem18_appendix`, which does not use the multiplier of Theorem 17) and
  the claims of the introduction about its examples (`|z|^β`, `|z|k(arg z)`, `Δφ` bounded, the spaces `𝓕_G`, the
  case `α = −2`; `MarcoMassanedaOrtega/Examples.lean`, which also gives the first concrete instances of the standing
  hypothesis `IsDoublingWeight`). No `sorry`, no `axiom`, no `native_decide`; the build has no warnings.
- **Main results** (`comparator/statements.lean`): Theorems A (`p < ∞` and `p = ∞`), B, C (also uniform), 14, 17, 18,
  31, 35, 36, Remark 6 and the weighted spaces of §2.3. They depend only on `propext`, `Classical.choice`,
  `Quot.sound` and are accepted by `lake comparator` against the self-contained `MMOChallenge.lean`
  (`comparator/README.md`).
- **Errata**: `NOTEBOOK.md` records 173 mistakes, gaps, clarifications and simplifications found in the source
  (among them: Lemma 4(b) is false as printed; the uniformity claimed in Lemma 45 is false; Lemma 9's ε(s); the
  normalisation of the weighted spaces in the introduction; the Appendix's bound of the peak functions misuses
  Lemma 2, N-168, with a counterexample in Lean). A corrected version of the paper, with these corrections
  incorporated, is in [`fixed/ph46_fixed.pdf`](fixed/ph46_fixed.pdf).

## Layout

| Path | Content |
|---|---|
| `MarcoMassanedaOrtega/Defs.lean` | statement-level definitions (imports only Mathlib) |
| `MarcoMassanedaOrtega/**` | the formalization (namespace `MMO`), one or more files per blueprint module |
| `OrtegaCerdaMultipliers/` | subset of the companion formalizations MR1949832 and (for Hörmander's theorem, `Dbar/`) MR1340337, vendored (`VENDORED.md`) |
| `blueprint/` | the blueprint: `README.md` (design, module table, dependency graph) and one detailed doc per module |
| `reviews/` | independent referee reports on the blueprint (rv1–rv10) |
| `comparator/` | main statements, comparator configuration and log |
| `NOTEBOOK.md` | errata and simplifications found in the paper; implementation log |
| `fixed/ph46_fixed.pdf` | the corrected paper (its TeX source, the version with the changes marked and the audits are kept locally) |
| `formalization.yaml` | metadata ([formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) v0.4) |
| `scripts/` | freeze check, challenge generator, blueprint sync, worktree helper, comparator sandbox wrapper, Appendix independence check |

## Building

Lean `v4.37.0-rc2`, Mathlib commit `a7bad5a`:

```sh
lake exe cache get
lake build
COMPARATOR_BWRAP=$PWD/scripts/bwrap-pkgs lake comparator --config comparator/config.json   # see comparator/README.md
```

Formalized with Claude (Anthropic) in Claude Code, directed by J. Ortega-Cerdà. License: Apache-2.0.

## Quality pass (Tau Ceti filters)

Final pass (November 2026, after the port to Lean/Mathlib v4.36.0). Mechanical filters, all passing on the final tree and again after the port to Lean v4.37.0-rc2 (25 December 2026): no `sorry`, `admit`, `axiom`, `native_decide`,
`set_option`, `nolint` or `have _ := h` workarounds in `MarcoMassanedaOrtega/` (`grep`); axioms of
all 13 main results: `propext`, `Classical.choice`, `Quot.sound`; `lake build` with the Mathlib
standard linter set (`weak.linter.mathlibStandardSet`, `unusedVariables.analyzeTactics`,
`longFile = 1500`): 0 errors, 0 warnings, 0 infos (only the `sorry` warnings of `MMOChallenge.lean`); every file has a Mathlib-style copyright header and a module
docstring; longest file 1435 lines; Mathlib environment linters (`#lint in MarcoMassanedaOrtega`):
0 errors in 1427 declarations; no file is longer than 1500 lines (`Local`, `NoSampInt` and
`Translations` were split); `scripts/check_statements.py` and `scripts/check_appendix_independence.py` pass.

```
Quality pass:
- Q1 Mathlib duplicates: checked — no project lemma restates a Mathlib lemma (the small wrappers around
  `TendstoLocallyUniformly`, `dslope`, `Real.smoothTransition` are not Mathlib statements).
- Q2 project duplicates: changed — `seqNorm_congr` (2 copies), `differentiable_dslope` (2),
  `memFock_zero`, `fockNorm_eq_eLpNorm_of_continuous`, `eLpNorm_restrict_le_fockNorm`,
  `exists_maximal_rhoSeparated`, `finite_inter_closedBall_of_sep`, `seqNorm_le_of_eq_zero'`,
  `exists_eq_prod_mul_of_eq_zero`, `(E')`, `peakBound_smul`/`tsum_dual_eval` reduced to one copy each.
  Kept: `Appendix.lean` is deliberately independent of the main chain (checked by
  `scripts/check_appendix_independence.py`).
- Q3 hypotheses: changed — unused hypothesis dropped from `approx_hreal`; unused `have`s, `set ... with`
  equations and pattern variables removed (about 600 linter hits); main statements untouched.
- Q4 section variables: checked — no declaration picks up an unused `variable` binder (`#lint`).
- Q5 proofs: changed — every declaration over 100 lines was split into named helper lemmas (53 of them,
  up to 567 lines, e.g. `exists_approx_of_tendstoWeak_aux`, `IsMultiplierWith.norm_le_tsum`, `theorem41`);
  no declaration now exceeds 100 lines; about 180 declarations of 51–100 lines remain.
```

Not applied: Tau Ceti requires every file to be a `module`; here only `Defs.lean` is (it must be, for
the comparator challenge). No hypothesis of a main theorem was dropped (the frozen statements are kept for
fidelity). The vendored library `OrtegaCerdaMultipliers/` was outside the pass (a port-only copy of the
upstream libraries, which had their own pass).
