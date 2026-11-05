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
  Lemma 2, N-168, with a counterexample in Lean).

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
| `formalization.yaml` | metadata ([formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) v0.4) |
| `scripts/` | freeze check, challenge generator, blueprint sync, worktree helper, comparator sandbox wrapper, Appendix independence check |

## Building

Lean `v4.35.0`, Mathlib `v4.35.0`:

```sh
lake exe cache get
lake build
COMPARATOR_BWRAP=$PWD/scripts/bwrap-pkgs lake comparator --config comparator/config.json   # see comparator/README.md
```

Formalized with Claude (Anthropic) in Claude Code, directed by J. Ortega-Cerdà. License: Apache-2.0.
