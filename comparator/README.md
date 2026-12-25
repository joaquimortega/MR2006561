# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) is a trustworthy judge for Lean proofs; Lean v4.35 ships it as
`lake comparator`. For every theorem listed in `config.json` it checks that:
1. it is stated in `MMOSolution` exactly as in `MMOChallenge` (all declarations used in the statements must coincide);
2. it uses no axioms beyond `propext`, `Quot.sound` and `Classical.choice`;
3. it is accepted by the Lean kernel.

## Files

| File | Role |
|---|---|
| `../MMOChallenge.lean` | **The self-contained file with the main results.** It imports only `Mathlib`, contains every definition used in the statements (a verbatim copy of `MarcoMassanedaOrtega/Defs.lean`), and states the thirteen main theorems with `sorry`. |
| `statements.lean` | The main-theorem statements, identical to those in the project. |
| `../scripts/make_challenge.py` | Regenerates `MMOChallenge.lean` and `config.json` from `Defs.lean` and `statements.lean`. |
| `../MMOSolution.lean` | `import MarcoMassanedaOrtega`: the project proves the theorems with the same names (namespace `MMO`). |
| `config.json` | The comparator configuration (13 theorems). |
| `last_run.log` | The log of the last run. |

## The thirteen theorems

| Name | Paper |
|---|---|
| `MMO.theoremA` | Theorem A, `1 ≤ p < ∞`: sampling ⟺ finite union of ρ-separated sequences containing a ρ-separated `Λ'` with `D⁻(Λ') > 1/2π` |
| `MMO.theoremA_top` | Theorem A, `p = ∞` |
| `MMO.theoremB` | Theorem B: interpolating ⟺ ρ-separated and `D⁺(Λ) < 1/2π`, all `p ∈ [1, ∞]` |
| `MMO.theoremC`, `MMO.theoremC_uniform` | Theorem C: `∂̄u = f` with `‖u e^{-φ}‖_p ≲ ‖f e^{-φ} ρ‖_p`, one `u` for all `p ∈ [1, ∞]`; uniform constant |
| `MMO.theorem31` | Theorem 31: no sequence is both sampling and interpolating |
| `MMO.theorem14` | Theorem 14 + Remark 5: regularisation of the weight (`ψ ∈ C^∞`, `Δψ = w dm` with `w ≃ ρ⁻²`, `|∇w| ≲ ρ⁻³`, equal densities) |
| `MMO.theorem17` | Theorem 17: the multiplier |
| `MMO.theorem18` | Theorem 18: peak functions |
| `MMO.remark6` | Lemma 21 / Remark 6: size of point evaluations in `F^p_φ` |
| `MMO.theorem35`, `MMO.theorem36` | Theorems 35, 36: inclusions between spaces of interpolating / sampling sequences |
| `MMO.weightedSpace` | §2.3 (with the normalisation of the introduction corrected, NOTEBOOK N-05) |

## How to run

From the repository root:

```sh
lake exe cache get                     # prebuilt Mathlib
python3 scripts/make_challenge.py      # (re)generate MMOChallenge.lean and comparator/config.json
lake build MMOChallenge MMOSolution    # optional: warms the cache
COMPARATOR_BWRAP=$PWD/scripts/bwrap-pkgs lake comparator --config comparator/config.json
```

`lake comparator` builds and exports `MMOChallenge` and `MMOSolution` inside a `bwrap` sandbox (bubblewrap must be
installed) and runs the Lean kernel on the export. If `.lake/packages` is a symlink to a directory outside the project
(as here, where it points to a shared prebuilt Mathlib), the symlink dangles inside the sandbox;
`scripts/bwrap-pkgs` is a wrapper for `bwrap` that adds a read-only bind of the symlink target. Without such a
symlink, plain `lake comparator --config comparator/config.json` suffices.

Expected final output (obtained on 2026-11-05 with Lean v4.35.0 and Mathlib v4.35.0, after adding M22 and M23, on 2026-11-25 with Lean v4.36.0 and Mathlib v4.36.0 after the final quality pass, and again on 2026-12-25 with Lean v4.37.0-rc2 and Mathlib `a7bad5a`; log in `last_run.log`):

```
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```
