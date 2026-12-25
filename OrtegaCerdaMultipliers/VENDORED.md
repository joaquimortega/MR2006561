# Vendored files

These files are a copy of a subset of the library `OrtegaCerdaMultipliers` of the companion
project

> J. Ortega-Cerdà, *Multipliers and weighted ∂̄-estimates*, Rev. Mat. Iberoamericana 18 (2002),
> 355–377 — formalization at `github.com/joaquimortega/MR1949832`, commit `0b811f4`
> (same author, Apache-2.0).

They are kept in their original namespace `OC`.  The copy is no longer verbatim: the lint fixes
and the module conversion listed below were made here (no mathematical content changed; every
statement listed only lost hypotheses that its proof never used, so it got stronger).  To update
from the companion project, copy the files again and re-apply these changes (or port them
upstream first).  The bridge between the statement-level definitions of this project (`MMO.*`, in
`MarcoMassanedaOrtega/Defs.lean`) and those of the vendored library (`OC.*`) is
`MarcoMassanedaOrtega/Bridge.lean`; the definitions coincide textually, so the bridge lemmas are
`rfl` or one-line unfoldings.

**Second source.** The two files in `Dbar/` are a copy of `BerndtssonOrtegaCerda/Dbar/{Duality,Hormander}.lean`
of the companion project

> B. Berndtsson, J. Ortega-Cerdà, *On interpolation and sampling in Hilbert spaces of analytic
> functions*, J. Reine Angew. Math. 464 (1995), 109–128 — formalization at
> `github.com/joaquimortega/MR1340337`, commit `9710d41` (same author, Apache-2.0),

with the namespace changed from `BOC` to `OC` and the imports redirected to `Foundations/Basic.lean` and
`Foundations/Wirtinger.lean` (which are themselves copies of the BOC files, see below). No other change: both files
build without warnings here. They give Hörmander's weighted `L²` theorem `OC.hormander`, used only by the
alternative proof of Theorem 18 in the Appendix (`MarcoMassanedaOrtega/Appendix.lean`, M22).

Files (the import closure of what this project uses):

| File | Content used here |
|---|---|
| `Defs.lean` | `OC.dbar`, `OC.IsWeakDbarSol`, `OC.IsSubharmonicWeight`, `OC.massRadius`, … |
| `Dbar/{Duality,Hormander}.lean` | Hilbert-space duality; Hörmander's `L²` estimate for `∂̄` on open sets (`OC.hormander`), from MR1340337 |
| `Foundations/*` | Wirtinger calculus, polar coordinates, Pompeiu formula and Cauchy transform, Weyl's lemma for `∂̄`, mean-value estimates |
| `Doubling/{Abstract,Plane,Line,HypDisc,Export}` | local doubling theory (null spheres, porosity); needed by `Partition/Rectangles` |
| `Potential/*` | `∫ log|z−ζ| Δχ = 2πχ(ζ)`, Weyl's lemma for `Δ`, local potentials, the modified log kernels |
| `LogModulus*.lean` | a function harmonic off a discrete set with logarithmic singularities is `log|h|` |
| `Partition/Rectangles.lean` | rectangle combinatorics: `exists_rect_partition` (bisection and slicing into mass-one quasi-squares) |
| `Quadrature.lean` | Newton identities, `exists_multiset_psum` (points with prescribed power sums) |
| `ModelKernels.lean` | the Schur test (`schur_test`, `schur_test_le_max`) |

## Modifications with respect to MR1949832 @ `0b811f4`

Made so that `lake build` is warning-free with Lean/Mathlib v4.35.0 (fixed in the code, not by
switching linters off).  All callers, here and in `MarcoMassanedaOrtega/`, were updated.

**Unused hypotheses removed** (unused-variables linter).  Where a lemma was left with no
hypothesis mentioning a variable, that variable became explicit.

* `Foundations/Wirtinger.lean`: `fderiv_apply_eq_dz_dbar {f z} (hf : DifferentiableAt ℝ f z) (w)`
  → `fderiv_apply_eq_dz_dbar (f z w)`; the identity holds for every real-linear map.
* `Foundations/Wirtinger.lean`: `fderiv_real_eq_two_re_dz {φ z} (hφ : DifferentiableAt ℝ φ z) (w)`
  → `fderiv_real_eq_two_re_dz (φ z w)`; `fderiv_cplx` is unconditional.
* `Foundations/Polar.lean`: `lintegral_inv_norm_sub_ball (a) {R} (hR : 0 ≤ R)` →
  `lintegral_inv_norm_sub_ball (a R)`; for `R < 0` both sides are `0`.  As a consequence the local
  `have hR : 0 ≤ R` in `lintegral_inv_norm_sub_le` was deleted.
* `Foundations/Pompeiu.lean`: `norm_cauchyTransform_le` loses `(hf : Continuous f)` (the bound
  only uses `‖f‖ ≤ M` and the support).
* `Foundations/Pompeiu.lean`: `differentiableOn_cauchyTransform` loses
  `(hc : HasCompactSupport f)` and `(hU : IsOpen U)`; `Foundations/Weyl.lean` no longer builds the
  then-unused `hgc`.
* `Foundations/DiscGeometry.lean`: `pseudoBall_subset_ball` loses `(hs : 0 < s)`; consequently
  `Foundations/HyperbolicExtra.lean`: `hypBall_subset_ball_tanh {z} (hz) {r} (hr : 0 < r)` →
  `hypBall_subset_ball_tanh {z} (hz) (r)`, and `Foundations/Hyperbolic.lean`
  (`hypBall_subset_ball`) no longer builds the then-unused `hs0 : 0 < tanh r`.
* `Foundations/HyperbolicExtra.lean`: `hypBall_zero {r} (hr : 0 < r)` → `hypBall_zero (r)`.
* `ModelKernels.lean`: `norm_one_sub_conj_mul_le_five_mul` loses `(hw : w ∈ 𝔻)`.
* `Potential/Radial.lean`: `contDiff_cutProfile (hab : a < b)` → `contDiff_cutProfile (a b)`;
  `cutProfile_mem_Icc (hab : a < b) (t)` → `cutProfile_mem_Icc (a b t)`;
  `continuous_cutProfile (hab : a < b)` → `continuous_cutProfile (a b)`;
  `contDiff_kernel (ha : 0 < a) (hab : a < b)` → `contDiff_kernel (a b)`;
  `kernel_eq_zero (ha : 0 < a) (hab) (hz)` → `kernel_eq_zero (hab) (hz)`;
  `kernel_scale (ha : 0 < a) (hab) (hε) (z)` → `kernel_scale (hab) (hε) (z)`.
  Consequently `Potential/Fundamental.lean`: `continuous_kernel_bump {s} (hs : 0 < s)` →
  `continuous_kernel_bump (s)`; `Potential/Weyl.lean`: `contDiff_bumpKernel {s} (hs : 0 < s)` →
  `contDiff_bumpKernel (s)`; in `Potential/Local.lean` (`integral_localPot_mul_laplacian`) the
  local `hHint` is stated for all `ζ` instead of `ζ ∈ Ω`.
* `Partition/Rectangles.lean`: `exists_rect_partition` loses
  `(hfin : ∀ x₁ x₂ y₁ y₂, P x₁ x₂ y₁ y₂ → ν (rect x₁ x₂ y₁ y₂) < ∞)` (finiteness already follows
  from `ν (rect …) = n`).

**Deprecations** (`Partition/Rectangles.lean`): `push_neg` → `push Not`; `if_pos` →
`ite_eq_left`, `if_neg` → `ite_eq_right`, `if_false` → `ite_false` (the replacements named by the
deprecation messages, same statements); the unused simp argument in `simp only [hF] at hFt`
(proof of `rectCore_bisect_x`) was dropped.

**Module system.**  `Defs.lean` and `LogModulus.lean`, the two files importing `Mathlib`
directly, are now modules (`module`, `public import Mathlib` (and `public import
OrtegaCerdaMultipliers.Defs`), content in `@[expose] public noncomputable section`), which removes
Lake's "consider adding `module`" hint.  `@[expose]` keeps all definition bodies unfoldable
downstream, so the `rfl` bridge lemmas still hold; the remaining files are unchanged non-module
files importing them.
- `Doubling/Abstract.lean`: the file-level `set_option linter.unusedSectionVars false` was removed; the 27 theorems that do not use some of the section instances (`[MeasurableSpace X]`, `[OpensMeasurableSpace X]`) now carry explicit `omit … in` clauses.

## Compatibility update for Lean/Mathlib v4.36.0 (2026-11-25)

The files were brought to Lean/Mathlib v4.36.0 with the port made upstream: the changes of
MR1949832 commit `be11cad` (the port, before that project's final quality pass) relative to
`c8916e6` were applied to the copied files (by copying the ported file where the copy was
identical to `c8916e6`, by a 3-way merge for `Doubling/Abstract.lean`, which carries the local
changes listed above), and the port of `BerndtssonOrtegaCerda/Dbar/{Duality,Hormander}.lean` made
in the companion project MR1655834 was merged into the two `Dbar/` files. The changes are
mechanical (deprecation renames, elaboration-order and timeout fixes, the `apriori_identity'`
helper split of `Dbar/Hormander.lean`); no statement changed.

## Port to Lean v4.37.0-rc2 (25 December 2026)

The files compile with Lean v4.37.0-rc2 / Mathlib `a7bad5a`. Two files changed, only inside proofs: in `Dbar/Duality.lean`
renamed lemmas and `memLp_iff_eLpNorm_of_ne_zero` instead of `memLp_iff`, and in `Doubling/HypDisc.lean`
`MeasurableEmbedding.subtypeVal` instead of `MeasurableEmbedding.subtype_coe`. No statement changed.
