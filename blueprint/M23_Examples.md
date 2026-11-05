# M23 — The examples of the introduction (pp. 862–863)

**Lean file:** `MarcoMassanedaOrtega/Examples.lean` (helpers may go to `MarcoMassanedaOrtega/Examples/*.lean`).

**Paper:** abstract and introduction, journal pp. 862–863 and 866, TeX l. 82–86, 113–172, 320–323.

**Statements covered** (frozen, see §3): `isSubharmonicWeight_of_contDiffOn_compl`,
`isDoublingMeasure_of_rpow_comparable`, `example_bounded_density`, `rpowDensity`, `example_rpow`, `homogeneousWeight`, `homogeneousDensity`,
`example_homogeneous`, `example_homogeneous_sqrt`, `normSqFG`, `example_FG`, `alpha_neg_two_le`, `alpha_neg_two_ge`,
`alpha_neg_two_regular`, `appendix_lemma2_step_false`.

**Why.** The thirteen main theorems are quantified over `IsDoublingWeight φ μ`; no other file contains a concrete
instance. This module checks the claims of the introduction about its examples and so shows that the hypothesis is
inhabited by the weights the paper has in mind.

**Depends on** (names checked in the current tree).
- **M02** `Doubling/Basic.lean`: `IsDoublingMeasure` (structure in `Basic.lean`: `doublingWith`, `ne_zero`,
  `measure_ball_lt_top`), `IsDoublingMeasure.measure_ball_massRadius`, `IsDoublingMeasure.massRadius_pos`,
  `IsDoublingMeasure.one_le_measure_ball_iff`, `IsDoublingMeasure.measure_ball_lt_one_iff` (l. 383, 372),
  `measure_rhoBall_bounds`, `massRadius_comparison`.
- **M07** `Local.lean`: `lemma19a_pow` (`(|f(z)|e^{−φ(z)})^p ≤ C∫_{D^r(z)}(|f|e^{−φ})^p dσ`), `fockNorm_eq_lintegral`
  (l. 1279), `bessel_local` (l. 1187, the Fubini template for §2.6).
- **M20** `WeightedSpaces.lean`: `weightedSpace` (`e^{−pψ}ρ_ν^{−2} ≃ e^{−pφ}ρ_μ^α`, `ρ_ν ≃ ρ_μ`), `weightedSpace_fockNorm`.
- **OC (vendored)**: `integral_mul_laplacian_of_contDiffOn` (`∫ U Δχ = ∫ ΔU χ`, `U ∈ C²(Ω)`, `tsupport χ ⊆ Ω`),
  `isSubharmonicWeight_of_contDiffOn` (`Potential/Weyl.lean:496`, a template for the four fields: its `laplacian_eq`
  proof is the `Ω = {a}ᶜ` half of §2.1), `measurable_indicator_ofReal_laplacian`, `continuous_laplacian`,
  `hasCompactSupport_laplacian`, `laplacian_eq_four_mul_lap`, `lap_comp_normSq` (`Foundations/Wirtinger.lean:340`:
  `lap (F(‖·‖²)) = F′(s) + sF″(s)`), `lap_comp_holomorphic` (`Foundations/DiscGeometry.lean:339`:
  `lap (u ∘ F) z = lap u (F z) ‖F′(z)‖²`), `lintegral_ball_comp_norm_sub` (`Foundations/Polar.lean:204`),
  `locallyIntegrable_inv_sub`, `norm_sq_le_lintegral_ball` (`Foundations/LocalEstimates.lean`: sub-mean value property
  of `|f|²`). All paths under `OrtegaCerdaMultipliers/`.
- **Bridge**: `isSubharmonicWeight_iff_oc` if an OC lemma about `OC.IsSubharmonicWeight` is used.
- **Mathlib:** `Complex.contDiffAt_log`, `Complex.deriv_log`, `ContDiffAt.restrict_scalars`,
  `Complex.arg_neg_eq_arg_sub_pi_of_im_pos`, `Complex.arg_neg_eq_arg_add_pi_of_im_neg` (the negative real axis, with the
  `2π`-periodicity of `k`), `Real.contDiffAt_rpow_const_of_ne`, `InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane`,
  `iteratedFDeriv_two_apply`, `ContDiffAt.laplacian_add`, `InnerProductSpace.laplacian_const`,
  `norm_iteratedFDeriv_mul_le` (Leibniz bound), `ContinuousLinearMap.iteratedFDeriv_comp_right` (scaling of the bump),
  `ContDiffBump` (`rIn = 1`, `rOut = 2`; pattern at `Regularization.lean:1083`),
  `MeasureTheory.tendsto_integral_of_dominated_convergence`, `integral_withDensity_eq_integral_toReal_smul₀`,
  `lintegral_lintegral_swap`, `withDensity_congr_ae`, `setLIntegral_mono`.

**Used by.** Nothing downstream; `README.md` lists the examples.

---

## 1. The paper

p. 863: "Canonical examples of the weights considered are `φ(z) = |z|^β`, with `β > 0`."

Abstract (p. 862) and p. 866: the theorems generalise the cases "`Δφ` bounded above and below" ([BeO], [OS]; "in these
cases the function `ρ` is bounded above and below") and "`φ(z) = |z|h(arg z)`, where `h` is a trigonometrically
strictly convex function" ([LS]).

p. 863 (spaces `{∫|f|^p e^{−pφ}ρ^α < ∞}`): "… The second case arises when `α = −2`; the standard `F^p_φ` spaces, they
coincide with `{f ∈ H(ℂ) : ∫ |f|^p e^{−pφ} Δφ < ∞}`."

p. 863 ([LS94], [Lyu88]): for `G` bounded smooth convex with the curvature of `∂G` bounded above and below,
Lyubarskiĭ's theorem identifies `E²(G)` with `𝓕_G = {f entire : ∫|f|² e^{−2k(arg z)|z|}|z|^{−1/2} dm < ∞}` (`k` the
support function of `G`). "The spaces `𝓕_G` are of the sort that we are considering, since `φ(z) = |z|k(arg(z))` has
doubling Laplacian and `ρ(z) ≃ √|z|`." Then: "It seems plausible that our spaces also cover some cases where the
curvature vanishes polynomially at some point, via the general Paley–Wiener theorem due to Lutsenko and Yulmukhametov
… it seems likely that it can be norm-equivalent to one of them".

### 1.1 What is formalized, and what is not

- **Bounded `Δφ`**: `ε ≤ w ≤ M` gives a doubling measure with `ρ ≃ 1` (`example_bounded_density`; the case `γ = 0`
  of §2.2).
- **`|z|^β`**: a doubling weight, `Δφ = β²|z|^{β−2}dm`, `ρ(z) ≃ (1+|z|)^{1−β/2}` (`example_rpow`).
- **`|z|k(arg z)`**: the hypothesis "`G` bounded smooth convex, curvature of `∂G` bounded above and below" is stated
  on `k`: `C²`, `2π`-periodic, `0 < a ≤ k + k'' ≤ b` (`k + k''` is the radius of curvature at the point of `∂G`
  with outer normal `e^{iθ}`). Formalizing support functions of convex sets is not needed for the claim
  (**[D, N-172]**). This is the paper's own wording on pp. 862 and 866 ("`h` trigonometrically strictly convex"); for
  `C²` periodic `k`, `0 < a ≤ k + k'' ≤ b` is equivalent to `k + k'' > 0` (compactness), and `k` may be negative. Then `Δφ = (k + k'')(arg z)|z|^{−1}dm`, doubling, `ρ(z) ≃ (1+|z|)^{1/2}`
  (`example_homogeneous`).
- **`ρ(z) ≃ √|z|`**: true only for `|z| ≥ 1` (or `|z| ≥ c`): `ρ(0) > 0` (**[G, N-171]**,
  `example_homogeneous_sqrt`). The same affects `|z|^{−1/2} ≃ ρ^{−1}`, so `𝓕_G` is not literally the space with weight
  `ρ^{−1}`; the norms are still equivalent on entire functions (sub-mean value property near `0`), `example_FG`.
- **`α = −2`** (N-06): `∫|f|^pe^{−pφ}dΔφ ≲ ‖f‖^p` always (`alpha_neg_two_le`), and `≳` when `ρ^{−2}dm ≤ KΔφ`
  (`alpha_neg_two_ge`), in particular for regular weights (`alpha_neg_two_regular`).
- **[T, N-173]** p. 863 (TeX l. 157): "By the isometry" (print: "By isometry") → "By the isomorphism": the map of the
  previous sentence is an isomorphism (equivalent norms); frames and Riesz families are preserved by isomorphisms. The converse for general doubling `Δφ` stays open (N-06).
- **Not formalized:** Lyubarskiĭ's Paley–Wiener theorem (a cited result of [Lyu88], not a claim of the paper) and the
  Lutsenko–Yulmukhametov remark (the paper says "seems plausible", "seems likely": no claim). NOTEBOOK N-160.
- **A counterexample for the Appendix** (N-168): with `φ = |z|^{12}`, `ρ(0)/ρ(z) ≃ (1+|z|)^5`, so the inequality
  `ρ(η)/ρ(z) ≲ (|z−η|/ρ(η))^{1−δ}` used in the Appendix fails (`appendix_lemma2_step_false`).

---

## 2. Proof plan

### 2.1 `isSubharmonicWeight_of_contDiffOn_compl`

Fields of `IsSubharmonicWeight univ φ μ`, `μ = volume.withDensity (ofReal ∘ Δφ)`. Template:
`OC.isSubharmonicWeight_of_contDiffOn` (`Potential/Weyl.lean:496`, its `laplacian_eq` proof is the `Ω = {a}ᶜ` half
below); `MMO.isSubharmonicWeight_iff_oc` converts.
- `continuousOn`: `hφ`. `carried`: `univᶜ = ∅`. `finite_of_compact`: `μ K = ∫⁻_K ofReal(Δφ) ≤ ∫⁻_K ‖Δφ‖ < ∞` (`hloc`).
- `laplacian_eq`: for a test function `χ` (`C^∞`, compact support): `∫ χ dμ = ∫ χ Δφ`
  (`integral_withDensity_eq_integral_toReal_smul₀`, `Δφ` is only a.e.-measurable from `hloc`; or replace the density by
  `{a}ᶜ.indicator (ofReal ∘ Δφ)`, measurable by `OC.measurable_indicator_ofReal_laplacian`, via `withDensity_congr_ae`;
  `Δφ ≥ 0` off `a`). Let `b` be a smooth bump (`ContDiffBump (0 : ℂ)` with `rIn = 1`, `rOut = 2`), `b = 1` on
  `D̄(0,1)`, support `D(0,2)`, `b_ε(z) = b((z−a)/ε)`. Split `χ = χ(1−b_ε) + χb_ε` (`ContDiffAt.laplacian_add`).
  - `tsupport (χ(1−b_ε)) ⊆ {a}ᶜ`, so `∫ φ Δ(χ(1−b_ε)) = ∫ Δφ χ(1−b_ε)` (`integral_mul_laplacian_of_contDiffOn`,
    `Ω = {a}ᶜ`), and this tends to `∫ Δφ χ` as `ε → 0` (dominated convergence, bound `|Δφ||χ|` integrable by `hloc`
    on the compact `tsupport χ`; pointwise for `z ≠ a`).
  - `∫ φ Δ(χb_ε) = ∫ (φ − φ(a)) Δ(χb_ε)`, since `∫ Δ(χb_ε) = 0` (`integral_mul_laplacian_of_contDiffOn` with
    `Ω = univ`, `U = 1`, and `InnerProductSpace.laplacian_const`). Then
    `|…| ≤ sup_{D(a,2ε)}|φ − φ(a)| · ∫|Δ(χb_ε)|`. The `L¹` norm of `Δ(χb_ε)` is bounded for `ε ≤ 1`:
    `|Δ(χb_ε)| ≤ 2‖D²(χb_ε)‖ ≤ C(χ)(1 + ε^{−1} + ε^{−2})` on `D(a,2ε)` (Leibniz `norm_iteratedFDeriv_mul_le`;
    `‖D^k b_ε‖ = ε^{−k}‖D^k b‖` by `ContinuousLinearMap.iteratedFDeriv_comp_right`), area `4πε²`. Continuity of `φ` at
    `a` gives `→ 0`.
  - So `∫ φΔχ = lim (∫ φΔ(χ(1−b_ε)) + ∫ φΔ(χb_ε)) = ∫ Δφ χ`. Use the sequence `ε = 1/(n+1)`.

### 2.2 `isDoublingMeasure_of_rpow_comparable`

Write `V(z,r) := r² max(|z|, r)^γ`. **Key estimate:** `c₁ V(z,r) ≤ μ(D(z,r)) ≤ c₂ V(z,r)` for all `z`, `r > 0`,
`c₁, c₂` depending on `γ, c, C`.
- `r ≤ |z|/2`: on `D(z,r)`, `|z|/2 ≤ |ζ| ≤ 3|z|/2`, so the density is between `c 3^{−|γ|}|z|^γ` and
  `C 3^{|γ|}|z|^γ` (or `2^{|γ|}`), times `πr²`.
- `r > |z|/2`: upper, `D(z,r) ⊆ D(0,3r)` and `∫_{D(0,R)}|ζ|^γ dm = 2πR^{γ+2}/(γ+2)` (polar coordinates; `γ > −2`);
  lower, `D(z,r) ⊇ D(z′, r/4)`, `z′ = z + (r/2)u` (`u = z/|z|`, or `1` if `z = 0`), on which `r/4 ≤ |ζ| ≤ 3r`.
  Here `max(|z|,r) ≃ r`. (`∫_{D(0,R)}|ζ|^γ dm` by `OC.lintegral_ball_comp_norm_sub` with `F t = ofReal (t^γ)`.)
- Doubling: `V(z,2r) ≤ 4·2^{|γ|}V(z,r)`. `ne_zero` and `measure_ball_lt_top` from the key estimate.
- `ρ(z) ≃ r₀ := (1+|z|)^{−γ/2}`: `V(z, r₀) ≃ 1` (if `|z| ≥ 1`, `r₀ ≤ 2|z|` because `−γ/2 < 1`, so
  `max(|z|, r₀) ≃ |z| ≃ 1+|z|`; if `|z| < 1`, `r₀ ≃ 1`). Then `V(z, Lr₀) ≥ L^{min(2, 2+γ)}V(z,r₀)` and
  `V(z, r₀/L) ≤ L^{−min(2,2+γ)}V(z,r₀)` for `L ≥ 1`; choose `L` with `μ(D(z,Lr₀)) ≥ 1 > μ(D(z,r₀/L))`, and conclude
  `r₀/L ≤ ρ(z) ≤ Lr₀` (`IsDoublingMeasure.one_le_measure_ball_iff`, `measure_ball_lt_one_iff`).
- `example_bounded_density`: the case `γ = 0`, `W = w`, `c = ε`, `C = M`.
- Measurability of the density: `hW`.

### 2.3 `example_rpow`

- `φ = ‖·‖^β` is continuous (`Real.continuousAt_rpow_const`, `β > 0`), `C^∞` off `0`.
- Off `0`, `Δφ = β²|z|^{β−2}`: `φ = g ∘ ‖·‖²` with `g(s) = s^{β/2}` (`Real.contDiffAt_rpow_const_of_ne`,
  `‖z‖^β = (‖z‖²)^{β/2}`); `OC.lap_comp_normSq` gives `lap φ = g′(s) + s g″(s) = (β²/4)s^{β/2−1}`, `s = |z|²`, and
  `Δ = 4 lap`.
- `Δφ ≥ 0`, locally integrable (`β − 2 > −2`, polar coordinates or §2.2's estimate).
- `isSubharmonicWeight_of_contDiffOn_compl` with `a = 0`, then `withDensity_congr_ae` to replace `ofReal(Δφ)` by
  `ofReal(β²‖z‖^{β−2})` (they agree off `0`).
- `isDoublingMeasure_of_rpow_comparable` with `γ = β − 2`, `W = β²‖·‖^{β−2}` (`c = C = β²`).

### 2.4 `example_homogeneous`, `example_homogeneous_sqrt`

- `φ(z) = |z| k(arg z)` is continuous: off `0`, `k ∘ arg` is continuous (on `slitPlane` by continuity of `arg`, on
  the negative real axis via `k(arg z) = k(arg(−z) + π)` and periodicity); at `0`, `|φ(z)| ≤ |z| sup|k| → 0`
  (`k` is continuous and periodic, hence bounded).
- `C²` off `0`: the same two charts; `arg` is `C^∞` on `slitPlane` (`Im ∘ log`).
- `Δφ(z) = (k + k″)(arg z)/|z|` for `z ≠ 0`, by the **conformal chart** (review rv10 F4; Mathlib has neither a
  second-derivative-along-a-line lemma nor a product rule for the Laplacian). Put `u(w) = e^{Re w}k(Im w)`; then
  `φ = u ∘ log` on `ℂ∖{0}` (`log z = log|z| + i arg z`). On `slitPlane` apply `OC.lap_comp_holomorphic`
  (`lap (u ∘ F) z = lap u (F z) ‖F′(z)‖²`) with `F = Complex.log` (`Complex.contDiffAt_log`,
  `ContDiffAt.restrict_scalars ℝ`, `Complex.deriv_log`: `‖F′(z)‖² = |z|^{−2}`). Near the negative axis take
  `F z = log(−z)` and `u_π(w) = e^{Re w}k(Im w + π)`; `φ =ᶠ u_π ∘ F` there by
  `Complex.arg_neg_eq_arg_sub_pi_of_im_pos` / `…_add_pi_of_im_neg`, `arg(−1) = π` and periodicity. This also gives
  `ContDiffAt ℝ 2 φ z` for `z ≠ 0` (`ContDiffAt.comp`). The one computation left:
  `Laplacian.laplacian (fun w ↦ Real.exp w.re * k w.im) w = Real.exp w.re * (k w.im + deriv (deriv k) w.im)`
  (`laplacian_eq_iteratedFDeriv_complexPlane`, `iteratedFDeriv_two_apply`, the `HasFDerivAt` of
  `w ↦ e^x k(y)·reCLM + e^x k′(y)·imCLM`; the cross terms vanish because `re I = 0`, `im 1 = 0`). Then
  `Δφ(z) = 4 lap u(log z)|z|^{−2} = |z|(k+k″)(arg z)/|z|² = (k+k″)(arg z)/|z|`.
- `a/|z| ≤ Δφ ≤ b/|z|`: apply §2.1 and §2.2 with `γ = −1`. `example_homogeneous_sqrt`: `(1+|z|)^{1/2} ≃ √|z|` for
  `|z| ≥ 1`.

### 2.5 `example_FG`

`weightedSpace φ μ hφ (−1) 2` (intro normalisation, N-05) gives `ψ, ν` with
`e^{−2ψ}ρ_ν^{−2} ≃ e^{−2φ}ρ_μ^{−1} ≃ e^{−2φ}(1+|z|)^{−1/2}` (§2.4). `fockNorm ψ ν 2 f ^ 2 = ∫ |f|²e^{−2ψ}ρ_ν^{−2} dm`
(`eLpNorm` at `p = 2`, `sigmaMeasure` is a `withDensity`). Compare `(1+|z|)^{−1/2}` with `|z|^{−1/2}`:
`(1+|z|)^{−1/2} ≤ |z|^{−1/2}` everywhere and `|z|^{−1/2} ≤ √2 (1+|z|)^{−1/2}` for `|z| ≥ 1`. On `D(0,1)`:
`∫_{D(0,1)}|f|²e^{−2φ}|z|^{−1/2} ≤ C sup_{D̄(0,1)}|f|²` (`φ` bounded there, `|z|^{−1/2}` integrable) and
`sup_{D̄(0,1)}|f|² ≤ (1/π)∫_{D(0,2)}|f|² ≤ C′∫_{D(0,2)}|f|²e^{−2φ}(1+|z|)^{−1/2}` (`norm_sq_le_lintegral_ball` with
radius `1`).

### 2.6 `alpha_neg_two_le`, `alpha_neg_two_ge`, `alpha_neg_two_regular`

- `alpha_neg_two_le`: `lemma19a` with `r = 1`, raised to the power `p`:
  `|f(z)|^pe^{−pφ(z)} ≤ C^p ∫_{D(z,ρ(z))} g dσ`, `g = |f|^pe^{−pφ}` (`lemma19a_pow` is exactly this). Integrate in `dμ(z)` and swap (Tonelli,
  `lintegral_lintegral_swap`; the set `{(z,ζ) : |z−ζ| < ρ(z)}` is measurable since `ρ` is continuous):
  `∫ g(ζ) μ({z : |z−ζ| < ρ(z)}) dσ(ζ)`, and `|z−ζ| < ρ(z) ⇒ |z − ζ| ≤ Aρ(ζ)` (`massRadius_comparison`), so
  `μ({…}) ≤ μ(D(ζ, Aρ(ζ))) ≤ C_A` (`measure_rhoBall_bounds`). Template: `bessel_local` (`Local.lean:1187`); for
  `lintegral_lintegral_swap` with an indicator kernel see `SamplingSufficiency.lean:456`.
- `alpha_neg_two_ge`: `fockNorm^p = ∫ g dσ ≤ K ∫ g dμ` (`lintegral_mono_measure`; `fockNorm_eq_lintegral`; `f`, `φ`
  continuous make `f e^{−φ}` measurable, so the `eLpNorm` is the integral).
- `alpha_neg_two_regular`: `ρ^{−2} ≤ K w` (`IsRegularWeight.le_density`), i.e. `sigmaMeasure ≤ K • densityMeasure w`;
  apply `alpha_neg_two_ge`.

### 2.7 `appendix_lemma2_step_false`

`example_rpow` with `β = 12`: `ρ(z) ≃ (1+|z|)^{−5}`, `ρ(0) ≃ 1`. If `C, δ` existed, then for large `|z|`,
`A^{−2}(1+|z|)^5 ≤ ρ(0)/ρ(z) ≤ C(|z|/ρ(0))^{1−δ} ≤ C′|z|^{1−δ}`, impossible since `1 − δ < 5`.

---

## 3. Frozen statements

See `MarcoMassanedaOrtega/Examples.lean` (scaffold, `sorry`), frozen at the tag `scaffold-reviewed-2`. Changing one
needs an APPROVED entry in `scripts/check_statements.py` and an implementation-log entry in the NOTEBOOK.

## 4. Risks

- Check scaffolds with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false <file>` or `lake build`
  (plain `lake env lean` ignores the lakefile's `autoImplicit = false`; rv10 F1 found an auto-bound `π`).
- §2.1 is the only analytic step with real content; budget for the Leibniz bound on `Δ(χb_ε)`.
- `Complex.arg` near the negative real axis: never differentiate `arg` there; use `arg(−z)` and periodicity.
- `Real.rpow` at `0` (`0^x = 0` for `x ≠ 0`): the densities are only used a.e.

---

## 5. Implementation notes (im-ex-calc)

Branch `impl/im-ex-calc`: §2.1, §2.3, §2.4 (`isSubharmonicWeight_of_contDiffOn_compl`, `example_rpow`,
`example_homogeneous`, `example_homogeneous_sqrt`).

**Status.** The four proofs have no `sorry`, and the files build with no warnings (only the other agent's `sorry`s).
The statements are unchanged (`check_statements.py scaffold-reviewed-2`). `#print axioms`:
- `isSubharmonicWeight_of_contDiffOn_compl`: `[propext, Classical.choice, Quot.sound]`.
- The other three add `sorryAx`, and only through the black box `isDoublingMeasure_of_rpow_comparable`.

Every hypothesis of the four frozen statements is used. `hab`'s upper bound `b` is redundant by compactness (rv10 F8),
but the proof uses it as the constant `C` of the black box.

**Auxiliary files.** All of them are in namespace `MMO.Calc`, and `Examples.lean` gets one import line:
`MarcoMassanedaOrtega/Examples/Calculus.lean`, which only imports the two files below. Neither of those imports any
`MarcoMassanedaOrtega` module, only `OrtegaCerdaMultipliers.Potential.Fundamental` and
`OrtegaCerdaMultipliers.Foundations.DiscGeometry`.

`Examples/CalculusCutoff.lean` (§2.1):
- `bumpB`: the `ContDiffBump (0:ℂ)` with `rIn = 1`, `rOut = 2`.
- `scaledBump a ε z = B(ε⁻¹ • (z − a))`. It is written through the CLM `ε⁻¹ • id`, so that
  `iteratedFDeriv_comp_sub` and `ContinuousLinearMap.iteratedFDeriv_comp_right` apply directly.
- `contDiff_bumpB`, `contDiff_scaledBump`, `scaledBump_nonneg`, `scaledBump_le_one`, `norm_smul_sub_eq`,
  `scaledBump_eq_one` (on `D̄(a,ε)`), `scaledBump_eq_zero` (off `D(a,2ε)`).
- `norm_iteratedFDeriv_scaledBump_le`: `‖D^j b_ε(z)‖ ≤ ε^{−j}‖D^j B(·)‖`.
- `abs_laplacian_le`: `|Δf(z)| ≤ 2‖D²f(z)‖`.
- `exists_bound_iteratedFDeriv`: one bound `N` for `‖D^i f‖`, `i ≤ 2`, when `f` is `C²` with compact support.
- `exists_bound_laplacian_mul_scaledBump`: `|Δ(χ b_ε)| ≤ K ε^{−2}` for `0 < ε ≤ 1`, with `K = 8NM`.
- `tsupport_mul_scaledBump_subset`, `tsupport_mul_one_sub_scaledBump_subset`.
- `integral_mul_laplacian_of_contDiffOn_compl`: the analytic content of §2.1. If `φ` is continuous, `C²` off `a` and
  `Δφ ∈ L¹_loc`, then `∫ φ Δχ = ∫ Δφ χ` for every `C²` function `χ` with compact support.

`Examples/CalculusLaplacian.lean` (§2.3, §2.4):
- `norm_rpow_eq_comp_normSq`, `contDiffAt_norm_rpow`, `laplacian_norm_rpow`: `Δ|z|^β = β²|z|^{β−2}` for `z ≠ 0`.
- `hasFDerivAt_exp_re_mul`, `contDiff_exp_re_mul`, `laplacian_exp_re_mul`:
  `Δ(e^{Re w}g(Im w)) = e^{Re w}(g + g'')(Im w)`.
- `contDiffAt_laplacian_of_chart`: the conformal chart, a generic form of rv10 F4.
- `periodic_deriv`: Mathlib has no `Function.Periodic.deriv`.
- `periodic_arg_neg_add_pi`: `h(arg(−w) + π) = h(arg w)` for `2π`-periodic `h` and `w ≠ 0`.
- `deriv_deriv_comp_add_const`.
- `contDiffAt_laplacian_homogeneous`: `|z|k(arg z)` is `C²` at `z ≠ 0`, with `Δ = (k + k'')(arg z)/|z|`.
- `continuous_homogeneous`.
- `locallyIntegrable_of_withDensity_ball_lt_top`: a nonnegative measurable `W` with `∫_{D(z,r)} W < ∞` for every
  disc is in `L¹_loc`.

**Deviations from §2.**
- **§2.1.**
  - The identity for each `n` (`ε = 1/(n+1)`) is `∫ φΔχ = ∫ Δφ·χ(1−b_ε) + ∫ (φ−φ(a))Δ(χb_ε)`. The first term tends
    to `∫ Δφ χ` by dominated convergence (bound `|Δφ χ|`). The second is at most `4πK·sup_{D̄(a,2ε)}|φ−φ(a)|`, which
    tends to `0`. The constant sequence `∫ φΔχ` then has both limits (`tendsto_nhds_unique`).
  - The Leibniz bound uses one constant for `‖D^iχ‖` (`i ≤ 2`) and one for `‖D^jB‖`, and bounds `ε^{−j} ≤ ε^{−2}`.
  - `μ K < ∞`: `ofReal ≤ ‖·‖ₑ` and `hloc` on compacts.
  - `∫ χ dμ`: `integral_withDensity_eq_integral_toReal_smul₀`, with `AEMeasurable` from `hloc` (rv10 F5, first
    option). `toReal ∘ ofReal = id` holds only off `a`, so this step is a.e.
- **§2.3, §2.4: local integrability of `Δφ`.** It comes from the black box (`IsDoublingMeasure.measure_ball_lt_top`
  for the density `W`, then `LocallyIntegrable.congr`, since `Δφ = W` off `0`), not from polar coordinates. Both
  theorems need the black box anyway.
- **§2.4.**
  - Two charts: `F = log` on `slitPlane` with `g = k`, and `F = log(−·)` on `−slitPlane` with `g = k(· + π)`
    (`mem_slitPlane_or_neg_mem_slitPlane`).
  - The identity `k(arg(−w) + π) = k(arg w)` holds for every `w ≠ 0`, not only near the negative axis. It is proved
    without cases, from `Complex.arg_neg_coe_angle` (in `Real.Angle`), `Real.Angle.angle_eq_iff_two_pi_dvd_sub` and
    `Function.Periodic.int_mul`, and it is applied to `k` and to `k''`.
  - In `laplacian_exp_re_mul`, `w ↦ Du(w)·1` is `u` itself and `w ↦ Du(w)·I` is `e^{Re w}g'(Im w)`. So
    `D²u[1,1] + D²u[I,I]` needs one more `HasFDerivAt` (with `g'` for `g`) and `OC.fderiv_fderiv_apply_const`.
  - Continuity of `|z|k(arg z)` at `0` uses only `sup_{[−π,π]}|k|`, since `arg z ∈ [−π, π]`; periodicity is not
    needed there.
- **`example_homogeneous_sqrt`.** Take the `A` of `example_homogeneous`, and `A' = A√2`:
  `√|z| ≤ (1+|z|)^{1/2} ≤ √2·√|z|` for `|z| ≥ 1`.

**Paper.** No new mistakes, gaps or simplifications. The claims checked here (p. 863: `|z|^β`, and `|z|k(arg z)` has
doubling Laplacian with `ρ ≃ √|z|` for `|z| ≥ 1`) are covered by N-171 and N-172. The upper bound in `hab` is
redundant by compactness (rv10 F8).
## 6. Implementation notes (im-ex-measure)

Scope: §2.2 (`isDoublingMeasure_of_rpow_comparable`, `example_bounded_density`), §2.5 (`example_FG`), §2.6
(`alpha_neg_two_le`, `alpha_neg_two_ge`, `alpha_neg_two_regular`), §2.7 (`appendix_lemma2_step_false`). All proved;
the proofs in `Examples.lean` are one to six lines, the work is in `MarcoMassanedaOrtega/Examples/Measure.lean`
(namespace `MMO.ExMeasure`, imported by `Examples.lean`). `example_FG` and `appendix_lemma2_step_false` depend on
`example_homogeneous` and `example_rpow` (the other agent's). The helper lemmas in `Measure.lean` that do the work,
`fockNorm_two_equiv_FG` and `not_exists_ratio_le_rpow`, take those conclusions as hypotheses and are sorry-free.

**Auxiliary lemmas** (`Examples/Measure.lean`):
- Real inequalities: `rpow_mem_of_mem_Icc` (`a ≤ x ≤ a⁻¹ ⇒ a^{|γ|} ≤ x^γ ≤ a^{-|γ|}`, through `exp(γ log x)`), and
  `rpow_comparable` (the case `a = 1/4`, with `x` compared to `y`).
- §2.2: `rpowVol γ z r = r² max(|z|,r)^γ`, with `rpowVol_pos`, `rpowVol_two_mul_le` (`V(z,2r) ≤ 4·4^{|γ|}V(z,r)`),
  `rpowVol_mul_ge` (`V(z,Lr) ≥ L^{2+min(γ,0)}V(z,r)`, `L ≥ 1`), and `rpowVol_scale_bounds` (`V(z,(1+|z|)^{-γ/2}) ≃ 1`).
  Also `lintegral_ball_zero_norm_rpow` (`∫_{D(0,R)}|ζ|^γ = 2πR^{γ+2}/(γ+2)`, from `OC.lintegral_ball_comp_norm_sub`
  and `integral_rpow`), `measure_ball_rpow_bounds` (the key estimate), and `isDoublingMeasure_of_rpow_bounds` (the
  frozen statement).
- §2.6: `enorm_mul_exp_rpow`, `fockNorm_rpow_eq` (`‖f‖^p = ∫|f|^pe^{-pφ}dσ` for continuous `f`, `φ`),
  `alpha_neg_two_le_aux`, `sigmaMeasure_le_of_isRegularWeight`.
- §2.7: `not_exists_ratio_le_rpow` (any `μ` with `ρ(z) ≃ (1+|z|)^e`, `e ≤ −2`).
- §2.5: `lintegral_FG_le`, `lintegral_FG_ge`, `fockNorm_two_sq`, `fockNorm_two_equiv_FG`.

**Deviations from the plan.**
- §2.2, key estimate: the two regimes `r ≤ |z|/2` and `r > |z|/2` are replaced by one argument, so no sub-disc
  `D(z′, r/4)` is needed. Put `M = max(|z|, r)` and `B = D(0, M/4)`.
  - On `S = D(z,r) ∖ B`: `M/4 ≤ |ζ| < 2M`, so `W(ζ)` is between `c4^{−|γ|}M^γ` and `C4^{|γ|}M^γ`.
  - Area of `S`: `vol(S) ≥ ¾πr²`, because `D(z,r) ∩ B = ∅` if `2r < |z|`, and `|B| ≤ πr²/4` otherwise.
  - Upper bound on `D(z,r) ∩ B`: needed only when `|z| ≤ 2r`, and then bounded by the polar integral over `B`.
  The constant `C` of the hypothesis is shown to be `≥ c > 0` (evaluate `hWb` at `z = 1`).
- §2.2, the bounds on `ρ`: with `r₀ = (1+|z|)^{−γ/2}`, `V(z,r₀) = (max(|z|,r₀)/(1+|z|))^γ`. The ratio lies in
  `[q₀, 1]`, where `q₀ = min(½, 2^{−γ/2−1})`. Then `L = max(1, 1/(c₁k₁), 2c₂k₂)^{1/m}` with `m = 2 + min(γ,0)`, and
  `A = L`.
- §2.5:
  - Uses `weightedSpace` (pointwise comparison of the weights), not `weightedSpace_fockNorm`.
  - `‖f‖²_{F²_ψ}` is unwound by `fockNorm_eq_lintegral` (`fockNorm_two_sq`).
  - The sub-mean value bound is used pointwise for `w ∈ D(0,1)`, on `D(w,1) ⊆ D(0,2)`: `|φ| ≤ m` on `D̄(0,2)` (by
    continuity), and `(1+|ζ|)^{−1/2} ≥ 4^{−1/2}` there. No supremum is taken.
  - Off `D(0,1)`, the constant `4^{1/2}` comes from `rpow_comparable` instead of `√2`.
  - The pointwise inequality `(1+|z|)^{−1/2} ≤ |z|^{−1/2}` holds only a.e., since Lean has `0^{−1/2} = 0`.
- §2.6, `alpha_neg_two_le`:
  - `lemma19a_pow` with `r = 1`, followed by Tonelli (`lintegral_lintegral_swap`) on the open set
    `{(z,ζ) : |ζ−z| < ρ(z)}`.
  - `μ{z : |ζ−z| < ρ(z)} ≤ μ(D^{A2^η}(ζ))`, by the second half of `massRadius_comparison` (`qdist < 1`) and
    `measure_rhoBall_bounds`.
  - `SFinite (sigmaMeasure μ)` has to be supplied by unfolding `sigmaMeasure`.
  - `alpha_neg_two_regular` holds with `C = K`.
- §2.7: as planned, through the abstract lemma above.
  - Test point: `z = x ∈ ℝ`, `x = max(ρ(0), |C|A³)`.
  - The left side is `≥ A^{−2}(1+x)^2` (using `e ≤ −2`). The right side is `≤ |C|Ax`, because
    `(x/ρ(0))^{1−δ} ≤ x/ρ(0)` and `ρ(0) ≥ A⁻¹`.
  - A side remark (not a mistake of the paper): the same argument works for every `β ≥ 4` (`e ≤ −1`), using
    `1 − δ < 1`; `β = 12` is just the value fixed in the statement.

**Unused hypotheses of frozen statements:** none.

**[NOTEBOOK] candidates:** none new. The parts handled here confirm, as stated in the paper, the claims of p. 866
("in these cases the function `ρ` is bounded above and below", `example_bounded_density`) and of p. 863 (`𝓕_G` is an
`F²_ψ`, up to N-171 near `0`).
