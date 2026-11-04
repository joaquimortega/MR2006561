# M23 — The examples of the introduction (pp. 862–863)

**Lean file:** `MarcoMassanedaOrtega/Examples.lean` (helpers may go to `MarcoMassanedaOrtega/Examples/*.lean`).

**Paper:** introduction, journal pp. 862–863, TeX l. 113–172.

**Statements covered** (frozen, see §3): `isSubharmonicWeight_of_contDiffOn_compl`,
`isDoublingMeasure_of_rpow_comparable`, `rpowDensity`, `example_rpow`, `homogeneousWeight`, `homogeneousDensity`,
`example_homogeneous`, `example_homogeneous_sqrt`, `normSqFG`, `example_FG`, `alpha_neg_two_le`,
`alpha_neg_two_regular`, `appendix_lemma2_step_false`.

**Why.** The thirteen main theorems are quantified over `IsDoublingWeight φ μ`; no other file contains a concrete
instance. This module checks the claims of the introduction about its examples and so shows that the hypothesis is
inhabited by the weights the paper has in mind.

**Depends on** (names checked in the current tree).
- **M02** `Doubling/Basic.lean`: `IsDoublingMeasure` (structure in `Basic.lean`: `doublingWith`, `ne_zero`,
  `measure_ball_lt_top`), `IsDoublingMeasure.measure_ball_massRadius`, `IsDoublingMeasure.massRadius_pos`,
  `strictMonoOn_measure_ball`, `measure_rhoBall_bounds`, `massRadius_comparison`; search the file for the lemmas
  "`1 ≤ μ(D(z,r)) → ρ(z) ≤ r`" and "`μ(D(z,r)) < 1 → r ≤ ρ(z)`" (they exist in some form; `massRadius` is an `sInf`).
- **M07** `Local.lean`: `lemma19a` (`|f(z)|e^{−φ(z)} ≲ ‖f e^{−φ}‖_{L^p(σ|D^r(z))}`).
- **M20** `WeightedSpaces.lean`: `weightedSpace` (`e^{−pψ}ρ_ν^{−2} ≃ e^{−pφ}ρ_μ^α`, `ρ_ν ≃ ρ_μ`), `weightedSpace_fockNorm`.
- **M08** `Translations.lean`: `laplacian_comp_tau` (`Δ(g(x + s·)) = s²(Δg)(x + s·)`), useful for the scaled bump.
- **OC (vendored)**: `integral_mul_laplacian_of_contDiffOn` (`∫ U Δχ = ∫ ΔU χ`, `U ∈ C²(Ω)`, `tsupport χ ⊆ Ω`),
  `continuous_laplacian`, `hasCompactSupport_laplacian`, `laplacian_eq_four_mul_lap`, Wirtinger calculus (`lap`),
  `Foundations/Polar.lean` (integrals in polar coordinates), `Foundations/LocalEstimates.lean`
  (`norm_sq_le_lintegral_ball`: sub-mean value property of `|f|²`).
- **Bridge**: `isSubharmonicWeight_iff_oc` if an OC lemma about `OC.IsSubharmonicWeight` is used.
- **Mathlib:** `Complex.contDiffAt_log` (so `arg = Im ∘ log` is smooth on `slitPlane`), `Complex.arg_neg_eq_arg_sub_pi_of_im_pos`
  and friends (to handle the negative real axis with the `2π`-periodicity of `k`), `contDiffAt_norm` (inner product
  space, off `0`), `Real.contDiffAt_rpow_const_of_ne`, `InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane`
  (or the orthonormal-basis form), `norm_iteratedFDeriv_mul_le` (Leibniz bound), `Real.smoothTransition` /
  `ContDiffBump` (cut-offs), `MeasureTheory.tendsto_integral_of_dominated_convergence`, `lintegral_lintegral_swap`,
  `withDensity_congr_ae`, `setLIntegral_mono`.

**Used by.** Nothing downstream; `README.md` lists the examples.

---

## 1. The paper

p. 862: "Canonical examples of the weights considered are `φ(z) = |z|^β`, with `β > 0`."

p. 863 (spaces `{∫|f|^p e^{−pφ}ρ^α < ∞}`): "… The second case arises when `α = −2`; the standard `F^p_φ` spaces, they
coincide with `{f ∈ H(ℂ) : ∫ |f|^p e^{−pφ} Δφ < ∞}`."

p. 863 ([LS94], [Lyu88]): for `G` bounded smooth convex with the curvature of `∂G` bounded above and below,
Lyubarskiĭ's theorem identifies `E²(G)` with `𝓕_G = {f entire : ∫|f|² e^{−2k(arg z)|z|}|z|^{−1/2} dm < ∞}` (`k` the
support function of `G`). "The spaces `𝓕_G` are of the sort that we are considering, since `φ(z) = |z|k(arg(z))` has
doubling Laplacian and `ρ(z) ≃ √|z|`." Then: "It seems plausible that our spaces also cover some cases where the
curvature vanishes polynomially at some point, via the general Paley–Wiener theorem due to Lutsenko and Yulmukhametov
… it seems likely that it can be norm-equivalent to one of them".

### 1.1 What is formalized, and what is not

- **`|z|^β`**: a doubling weight, `Δφ = β²|z|^{β−2}dm`, `ρ(z) ≃ (1+|z|)^{1−β/2}` (`example_rpow`).
- **`|z|k(arg z)`**: the hypothesis "`G` bounded smooth convex, curvature of `∂G` bounded above and below" is stated
  on `k`: `C²`, `2π`-periodic, `0 < a ≤ k + k'' ≤ b` (`k + k''` is the radius of curvature at the point of `∂G`
  with outer normal `e^{iθ}`). Formalizing support functions of convex sets is not needed for the claim
  (**[D, N-174]**). Then `Δφ = (k + k'')(arg z)|z|^{−1}dm`, doubling, `ρ(z) ≃ (1+|z|)^{1/2}`
  (`example_homogeneous`).
- **`ρ(z) ≃ √|z|`**: true only for `|z| ≥ 1` (or `|z| ≥ c`): `ρ(0) > 0` (**[G, N-173]**,
  `example_homogeneous_sqrt`). The same affects `|z|^{−1/2} ≃ ρ^{−1}`, so `𝓕_G` is not literally the space with weight
  `ρ^{−1}`; the norms are still equivalent on entire functions (sub-mean value property near `0`), `example_FG`.
- **`α = −2`** (N-06): `∫|f|^pe^{−pφ}dΔφ ≲ ‖f‖^p` always (`alpha_neg_two_le`), and `≳` when `Δφ ≃ ρ^{−2}dm`
  (`alpha_neg_two_regular`). The converse for general doubling `Δφ` stays open (N-06).
- **Not formalized:** Lyubarskiĭ's Paley–Wiener theorem (a cited result of [Lyu88], not a claim of the paper) and the
  Lutsenko–Yulmukhametov remark (the paper says "seems plausible", "seems likely": no claim). NOTEBOOK N-160.
- **A counterexample for the Appendix** (N-168): with `φ = |z|^{12}`, `ρ(0)/ρ(z) ≃ (1+|z|)^5`, so the inequality
  `ρ(η)/ρ(z) ≲ (|z−η|/ρ(η))^{1−δ}` used in the Appendix fails (`appendix_lemma2_step_false`).

---

## 2. Proof plan

### 2.1 `isSubharmonicWeight_of_contDiffOn_compl`

Fields of `IsSubharmonicWeight univ φ μ`, `μ = volume.withDensity (ofReal ∘ Δφ)`:
- `continuousOn`: `hφ`. `carried`: `univᶜ = ∅`. `finite_of_compact`: `μ K = ∫⁻_K ofReal(Δφ) ≤ ∫⁻_K ‖Δφ‖ < ∞` (`hloc`).
- `laplacian_eq`: for a test function `χ` (`C^∞`, compact support): `∫ χ dμ = ∫ χ Δφ`
  (`integral_withDensity_eq_integral_toReal_smul` or `integral_withDensity_eq_integral_smul` with
  `ofReal(Δφ)`, using `Δφ ≥ 0` off `a`, i.e. a.e.). Let `b` be a smooth bump, `b = 1` on `D(0,1)`, `0` off `D(0,2)`,
  `b_ε(z) = b((z−a)/ε)`. Split `χ = χ(1−b_ε) + χb_ε`.
  - `tsupport (χ(1−b_ε)) ⊆ {a}ᶜ`, so `∫ φ Δ(χ(1−b_ε)) = ∫ Δφ χ(1−b_ε)` (`integral_mul_laplacian_of_contDiffOn`,
    `Ω = {a}ᶜ`), and this tends to `∫ Δφ χ` as `ε → 0` (dominated convergence, bound `|Δφ||χ|` integrable by `hloc`
    on the compact `tsupport χ`; pointwise for `z ≠ a`).
  - `∫ φ Δ(χb_ε) = ∫ (φ − φ(a)) Δ(χb_ε)` (since `∫ Δ(χb_ε) = 0`: the same identity with `U = 1`), and
    `|…| ≤ sup_{D(a,2ε)}|φ − φ(a)| · ∫|Δ(χb_ε)|`. The `L¹` norm of `Δ(χb_ε)` is bounded for `ε ≤ 1`:
    `|Δ(χb_ε)| ≤ 2‖D²(χb_ε)‖ ≤ C(χ)(1 + ε^{−1} + ε^{−2})` on `D(a,2ε)` (Leibniz, `‖D^k b_ε‖ = ε^{−k}‖D^k b‖`), area
    `4πε²`. Continuity of `φ` at `a` gives `→ 0`.
  - So `∫ φΔχ = lim (∫ φΔ(χ(1−b_ε)) + ∫ φΔ(χb_ε)) = ∫ Δφ χ`. Use a sequence `ε = 1/(n+1)`.

### 2.2 `isDoublingMeasure_of_rpow_comparable`

Write `V(z,r) := r² max(|z|, r)^γ`. **Key estimate:** `c₁ V(z,r) ≤ μ(D(z,r)) ≤ c₂ V(z,r)` for all `z`, `r > 0`,
`c₁, c₂` depending on `γ, c, C`.
- `r ≤ |z|/2`: on `D(z,r)`, `|z|/2 ≤ |ζ| ≤ 3|z|/2`, so the density is between `c 3^{−|γ|}|z|^γ` and
  `C 3^{|γ|}|z|^γ` (or `2^{|γ|}`), times `πr²`.
- `r > |z|/2`: upper, `D(z,r) ⊆ D(0,3r)` and `∫_{D(0,R)}|ζ|^γ dm = 2πR^{γ+2}/(γ+2)` (polar coordinates; `γ > −2`);
  lower, `D(z,r) ⊇ D(z′, r/4)`, `z′ = z + (r/2)u` (`u = z/|z|`, or `1` if `z = 0`), on which `r/4 ≤ |ζ| ≤ 3r`.
  Here `max(|z|,r) ≃ r`.
- Doubling: `V(z,2r) ≤ 4·2^{|γ|}V(z,r)`. `ne_zero` and `measure_ball_lt_top` from the key estimate.
- `ρ(z) ≃ r₀ := (1+|z|)^{−γ/2}`: `V(z, r₀) ≃ 1` (if `|z| ≥ 1`, `r₀ ≤ 2|z|` because `−γ/2 < 1`, so
  `max(|z|, r₀) ≃ |z| ≃ 1+|z|`; if `|z| < 1`, `r₀ ≃ 1`). Then `V(z, Lr₀) ≥ L^{min(2, 2+γ)}V(z,r₀)` and
  `V(z, r₀/L) ≤ L^{−min(2,2+γ)}V(z,r₀)` for `L ≥ 1`; choose `L` with `μ(D(z,Lr₀)) ≥ 1 > μ(D(z,r₀/L))`, and conclude
  `r₀/L ≤ ρ(z) ≤ Lr₀` from the definition of `massRadius` (an `sInf`) and strict monotonicity of `r ↦ μ(D(z,r))`.
- Measurability of the density: `hW`.

### 2.3 `example_rpow`

- `φ = ‖·‖^β` is continuous (`Real.continuousAt_rpow_const`, `β > 0`), `C^∞` off `0`.
- Off `0`, `Δφ = β²|z|^{β−2}`: `φ = g ∘ ‖·‖²` with `g(s) = s^{β/2}`; `Δ(g(|z|²)) = 4(g′(s) + s g″(s))`,
  `s = |z|²` (or through `lap` and the Wirtinger rules, or via directional second derivatives along `z/|z|` and
  `iz/|z|`).
- `Δφ ≥ 0`, locally integrable (`β − 2 > −2`, polar coordinates or §2.2's estimate).
- `isSubharmonicWeight_of_contDiffOn_compl` with `a = 0`, then `withDensity_congr_ae` to replace `ofReal(Δφ)` by
  `ofReal(β²‖z‖^{β−2})` (they agree off `0`).
- `isDoublingMeasure_of_rpow_comparable` with `γ = β − 2`, `W = β²‖·‖^{β−2}` (`c = C = β²`).

### 2.4 `example_homogeneous`, `example_homogeneous_sqrt`

- `φ(z) = |z| k(arg z)` is continuous: off `0`, `k ∘ arg` is continuous (on `slitPlane` by continuity of `arg`, on
  the negative real axis via `k(arg z) = k(arg(−z) + π)` and periodicity); at `0`, `|φ(z)| ≤ |z| sup|k| → 0`
  (`k` is continuous and periodic, hence bounded).
- `C²` off `0`: the same two charts; `arg` is `C^∞` on `slitPlane` (`Im ∘ log`).
- `Δφ(z) = (k + k″)(arg z)/|z|` for `z ≠ 0`. Suggested route: at `z₀ = r₀e^{iθ₀}`, the Laplacian is the sum of the
  second derivatives along the orthonormal directions `e^{iθ₀}`, `ie^{iθ₀}`; along the first, `φ(z₀ + te^{iθ₀}) =
  (r₀ + t)k(θ₀)` (second derivative `0`); along the second, `φ(z₀ + ite^{iθ₀}) = √(r₀² + t²) k(θ₀ + arctan(t/r₀))`,
  whose second derivative at `0` is `k(θ₀)/r₀ + k″(θ₀)/r₀`. Alternatively the product rule
  `Δ(fg) = fΔg + 2∇f·∇g + gΔf` with `f = |z|`, `g = k∘arg`, `∇|z| ⊥ ∇arg`, `Δ arg = 0`, `|∇arg| = 1/|z|`.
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

### 2.6 `alpha_neg_two_le`, `alpha_neg_two_regular`

- `alpha_neg_two_le`: `lemma19a` with `r = 1`, raised to the power `p`:
  `|f(z)|^pe^{−pφ(z)} ≤ C^p ∫_{D(z,ρ(z))} g dσ`, `g = |f|^pe^{−pφ}`. Integrate in `dμ(z)` and swap (Tonelli,
  `lintegral_lintegral_swap`; the set `{(z,ζ) : |z−ζ| < ρ(z)}` is measurable since `ρ` is continuous):
  `∫ g(ζ) μ({z : |z−ζ| < ρ(z)}) dσ(ζ)`, and `|z−ζ| < ρ(z) ⇒ |z − ζ| ≤ Aρ(ζ)` (`massRadius_comparison`), so
  `μ({…}) ≤ μ(D(ζ, Aρ(ζ))) ≤ C_A` (`measure_rhoBall_bounds`). Look for an existing template (the discrete version
  `∑_λ |f(λ)|^pe^{−pφ(λ)} ≲ ‖f‖^p` is proved in M13/M14).
- `alpha_neg_two_regular`: `ρ^{−2} ≤ K w`, so `∫ g ρ^{−2} dm ≤ K ∫ g w dm = K ∫ g d(densityMeasure w)`.

### 2.7 `appendix_lemma2_step_false`

`example_rpow` with `β = 12`: `ρ(z) ≃ (1+|z|)^{−5}`, `ρ(0) ≃ 1`. If `C, δ` existed, then for large `|z|`,
`A^{−2}(1+|z|)^5 ≤ ρ(0)/ρ(z) ≤ C(|z|/ρ(0))^{1−δ} ≤ C′|z|^{1−δ}`, impossible since `1 − δ < 5`.

---

## 3. Frozen statements

See `MarcoMassanedaOrtega/Examples.lean` (scaffold, `sorry`). Changing one needs an APPROVED entry in
`scripts/check_statements.py` and an implementation-log entry in the NOTEBOOK.

## 4. Risks

- §2.1 is the only analytic step with real content; budget for the Leibniz bound on `Δ(χb_ε)`.
- `Complex.arg` near the negative real axis: never differentiate `arg` there; use `arg(−z)` and periodicity.
- `Real.rpow` at `0` (`0^x = 0` for `x ≠ 0`): the densities are only used a.e.
