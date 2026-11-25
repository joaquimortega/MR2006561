# M11 — Scaled translations and invariance (§3.4)

**Lean file:** `MarcoMassanedaOrtega/Translations.lean`.

**Paper:** §3.4, pp. 886–888: the class `W_φ`, the kernel `κ` and the operator `K` (p. 886), `τ_x`,
`φ_x`, `h_x`, `H_x`, `T_x` (p. 887), Lemma 22 with identity (11), Lemma 23 (p. 888).
Also the uses of translations of `(1+ε)φ` in Lemma 29 (p. 894) and Theorem 36(b) (p. 900).

**Statements covered.** Scaled translations `tau`, `tauInv`, the pull-back measure `pullback` and
density `pullbackDensity`; identity (11) `massRadius_pullback` (every measure, every scale);
invariance of doubling, weights and the regular class (`IsRegularWeight.comp_tau`, same `Cd, K`);
multiples `exists_isRegularWeight_const_mul`, `IsRegularWeight.const_mul`, `densityMeasure_const_mul`
(the last two in the forms used by M17, M18); uniform growth `exists_density_growth`; the kernel
`kappa`, the operator `potK` and its properties (`abs_kappa_le`, `integrable_kappa_mul`,
`continuous_potK`, `integral_potK_mul_laplacian`, `isSubharmonicWeight_potK`, `potK_const_mul`,
`tendstoLocallyUniformly_potK`); `translatedWeight`, `lemma22a`, `kernelDegree`, `kernelDegree_spec`,
`stdTranslatedWeight`; `exists_differentiable_re_eq` (`H_x`); `transOp`, `transOpInv`, `lemma22b`,
`lemma22b_memFock`, `seqNorm_transOp`; `lemma23a_with`, `lemma23a`,
`isFiniteUnionRhoSeparated_pullback_iff`, `lemma23b_sampling_with`, `lemma23b_sampling`,
`lemma23b_interpolating_with`, `lemma23b_interpolating`, `densityQuot_pullback`, `lemma23c`. The
`_with` versions are stated with the shared predicates `IsSamplingWith`, `IsInterpolatingWith` of
`Basic.lean` (constants in `ℝ≥0`), as M12/M13 use them.

**Depends on** (resolved; every name checked against the scaffold statement).
- **M02** (`Doubling/Basic.lean`): uses `IsDoublingWeight.isDoublingMeasure` (§4.2, §4.4: a regular
  `(φ, w)` gives `IsDoublingMeasure (densityMeasure w) Cd` from the fields `doublingWeight`,
  `doublingWith`), `IsDoublingMeasure.massRadius_pos` (§4.1, §4.2, §4.4), `IsDoublingMeasure.smul`,
  `IsDoublingMeasure.measure_ball_massRadius` (§4.2, `exists_isRegularWeight_const_mul`: doubling of
  `μ_{c₀⁻¹}` and the hypothesis `∃ r, 0 < r ∧ 1 ≤ μ_{c₀⁻¹}(ball z r)` of
  `massRadius_antitone_measure`), `massRadius_antitone_measure`, `massRadius_smul_comparison`,
  `corollary3` (§4.2), `massRadius_comparison` (§4.2, `exists_density_growth`).
- **M03** (`Integrals.lean`): uses `IsRhoSeparatedWith`, `isRhoSeparated_iff` (§4.6).
- **M00** (`Basic.lean`): uses `IsSamplingWith`, `IsInterpolatingWith` (§4.6, in
  `lemma23b_sampling_with`, `lemma23b_interpolating_with`), `IsRegularWeight`, `densityMeasure`.
- **Bridge** (`Bridge.lean`): uses `isSubharmonicWeight_iff_oc` (§4.4, to apply the `OC` lemmas).
- Nothing from M08 (`Translations.lean` imports only `Integrals` and `Bridge`).
- **OC** (vendored, `Potential/Fundamental.lean`, `Potential/Weyl.lean`; all proved): uses
  `OC.integral_log_norm_sub_mul_laplacian` (`∫ log|z − ζ| Δχ(z) dm(z) = 2πχ(ζ)` for `χ ∈ C²_c`),
  `OC.integral_mul_laplacian_eq_zero_of_harmonicOnNhd`, `OC.integrableOn_log_norm_sub_uniform`,
  `OC.locallyIntegrable_log_norm_sub`, `OC.continuous_laplacian`, `OC.hasCompactSupport_laplacian`,
  `OC.laplacian_eq_zero_of_notMem_tsupport` (§4.3: near-field bounds, Fubini, `ΔK[f] = f`);
  `OC.IsSubharmonicWeight.add_harmonic`, `OC.IsSubharmonicWeight.harmonicOnNhd_sub` (§4.4).
- **Mathlib** (checked): `Complex.logTaylor`, `Complex.norm_log_sub_logTaylor_le`,
  `Complex.log_re`, `AnalyticAt.harmonicAt_re`, `InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_univ_re_eq`,
  `integrable_one_add_norm` (`Analysis/SpecialFunctions/JapaneseBracket.lean`),
  `continuousAt_of_dominated`, `continuous_of_dominated`, `tendstoLocallyUniformly_iff_forall_isCompact`,
  `Measure.map_smul`, `Measure.map_addHaar_smul`, `IsAddLeftInvariant.map_add_left_eq_self`,
  `MeasurableEmbedding.map_apply`, `MeasurableEmbedding.lintegral_map`,
  `MeasurableEmbedding.eLpNorm_map_measure`, `Homeomorph.toMeasurableEquiv`, `Real.sInf_smul_of_nonneg`,
  `iteratedFDeriv_comp_sub`, `ContinuousLinearMap.iteratedFDeriv_comp_right`,
  `InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane`, `Measure.integral_comp_smul`, `Equiv.tsum_eq`,
  `withDensity_smul'`, `ENNReal.ofReal_mul`, `TendstoLocallyUniformly.continuous` (hypothesis
  `∃ᶠ n in p, Continuous (F n)`), `TendstoLocallyUniformly.tendstoLocallyUniformlyOn`,
  `TendstoLocallyUniformlyOn.tendsto_at`, `le_of_tendsto'`, `Filter.Frequently.of_forall`,
  `inv_le_of_inv_le₀`, `one_le_inv₀`.

**Used by.**
- **M12** (weak limits, Lemma 24, Corollary 25, Lemma 26; and the translation wrappers of
  `WeakLimits.lean` used by M13, `fockNorm_transl`, `isSamplingWith_transl_iff`, …): `tau`, `pullback`, `pullbackDensity`, `pullback_densityMeasure`,
  `massRadius_pullback`, `massRadius_pullback_self_zero`, `IsRegularWeight.comp_tau`,
  `IsRegularWeight.of_isSubharmonicWeight`, `exists_density_growth`, `kappa`, `potK`, `abs_kappa_le`,
  `continuous_potK`, `isSubharmonicWeight_potK`, `tendstoLocallyUniformly_potK`,
  `stdTranslatedWeight`, `exists_differentiable_re_eq`,
  `transOp`, `lemma22b`, `lemma22b_memFock`, `seqNorm_transOp`, `lemma23a_with`,
  `lemma23b_sampling_with`, `lemma23b_interpolating_with`, `densityQuot_pullback`.
- **M13** (Proposition 28, Lemma 29, Theorem 31, Lemma 33): `tau`, `tau_tauInv`, `transOp`,
  `transOpInv`, `transOp_transOpInv`, `pullbackDensity` (Lemmas 22(b), 23 through M12's wrappers).
- **M17, M18**: `IsRegularWeight.const_mul`, `densityMeasure_const_mul` (the weights `(1 ± ε)φ`).
- **M14–M16, M19**: indirectly, through M12 and M13.

---

## 1. The paper

**The class `W_φ`** (p. 886): subharmonic `ψ` with (i) `Δψ` doubling with `C_{Δψ} ≤ C_{Δφ}`;
(ii) `∫_{D_φ(0)} Δψ ≃ 1`; (iii) `ψ(0) = 0`. "An important property of `W_φ` is that there exists `η`
such that `Δψ(z) ≲ |z|^{2η}` for all `ψ ∈ W_φ` of class `C²`. This is a consequence of (5) and the fact
that `Δψ ≃ 1/ρ_ψ²`."

**The kernel** (p. 886). "Fix `q > 2η + 1` and consider the kernel
`κ(z,ζ) := (1/2π)[log|1 − z/ζ| − Re(P_q(z/ζ)) χ_{ℂ∖D(0,1)}(ζ)]`, where `P_q` is the Taylor polynomial
of degree `q` of `log(1+x)` around `x = 0`, and its associated integral operator
`K[f](z) = ∫ κ(z,ζ) f(ζ) dm(ζ)`. This operator solves the Poisson equation, that is `ΔK[f] = f`."

**Translations** (p. 887). `τ_x(z) = x + zρ_φ(x)`; `φ_x(z) = K[Δ(φ∘τ_x)](z) − K[Δ(φ∘τ_x)](0)`;
`h_x := φ∘τ_x − φ_x` "is harmonic"; `H_x` holomorphic with `Re H_x = h_x`;
`T^φ_x f(z) = f(τ_x(z)) e^{−H_x(z)}`.

**Lemma 22** (p. 887). For every `x ∈ ℂ`: (a) `φ_x ∈ W_φ` and `ρ_{φ_x}(0) = 1`; (b) `T^φ_x` is an
isometry from `F^p_φ` to `F^p_{φ_x}`, `1 ≤ p ≤ ∞`. Proof via
**(11)** `ρ_φ(τ_x(z)) = ρ_{φ_x}(z) ρ_φ(x)` and (12) `d_{φ_x}(z,ζ) = d_φ(τ_x z, τ_x ζ)`.

**Lemma 23** (p. 888). With `Λ_x = τ_x⁻¹(Λ)`: (a) `Λ` is `ρ`-separated iff `Λ_x` is
`ρ_{φ_x}`-separated; (b) `Λ ∈ Int F^p_φ` iff `Λ_x ∈ Int F^p_{φ_x}`, and the same for `Samp`, "the
interpolation and sampling constants remain the same"; (c) `D^±_{Δφ}(Λ) = D^±_{Δφ_x}(Λ_x)`, via
`D_{Δφ}(z, r, Λ) = D_{Δφ_x}(τ_x⁻¹(z), r, Λ_x)` (13).

### 1.1 Problems in the printed text [NOTEBOOK]

- **[NOTEBOOK T] sign of the Taylor polynomial** (p. 886, SOURCE_DIFFERENCES B7). `P_q` must be the
  Taylor polynomial of `log(1 − x)`, `P_q(x) = −∑_{j=1}^q x^j/j`, not of `log(1 + x)`: otherwise
  `log|1 − w| − Re P_q(w) = −2 Re w + O(|w|²)` and there is no decay. In Lean:
  `P_q(x) = logTaylor (q + 1) (−x)` (Mathlib's `logTaylor n` is the Taylor polynomial of
  `log(1 + ·)` of degree `n − 1`).
- **[NOTEBOOK T] remainder exponent** (proof of Lemma 24, p. 889, B8). With the degree-`q` Taylor
  polynomial the remainder is `O(|z/ζ|^{q+1})` (`abs_kappa_le`), not `(R/|ζ|)^q`. With `q + 1` the
  hypothesis `q > 2η + 1` is exactly what makes `∫_{|ζ|>t} |ζ|^{2η−q−1} dm(ζ)` finite
  (`2η − q − 1 < −2`); with the printed exponent `q` one would need `q > 2η + 2`. In Lean the
  condition is `a + 1 < q` for densities `|f(ζ)| ≤ B(1 + |ζ|)^a` (`a = 2η`).
- **[NOTEBOOK T] growth bound** (p. 886). "`Δψ(z) ≲ |z|^{2η}`" should be `Δψ(z) ≲ (1 + |z|)^{2η}`
  (the density is positive near `0`). The constant depends on the doubling constant, the constant in
  `Δψ ≃ ρ_ψ⁻²`, and a lower bound for `ρ_ψ(0)` (condition (ii)); `η` depends only on the doubling
  constant (Remark 1 (5), uniform form `massRadius_comparison`).
- **[NOTEBOOK G] "It is clear that `h_x` is harmonic"** (p. 887). `φ ∘ τ_x` and `φ_x` are continuous
  with the same distributional Laplacian (this needs `ΔK[f] = f`, which in turn needs the growth
  bound and `q > 2η + 1`); Weyl's lemma then gives that the difference is harmonic
  (`OC.IsSubharmonicWeight.harmonicOnNhd_sub`). `H_x` exists because `ℂ` is simply connected
  (Mathlib `InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_univ_re_eq`).
- **[NOTEBOOK S] Lemma 22(b) and Lemma 23 hold for every scale.** The only property used is (11),
  and the pull-back identity `ρ_{μ_{x,s}}(z) = ρ_μ(x + sz)/s` holds for every `s > 0` and every
  measure (it is a rescaling of the defining infimum). Likewise the isometry holds for **any** weight
  `ψ` and any entire `H` with `Re H = φ ∘ τ − ψ`. Formalised in this generality.
- **[NOTEBOOK G] translations of `(1 + ε)φ` in Lemma 29** (p. 894). The proof sets
  `ψ_n = (1+ε_n)φ`, `Λ_n = (τ^{ψ_n}_{z_n})⁻¹(Λ)`, `g_n = T^{ψ_n}_{z_n} f_n` and "denoting
  `ψ_{n,z_n} = (1+ε_n)φ_{z_n}`". But `τ^{ψ_n}_{z_n}` has the scale `ρ_{ψ_n}(z_n) = ρ_{(1+ε_n)μ}(z_n)`,
  while `φ_{z_n}` is built with `τ^φ_{z_n}` (scale `ρ_φ(z_n)`); the translated weight of `ψ_n` at its
  own scale is not `(1+ε_n)φ_{z_n}`, and the weak limit `(Λ*, φ*)` must belong to `W(Λ, φ)`, which is
  defined with the `τ^φ` translations. **Fix:** translate with `τ_{z_n} = τ^φ_{z_n}` (scale
  `ρ_φ(z_n)`) and use the harmonic part `(1+ε_n)H_{z_n}`:
  `g_n = (f_n ∘ τ_{z_n}) e^{−(1+ε_n)H_{z_n}}`. Since `K` is linear,
  the translated weight of `(1+ε_n)φ` at scale `ρ_φ(z_n)` is exactly `(1+ε_n)φ_{z_n}`
  (`translatedWeight_const_mul`), its Laplacian is `(1+ε_n)μ_{z_n}` (`pullback_smul`), and `g_n` is an
  isometry `F^∞_{(1+ε_n)φ} → F^∞_{(1+ε_n)φ_{z_n}}` by Lemma 22(b) at that scale (`lemma22b` with
  `ψ = (1+ε_n)φ_{z_n}`, `H = (1+ε_n)H_{z_n}`, measure `(1+ε_n)μ`). Then `Λ_n = τ_{z_n}⁻¹(Λ)` and
  `(1+ε_n)φ_{z_n} → φ*` whenever `φ_{z_n} → φ*`.
- **[NOTEBOOK E] Theorem 36(b)** (p. 900; SOURCE_DIFFERENCES B14 and §3c). The proof writes
  `f̃_n = T^φ_{z_n} f_n` with `f_n ∈ F^∞_{(1+ε_n)φ}` and weight `φ_n = (1+ε_n)φ_{z_n}`. Then
  `|f̃_n| e^{−(1+ε_n)φ_{z_n}} = |f_n ∘ τ_{z_n}| e^{−(1+ε_n)φ∘τ_{z_n}} e^{ε_n h_{z_n}}`, which is not
  controlled (`h_{z_n}` is unbounded). The operator must be `f ↦ (f ∘ τ_{z_n}) e^{−(1+ε_n)H_{z_n}}`,
  exactly as in the fix of Lemma 29 (scale `ρ_φ(z_n)`, harmonic part `(1+ε_n)H_{z_n}`). With this,
  `|f̃_n(0)| e^{−φ_n(0)} = |f_n(z_n)| e^{−(1+ε_n)φ(z_n)}` and the rest of the argument is unchanged
  (together with the missing normalisation `‖f_n‖ ≤ 2`, B14).
- **[NOTEBOOK D] the kernel for `|ζ| < 1`.** We use `(2π)⁻¹ log|z − ζ|` instead of
  `(2π)⁻¹ log|1 − z/ζ| = (2π)⁻¹(log|z − ζ| − log|ζ|)`; the difference depends only on `ζ`, so `K[f]`
  changes by a constant, which cancels in `φ_x = K[·] − K[·](0)`. This avoids the singularity at
  `ζ = 0` and the junk value `z/0 = 0`.
- **[NOTEBOOK D] normalisation.** Instead of `W_φ` we use regular weights (`IsRegularWeight`) with
  `ρ(0) ∈ [C₀⁻¹, C₀]`: the translations `(x, s)` with `s ∈ [ρ(x)/C₀, C₀ρ(x)]`, and the weights
  `(1+ε)φ_x` (`ρ_{(1+ε)μ_x}(0) ∈ [A⁻¹, 1]`), are all in this class with uniform constants.
  (12) (`d_φ` is an isometry) is not formalised (README §2.5).

## 2. Design decisions

1. **Arbitrary scale.** `tau x s z = x + s z` for any `s : ℝ` (the lemmas assume `0 < s`). The paper's
   `τ_x` is `tau x (ρ(x))`. All of Lemma 22(b), Lemma 23 and the regular-class invariance hold for
   every `s > 0` with the same constants; only `ρ_{φ_{x,s}}(0) = ρ(x)/s` depends on `s`.
2. **Pull-back measure.** `pullback μ x s = map (tauInv x s) μ`, so `pullback μ x s (E) = μ(τ(E))`.
   This is the Laplacian of `φ ∘ τ` (`IsSubharmonicWeight.comp_tau`), with no factor `s²` (the factor
   appears for densities: `pullbackDensity w x s = s² w ∘ τ`, `pullback_densityMeasure`).
3. **General `ψ, H` in Lemmas 22(b), 23.** The statements take any `ψ` and any `H` with
   `∀ z, (H z).re = φ (tau x s z) − ψ z` (differentiability of `H` only where holomorphy of
   `T f` matters). This covers `φ_x` with `H_x`, `(1+ε)φ_x` with `(1+ε)H_x`, and the plain
   `φ ∘ τ` with `H = 0`.
4. **Kernel degree.** `lemma22a Cd : ∃ q₀, ∀ q ≥ q₀, …`; `kernelDegree Cd := Classical.choose (lemma22a Cd)`
   fixes one degree per doubling constant, and `stdTranslatedWeight Cd w x` is the paper's `φ_x`.
   Downstream statements use `stdTranslatedWeight Cd w x` (for `φ`) and
   `fun z ↦ (1 + ε) * stdTranslatedWeight Cd w x z` (for `(1+ε)φ`, by `translatedWeight_const_mul`)
   and never carry `∃ q₀`. Note that the weights `(1+ε)φ` have the same doubling constant `Cd`, so the
   same degree works for them.
5. **`H_x` is not a definition.** It is obtained from `exists_differentiable_re_eq` (non-unique up to
   an imaginary constant, which is irrelevant). Downstream modules choose `H` with `choose`.
6. **Regular class.** `translatedWeight` needs a density with polynomial growth, so §3.4 is stated
   for regular weights (README §2.7). `IsRegularWeight.of_isSubharmonicWeight` says that the class only
   depends on the density.

## 3. Constants
`(A, δ, η)` from `massRadius_comparison Cd`; `(A₃, γ₃)` from `corollary3 Cd`; `A(c)` from
`massRadius_smul_comparison Cd c`. All constants depend only on the displayed parameters.

## 4. Detailed proofs

### 4.1 Elementary facts
**`tau_tauInv`, `tauInv_tau`.** `(s : ℂ) ≠ 0`; `field_simp`. **`dist_tau`.**
`dist (x + sz) (x + sw) = ‖s(z − w)‖ = |s| ‖z − w‖ = s·dist z w`.
`tau x s` is a homeomorphism of `ℂ` for `s ≠ 0` (inverse `tauInv x s`), hence a measurable
equivalence (`Homeomorph.toMeasurableEquiv`) and a measurable embedding.

**`pullback_apply`.** `MeasurableEmbedding.map_apply` (valid for every set):
`pullback μ x s E = μ (tauInv⁻¹' E)` and `tauInv⁻¹' E = tau '' E` (bijection).
**`pullback_ball`.** `tau '' ball z r = ball (tau z) (s r)` (`dist_tau`, surjectivity).
**`pullback_smul`.** `Measure.map_smul`.

**`pullback_densityMeasure`.** Both sides are measures; compare on measurable `E`
(`Measure.ext`). Lebesgue measure scales: `map (tau x s) volume = ofReal(s⁻²) • volume`
(`Measure.map_addHaar_smul` with `finrank ℝ ℂ = 2`, and translation invariance
`map_add_left_eq_self`). Hence, for any `g : ℂ → ℝ≥0∞` (no measurability needed,
`MeasurableEmbedding.lintegral_map`, `MeasurableEmbedding.restrict_map`):
`∫⁻_E g(τz) dz = s⁻² ∫⁻_{τ(E)} g(ζ) dζ`. With `g = ofReal ∘ w`:
`densityMeasure (pullbackDensity w x s) E = ∫⁻_E ofReal(s² w(τz)) dz = s² · s⁻² ∫⁻_{τ(E)} ofReal(w) = pullback (densityMeasure w) x s E`
(`ofReal(s² t) = ofReal(s²) ofReal(t)` since `s² ≥ 0`).

**`massRadius_pullback`** (identity (11)). By `pullback_ball`,
`{r | 0 < r ∧ 1 ≤ μ_{x,s}(ball z r)} = {r | 0 < r ∧ 1 ≤ μ(ball (τz) (sr))} = s⁻¹ • S`, where
`S = {R | 0 < R ∧ 1 ≤ μ(ball (τz) R)}`. `Real.sInf_smul_of_nonneg` (`s⁻¹ ≥ 0`; valid also for
`S = ∅`): `massRadius μ_{x,s} z = s⁻¹ sInf S = massRadius μ (τz) / s`.

**`massRadius_pullback_self_zero`.** `τ_{x,ρ(x)}(0) = x` and `ρ(x)/ρ(x) = 1` (`massRadius_pos`).

**`IsDoublingWith.pullback`.** `μ_{x,s}(ball z (2r)) = μ(ball (τz) (2(sr))) ≤ Cd μ(ball (τz) (sr)) = Cd μ_{x,s}(ball z r)`
for `r > 0` (`sr > 0`). **`IsDoublingMeasure.pullback`**: also `μ_{x,s}(univ) = μ(univ) ≠ 0` and balls
are finite by `pullback_ball`.

**`IsSubharmonicWeight.comp_tau`.** Continuity: composition. `finite_of_compact`:
`μ_{x,s}(K) = μ(τ(K))`, `τ(K)` compact. `carried`: trivial. `laplacian_eq`: let `χ` be a test function
and `χ̃ = χ ∘ tauInv`, again smooth with compact support. **Chain rule for `Δ`:**
`Δχ̃(ζ) = s⁻² Δχ(tauInv ζ)` (`InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane`; `iteratedFDeriv_comp_sub` for
the translation and `ContinuousLinearMap.iteratedFDeriv_comp_right` for `ζ ↦ s⁻¹ζ`:
`D²(χ ∘ L)(ζ)(v,v) = D²χ(Lζ)(Lv, Lv)`, `Lv = s⁻¹v`). **Change of variables** (`ζ = τz`,
`Measure.integral_comp_smul` and translation invariance): `∫ g(τz) dz = s⁻² ∫ g(ζ) dζ`. Hence
`∫ φ(τz) Δχ(z) dz = s⁻² ∫ φ(ζ) Δχ(tauInv ζ) dζ = ∫ φ(ζ) Δχ̃(ζ) dζ = ∫ χ̃ dμ = ∫ χ dμ_{x,s}`
(hypothesis for `χ̃`, then `MeasurableEmbedding.integral_map`).
**`IsDoublingWeight.comp_tau`.** Combine with `IsDoublingWith.pullback` and `μ_{x,s} ≠ 0`.

### 4.2 The regular class

**`IsRegularWeight.comp_tau`.** Put `w' = pullbackDensity w x s`, `ρ' = massRadius (densityMeasure w')`.
By `pullback_densityMeasure` and `massRadius_pullback`, `ρ'(z) = ρ(τz)/s`.
- `doublingWeight`: `IsDoublingWeight.comp_tau` and `pullback_densityMeasure`; `doublingWith`:
  `IsDoublingWith.pullback`; `continuous`: composition; `one_le`: same `K`.
- `K⁻¹/ρ'(z)² = s² K⁻¹/ρ(τz)² ≤ s² w(τz) = w'(z)`, and the upper bound likewise.
- Lipschitz: if `|z − ζ| ≤ ρ'(z)`, then `|τz − τζ| = s|z − ζ| ≤ ρ(τz)`, so
  `|w'(z) − w'(ζ)| = s²|w(τz) − w(τζ)| ≤ s² K s|z−ζ| ρ(τz)⁻³ = K|z − ζ| ρ'(z)⁻³`.

**`IsRegularWeight.of_isSubharmonicWeight`.** Replace the first field by
`⟨hψ, h.doublingWeight.doubling, h.doublingWeight.ne_zero⟩`; the others only involve `w`.

**`densityMeasure_const_mul`** (`c ≥ 0`, any `w`). Unfold `densityMeasure`. Pointwise
`ofReal(c w(z)) = ofReal c · ofReal(w z)` (`ENNReal.ofReal_mul hc`), i.e. the density of the left side
is `ofReal c • (ofReal ∘ w)` (`funext`); then `withDensity_smul' (ofReal c) _ ENNReal.ofReal_ne_top`
(no measurability needed). (Checked in Lean: `rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]`,
`congr 1; funext z; simp [ENNReal.ofReal_mul hc]`.)

**`exists_isRegularWeight_const_mul`.** Let `μ = densityMeasure w`; it is doubling,
`IsDoublingMeasure μ Cd` (`IsDoublingWeight.isDoublingMeasure h.doublingWeight h.doublingWith`; this
is how the M02 lemmas are applied to a regular weight here and in `exists_density_growth`,
`lemma22a`). Let `c ∈ [c₀⁻¹, c₀]` (so `c > 0`),
`μ_c = densityMeasure (c w) = ofReal c • μ` (`densityMeasure_const_mul`), `ρ_c = massRadius μ_c`.
Let `A₊ = A(c₀)`, `A₋ = A(c₀⁻¹)` (`massRadius_smul_comparison`), `B = max(A₊, A₋)`.
- *Uniform comparison:* `μ_{c₀⁻¹} ≤ μ_c ≤ μ_{c₀}`, so `ρ_{c₀} ≤ ρ_c ≤ ρ_{c₀⁻¹}`
  (`massRadius_antitone_measure`; its hypothesis `∃ r, 0 < r ∧ 1 ≤ μ_{c₀⁻¹}(ball z r)`, and the same
  for `μ_c ≥ μ_{c₀⁻¹}`, holds with `r = ρ_{c₀⁻¹}(z)` by `IsDoublingMeasure.massRadius_pos` and
  `IsDoublingMeasure.measure_ball_massRadius` for `μ_{c₀⁻¹}`, doubling by `IsDoublingMeasure.smul`),
  hence `B⁻¹ρ ≤ ρ_c ≤ Bρ`.
- `doublingWeight`: `∫ cφ Δχ = c ∫ χ dμ = ∫ χ d(c • μ)` (`integral_smul_measure`); doubling with the
  same `Cd`; `μ_c ≠ 0`.
- Bounds: `c w ≤ c₀ K ρ⁻² ≤ c₀ K B² ρ_c⁻²` and `c w ≥ c₀⁻¹ K⁻¹ ρ⁻² ≥ c₀⁻¹K⁻¹B⁻² ρ_c⁻²`.
- **Lipschitz (chaining).** Let `|z − ζ| ≤ ρ_c(z) ≤ Bρ(z)`. On the segment `[z, ζ] ⊆ D̄(z, Bρ(z))`,
  `ρ ≥ ρ(z)/L` with `L = A₃ B^{γ₃}` (`corollary3`, `r = B ≥ 1`). Subdivide `[z, ζ]` into `N = ⌈BL⌉`
  equal pieces `η_0 = z, …, η_N = ζ`; then `|η_i − η_{i+1}| ≤ Bρ(z)/N ≤ ρ(z)/L ≤ ρ(η_i)`, so the
  hypothesis applies to each pair:
  `|w(η_i) − w(η_{i+1})| ≤ K|η_i − η_{i+1}| ρ(η_i)⁻³ ≤ K L³ |η_i − η_{i+1}| ρ(z)⁻³`. Summing (the
  lengths add up to `|z − ζ|`): `|w(z) − w(ζ)| ≤ KL³|z − ζ|ρ(z)⁻³ ≤ KL³B³|z − ζ| ρ_c(z)⁻³`, and
  `|cw(z) − cw(ζ)| ≤ c₀KL³B³ |z − ζ|ρ_c(z)⁻³`.
- `K' = max(1, c₀KB², c₀KL³B³)`, depending only on `Cd, K, c₀`.

**`IsRegularWeight.const_mul`** (`c > 0`). Put `c₀ = max(c, c⁻¹)`. Then `1 ≤ c₀` (if `1 ≤ c`, then
`1 ≤ c ≤ c₀`; otherwise `c ≤ 1` and `1 ≤ c⁻¹ ≤ c₀`, `one_le_inv₀`), `c ≤ c₀` (`le_max_left`) and
`c₀⁻¹ ≤ c` (from `c⁻¹ ≤ c₀`, `inv_le_of_inv_le₀ hc`). Take `K'` from
`exists_isRegularWeight_const_mul Cd K c₀` and apply it to `(φ, w, c)`. (Checked in Lean.) The
constant `K'` depends on `c`, as the existential after `c` allows; for a whole family
`c ∈ [c₀⁻¹, c₀]` use `exists_isRegularWeight_const_mul` directly.

**`exists_density_growth`.** `a = 2η`. Given `K, C₀ > 0` and a regular `(φ, w)` with
`ρ(0) ≥ C₀⁻¹`: by `massRadius_comparison` (second inequality with `z = 0`, `ζ = z`),
`ρ(0) ≤ Aρ(z)(1 + |z|/ρ(0))^η`, and `1 + |z|/ρ(0) ≤ 1 + C₀|z| ≤ max(1, C₀)(1 + |z|)`. Hence
`ρ(z) ≥ C₀⁻¹ A⁻¹ max(1,C₀)^{−η} (1+|z|)^{−η}` and
`w(z) ≤ Kρ(z)⁻² ≤ K A² C₀² max(1, C₀)^{2η} (1 + |z|)^{2η}`. `B = max(1, K A² C₀² max(1,C₀)^{2η})`.

### 4.3 The kernel and the operator `K`

Throughout `f` is continuous with `|f(ζ)| ≤ B(1 + |ζ|)^a` and `a + 1 < q`.

**`abs_kappa_le`.** For `|ζ| ≥ 1`, `w = z/ζ`, `|w| ≤ 1/2`:
`kappa q z ζ = (2π)⁻¹ Re(log(1 + (−w)) − logTaylor (q+1) (−w))` (`Complex.log_re`:
`Re log u = log |u|`). By `Complex.norm_log_sub_logTaylor_le q` (with `‖−w‖ < 1`):
`|kappa q z ζ| ≤ (2π)⁻¹ |w|^{q+1}(1 − |w|)⁻¹/(q+1) ≤ (2π)⁻¹ · 2|w|^{q+1} ≤ |w|^{q+1}`.

**Uniform bounds.** Fix `R₀ ≥ 0` and let `R = max(1, 2R₀)`. For `|z| ≤ R₀`:
- *far field* `|ζ| > R`: `|κ(z,ζ) f(ζ)| ≤ (R₀/|ζ|)^{q+1} B(1 + |ζ|)^a ≤ B (2R₀)^{q+1} 2^{|a|} (1 + |ζ|)^{a − q − 1}`
  (using `|ζ| ≥ (1 + |ζ|)/2`), and `(1 + |ζ|)^{a−q−1}` is integrable on `ℂ` because `q + 1 − a > 2`
  (`integrable_one_add_norm` with `finrank ℝ ℂ = 2`);
- *near field* `|ζ| ≤ R`: `κ(z,ζ) = (2π)⁻¹ log|z − ζ| + h(z,ζ)` (a.e.), with
  `h(z,ζ) = −(2π)⁻¹ 1_{|ζ|≥1}(log|ζ| + Re logTaylor (q+1)(−z/ζ))`, bounded for `|z| ≤ R₀`,
  `|ζ| ≤ R` and continuous in `z`; and `sup_{|z| ≤ R₀} ∫_{|ζ| ≤ R} |log|z − ζ|| dm(ζ) < ∞`
  (`OC.integrableOn_log_norm_sub_uniform`). `f` is bounded on `D̄(0,R)`.
(At `ζ = z` the identity `log‖1 − z/ζ‖ = log|z − ζ| − log|ζ|` fails only because of the junk value
`Real.log 0 = 0`; this is a null set.)

**`integrable_kappa_mul`.** The two bounds above with `R₀ = |z|`; measurability of `ζ ↦ κ(z,ζ)`
(piecewise measurable).

**`continuous_potK`.** Fix `z₀`; work on `|z − z₀| ≤ 1`, `R₀ = |z₀| + 1`. The far part is continuous
by `continuous_of_dominated` (the integrand is continuous in `z` for `|ζ| > R ≥ 2|z|`, dominated by the
integrable far-field bound). Near part: the `h`-term is continuous by dominated convergence. For the
logarithmic term `L(z) = ∫_{|ζ|≤R} log|z − ζ| f(ζ) dm(ζ)` split, for `0 < δ < 1`,
`log t = max(log t, log δ) + min(log(t/δ), 0)`: the first part is continuous in `z` and bounded, so
its integral is continuous (dominated convergence); the second is bounded in absolute value, uniformly
in `z`, by `‖f‖_{∞, D̄_R} ∫_{|u|<δ} |log(|u|/δ)| dm(u) = ‖f‖_∞ π δ²/2`. So `L` is a uniform limit of
continuous functions as `δ → 0`, hence continuous.

**`integral_potK_mul_laplacian`.** Let `supp χ ⊆ D̄(0,R₀)`. By the uniform bounds,
`∫∫ |κ(z,ζ)||f(ζ)||Δχ(z)| dm(ζ) dm(z) < ∞`, so by Fubini
`∫ K[f] Δχ = ∫ f(ζ) (∫ κ(z,ζ) Δχ(z) dm(z)) dm(ζ)`. For every `ζ`, `∫ κ(z,ζ)Δχ(z) dm(z) = χ(ζ)`:
- `|ζ| < 1`: `(2π)⁻¹ ∫ log|z − ζ| Δχ(z) = χ(ζ)` (`OC.integral_log_norm_sub_mul_laplacian`);
- `|ζ| ≥ 1`: a.e. in `z`, `κ(z, ζ) = (2π)⁻¹(log|z − ζ| − log|ζ| − Re P(z))` with
  `P(z) = logTaylor (q+1) (−z/ζ)` a polynomial in `z`; `∫ log|z−ζ|Δχ = 2πχ(ζ)`;
  `∫ (log|ζ|) Δχ = 0` and `∫ Re P · Δχ = 0` by `OC.integral_mul_laplacian_eq_zero_of_harmonicOnNhd`
  (constants and `Re P` are harmonic: `AnalyticAt.harmonicAt_re`).
Hence `∫ K[f]Δχ = ∫ χ f`.

**`isSubharmonicWeight_potK`.** Continuity (`continuous_potK`), `densityMeasure f` finite on compacts
(`f` continuous), carried trivially; for test functions `χ`,
`∫ K[f] Δχ = ∫ χ f = ∫ χ d(densityMeasure f)` (`f ≥ 0`;
`integral_withDensity_eq_integral_toReal_smul`).

**`potK_const_mul`.** `funext`; `κ (c f) = c (κ f)` and `integral_const_mul` (unconditional).

**`tendstoLocallyUniformly_potK`.** *The limit is admissible* (this is why the scaffold has no
hypotheses on `f`). If `l = ⊥`, every `TendstoLocallyUniformly … ⊥` holds trivially
(`∀ᶠ i in ⊥, _` is `True`), and the conclusion is of this form. Otherwise `l` is `NeBot`; then
`f` is continuous (`TendstoLocallyUniformly.continuous hlim (Frequently.of_forall hF)`), and for every
`ζ`, `F_i(ζ) → f(ζ)` along `l` (`hlim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ ζ)`:
`TendstoLocallyUniformly.tendstoLocallyUniformlyOn`, `TendstoLocallyUniformlyOn.tendsto_at`), so
`|f(ζ)| ≤ B(1 + |ζ|)^a` (`le_of_tendsto'` with `continuous_abs`, the bound holding for every `i`). So
from now on `f` is continuous with `|f| ≤ B(1+|ζ|)^a`, and the bounds of §4.3 apply to `F_i` and `f`.

By `tendstoLocallyUniformly_iff_forall_isCompact` it suffices to
treat a compact `Z ⊆ D̄(0, R₀)` and `ε > 0`. Choose `R ≥ max(1, 2R₀)` with
`∫_{|ζ|>R} 2B (2R₀)^{q+1}2^{|a|}(1 + |ζ|)^{a−q−1} dm ≤ ε/2` (tail of an integrable function). Then for
`z ∈ Z`: `|K[F_i](z) − K[f](z)| ≤ ∫_{|ζ| ≤ R} |κ(z,ζ)| |F_i − f|(ζ) + ∫_{|ζ| > R} |κ(z,ζ)| 2B(1+|ζ|)^a
≤ sup_{D̄(0,R)} |F_i − f| · M_R + ε/2`, where `M_R = sup_{z ∈ Z} ∫_{|ζ|≤R}|κ(z,ζ)| < ∞` (near-field
bound). Since `F_i → f` uniformly on `D̄(0,R)` (`l`-eventually), the first term is `≤ ε/2` eventually.
This works for every filter `l`.

### 4.4 Translated weights, Lemma 22(a)

**`translatedWeight_zero`.** `sub_self`. **`translatedWeight_const_mul`.**
`pullbackDensity (c w) = c · pullbackDensity w` and `potK_const_mul`.

**`lemma22a`.** Let `a` be the exponent of `exists_density_growth Cd` and `q₀ = ⌊a⌋₊ + 2`, so
`a + 1 < q` for `q ≥ q₀`. Fix `K, φ, w, x, s > 0` with `(φ, w)` regular, and `q ≥ q₀`. Put
`w' = pullbackDensity w x s`.
1. `(φ ∘ τ, w')` is regular with constants `Cd, K` (`IsRegularWeight.comp_tau`), and
   `ρ_{w'}(0) = ρ(x)/s > 0` (`massRadius_pullback`, `pullback_densityMeasure`). With
   `C₀ = s/ρ(x)`, `exists_density_growth` gives `0 ≤ w'(ζ) ≤ B(1 + |ζ|)^a`.
2. `potK q w'` is a weight with Laplacian `densityMeasure w'` (`isSubharmonicWeight_potK`), hence so is
   `translatedWeight q w x s = potK q w' − potK q w' 0` (subtracting a constant:
   `OC.IsSubharmonicWeight.add_harmonic` with a constant harmonic function).
3. `IsRegularWeight (translatedWeight q w x s) w' Cd K` by `IsRegularWeight.of_isSubharmonicWeight`.
4. `translatedWeight q w x s 0 = 0`; the `massRadius` identity as in 1.
5. `φ ∘ τ` and `translatedWeight q w x s` are weights with the same Laplacian, so their difference is
   harmonic (`OC.IsSubharmonicWeight.harmonicOnNhd_sub`, via `isSubharmonicWeight_iff_oc`).

**`kernelDegree_spec`.** `Classical.choose_spec (lemma22a Cd)` at `q = kernelDegree Cd`.

**`exists_differentiable_re_eq`.** `InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_univ_re_eq`
gives `F` analytic on `ℂ` with `(F ·).re = h`; analytic implies differentiable.

### 4.5 Lemma 22(b)

**`transOp_transOpInv`, `transOpInv_transOp`.** `tauInv (tau z) = z`, `tau (tauInv ζ) = ζ`,
`exp(−H) exp(H) = 1`.

**`lemma22b`.** Put `ν = μ_{x,s}`, `G = f e^{−φ}`. Pointwise
`‖(Tf)(z) e^{−ψ(z)}‖ = ‖f(τz)‖ e^{−Re H(z) − ψ(z)} = ‖f(τz)‖ e^{−φ(τz)} = ‖G(τz)‖` (`Complex.norm_exp`).
- `p = ∞`: `⨆_z ofReal(‖G(τz)‖) = ⨆_ζ ofReal(‖G(ζ)‖)` (`τ` surjective, `Function.Surjective.iSup_comp`).
- `p ≠ ∞`: `eLpNorm` only depends on the pointwise norm (`eLpNorm_congr_norm_ae`), so
  `fockNorm ψ ν p (Tf) = eLpNorm (G ∘ τ) p σ_ν`. **Claim:** `map τ σ_ν = σ_μ`. The density of `σ_ν` is
  `ofReal((ρ_ν(z)²)⁻¹) = ofReal(s² (ρ(τz)²)⁻¹)` (`massRadius_pullback`; both sides vanish if
  `ρ(τz) = 0`). For measurable `E`, by the change of variables of §4.1,
  `σ_ν(τ⁻¹E) = ∫⁻_{τ⁻¹E} ofReal(s² ρ(τz)⁻²) dz = ∫⁻_E ofReal(ρ⁻²) = σ_μ(E)`. Then
  `eLpNorm (G ∘ τ) p σ_ν = eLpNorm G p (map τ σ_ν) = eLpNorm G p σ_μ`
  (`MeasurableEmbedding.eLpNorm_map_measure`).
No hypothesis on `p`, `μ`, `φ` or `ψ` is needed.

**`lemma22b_memFock`.** `Tf` is entire iff `f` is: `f = transOpInv (Tf)` and both operators preserve
holomorphy when `H` is entire. The norms agree by `lemma22b`.

**`seqNorm_transOp`.** The map `a ↦ τa` is a bijection `τ⁻¹(Λ) ≃ Λ` (inverse `tauInv`); termwise
`ofReal(‖(Tv)(a)‖ e^{−ψ(a)}) = ofReal(‖v(τa)‖ e^{−φ(τa)})`; reindex the `tsum` (`Equiv.tsum_eq`) or the
`iSup`.

### 4.6 Lemma 23

**`lemma23a_with`.** For `a ≠ b` in `τ⁻¹Λ` (equivalently `τa ≠ τb` in `Λ`):
`δ max(ρ_ν a, ρ_ν b) = δ max(ρ(τa), ρ(τb))/s` and `dist a b = dist(τa, τb)/s`; multiply by `s > 0`.
**`lemma23a`.** `isRhoSeparated_iff` and `lemma23a_with`.
**`isFiniteUnionRhoSeparated_pullback_iff`.** `τ⁻¹(⋃ Λ_i) = ⋃ τ⁻¹(Λ_i)`; conversely, from
`τ⁻¹Λ = ⋃ Λ'_i` put `Λ_i = τ '' Λ'_i`, so `Λ = ⋃ Λ_i` and `τ⁻¹Λ_i = Λ'_i`; apply `lemma23a` to each.

**`lemma23b_sampling_with`.** Unfold `IsSamplingWith` (`Basic.lean`): both sides are
"`∀ f ∈ F^p`, (`p ≠ ∞ → C⁻¹‖f|Λ‖ ≤ ‖f‖`) ∧ `‖f‖ ≤ C‖f|Λ‖`". (⇐) Given `g ∈ F^p_ψ(ν)`, put
`f = transOpInv g`; then `Tf = g`, `f ∈ F^p_φ(μ)` (`lemma22b_memFock`), and the four quantities agree
(`lemma22b`, `seqNorm_transOp`). (⇒) Given `f ∈ F^p_φ`, apply the hypothesis to `g = Tf`.
**`lemma23b_sampling`.** `IsSampling φ μ p Λ ↔ ∃ C, 0 < C ∧ IsSamplingWith φ μ p Λ C` (unfold);
take the same `C`.

**`lemma23b_interpolating_with`.** Unfold `IsInterpolatingWith` (`Basic.lean`; `M : ℝ≥0`, coerced
to `ℝ≥0∞` in the norm bound). (⇒) Let `‖v‖_{ℓ^p_φ(Λ)} < ∞`; `v' = T v` has
`‖v'‖_{ℓ^p_ψ(τ⁻¹Λ)} = ‖v‖ < ∞`; take `g` from the hypothesis and `f = transOpInv g`. For `a ∈ Λ`,
`tauInv a ∈ τ⁻¹Λ` and `f(a) = g(tauInv a) e^{H(tauInv a)} = v(a) e^{−H(tauInv a)} e^{H(tauInv a)} = v(a)`;
`‖f‖ = ‖g‖ ≤ M‖v'‖ = M‖v‖`. (⇐) symmetric, with `u = transOpInv v` and `g = Tf`.
**`lemma23b_interpolating`.** The same without the norm bound.

**`densityQuot_pullback`.** With `ρ_ν(z) = ρ(τz)/s` and `dist_tau`:
`closedBall z (rρ(τz)/s) = τ⁻¹(closedBall (τz) (rρ(τz)))` and the same for open balls (for every real
`r`; negative radii give empty balls on both sides). So the numerators agree
(`Set.encard_preimage_of_injective_subset_range`, `τ` bijective) and
`ν(ball z (rρ(τz)/s)) = μ(ball (τz) (rρ(τz)))` (`pullback_ball`).

**`lemma23c`.** `⨆_z densityQuot ν (τ⁻¹Λ) r z = ⨆_z densityQuot μ Λ r (τz) = ⨆_ζ densityQuot μ Λ r ζ`
(surjectivity), and the same for `⨅`; the `limsup`/`liminf` in `r` are then equal.

## 5. Interface

**Needed from other modules** (resolved; signatures as in the scaffold files).
- **M02** (`Doubling/Basic.lean`): uses `IsDoublingWeight.isDoublingMeasure` (§4.2, §4.4),
  `IsDoublingMeasure.massRadius_pos` (§4.1, §4.2, §4.4), `IsDoublingMeasure.{smul,
  measure_ball_massRadius}` (§4.2),
  `massRadius_antitone_measure`, `massRadius_smul_comparison`, `corollary3`, `massRadius_comparison`
  (§4.2).
- **M03** (`Integrals.lean`): uses `IsRhoSeparatedWith`, `isRhoSeparated_iff` (§4.6).
- **M00** (`Basic.lean`): uses `IsSamplingWith`, `IsInterpolatingWith` (§4.6), `IsRegularWeight`,
  `densityMeasure`.
- **Bridge** (`Bridge.lean`): uses `isSubharmonicWeight_iff_oc` (§4.4).
- **OC** (vendored): the potential-theory lemmas listed in the header (§4.3, §4.4).
- Nothing from M08.

**Provided to M12–M18.**
- The standard translated weight of a regular `(φ, w)` at `x` is `stdTranslatedWeight Cd w x`, with
  density `pullbackDensity w x (massRadius (densityMeasure w) x)`, measure
  `pullback (densityMeasure w) x (massRadius (densityMeasure w) x)` (`pullback_densityMeasure`),
  `ρ(0) = 1` (`massRadius_pullback_self_zero`), regular with the same `Cd, K`, and `φ ∘ τ − φ_x`
  harmonic (`kernelDegree_spec`); `H_x` from `exists_differentiable_re_eq`.
- For `(1 + ε)φ`: weight `fun z ↦ (1+ε) * stdTranslatedWeight Cd w x z`, density `(1+ε) w_x`,
  measure `ofReal(1+ε) • pullback …` (`pullback_smul`), harmonic part `(1+ε) H_x`; regular with
  constants `(Cd, K')`, `K'` from `exists_isRegularWeight_const_mul Cd K 2` for `ε ≤ 1`;
  `ρ(0) ∈ [A(2)⁻¹, 1]`. Translation operator `transOp x (ρ(x)) ((1+ε) • H_x)`; `lemma22b`,
  `lemma22b_memFock`, `seqNorm_transOp`, `lemma23a_with`, `lemma23a`, `lemma23b_sampling_with`,
  `lemma23b_sampling`, `lemma23b_interpolating_with`, `lemma23b_interpolating` and `lemma23c` apply
  verbatim with `μ ↦ ofReal(1+ε) • μ`.
- Scaling (M17, M18): `IsRegularWeight.const_mul` (`c > 0`, constant depending on `c`) and
  `densityMeasure_const_mul` (`densityMeasure (c w) = ofReal c • densityMeasure w`, `c ≥ 0`).
- Sampling/interpolation constants (M12, M13): `lemma23b_sampling_with`,
  `lemma23b_interpolating_with` are stated with `IsSamplingWith`/`IsInterpolatingWith`; with the
  standard scale, `pullback (densityMeasure w) x (ρ x) = densityMeasure (pullbackDensity w x (ρ x))`
  (`pullback_densityMeasure`, needs `0 < ρ(x)`) converts them to the density form.
- Weak limits (Lemma 24): with `q = kernelDegree Cd`, `a` from `exists_density_growth Cd` and the
  normalisation `ρ(0) ≥ C₀⁻¹`, all densities satisfy `w'(ζ) ≤ B(1+|ζ|)^a`; if the densities converge
  locally uniformly (Arzelà–Ascoli: uniform bounds and the Lipschitz condition of the regular class),
  then the weights converge locally uniformly by `tendstoLocallyUniformly_potK` (subtract the value at
  `0`); only the continuity and the uniform bound of the approximating densities are required, the
  limit density inherits them.

## 6. Lean statements (verbatim copies of the scaffold files)

### 6.1 `MarcoMassanedaOrtega/TranslationsPullback.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Integrals
import MarcoMassanedaOrtega.Bridge

/-!
# M11, part 1 — Scaled translations and the regular class

Split off from `MarcoMassanedaOrtega/Translations.lean` to keep files short; see the docstring
there.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Scaled translations and pull-back measures -/

/-- The scaled translation `τ_{x,s}(z) = x + s z` (paper, p. 887, with `s = ρ_φ(x)`). -/
def tau (x : ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  x + (s : ℂ) * z

/-- The inverse scaled translation `τ_{x,s}⁻¹(ζ) = (ζ - x)/s`. -/
def tauInv (x : ℂ) (s : ℝ) (ζ : ℂ) : ℂ :=
  (ζ - x) / (s : ℂ)

theorem tau_tauInv (x : ℂ) {s : ℝ} (hs : s ≠ 0) (ζ : ℂ) : tau x s (tauInv x s ζ) = ζ := by
  …

theorem tauInv_tau (x : ℂ) {s : ℝ} (hs : s ≠ 0) (z : ℂ) : tauInv x s (tau x s z) = z := by
  …

theorem dist_tau (x : ℂ) {s : ℝ} (hs : 0 < s) (z w : ℂ) :
    dist (tau x s z) (tau x s w) = s * dist z w := by
  …

theorem continuous_tau (x : ℂ) (s : ℝ) : Continuous (tau x s) := by
  …

theorem continuous_tauInv (x : ℂ) (s : ℝ) : Continuous (tauInv x s) := by
  …

/-- `τ_{x,s}` as a homeomorphism of `ℂ` (`s ≠ 0`). -/
def tauHomeomorph (x : ℂ) {s : ℝ} (hs : s ≠ 0) : ℂ ≃ₜ ℂ where
  toFun := tau x s
  invFun := tauInv x s
  left_inv := tauInv_tau x hs
  right_inv := tau_tauInv x hs
  continuous_toFun := continuous_tau x s
  continuous_invFun := continuous_tauInv x s

theorem measurableEmbedding_tau (x : ℂ) {s : ℝ} (hs : s ≠ 0) : MeasurableEmbedding (tau x s) :=
  (tauHomeomorph x hs).measurableEmbedding

theorem measurableEmbedding_tauInv (x : ℂ) {s : ℝ} (hs : s ≠ 0) :
    MeasurableEmbedding (tauInv x s) :=
  (tauHomeomorph x hs).symm.measurableEmbedding

theorem tau_surjective (x : ℂ) {s : ℝ} (hs : s ≠ 0) : Function.Surjective (tau x s) :=
  fun ζ ↦ ⟨tauInv x s ζ, tau_tauInv x hs ζ⟩

theorem tau_injective (x : ℂ) {s : ℝ} (hs : s ≠ 0) : Function.Injective (tau x s) :=
  Function.LeftInverse.injective (tauInv_tau x hs)

theorem tau_zero (x : ℂ) (s : ℝ) : tau x s 0 = x := by simp [tau]

theorem preimage_tauInv (x : ℂ) {s : ℝ} (hs : s ≠ 0) (E : Set ℂ) :
    tauInv x s ⁻¹' E = tau x s '' E := by
  …

theorem preimage_tau_ball (x : ℂ) {s : ℝ} (hs : 0 < s) (z : ℂ) (r : ℝ) :
    tau x s ⁻¹' ball (tau x s z) (s * r) = ball z r := by
  …

theorem preimage_tau_closedBall (x : ℂ) {s : ℝ} (hs : 0 < s) (z : ℂ) (r : ℝ) :
    tau x s ⁻¹' closedBall (tau x s z) (s * r) = closedBall z r := by
  …

theorem image_tau_ball (x : ℂ) {s : ℝ} (hs : 0 < s) (z : ℂ) (r : ℝ) :
    tau x s '' ball z r = ball (tau x s z) (s * r) := by
  …

/-- The pull-back `μ_{x,s} = (τ_{x,s}⁻¹)_* μ`, i.e. `μ_{x,s}(E) = μ(τ_{x,s}(E))`.  If `Δφ = μ`
then `Δ(φ ∘ τ_{x,s}) = μ_{x,s}` (`IsSubharmonicWeight.comp_tau`). -/
def pullback (μ : Measure ℂ) (x : ℂ) (s : ℝ) : Measure ℂ :=
  Measure.map (tauInv x s) μ

/-- The density `w_{x,s}(z) = s² w(x + s z)` of the pull-back of `w dm` (paper, p. 887). -/
def pullbackDensity (w : ℂ → ℝ) (x : ℂ) (s : ℝ) (z : ℂ) : ℝ :=
  s ^ 2 * w (tau x s z)

theorem pullback_apply (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) (E : Set ℂ) :
    pullback μ x s E = μ (tau x s '' E) := by
  …

theorem pullback_ball (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) (z : ℂ) (r : ℝ) :
    pullback μ x s (ball z r) = μ (ball (tau x s z) (s * r)) := by
  …

theorem pullback_smul (μ : Measure ℂ) (x : ℂ) (s : ℝ) (c : ℝ≥0∞) :
    pullback (c • μ) x s = c • pullback μ x s :=
  Measure.map_smul c (continuous_tauInv x s).measurable.aemeasurable

theorem pullback_ne_zero {μ : Measure ℂ} (hμ : μ ≠ 0) (x : ℂ) (s : ℝ) : pullback μ x s ≠ 0 :=
  (Measure.map_eq_zero_iff (continuous_tauInv x s).measurable.aemeasurable).not.2 hμ

/-- Lebesgue measure under `τ_{x,s}`: `τ_* m = s⁻² m`. -/
theorem map_tau_volume (x : ℂ) {s : ℝ} (hs : s ≠ 0) :
    Measure.map (tau x s) (volume : Measure ℂ) = ENNReal.ofReal ((s ^ 2)⁻¹) • volume := by
  …

/-- Change of variables `ζ = τ_{x,s}(z)` for nonnegative functions (no measurability needed). -/
theorem lintegral_comp_tau (x : ℂ) {s : ℝ} (hs : s ≠ 0) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, g (tau x s z) = ENNReal.ofReal ((s ^ 2)⁻¹) * ∫⁻ ζ, g ζ := by
  …

/-- Change of variables `ζ = τ_{x,s}(z)` for Bochner integrals. -/
theorem integral_comp_tau (x : ℂ) {s : ℝ} (hs : s ≠ 0) (g : ℂ → ℝ) :
    ∫ z, g (tau x s z) = (s ^ 2)⁻¹ * ∫ ζ, g ζ := by
  …

theorem pullback_densityMeasure (w : ℂ → ℝ) (x : ℂ) {s : ℝ} (hs : 0 < s) :
    pullback (densityMeasure w) x s = densityMeasure (pullbackDensity w x s) := by
  …

open scoped Pointwise in
/-- **Identity (11)** (p. 887), for every measure and every scale:
`ρ_{μ_{x,s}}(z) = ρ_μ(x + s z)/s`. -/
theorem massRadius_pullback (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) (z : ℂ) :
    massRadius (pullback μ x s) z = massRadius μ (tau x s z) / s := by
  …

/-- With the standard scale `s = ρ(x)`: `ρ_{μ_x}(0) = 1` (Lemma 22(a)). -/
theorem massRadius_pullback_self_zero {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    (x : ℂ) : massRadius (pullback μ x (massRadius μ x)) 0 = 1 := by
  …

theorem IsDoublingWith.pullback {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingWith μ Cd) (x : ℂ)
    {s : ℝ} (hs : 0 < s) : IsDoublingWith (pullback μ x s) Cd := by
  …

theorem IsDoublingMeasure.pullback {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd)
    (x : ℂ) {s : ℝ} (hs : 0 < s) : IsDoublingMeasure (pullback μ x s) Cd := by
  …

theorem contDiff_tauInv (x : ℂ) (s : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (tauInv x s) :=
  (contDiff_id.sub contDiff_const).div_const _

/-- **Chain rule for the Laplacian**: `Δ(g ∘ τ_{x,s}) = s² (Δg) ∘ τ_{x,s}`. -/
theorem laplacian_comp_tau {g : ℂ → ℝ} (hg : ContDiff ℝ 2 g) (x : ℂ) (s : ℝ) (z : ℂ) :
    Laplacian.laplacian (fun w ↦ g (tau x s w)) z =
      s ^ 2 * Laplacian.laplacian g (tau x s z) := by
  …

/-- `Δ(φ ∘ τ_{x,s}) = μ_{x,s}`. -/
theorem IsSubharmonicWeight.comp_tau {φ : ℂ → ℝ} {μ : Measure ℂ}
    (h : IsSubharmonicWeight univ φ μ) (x : ℂ) {s : ℝ} (hs : 0 < s) :
    IsSubharmonicWeight univ (fun z ↦ φ (tau x s z)) (pullback μ x s) := by
  …

theorem IsDoublingWeight.comp_tau {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDoublingWeight φ μ)
    (x : ℂ) {s : ℝ} (hs : 0 < s) :
    IsDoublingWeight (fun z ↦ φ (tau x s z)) (pullback μ x s) := by
  …

/-! ## Invariance of the regular class -/

/-- **The regular class is invariant under scaled translations, with the same constants**
(blueprint M00 §3.2), for every scale `s > 0`. -/
theorem IsRegularWeight.comp_tau {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (h : IsRegularWeight φ w Cd K) (x : ℂ) {s : ℝ} (hs : 0 < s) :
    IsRegularWeight (fun z ↦ φ (tau x s z)) (pullbackDensity w x s) Cd K := by
  …

/-- The regular class only depends on the density: any weight with Laplacian `w dm` is regular. -/
theorem IsRegularWeight.of_isSubharmonicWeight {φ ψ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (h : IsRegularWeight φ w Cd K) (hψ : IsSubharmonicWeight univ ψ (densityMeasure w)) :
    IsRegularWeight ψ w Cd K :=
  ⟨⟨hψ, h.doublingWeight.doubling, h.doublingWeight.ne_zero⟩, h.doublingWith, h.continuous,
    h.one_le, h.le_density, h.density_le, h.lipschitz⟩

/-- The measure with density `c w` is `c` times the measure with density `w` (`c ≥ 0`; no
measurability of `w` needed). -/
theorem densityMeasure_const_mul (w : ℂ → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    densityMeasure (fun z ↦ c * w z) = ENNReal.ofReal c • densityMeasure w := by
  …

/-- Uniform comparison of `ρ_{cμ}` and `ρ_μ` for `c ∈ [c₀⁻¹, c₀]` (from
`massRadius_smul_comparison` at `c₀` and `c₀⁻¹`, and monotonicity of `ρ` in the measure). -/
theorem exists_massRadius_smul_uniform (Cd : ℝ≥0) (c₀ : ℝ) (hc₀ : 1 ≤ c₀) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ c : ℝ, c₀⁻¹ ≤ c → c ≤ c₀ →
      ∀ z, massRadius μ z ≤ B * massRadius (ENNReal.ofReal c • μ) z ∧
        massRadius (ENNReal.ofReal c • μ) z ≤ B * massRadius μ z := by
  …

/-- **Multiples of regular weights** (the weights `(1 + ε) φ` of §4): uniformly for
`c ∈ [c₀⁻¹, c₀]`, `c φ` is regular with density `c w`, the same doubling constant and a constant
`K'` depending only on `Cd, K, c₀`. -/
theorem exists_isRegularWeight_const_mul (Cd : ℝ≥0) (K c₀ : ℝ) (hc₀ : 1 ≤ c₀) :
    ∃ K' : ℝ, ∀ (φ w : ℂ → ℝ) (c : ℝ), c₀⁻¹ ≤ c → c ≤ c₀ → IsRegularWeight φ w Cd K →
      IsRegularWeight (fun z ↦ c * φ z) (fun z ↦ c * w z) Cd K' := by
  …

/-- A positive multiple of a regular weight is regular (same `Cd`, a constant `K'` depending on
`c`; see `exists_isRegularWeight_const_mul` for the uniform version). -/
theorem IsRegularWeight.const_mul {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) {c : ℝ} (hc : 0 < c) :
    ∃ K' : ℝ, IsRegularWeight (fun z ↦ c * φ z) (fun z ↦ c * w z) Cd K' := by
  …

/-- **Uniform polynomial growth** of the densities of normalised regular weights (p. 886,
"`Δψ(z) ≲ |z|^{2η}`"): the exponent depends only on `Cd`, the constant on `Cd, K` and the
normalisation `ρ(0) ≥ C₀⁻¹`. -/
theorem exists_density_growth (Cd : ℝ≥0) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ (K C₀ : ℝ), 0 < C₀ → ∃ B : ℝ, 0 < B ∧ ∀ φ w : ℂ → ℝ,
      IsRegularWeight φ w Cd K → C₀⁻¹ ≤ massRadius (densityMeasure w) 0 →
        ∀ z, w z ≤ B * (1 + ‖z‖) ^ a := by
  …

end MMO
```

### 6.2 `MarcoMassanedaOrtega/Translations.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Integrals
import MarcoMassanedaOrtega.Bridge
import MarcoMassanedaOrtega.TranslationsPullback

/-!
# M11 — Scaled translations and invariance (paper, §3.4, pp. 886–888)

See `blueprint/M11_Translations.md`.

* `tau x s z = x + s z` is the scaled translation, for an **arbitrary** scale `s > 0` (the paper
  only uses `s = ρ_φ(x)`); `pullback μ x s = (τ_{x,s}⁻¹)_* μ` is the Laplacian of `φ ∘ τ_{x,s}`,
  and `pullbackDensity w x s = s² w ∘ τ_{x,s}` its density.  Identity (11) holds for every `s`:
  `ρ_{μ_{x,s}}(z) = ρ_μ(τ_{x,s} z)/s` (`massRadius_pullback`).
* `kappa q`, `potK q` are the kernel `κ` and the operator `K` of p. 886, with the sign of the
  Taylor polynomial corrected (NOTEBOOK, B7);
      `translatedWeight q w x s = K[w_{x,s}] - K[w_{x,s}](0)`
  is the paper's `φ_x` (for `s = ρ(x)`).
* Lemma 22 and Lemma 23 are stated for any weight `ψ` and any entire `H` with
  `Re H = φ ∘ τ_{x,s} - ψ`.  This covers both `φ_x` and `(1 + ε) φ_x` (with `(1 + ε) H`): §4
  (Lemma 29, Theorem 36(b)) must translate `(1 + ε) φ` with the scale `ρ_φ(x)` of `φ`, not with
  `ρ_{(1+ε)φ}(x)` (NOTEBOOK).

## Implementation notes

* `lemma22b` assumes `Measurable H` (approved change of the frozen statement, NOTEBOOK I-02: without
  it
  the statement is false for `p < ∞`, since `eLpNorm` of a non-measurable function is `∞`; take
  `H = iπ 1_N` with `N` non-measurable).  The paper's `H` is entire.
* `continuous_potK`: smooth cut-off `χ` (`ContDiffBump`); the near-field logarithmic part is a
  convolution of `χ f` with `log |·|` (`HasCompactSupport.continuous_convolution_left`), the rest is
  handled by dominated convergence (`kappaReg` is the part of the kernel regular on the diagonal).
* `exists_isRegularWeight_const_mul`: no chaining along segments is needed (for
  `ρ(z) < |z - ζ| ≤ Bρ(z)` the trivial bound `|w(z) - w(ζ)| ≤ w(z) + w(ζ) ≲ ρ(z)⁻²` suffices).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## The kernel `κ` and the operator `K` (p. 886) -/

/-- The kernel `κ_q` of p. 886, with the sign of the Taylor polynomial corrected (NOTEBOOK, B7):
for `|ζ| ≥ 1`, `κ_q(z, ζ) = (2π)⁻¹ (log |1 - z/ζ| - Re P_q(z/ζ))` where
`P_q(x) = -∑_{j=1}^q x^j/j` is the Taylor polynomial of degree `q` of `log (1 - x)`, written
`logTaylor (q+1) (-x)`; for `|ζ| < 1` we use `(2π)⁻¹ log |z - ζ|` (the paper's
`(2π)⁻¹ log |1 - z/ζ|` differs by a function of `ζ` alone, which cancels in `translatedWeight`). -/
def kappa (q : ℕ) (z ζ : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (if 1 ≤ ‖ζ‖ then Real.log ‖1 - z / ζ‖ - (logTaylor (q + 1) (-(z / ζ))).re
    else Real.log ‖z - ζ‖)

/-- The operator `K[f](z) = ∫ κ_q(z, ζ) f(ζ) dm(ζ)` (p. 886). -/
def potK (q : ℕ) (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∫ ζ, kappa q z ζ * f ζ

/-- Far-field bound of the kernel (the corrected form of the bound in the proof of Lemma 24,
NOTEBOOK B8): `|κ_q(z, ζ)| ≤ (|z|/|ζ|)^{q+1}` for `|ζ| ≥ max(1, 2|z|)`. -/
theorem abs_kappa_le (q : ℕ) {z ζ : ℂ} (hζ : 1 ≤ ‖ζ‖) (hz : 2 * ‖z‖ ≤ ‖ζ‖) :
    |kappa q z ζ| ≤ (‖z‖ / ‖ζ‖) ^ (q + 1) := by
  …

/-! ### Auxiliary bounds for the kernel -/

theorem continuous_logTaylor (n : ℕ) : Continuous (logTaylor n) := by
  …

theorem norm_logTaylor_le (n : ℕ) (w : ℂ) : ‖logTaylor n w‖ ≤ n * (1 + ‖w‖) ^ n := by
  …

theorem measurable_kappa (q : ℕ) : Measurable fun p : ℂ × ℂ ↦ kappa q p.1 p.2 := by
  …

theorem measurable_kappa_left (q : ℕ) (z : ℂ) : Measurable (kappa q z) := by
  …

/-- Far field: `|κ_q(z, ζ)| ≤ (2R₀)^{q+1} (1 + |ζ|)^{-(q+1)}` for `|z| ≤ R₀`, `|ζ| ≥ max(1, 2R₀)`.
-/
theorem abs_kappa_le_far (q : ℕ) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {z ζ : ℂ} (hz : ‖z‖ ≤ R₀)
    (hζ1 : 1 ≤ ‖ζ‖) (hζ2 : 2 * R₀ ≤ ‖ζ‖) :
    |kappa q z ζ| ≤ (2 * R₀) ^ (q + 1) * (1 + ‖ζ‖) ^ (-((q : ℝ) + 1)) := by
  …

/-- Near field: `|κ_q(z, ζ)| ≤ (2π)⁻¹ (|log|z - ζ|| + C)` for `|z| ≤ R₀`, `|ζ| ≤ R`. -/
theorem abs_kappa_le_near (q : ℕ) {R₀ R : ℝ} {z ζ : ℂ} (hz : ‖z‖ ≤ R₀) (hζ : ‖ζ‖ ≤ R) :
    |kappa q z ζ| ≤
      (2 * Real.pi)⁻¹ * (|Real.log ‖z - ζ‖| + (R + (q + 1) * (1 + R₀) ^ (q + 1))) := by
  …

/-- Uniform `L¹` bound of `κ_q(z, ·)` on a disc, for `z` in a disc. -/
theorem exists_integral_abs_kappa_near (q : ℕ) (R₀ R : ℝ) :
    ∃ M : ℝ, ∀ z : ℂ, ‖z‖ ≤ R₀ → IntegrableOn (kappa q z) (closedBall 0 R) ∧
      ∫ ζ in closedBall (0 : ℂ) R, |kappa q z ζ| ≤ M := by
  …

/-- The integrable majorant of the far field, `(1 + |ζ|)^{a - (q+1)}` (`a + 1 < q`). -/
theorem integrable_one_add_norm_rpow {a : ℝ} {q : ℕ} (hq : a + 1 < q) :
    Integrable fun ζ : ℂ ↦ (1 + ‖ζ‖) ^ (a - ((q : ℝ) + 1)) := by
  …

/-- Far-field bound of `κ_q(z, ζ) f(ζ)`. -/
theorem abs_kappa_mul_le_far (q : ℕ) {R₀ a B : ℝ} (hR₀ : 0 ≤ R₀) {f : ℂ → ℝ}
    (hfB : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ a) {z ζ : ℂ} (hz : ‖z‖ ≤ R₀)
    (hζ1 : 1 ≤ ‖ζ‖) (hζ2 : 2 * R₀ ≤ ‖ζ‖) :
    |kappa q z ζ * f ζ| ≤ (2 * R₀) ^ (q + 1) * B * (1 + ‖ζ‖) ^ (a - ((q : ℝ) + 1)) := by
  …

theorem nonneg_of_growth {f : ℂ → ℝ} {a B : ℝ} (hfB : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ a) :
    0 ≤ B := by
  …

/-- **Uniform `L¹` bound** of `κ_q(z, ·) f` for `|z| ≤ R₀` (`f` continuous with
`|f(ζ)| ≤ B(1 + |ζ|)^a`, `a + 1 < q`). -/
theorem exists_integral_abs_kappa_mul_le {q : ℕ} {f : ℂ → ℝ} {a B : ℝ} (hf : Continuous f)
    (hfB : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ a) (hq : a + 1 < q) (R₀ : ℝ) :
    ∃ M : ℝ, ∀ z : ℂ, ‖z‖ ≤ R₀ → Integrable (fun ζ ↦ kappa q z ζ * f ζ) ∧
      ∫ ζ, |kappa q z ζ * f ζ| ≤ M := by
  …

theorem integrable_kappa_mul {q : ℕ} {f : ℂ → ℝ} {a B : ℝ} (hf : Continuous f)
    (hfB : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ a) (hq : a + 1 < q) (z : ℂ) :
    Integrable (fun ζ ↦ kappa q z ζ * f ζ) :=
  ((exists_integral_abs_kappa_mul_le hf hfB hq ‖z‖).choose_spec z le_rfl).1

/-- The part of `κ_q(z, ζ)` that is regular on the diagonal:
`κ_q(z, ζ) = (2π)⁻¹ log|z - ζ| + kappaReg q z ζ` for `ζ ≠ z` (`kappa_eq_log_add`). -/
def kappaReg (q : ℕ) (z ζ : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (if 1 ≤ ‖ζ‖ then -Real.log ‖ζ‖ - (logTaylor (q + 1) (-(z / ζ))).re else 0)

theorem kappa_eq_log_add (q : ℕ) {z ζ : ℂ} (h : ζ ≠ z) :
    kappa q z ζ = (2 * Real.pi)⁻¹ * Real.log ‖z - ζ‖ + kappaReg q z ζ := by
  …

theorem continuous_kappaReg_left (q : ℕ) (ζ : ℂ) : Continuous fun z ↦ kappaReg q z ζ := by
  …

theorem measurable_kappaReg_left (q : ℕ) (z : ℂ) : Measurable (kappaReg q z) := by
  …

theorem abs_kappaReg_le (q : ℕ) {R₀ R : ℝ} {z ζ : ℂ} (hz : ‖z‖ ≤ R₀) (hζ : ‖ζ‖ ≤ R) :
    |kappaReg q z ζ| ≤ (2 * Real.pi)⁻¹ * (R + (q + 1) * (1 + R₀) ^ (q + 1)) := by
  …

/-- `z ↦ κ_q(z, ζ)` is continuous at `z₀` when `|ζ| > max(1, |z₀|)`. -/
theorem continuousAt_kappa_far (q : ℕ) {z₀ ζ : ℂ} (hζ1 : 1 ≤ ‖ζ‖) (hζ : ‖z₀‖ < ‖ζ‖) :
    ContinuousAt (fun z ↦ kappa q z ζ) z₀ := by
  …

/-- A smooth cut-off equal to `1` on `D̄(0, R)` and supported in `D(0, 2R)`, `0 ≤ χ ≤ 1`. -/
private theorem exists_cutoff_two_mul {R : ℝ} (hR : 0 < R) :
    ∃ χ : ℂ → ℝ, Continuous χ ∧ (∀ ζ, ‖ζ‖ ≤ R → χ ζ = 1) ∧ (∀ ζ, 0 ≤ χ ζ) ∧
      (∀ ζ, χ ζ ≤ 1) ∧ HasCompactSupport χ ∧ ∀ ζ, ¬ ‖ζ‖ ≤ 2 * R → χ ζ = 0 := by
  …

/-- Bound for the far part of the kernel integral in `continuous_potK`. -/
private theorem abs_kappa_cut_le {q : ℕ} {f : ℂ → ℝ} {a B R₀ R : ℝ} {χ : ℂ → ℝ}
    (hfB : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ a) (hR₀ : 0 ≤ R₀) (hR1 : 1 ≤ R) (hR2 : 2 * R₀ ≤ R)
    (hχ1 : ∀ ζ, ‖ζ‖ ≤ R → χ ζ = 1) (hχ0 : ∀ ζ, 0 ≤ χ ζ) (hχle : ∀ ζ, χ ζ ≤ 1) {z : ℂ}
    (hz : ‖z‖ ≤ R₀) (ζ : ℂ) :
    |kappa q z ζ * ((1 - χ ζ) * f ζ)| ≤
      (2 * R₀) ^ (q + 1) * B * (1 + ‖ζ‖) ^ (a - ((q : ℝ) + 1)) := by
  …

theorem continuous_potK {q : ℕ} {f : ℂ → ℝ} {a B : ℝ} (hf : Continuous f)
    (hfB : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ a) (hq : a + 1 < q) : Continuous (potK q f) := by
  …

/-- `z ↦ kappaReg q z ζ` is harmonic (a constant, or the real part of a polynomial). -/
theorem harmonicOnNhd_kappaReg (q : ℕ) (ζ : ℂ) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ kappaReg q z ζ) univ := by
  …

/-- The kernel is a fundamental solution: `∫ κ_q(z, ζ) Δχ(z) dm(z) = χ(ζ)` for every `ζ`. -/
theorem integral_kappa_mul_laplacian (q : ℕ) {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hc : HasCompactSupport χ) (ζ : ℂ) :
    ∫ z, kappa q z ζ * Laplacian.laplacian χ z = χ ζ := by
  …

/-- **`ΔK[f] = f`** in the sense of distributions (p. 887, "This operator solves the Poisson
equation"). -/
theorem integral_potK_mul_laplacian {q : ℕ} {f : ℂ → ℝ} {a B : ℝ} (hf : Continuous f)
    (hfB : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ a) (hq : a + 1 < q) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∫ z, potK q f z * Laplacian.laplacian χ z = ∫ z, χ z * f z := by
  …

theorem isSubharmonicWeight_potK {q : ℕ} {f : ℂ → ℝ} {a B : ℝ} (hf : Continuous f)
    (hfB : ∀ ζ, |f ζ| ≤ B * (1 + ‖ζ‖) ^ a) (hq : a + 1 < q) (hf0 : ∀ ζ, 0 ≤ f ζ) :
    IsSubharmonicWeight univ (potK q f) (densityMeasure f) := by
  …

theorem potK_const_mul (q : ℕ) (c : ℝ) (f : ℂ → ℝ) :
    potK q (fun ζ ↦ c * f ζ) = fun z ↦ c * potK q f z := by
  …

/-- The tail integrals of an integrable function over `ℂ ∖ D̄(0, N)` tend to `0`. -/
private theorem exists_closedBall_tail_lt {G : ℂ → ℝ} (hGi : Integrable G) (ε' : ℝ)
    (hε' : 0 < ε') : ∃ N : ℕ, ∫ ζ in (closedBall (0 : ℂ) N)ᶜ, G ζ < ε' := by
  …

/-- **Continuity of `K`** (used in Lemma 24, M12): locally uniform convergence of the densities,
with a uniform growth bound, gives locally uniform convergence of the potentials.  (The limit `f`
is then continuous with the same growth bound, unless `l = ⊥`, where the claim is trivial.) -/
theorem tendstoLocallyUniformly_potK {ι : Type*} {l : Filter ι} {q : ℕ} {F : ι → ℂ → ℝ}
    {f : ℂ → ℝ} {a B : ℝ} (hF : ∀ i, Continuous (F i))
    (hFB : ∀ i ζ, |F i ζ| ≤ B * (1 + ‖ζ‖) ^ a)
    (hq : a + 1 < q) (hlim : TendstoLocallyUniformly F f l) :
    TendstoLocallyUniformly (fun i ↦ potK q (F i)) (potK q f) l := by
  …

/-! ## The translated weights `φ_x` (p. 887) -/

/-- The translated weight `φ_{x,s} = K[w_{x,s}] - K[w_{x,s}](0)`, where `w_{x,s}` is the density of
`Δ(φ ∘ τ_{x,s})`.  For `s = ρ(x)` this is the paper's `φ_x` (p. 887). -/
def translatedWeight (q : ℕ) (w : ℂ → ℝ) (x : ℂ) (s : ℝ) (z : ℂ) : ℝ :=
  potK q (pullbackDensity w x s) z - potK q (pullbackDensity w x s) 0

theorem translatedWeight_zero (q : ℕ) (w : ℂ → ℝ) (x : ℂ) (s : ℝ) :
    translatedWeight q w x s 0 = 0 := sub_self _

/-- Linearity: the translated weight of `c φ` (density `c w`) is `c φ_{x,s}`.  This is how the
weights `(1 + ε) φ_x` of Lemma 29 and Theorem 36(b) arise. -/
theorem translatedWeight_const_mul (q : ℕ) (c : ℝ) (w : ℂ → ℝ) (x : ℂ) (s : ℝ) :
    translatedWeight q (fun z ↦ c * w z) x s = fun z ↦ c * translatedWeight q w x s z := by
  …

/-- **Lemma 22(a)** (p. 887), for every scale `s > 0` and with the regular class: `φ_{x,s}` is a
regular weight with the same constants `Cd, K` and density `w_{x,s}`, `φ_{x,s}(0) = 0`,
`ρ_{φ_{x,s}}(0) = ρ_φ(x)/s` (`= 1` for `s = ρ(x)`), and `h_{x,s} = φ ∘ τ_{x,s} - φ_{x,s}` is
harmonic.  The degree `q₀` of the kernel depends only on `Cd`. -/
theorem lemma22a (Cd : ℝ≥0) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ (K : ℝ) (φ w : ℂ → ℝ) (x : ℂ) (s : ℝ),
      IsRegularWeight φ w Cd K → 0 < s →
        IsRegularWeight (translatedWeight q w x s) (pullbackDensity w x s) Cd K ∧
          translatedWeight q w x s 0 = 0 ∧
          massRadius (densityMeasure (pullbackDensity w x s)) 0 =
            massRadius (densityMeasure w) x / s ∧
          InnerProductSpace.HarmonicOnNhd
            (fun z ↦ φ (tau x s z) - translatedWeight q w x s z) univ := by
  …

/-- **The kernel degree**: a degree `q` that works for every regular weight with doubling constant
`Cd` (`kernelDegree_spec`).  Downstream modules (M12–M18) use the standard translated weight
`stdTranslatedWeight Cd w x` with this degree. -/
def kernelDegree (Cd : ℝ≥0) : ℕ :=
  Classical.choose (lemma22a Cd)

theorem kernelDegree_spec (Cd : ℝ≥0) (K : ℝ) (φ w : ℂ → ℝ) (x : ℂ) (s : ℝ)
    (h : IsRegularWeight φ w Cd K) (hs : 0 < s) :
    IsRegularWeight (translatedWeight (kernelDegree Cd) w x s) (pullbackDensity w x s) Cd K ∧
      translatedWeight (kernelDegree Cd) w x s 0 = 0 ∧
      massRadius (densityMeasure (pullbackDensity w x s)) 0 =
        massRadius (densityMeasure w) x / s ∧
      InnerProductSpace.HarmonicOnNhd
        (fun z ↦ φ (tau x s z) - translatedWeight (kernelDegree Cd) w x s z) univ :=
  Classical.choose_spec (lemma22a Cd) _ le_rfl K φ w x s h hs

/-- The standard translated weight `φ_x` of p. 887: scale `s = ρ(x)` and degree `kernelDegree Cd`.
Its Laplacian has density `pullbackDensity w x (ρ(x))` and `ρ_{φ_x}(0) = 1`. -/
def stdTranslatedWeight (Cd : ℝ≥0) (w : ℂ → ℝ) (x : ℂ) : ℂ → ℝ :=
  translatedWeight (kernelDegree Cd) w x (massRadius (densityMeasure w) x)

/-- A harmonic function on `ℂ` is the real part of an entire function (the `H_x` of p. 887). -/
theorem exists_differentiable_re_eq {h : ℂ → ℝ} (hh : InnerProductSpace.HarmonicOnNhd h univ) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ z, (H z).re = h z := by
  …

/-! ## The translation operator `T_x` and Lemma 22(b) -/

/-- The scaled translation operator `T f = (f ∘ τ_{x,s}) e^{-H}` (p. 887). -/
def transOp (x : ℂ) (s : ℝ) (H : ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f (tau x s z) * Complex.exp (-H z)

/-- The inverse of `transOp`: `g ↦ (g ∘ τ_{x,s}⁻¹) e^{H ∘ τ_{x,s}⁻¹}`. -/
def transOpInv (x : ℂ) (s : ℝ) (H : ℂ → ℂ) (g : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  g (tauInv x s ζ) * Complex.exp (H (tauInv x s ζ))

theorem transOp_transOpInv (x : ℂ) {s : ℝ} (hs : s ≠ 0) (H g : ℂ → ℂ) :
    transOp x s H (transOpInv x s H g) = g := by
  …

theorem transOpInv_transOp (x : ℂ) {s : ℝ} (hs : s ≠ 0) (H f : ℂ → ℂ) :
    transOpInv x s H (transOp x s H f) = f := by
  …

theorem differentiable_tau (x : ℂ) (s : ℝ) : Differentiable ℂ (tau x s) := by
  …

theorem differentiable_tauInv (x : ℂ) (s : ℝ) : Differentiable ℂ (tauInv x s) := by
  …

theorem differentiable_transOp (x : ℂ) (s : ℝ) {H f : ℂ → ℂ} (hH : Differentiable ℂ H)
    (hf : Differentiable ℂ f) : Differentiable ℂ (transOp x s H f) :=
  (hf.comp (differentiable_tau x s)).mul hH.neg.cexp

theorem differentiable_transOpInv (x : ℂ) (s : ℝ) {H g : ℂ → ℂ} (hH : Differentiable ℂ H)
    (hg : Differentiable ℂ g) : Differentiable ℂ (transOpInv x s H g) :=
  (hg.comp (differentiable_tauInv x s)).mul (hH.comp (differentiable_tauInv x s)).cexp

/-- The pointwise identity behind Lemma 22(b): `|T f| e^{-ψ} = |f ∘ τ| e^{-φ ∘ τ}`. -/
theorem norm_transOp_mul_exp {φ ψ : ℂ → ℝ} {x : ℂ} {s : ℝ} {H : ℂ → ℂ}
    (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z) (f : ℂ → ℂ) (z : ℂ) :
    ‖transOp x s H f z‖ * Real.exp (-ψ z) = ‖f (tau x s z)‖ * Real.exp (-φ (tau x s z)) := by
  …

/-- The complex form: `(T f) e^{-ψ} = ((f e^{-φ}) ∘ τ) e^{-i Im H}`. -/
theorem transOp_mul_exp_eq {φ ψ : ℂ → ℝ} {x : ℂ} {s : ℝ} {H : ℂ → ℂ}
    (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z) (f : ℂ → ℂ) (z : ℂ) :
    transOp x s H f z * (Real.exp (-ψ z) : ℂ) =
      f (tau x s z) * (Real.exp (-φ (tau x s z)) : ℂ) * Complex.exp (-((H z).im * I)) := by
  …

/-- Multiplying by a measurable unimodular function does not change `eLpNorm` (also when the
function is not a.e. strongly measurable, where both sides are `∞`). -/
theorem eLpNorm_mul_of_norm_eq_one {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {F u : α → ℂ} (hu : Measurable u) (hu1 : ∀ z, ‖u z‖ = 1) (p : ℝ≥0∞) :
    eLpNorm (fun z ↦ F z * u z) p ν = eLpNorm F p ν := by
  …

/-- The measure `σ` of the pull-back is the pull-back of `σ` (by identity (11)). -/
theorem sigmaMeasure_pullback (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) :
    sigmaMeasure (pullback μ x s) = pullback (sigmaMeasure μ) x s := by
  …

theorem map_tau_sigmaMeasure_pullback (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) :
    Measure.map (tau x s) (sigmaMeasure (pullback μ x s)) = sigmaMeasure μ := by
  …

/-- **Lemma 22(b) with a measurable `H`** (the form used in this file and downstream; the frozen
`lemma22b`, without any measurability of `H`, fails for `p < ∞`, see the implementation notes):
`T` is an isometry `F^p_φ → F^p_ψ` for every `p` and every scale. -/
theorem lemma22b_of_measurable {φ ψ : ℂ → ℝ} (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s)
    {H : ℂ → ℂ} (hHm : Measurable H) (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z) (p : ℝ≥0∞)
    (f : ℂ → ℂ) :
    fockNorm ψ (pullback μ x s) p (transOp x s H f) = fockNorm φ μ p f := by
  …

/-- **Lemma 22(b)** (p. 887): `T_x` is an isometry `F^p_φ → F^p_ψ` for every `p ∈ [0, ∞]`, every
scale `s > 0` and every measurable `H` with `Re H = φ ∘ τ - ψ` (in the paper `H` is entire).  The
measurability of `H` is needed (NOTEBOOK I-02). -/
theorem lemma22b {φ ψ : ℂ → ℝ} (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) {H : ℂ → ℂ}
    (hHm : Measurable H) (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    fockNorm ψ (pullback μ x s) p (transOp x s H f) = fockNorm φ μ p f :=
  lemma22b_of_measurable μ x hs hHm hH p f

theorem lemma22b_memFock {φ ψ : ℂ → ℝ} (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s)
    {H : ℂ → ℂ} (hHd : Differentiable ℂ H) (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z)
    (p : ℝ≥0∞) (f : ℂ → ℂ) :
    MemFock ψ (pullback μ x s) p (transOp x s H f) ↔ MemFock φ μ p f := by
  …

/-- The identity `‖f|Λ‖_{ℓ^p_φ(Λ)} = ‖T f|Λ_x‖_{ℓ^p_{φ_x}(Λ_x)}` (proof of Lemma 23(b)), with
`Λ_{x,s} = τ_{x,s}⁻¹(Λ)`. -/
theorem seqNorm_transOp {φ ψ : ℂ → ℝ} (x : ℂ) {s : ℝ} (hs : 0 < s) {H : ℂ → ℂ}
    (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z) (p : ℝ≥0∞) (Λ : Set ℂ) (v : ℂ → ℂ) :
    seqNorm ψ p (tau x s ⁻¹' Λ) (transOp x s H v) = seqNorm φ p Λ v := by
  …

/-! ## Lemma 23 -/

/-- **Lemma 23(a)** (p. 888), with the same separation constant. -/
theorem lemma23a_with (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) (δ : ℝ) (Λ : Set ℂ) :
    IsRhoSeparatedWith (pullback μ x s) δ (tau x s ⁻¹' Λ) ↔ IsRhoSeparatedWith μ δ Λ := by
  …

theorem lemma23a (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) (Λ : Set ℂ) :
    IsRhoSeparated (pullback μ x s) (tau x s ⁻¹' Λ) ↔ IsRhoSeparated μ Λ := by
  …

theorem isFiniteUnionRhoSeparated_pullback_iff (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s)
    (Λ : Set ℂ) :
    IsFiniteUnionRhoSeparated (pullback μ x s) (tau x s ⁻¹' Λ) ↔
      IsFiniteUnionRhoSeparated μ Λ := by
  …

/-- **Lemma 23(b), sampling, with the same constant** (p. 888). -/
theorem lemma23b_sampling_with {φ ψ : ℂ → ℝ} (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s)
    {H : ℂ → ℂ} (hHd : Differentiable ℂ H) (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z)
    (p : ℝ≥0∞) (Λ : Set ℂ) (C : ℝ≥0) :
    IsSamplingWith ψ (pullback μ x s) p (tau x s ⁻¹' Λ) C ↔ IsSamplingWith φ μ p Λ C := by
  …

theorem lemma23b_sampling {φ ψ : ℂ → ℝ} (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s)
    {H : ℂ → ℂ} (hHd : Differentiable ℂ H) (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z)
    (p : ℝ≥0∞) (Λ : Set ℂ) :
    IsSampling ψ (pullback μ x s) p (tau x s ⁻¹' Λ) ↔ IsSampling φ μ p Λ :=
  exists_congr fun C ↦ and_congr Iff.rfl (lemma23b_sampling_with μ x hs hHd hH p Λ C)

/-- **Lemma 23(b), interpolation, with the same constant `M`** (p. 888). -/
theorem lemma23b_interpolating_with {φ ψ : ℂ → ℝ} (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s)
    {H : ℂ → ℂ} (hHd : Differentiable ℂ H) (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z)
    (p : ℝ≥0∞) (Λ : Set ℂ) (M : ℝ≥0) :
    IsInterpolatingWith ψ (pullback μ x s) p (tau x s ⁻¹' Λ) M ↔
      IsInterpolatingWith φ μ p Λ M := by
  …

theorem lemma23b_interpolating {φ ψ : ℂ → ℝ} (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s)
    {H : ℂ → ℂ} (hHd : Differentiable ℂ H) (hH : ∀ z, (H z).re = φ (tau x s z) - ψ z)
    (p : ℝ≥0∞) (Λ : Set ℂ) :
    IsInterpolating ψ (pullback μ x s) p (tau x s ⁻¹' Λ) ↔ IsInterpolating φ μ p Λ := by
  …

/-- The identity `D_{Δφ}(z, r, Λ) = D_{Δφ_x}(τ_x⁻¹(z), r, Λ_x)` (proof of Lemma 23(c)), for every
scale. -/
theorem densityQuot_pullback (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) (Λ : Set ℂ) (r : ℝ)
    (z : ℂ) : densityQuot (pullback μ x s) (tau x s ⁻¹' Λ) r z = densityQuot μ Λ r (tau x s z) := by
  …

/-- **Lemma 23(c)** (p. 888): the densities are invariant. -/
theorem lemma23c (μ : Measure ℂ) (x : ℂ) {s : ℝ} (hs : 0 < s) (Λ : Set ℂ) :
    upperDensity (pullback μ x s) (tau x s ⁻¹' Λ) = upperDensity μ Λ ∧
      lowerDensity (pullback μ x s) (tau x s ⁻¹' Λ) = lowerDensity μ Λ := by
  …

end MMO
```

## 7. Implementation notes

- **Measurable equivalence.** Build a private helper `tauEquiv x s hs : ℂ ≃ₜ ℂ` (affine homeomorphism;
  to be written, not part of the scaffold) once and use
  `(tauEquiv …).toMeasurableEquiv`; `pullback μ x s = map (tauEquiv …).symm μ`. Most identities
  (`pullback_apply`, `pullback_ball`, `lemma22b`, `densityQuot_pullback`) are then rewriting with
  `MeasurableEquiv.map_apply` and the image/preimage of balls.
- **Lebesgue scaling.** `volume` on `ℂ` is an additive Haar measure with `finrank ℝ ℂ = 2`
  (`Complex.finrank_real_complex`); `Measure.map_addHaar_smul` gives `map (s • ·) volume =
  ofReal |s²|⁻¹ • volume`, and `map (x + ·) volume = volume`.
- **Chain rule for the Laplacian** (`comp_tau`): it is convenient to prove a small private lemma (to
  be written, not part of the scaffold) `laplacian_comp_tau : Δ(χ ∘ tau x s) z = s² Δχ (tau x s z)` from
  `InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane`, `iteratedFDeriv_comp_add_left` and
  `ContinuousLinearMap.iteratedFDeriv_comp_right`, and apply it to `χ ∘ tauInv` (which is
  `χ ∘ tau (−x/s) (1/s)`).
- **`kappa`.** The `if` is on `1 ≤ ‖ζ‖` only, so measurability in `ζ` and continuity in `z` (for
  fixed `ζ`, off `ζ = z`) are immediate. Avoid unfolding `logTaylor`; use
  `Complex.norm_log_sub_logTaylor_le` and, for harmonicity, that `logTaylor (q+1) (−z/ζ)` is a polynomial
  in `z` (`Differentiable`, hence `AnalyticAt`, hence `AnalyticAt.harmonicAt_re`).
- **Uniform near-field bound.** `OC.integrableOn_log_norm_sub_uniform hK hK'` gives
  `sup_{a ∈ K'} ∫_K |log|z − a|| ≤ M`; use it with `K = D̄(0, R)`, `K' = D̄(0, R₀)` both for Fubini in
  `integral_potK_mul_laplacian` and for `M_R` in `tendstoLocallyUniformly_potK`.
- **`kernelDegree`** is `Classical.choose (lemma22a Cd)`. It must stay a `def` (not `irreducible`)
  so that `kernelDegree_spec` is `Classical.choose_spec` instantiated at `le_rfl`.
- **Lemma 23(b) with constants.** The `_with` versions are the content; the plain versions follow by
  `exists` bookkeeping for sampling (`IsSampling φ μ p Λ` unfolds to
  `∃ C, 0 < C ∧ IsSamplingWith φ μ p Λ C`); `lemma23b_interpolating` is proved directly by the same
  argument without the norm bound (no closed-graph constant is needed in M11). The interpolation constant `M(Λ)` of p. 864 (closed graph theorem) is M13's;
  `lemma23b_interpolating_with` shows that whatever constant works for `Λ` works for `Λ_x`.

### 7.1 Implementation record (worktree `im-transl`, 2026-11-04)

`Translations.lean` is proved except for `lemma22b`, which is **false as stated** (below) and keeps
its `sorry`. Every other theorem depends only on `propext`, `Classical.choice`, `Quot.sound` and on
upstream `sorry`s of M02/M03 (`IsDoublingWeight.isDoublingMeasure`, `IsDoublingMeasure.massRadius_pos`,
`.smul`, `.measure_ball_massRadius`, `massRadius_antitone_measure`, `isDoublingWith_smul`,
`IsDoublingWeight.const_mul`, `massRadius_smul_comparison`, `massRadius_comparison`, `corollary3`,
`isRhoSeparated_iff`). The kernel block (`abs_kappa_le` … `tendstoLocallyUniformly_potK`) and
Lemma 22(b)/23(b) are free of `sorryAx`.

**`lemma22b` is false for `p < ∞` (statement problem, not a paper problem).** `fockNorm` for `p ≠ ∞`
is an `eLpNorm`, and in this Mathlib `eLpNorm g p ν = ∞` whenever `g` is not a.e. strongly
measurable. The statement has no measurability hypothesis on `H`. Counterexample: `φ = ψ = 0`,
`x = 0`, `s = 1`, `μ = volume` (so `pullback μ 0 1 = volume`, `ρ ≡ π^{-1/2}`, `σ = π·m`),
`f = 1_{D(0,1)}`, `H = iπ·1_N` with `N ⊆ D(0,1)` not Lebesgue measurable (`Re H = 0 = φ∘τ − ψ`).
Then `(T f) e^{-ψ} = 1_D (1 − 2·1_N)` is not a.e. measurable, so the left side is `∞`, while the
right side is `‖1_D‖_{L^p(πm)} < ∞` (any `p ∈ [1, ∞)`; also `p = 0`). **Proposed correction:** add
`(hHm : Measurable H)` (or `(hHd : Differentiable ℂ H)`, as in `lemma22b_memFock`). This is proved as
`lemma22b_of_measurable`, and `lemma22b_memFock`, `lemma23b_sampling(_with)`,
`lemma23b_interpolating(_with)` use it (they already carry `hHd`). The M12 wrapper
`fockNorm_transl` (`WeakLimits.lean`, "any `H`; no differentiability needed") inherits the same
defect and needs the same extra hypothesis. The paper is not affected (its `H_x` is entire).

**Deviations from §4 and auxiliary lemmas.**
- §4.1: `tauHomeomorph` (+ `measurableEmbedding_tau(Inv)`, `tau_surjective`, `tau_injective`,
  `preimage_tauInv`, `preimage_tau_ball`, `preimage_tau_closedBall`, `image_tau_ball`);
  `map_tau_volume : map τ m = ofReal (s²)⁻¹ • m` and its consequences `lintegral_comp_tau`,
  `integral_comp_tau`; `pullback_ne_zero` (from `Measure.map_eq_zero_iff`, no `s ≠ 0` needed);
  `laplacian_comp_tau : Δ(g ∘ τ) = s² (Δg) ∘ τ` (`iteratedFDeriv_comp_add_left` and
  `ContinuousLinearMap.iteratedFDeriv_comp_right`), applied to `χ ∘ tauInv` in
  `IsSubharmonicWeight.comp_tau`; `contDiff_tauInv`.
- §4.2: `exists_isRegularWeight_const_mul` **without the chaining argument** (simplification): if
  `|z − ζ| ≤ ρ(z)` use the Lipschitz hypothesis; if `ρ(z) < |z − ζ| ≤ Bρ(z)`, then
  `|w(z) − w(ζ)| ≤ w(z) + w(ζ) ≤ K(1 + L²)ρ(z)⁻² < K(1 + L²)|z − ζ|ρ(z)⁻³` with `L = A₃B^{γ₃}`
  (`corollary3`, `r = B`). Constant `K' = max(1, c₀KB², c₀K(1+L²)B³)`. The uniform comparison of
  `ρ_{cμ}` and `ρ_μ` for `c ∈ [c₀⁻¹, c₀]` is the auxiliary `exists_massRadius_smul_uniform`.
  `densityMeasure_const_mul` was moved above `exists_isRegularWeight_const_mul`.
- §4.3: shared bounds `norm_logTaylor_le` (`‖logTaylor n w‖ ≤ n(1+‖w‖)ⁿ`), `continuous_logTaylor`,
  `measurable_kappa(_left)`, `abs_kappa_le_far` (`|κ| ≤ (2R₀)^{q+1}(1+|ζ|)^{-(q+1)}`),
  `abs_kappa_le_near` (`|κ| ≤ (2π)⁻¹(|log|z−ζ|| + R + (q+1)(1+R₀)^{q+1})`),
  `exists_integral_abs_kappa_near` (uniform `L¹` bound on `D̄(0,R)` via
  `OC.integrableOn_log_norm_sub_uniform`), `integrable_one_add_norm_rpow`, `abs_kappa_mul_le_far`,
  `nonneg_of_growth`, and `exists_integral_abs_kappa_mul_le` (uniform bound of `∫|κ(z,·) f|` for
  `|z| ≤ R₀`), used by `integrable_kappa_mul`, the Fubini step and `tendstoLocallyUniformly_potK`.
- `continuous_potK` **does not use the `δ`-splitting of the logarithm**: with a `ContDiffBump` cut-off
  `χ` (`= 1` on `D̄(0,R)`, support `D(0,2R)`), `K[f] = (2π)⁻¹ (χf ⋆ log|·|) + ∫ kappaReg(·,ζ) χf +
  ∫ κ(·,ζ)(1−χ)f` near `z₀`, where `kappaReg` is the part of the kernel that is regular on the
  diagonal (`kappa_eq_log_add`, valid for `ζ ≠ z`). The first term is continuous by
  `HasCompactSupport.continuous_convolution_left`, the other two by `continuousAt_of_dominated`
  (`abs_kappaReg_le`, `continuousAt_kappa_far`).
- `integral_potK_mul_laplacian`: Fubini as in `OC.integral_logPotential_mul_laplacian`; the inner
  identity is `integral_kappa_mul_laplacian` (`∫ κ(z,ζ)Δχ(z) dm(z) = χ(ζ)` for every `ζ`), using
  `harmonicOnNhd_kappaReg` (real part of a polynomial, or `0`).
- `tendstoLocallyUniformly_potK`: as in §4.3; the tail `∫_{|ζ|>N}(1+|ζ|)^{a−q−1} → 0` comes from
  `tendsto_setIntegral_of_monotone` over `closedBall 0 N`.
- §4.4: `lemma22a` with `q₀ = ⌊a⌋₊ + 2`, `a` from `exists_density_growth Cd`, normalisation
  `C₀ = s/ρ(x)`.
- §4.5: the pointwise identities `norm_transOp_mul_exp`, `transOp_mul_exp_eq`
  (`(Tf)e^{−ψ} = ((fe^{−φ})∘τ)e^{−i Im H}`), `eLpNorm_mul_of_norm_eq_one` (a measurable unimodular
  factor does not change `eLpNorm`, also in the non-measurable case), `sigmaMeasure_pullback`
  (`σ_{μ_{x,s}} = (σ_μ)_{x,s}`, from `pullback_densityMeasure` with `w = ρ⁻²`) and
  `map_tau_sigmaMeasure_pullback`; `differentiable_tau(Inv)`, `differentiable_transOp(Inv)`.
- §4.6 as in the blueprint (`seqNorm_transOp` via an explicit `τ⁻¹(Λ) ≃ Λ` and `iSup_image`).

No new [NOTEBOOK] entries about the paper were found beyond those of §1.1.
