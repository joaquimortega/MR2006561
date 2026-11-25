# M15 — Sufficient conditions for sampling (Jensen)

**Lean file:** `MarcoMassanedaOrtega/SamplingSufficiency.lean`.

**Paper:** §5 "Sufficient Conditions for Sampling", journal p. 902–903 (PDF pp. 41–42), TeX l. 3189–3233.

**Statements covered:** the sufficiency half of Theorem A for regular weights (`sampling_of_lowerDensity_gt_regular`)
and for doubling weights (`sampling_of_lowerDensity_gt`); the uniqueness theorem behind it
(`eq_zero_of_lowerDensity_gt`); the Riesz–Jensen formula (`circleAverage_sub_eq_integral_log`); Jensen's inequality for
`|f| ≤ M e^φ` (`sum_log_le_of_norm_le_mul_exp`); two layer-cake identities (`sum_log_eq_integral_card`,
`lintegral_log_eq_lintegral_measure`); three auxiliary lemmas on zeros of entire functions copied from the companion
project `../MR1682065` (`one_le_divisor_of_eq_zero`, `sum_log_div_le_circleAverage`,
`finite_inter_closedBall_of_eq_zero`, §4.0).

**Depends on** (resolved list, grouped by provider; details in §7):
- **M00** (`Defs.lean`, `Basic.lean`): `IsDoublingWeight` (field `weight`), `IsSubharmonicWeight` (fields
  `continuousOn`, `laplacian_eq`), `IsRegularWeight` (fields `doublingWeight`, `continuous`), `IsDoublingMeasure`
  (field `measure_ball_lt_top`), `densityMeasure`, `MemFock`, `fockNorm`, `IsSampling`, `IsRhoSeparated`, `densityQuot`,
  `lowerDensity`, `criticalDensity`, `massRadius`.
- **M01** (vendored `OC`; `IsSubharmonicWeight` agrees with `OC`'s by `isSubharmonicWeight_iff_oc`, `Bridge.lean`):
  `OC.harmonicOnNhd_of_weakHarmonic` (continuous and weakly harmonic ⇒ harmonic),
  `OC.integral_log_norm_sub_mul_laplacian` (`∫ log‖z - a‖ Δχ(z) dz = 2π χ(a)`), `OC.locallyIntegrable_log_norm_sub`
  (§4.1).
- **M02** (`Doubling/Basic.lean`): `IsDoublingWeight.exists_isDoublingMeasure`, `IsDoublingMeasure.massRadius_pos`,
  `IsDoublingMeasure.measure_ball_pos`, `IsDoublingMeasure.measure_singleton`, `IsDoublingMeasure.measure_sphere`,
  `IsDoublingMeasure.sigmaFinite` (§4.4).
- **M03** (`Integrals.lean`): `lemma5a` (finiteness of `∫_{D̄(c,R)} log(R/|c − ζ|) dμ`, §4.4; added in the
  implementation, §6.1).
- **M08** (`Regularization.lean`, `Transfer.lean`): `exists_isRegularWeight_comparable`,
  `isRhoSeparated_iff_of_comparable`, `isSampling_iff_of_comparable` (§4.6).
- **M12** (`WeakLimits.lean`): `IsWeakLimit`, `IsWeakLimit.isRegularWeight`, `lemma26b` (§4.5).
- **M13** (`SampInt.lean`): `IsUniquenessSet`, `lemma29` (§4.5).
- **M14** (`Inclusions.lean`): `theorem36c` (§4.5).
- **Companion project OCS** (`../MR1682065`, commit `3ac0194`; not imported): `OCS.one_le_divisor_of_eq_zero`,
  `OCS.sum_log_div_le_circleAverage` (`OrtegaCerdaSeip/Necessity/Density.lean`),
  `OCS.finite_inter_closedBall_of_eq_zero` (`OrtegaCerdaSeip/Sampling/Sufficiency.lean`), copied verbatim into `SamplingSufficiency.lean` (namespace
  `OCS → MMO`) as `one_le_divisor_of_eq_zero`, `sum_log_div_le_circleAverage`, `finite_inter_closedBall_of_eq_zero`
  (§4.0).
- **Mathlib** (checked with `grep`): `AnalyticOnNhd.circleAverage_log_norm` (Jensen, `Analysis/Complex/JensenFormula.lean`),
  `MeromorphicOn.divisor`, `MeromorphicOn.AnalyticOnNhd.divisor_apply`, `MeromorphicOn.AnalyticOnNhd.divisor_nonneg`,
  `Function.locallyFinsuppWithin.finiteSupport` (`Analysis/Meromorphic/Divisor.lean`, `Topology/LocallyFinsupp.lean`;
  used in the copied proofs of §4.0), `MeromorphicOn.circleIntegrable_log_norm`,
  `circleAverage_log_norm_sub_const_eq_log_radius_add_posLog` (`Analysis/SpecialFunctions/Integrals/PosLog.lean`),
  `InnerProductSpace.HarmonicOnNhd.circleAverage_eq` (`Analysis/Complex/Harmonic/MeanValue.lean`),
  `Real.circleAverage_mono`, `Real.circleAverage_sub`, `Real.circleAverage_congr_codiscreteWithin`,
  `Real.circleAverage_def` (`MeasureTheory/Integral/CircleAverage.lean`),
  `HasCompactSupport.continuous_convolution_right` (`Analysis/Convolution.lean`), `ContDiffBump`,
  `MeasureTheory.integral_integral_swap`, `MeasureTheory.lintegral_lintegral_swap`,
  `MeasureTheory.Measure.eqOn_open_of_ae_eq`, `integral_inv_of_pos`, `intervalIntegral.integral_finsetSum`,
  `Filter.eventually_lt_of_lt_liminf`, `ENNReal.lt_iff_exists_real_btwn`, `ENNReal.lt_div_iff_mul_lt`.

**Used by:** M19 (Theorem A, sufficiency: `sampling_of_lowerDensity_gt`).

---

## 1. The paper (p. 902–903)

"We prove here the sufficiency part of Theorem A. … Assume that `D⁻_{Δφ}(Λ) > 1/2π`. By Lemma 27 we can assume that `Λ`
is `ρ`-separated, and according to Theorem 36 it will be enough to prove that `Λ ∈ Samp F^∞_φ`. By Corollary 30 this
will be done as soon as we show that every weak limit `Λ*` is a uniqueness sequence for `F^∞_{φ*}`.
Recall the notation `n_Λ(z,r) = #[Λ ∩ D̄(z,r)]`.
Assume thus that we have `f ∈ F^∞_{φ*}` with `f|Λ* ≡ 0` and `‖f‖_{F^∞_{φ*}} = 1`. There is no loss of generality in
assuming that `f(0) ≠ 0`. Applying Jensen's formula to `f` on `D_{φ*}(0)`
`∫_0^{rρ_{φ*}(0)} n_{Λ*}(0,t)/t dt = (1/2π) ∫_0^{2π} log|f(rρ_{φ*}(0)e^{iθ})| dθ − log|f(0)|
 ≤ (1/2π) ∫_0^{2π} φ*(rρ_{φ*}(0)e^{iθ}) dθ − log|f(0)|
 = [(1/2π) ∫_0^{2π} φ*(rρ_{φ*}(0)e^{iθ}) dθ − φ*(0)] + φ*(0) − log|f(0)|.`
By Lemma 4, Green's identity yields
`∫_0^{rρ_{φ*}(0)} n_{Λ*}(0,t)/t dt ≤ (1/2π) ∫_{D(0,rρ_{φ*}(0))} log(rρ_{φ*}(0)/|ζ|) Δφ*(ζ) + O(1)
 = (1/2π) ∫_0^{rρ_{φ*}(0)} Δφ*(D(0,t)) dt/t + O(1),`
for all `r` large enough. This contradicts the hypothesis, which implies in particular that for some `ε > 0` and all
`t` large enough `n_{Λ*}(0,t) ≥ (1/2π + ε) Δφ*(D(0,t))`."

(The TeX has "By Lemma~\ref{distance}, Then, Green's identity yields"; the printed text "By Lemma 4, Green's identity
yields".)

### 1.1 [NOTEBOOK] items for M15

1. **[NOTEBOOK] p. 903 (garbled sentence, = SOURCE_DIFFERENCES D3).** "By Lemma 4, Then, Green's identity yields" (TeX)
   / "By Lemma 4, Green's identity yields" (print). Lemma 4 plays no role. The step is the **Riesz–Jensen formula**
   `(1/2π) ∫_0^{2π} φ*(Re^{iθ}) dθ − φ*(0) = (1/2π) ∫_{D(0,R)} log(R/|ζ|) dΔφ*(ζ)` (Green's identity for `φ*` and
   `log⁺(R/|ζ|)`, whose Laplacian is `σ_R/R − 2πδ₀`), valid for **every** `R > 0`, not only for "`r` large enough".
2. **[NOTEBOOK] p. 903 (`O(1)` made explicit).** With `‖f‖_{F^∞_{φ*}} = 1`, `log|f| ≤ φ*`; the `O(1)` is
   `φ*(0) − log|f(0)|` (`= −log|f(0)|`, since `φ*(0) = 0` for the canonical potentials of M11). It depends on `f` and on
   the centre, not on `r`.
3. **[NOTEBOOK] p. 903 (the contradiction).** From `n(t) ≥ (1/2π + ε) μ*(D(0,t))` for `t ≥ t₀` one gets
   `ε ∫_{t₀}^R μ*(D(0,t)) dt/t ≤ (1/2π) ∫_0^{t₀} μ*(D(0,t)) dt/t + O(1)`; the left side is
   `≥ ε μ*(D(0,t₀)) log(R/t₀) → ∞`. Only `μ*(D(0,t₀)) > 0` is used (no growth `μ(D(t)) ≳ t^γ` is needed), and the
   finiteness of `∫_0^{t₀} μ*(D(0,t)) dt/t = ∫_{D(0,t₀)} log(t₀/|ζ|) dμ*` (Lemma 5(a), or simply the boundedness of the
   density of `μ*`).
4. **[NOTEBOOK] p. 903 ("no loss of generality in assuming `f(0) ≠ 0`").** Two correct ways: (i) divide by `z^k`
   (`k` the order of the zero at `0`): `g = f/z^k` is entire, `|g| ≤ |f|` on `|z| ≥ 1` and `g` is bounded on `D̄(0,1)`,
   so `g ∈ F^∞_{φ*}`, and `g` vanishes on `Λ* ∖ {0}`, whose lower density is the same; (ii) — used here — the density
   hypothesis is uniform in the centre, so apply Jensen at any point `c` with `f(c) ≠ 0`, with the radii `t ≥ r₀ ρ*(c)`.
5. **[NOTEBOOK] p. 902 (misattribution).** "By Lemma 27 we can assume that `Λ` is `ρ`-separated": Lemma 27 concerns sampling
   sequences. The hypothesis of Theorem A is that `Λ` *contains* a `ρ`-separated `Λ'` with `D⁻(Λ') > 1/2π`; one proves
   `Λ' ∈ Samp F^p_φ` and then `Λ ∈ Samp F^p_φ` (for `p = ∞` trivially; for `p < ∞` the left inequality uses that `Λ`
   is a finite union of separated sequences — M19).
6. **[NOTEBOOK] p. 902 (simplification of the reduction).** "according to Theorem 36 … enough to prove `Λ ∈ Samp F^∞_φ`.
   By Corollary 30 …": the chain uniqueness of weak limits ⇒ (Cor. 30) `Samp F^∞_φ` ⇒ (Thm 36(b)) `Samp F^∞_{(1+ε)φ}` ⇒
   (Thm 36(c)) `Samp F^p_φ` collapses to uniqueness ⇒ **Lemma 29** ⇒ `Samp F^∞_{(1+ε)φ}` ⇒ **Theorem 36(c)** ⇒
   `Samp F^p_φ` for all `p`. No rescaling of the density (`D⁻_{Δ((1+ε)φ)}` vs `D⁻_{Δφ}`) is needed.
7. **[NOTEBOOK] (alternative check of the Riesz–Jensen identity for canonical potentials).** For
   `φ* = K[w*] − K[w*](0)` (M11) the identity also follows from Fubini: the circle average over `|z| = R` of
   `log|1 − z/ζ|` is `log⁺(R/|ζ|)` (`circleAverage_log_norm_sub_const_eq_log_radius_add_posLog`), and the Taylor terms
   `Re P_q(z/ζ)` are harmonic polynomials vanishing at `0`, so they average to `0`; also `κ(0,ζ) = 0`, so `φ*(0) = 0`.
   (With the corrected kernel, B7: `P_q` is the Taylor polynomial of `log(1−x)`.) We prove the identity for every
   weight with continuous density instead (§4.1), which avoids M11's kernel.
8. **[NOTEBOOK] p. 902–903 (typo; review rv2 F12).** "Applying Jensen's formula to `f` on `D_{φ*}(0)`" (print and TeX
   l. 3207, `$D_{\phi^*}(0)$`): the integrals that follow run up to `rρ_{φ*}(0)`, so the disc is `D^r_{φ*}(0)`.

---

## 2. Design decisions

1. **Riesz–Jensen for weights with continuous density** (`IsSubharmonicWeight univ φ (densityMeasure w)`, `w`
   continuous). All weak limits of regular weights are of this form (`IsWeakLimit.isRegularWeight`, M12), and it avoids any
   reference to M11's kernel `κ`.
2. **Uniqueness statement without weak limits.** `eq_zero_of_lowerDensity_gt` is a statement about one weight `(φ, w)`
   and one set `Λ`; it is applied to every weak limit `(φ*, w*, Λ*)` in the proof of the sufficiency theorem.
3. **Counting with closed discs** (`n(c,t) = #(Λ ∩ D̄(c,t))`), as in `densityQuot` and as needed by Jensen's sum over
   zeros in `D̄(c,R)`; the measure side uses open or closed discs indifferently (null circles).
4. **Layer cakes** are stated separately: a finite-sum identity (zeros) in `ℝ` with an interval integral, and a measure
   identity in `ℝ≥0∞` (no integrability side conditions).
5. **Main results:** `sampling_of_lowerDensity_gt_regular` (regular weights, the paper's setting) and
   `sampling_of_lowerDensity_gt` (doubling weights, via M08), both for `ρ`-separated `Λ` and every `p ∈ [1, ∞]`.
   The passage from a separated subsequence `Λ' ⊆ Λ` to `Λ` is M19's.

---

## 3. Notation

`μ = densityMeasure w = w⁺ dm` (`w⁺ = max(w, 0)`; `densityMeasure` uses `ENNReal.ofReal ∘ w`), `D(c,t) = ball c t`,
`D̄(c,t) = closedBall c t`, `n(c,t) := #(Λ ∩ D̄(c,t))`, `m(t) := μ(D(c,t))` (finite, nondecreasing, `m(t) = μ(D̄(c,t))`),
`crit = 1/2π`.

---

## 4. Detailed proofs

### 4.0 Zeros of entire functions (copied from `../MR1682065`)

Three lemmas of the companion project (namespace `OCS`, commit `3ac0194`, all proved there without `sorry`) are copied
verbatim into `SamplingSufficiency.lean`, namespace `OCS → MMO`, each with a provenance line. Mathlib has the Jensen
formula `AnalyticOnNhd.circleAverage_log_norm` (an equality with `∑ᶠ` over the divisor) and the counting inequality
`AnalyticOnNhd.sum_divisor_le` (which needs `|f| ≤ M`, `1 ≤ M`, on a circle and bounds the divisor mass), but neither
of the two forms needed here.
- **`one_le_divisor_of_eq_zero`** (`OrtegaCerdaSeip/Necessity/Density.lean`): `f` entire, `f c ≠ 0`, `f u = 0`,
  `AnalyticOnNhd ℂ f U`, `u ∈ U` ⇒ `1 ≤ MeromorphicOn.divisor f U u`. (Identity theorem on `univ`: the order at `u` is
  finite and nonzero; `MeromorphicOn.AnalyticOnNhd.divisor_apply`.) Used only by the next two.
- **`sum_log_div_le_circleAverage`** (same file): `f` entire, `f c ≠ 0`, `0 < A`, `Z : Finset ℂ` with
  `f u = 0 ∧ ‖c - u‖ ≤ A` for `u ∈ Z` ⇒
  `∑_{u∈Z} log(A/‖c - u‖) ≤ circleAverage (log‖f‖) c A - log‖f c‖`. (Jensen's formula; every term of the divisor sum
  is `≥ 0` (`MeromorphicOn.AnalyticOnNhd.divisor_nonneg`, `log(A/‖c-u‖) ≥ 0` on `D̄(c, A)`), and the divisor is `≥ 1`
  on `Z`.) Used in §4.2.
- **`finite_inter_closedBall_of_eq_zero`** (`OrtegaCerdaSeip/Sampling/Sufficiency.lean`): `f` entire, `f c ≠ 0`, `f = 0`
  on `Λ₀` ⇒ `(Λ₀ ∩ closedBall z R).Finite` for all `z, R`. (`Λ₀ ∩ D̄(z,R)` lies in the support of the divisor of `f` on
  the compact `D̄(z,R)`, which is finite: `Function.locallyFinsuppWithin.finiteSupport`.) Used in §4.4.

### 4.1 The Riesz–Jensen formula (`circleAverage_sub_eq_integral_log`)

Fix `c`, `R > 0`.
1. **Cut-off.** `χ := ContDiffBump c` with radii `2R < 3R`: smooth, `0 ≤ χ ≤ 1`, `χ = 1` on `D̄(c, 2R)`,
   `tsupport χ ⊆ D̄(c, 3R)`. `g := χ w⁺` is continuous with compact support.
2. **The local potential.** `V(z) := (2π)⁻¹ ∫ log‖z − s‖ g(s) dm(s)`. With `L := log‖·‖` (locally integrable,
   `OC.locallyIntegrable_log_norm_sub 0`), `V = (2π)⁻¹ (L ⋆ g)` (Mathlib's convolution `∫ L(t) g(z − t) dt`, then
   `s = z − t`, `MeasureTheory.integral_sub_left_eq_self`), so `V` is continuous (`HasCompactSupport.continuous_convolution_right`).
3. **`ΔV = g` weakly.** For a test function `ψ`: `∫ V Δψ = (2π)⁻¹ ∫ g(s) (∫ log‖z − s‖ Δψ(z) dz) ds = ∫ g ψ`
   (`integral_integral_swap`: the integrand is supported in `supp g × supp ψ`, compact, and `log‖z − s‖` is integrable on
   compact sets of `ℂ × ℂ`; then `OC.integral_log_norm_sub_mul_laplacian`).
4. **`φ − V` is harmonic on `U := ball c (2R)`.** For a test function `ψ` with `tsupport ψ ⊆ U`:
   `∫ φ Δψ = ∫ ψ dμ = ∫ ψ w⁺ dm` (`hφ.laplacian_eq`, `integral_withDensity_eq_integral_toReal_smul`) and
   `∫ V Δψ = ∫ ψ χ w⁺ dm = ∫ ψ w⁺ dm` (`χ = 1` on `U`). So `∫ (φ − V) Δψ = 0`; `φ − V` is continuous
   (`hφ.continuousOn`, step 2), and `OC.harmonicOnNhd_of_weakHarmonic` gives `HarmonicOnNhd (φ − V) U`.
5. **Mean value.** `closedBall c |R| = closedBall c R ⊆ U`, so `circleAverage (φ − V) c R = φ(c) − V(c)`
   (`InnerProductSpace.HarmonicOnNhd.circleAverage_eq`), i.e. `circleAverage φ c R − φ(c) = circleAverage V c R − V(c)`
   (`Real.circleAverage_sub`, continuity gives circle integrability).
6. **Circle average of `V`.** Fubini (θ ∈ `[0, 2π]` against `s`; `|log‖c + Re^{iθ} − s‖| g(s)` is integrable on
   `[0,2π] × supp g`): `circleAverage V c R = (2π)⁻¹ ∫ g(s) circleAverage (log‖· − s‖) c R ds`, and by
   `circleAverage_log_norm_sub_const_eq_log_radius_add_posLog`, `circleAverage (log‖· − s‖) c R = log R + log⁺(‖c − s‖/R)`.
   Hence `circleAverage V c R − V(c) = (2π)⁻¹ ∫ g(s) [log R + log⁺(‖c−s‖/R) − log‖c − s‖] ds`. For `s ≠ c` the bracket is
   `log(R/‖c − s‖)` if `‖c − s‖ < R` and `0` if `‖c − s‖ ≥ R` (for `‖c−s‖ ≥ R`: `log R + log‖c−s‖ − log R − log‖c−s‖`);
   the point `s = c` is Lebesgue-null.
7. **Conclusion.** `circleAverage φ c R − φ(c) = (2π)⁻¹ ∫_{D(c,R)} log(R/dist c s) w⁺(s) dm(s)
   = (2π)⁻¹ ∫_{D(c,R)} log(R/dist c s) dμ(s)` (`χ = 1` on `D(c,R)`; `integral_withDensity_eq_integral_toReal_smul`). ∎

Sanity check (normalisation): `φ = |z|²`, `w = 4`, `c = 0`: left side `R²`; right side
`(4/2π) ∫_0^R log(R/r) 2πr dr = 4 · R²/4 = R²`.

### 4.2 Jensen's inequality (`sum_log_le_of_norm_le_mul_exp`)

`M > 0` (from `0 < ‖f c‖ ≤ M e^{φ(c)}`). By `sum_log_div_le_circleAverage hf hfc hR Z` (§4.0; `dist c u = ‖c - u‖`,
`dist_eq_norm`, converts `hZ` and the summands):
`Σ_{u∈Z} log(R/|c − u|) ≤ circleAverage (log‖f‖) c R − log‖f c‖`. Then
`circleAverage (log‖f‖) c R ≤ circleAverage (log M + φ) c R = log M + circleAverage φ c R`: the zeros of `f` on the
circle are finitely many (`f ≢ 0`, isolated zeros), and off them `log‖f‖ ≤ log M + φ`; use
`Real.circleAverage_congr_codiscreteWithin` to modify `log‖f‖` on the finite set of zeros (e.g. replace it by
`min(log‖f‖, log M + φ)`, which agrees with it off the zeros), then `Real.circleAverage_mono`. (OCS used `M ≥ 1` and
`φ ≥ 0` to avoid this; here `log M + φ` may be negative at a zero.) Note `u ≠ c` for `u ∈ Z` since `f(c) ≠ 0`. ∎

### 4.3 Layer cakes

**`sum_log_eq_integral_card`.** For `u ∈ Z`, `0 < d_u := dist c u ≤ R`, and `log(R/d_u) = ∫_{d_u}^R dt/t =
∫_0^R 1[d_u ≤ t]/t dt` (`integral_inv_of_pos`; on `(0, d_u)` the integrand vanishes). Sum over `u`
(`intervalIntegral.integral_finsetSum`; each summand is integrable on `[0,R]`, being `0` on `(0,d_u)` and bounded by
`1/d_u` on `[d_u, R]`): `Σ_u 1[d_u ≤ t] = #(Z.filter (dist c · ≤ t))`. If `Z = ∅` both sides are `0` (any `R`). ∎

**`lintegral_log_eq_lintegral_measure`.** For `ζ ∈ D̄(c,R)`, `ζ ≠ c`: `ofReal(log(R/dist c ζ)) =
∫⁻_{Ioc 0 R} 1[dist c ζ ≤ t] (ofReal t)⁻¹ dt` (`lintegral` of `t⁻¹` over `[d, R]` is `log(R/d)`). The point `ζ = c` is
`μ`-null (`hc`). Tonelli (`lintegral_lintegral_swap`, `μ` s-finite, measurability of `(ζ,t) ↦ 1[dist c ζ ≤ t]/t`):
`∫⁻_{D̄(c,R)} ofReal(log(R/dist)) dμ = ∫⁻_{Ioc 0 R} (ofReal t)⁻¹ μ(D̄(c,R) ∩ D̄(c,t)) dt` and `D̄(c,R) ∩ D̄(c,t) = D̄(c,t)`
for `t ≤ R`. For `R ≤ 0` both sides vanish (`Ioc 0 R = ∅`, `D̄(c,R) ⊆ {c}`). ∎

### 4.4 Uniqueness (`eq_zero_of_lowerDensity_gt`)

Suppose `f ≠ 0`; pick `c` with `f(c) ≠ 0`. Let `Cd` be a doubling constant of `μ` (`exists_isDoublingMeasure`),
`M := (fockNorm φ μ ∞ f).toReal`, so `‖f z‖ ≤ M e^{φ(z)}` for all `z` (`fockNorm < ∞`).
1. **Density at `c`.** By `ENNReal.lt_iff_exists_real_btwn` choose `a ∈ ℝ` with `crit < ofReal a < lowerDensity μ Λ`;
   then `a > 1/2π`. By `Filter.eventually_lt_of_lt_liminf` there is `r₀` with `ofReal a < ⨅_z densityQuot μ Λ r z ≤
   densityQuot μ Λ r c` for `r ≥ r₀`. Put `t₀ := max(r₀, 1) ρ(c) > 0` (`massRadius_pos`). For `t ≥ t₀`, `r := t/ρ(c) ≥ r₀`
   and `rρ(c) = t`, so `ofReal a < n(c,t)/μ(D(c,t))`; as `0 < μ(D(c,t)) < ∞`, `ofReal a · μ(D(c,t)) < n(c,t)`
   (`ENNReal.lt_div_iff_mul_lt`). Since `Λ ∩ D̄(c,t)` is finite (`finite_inter_closedBall_of_eq_zero hf.1 hfc hfΛ c t`,
   §4.0), in `ℝ`:
   `a m(t) ≤ n(c,t)` for `t ≥ t₀`.
2. **Jensen + Riesz–Jensen.** For `R > t₀`, with `Z_R := (Λ ∩ D̄(c,R)).toFinset` (zeros of `f`, `≠ c`):
   `Σ_{u∈Z_R} log(R/|c−u|) ≤ log M + circleAverage φ c R − log‖f c‖ = (2π)⁻¹ ∫_{D(c,R)} log(R/dist c ζ) dμ + B`,
   `B := log M + φ(c) − log‖f c‖` (independent of `R`) (§4.2 with `Continuous φ` from `hφ.weight.continuousOn`; §4.1
   with `hφ.weight`, `hw`).
3. **Layer cakes.** Left side `= ∫_0^R n(c,t)/t dt ≥ ∫_{t₀}^R n(c,t)/t dt ≥ a ∫_{t₀}^R m(t)/t dt` (§4.3; for `t ≤ R`,
   `Z_R ∩ D̄(c,t) = Λ ∩ D̄(c,t)`; `n ≥ 0`). Right side: `∫_{D(c,R)} log(R/dist) dμ = ∫_{D̄(c,R)} … dμ` (`μ(sphere) = 0`)
   `= (∫⁻_{Ioc 0 R} μ(D̄(c,t))/t dt).toReal = ∫_0^R m(t)/t dt` (§4.3, `μ{c} = 0`, `μ(D̄(c,t)) = μ(D(c,t))`). Put
   `X(R) := ∫_{t₀}^R m(t)/t dt`, `Y := ∫_0^{t₀} m(t)/t dt`; `Y < ∞` because `m(t) ≤ π t² sup_{D̄(c,t₀)} w⁺`
   (continuity of `w`), so `m(t)/t ≤ C t`.
4. **Contradiction.** `a X(R) ≤ (2π)⁻¹ (Y + X(R)) + B`, i.e. `(a − (2π)⁻¹) X(R) ≤ (2π)⁻¹ Y + B` for all `R > t₀`. But
   `X(R) ≥ m(t₀) log(R/t₀)` (`m` nondecreasing) with `m(t₀) > 0` (`measure_ball_pos`) and `a − (2π)⁻¹ > 0`; the left side
   tends to `∞`. Take `R := t₀ exp(((2π)⁻¹Y + B)/((a − (2π)⁻¹) m(t₀)) + 1)`. ∎

### 4.5 Sufficiency, regular weights (`sampling_of_lowerDensity_gt_regular`)

Let `μ = densityMeasure w`. For every weak limit `(Λ*, φ*, w*)` of `(Λ, φ, w)` (`hL : IsWeakLimit φ w Λ φ* w* Λ*`,
M12):
- `IsWeakLimit.isRegularWeight hφ hL : IsRegularWeight φ* w* Cd K`, so `IsDoublingWeight φ* (densityMeasure w*)` (field
  `doublingWeight`) and `Continuous w*` (field `continuous`);
- `crit < lowerDensity (densityMeasure w*) Λ*` (`lemma26b hφ hsep hL hΛ`, M12);
- hence (§4.4) every `f ∈ F^∞_{φ*}` vanishing on `Λ*` is `0`, i.e. `IsUniquenessSet φ* (densityMeasure w*) ∞ Λ*` (M13;
  this unfolds to the shape of `eq_zero_of_lowerDensity_gt`).
`lemma29 hφ` (M13; no separation hypothesis) gives `ε > 0` with `Λ ∈ Samp F^∞_{(1+ε)φ}`; `theorem36c` (with
`hφ.doublingWeight`, `hsep`) gives `Λ ∈ Samp F^p_φ` for every `p ∈ [1, ∞]`. In Lean:
`lemma29 hφ fun _ _ _ hL f hf hfΛ ↦ eq_zero_of_lowerDensity_gt (hL.isRegularWeight hφ).doublingWeight
(hL.isRegularWeight hφ).continuous (lemma26b hφ hsep hL hΛ) hf hfΛ`, then `theorem36c hφ.doublingWeight hε hsep h hp`. ∎

### 4.6 Sufficiency, doubling weights (`sampling_of_lowerDensity_gt`)

`exists_isRegularWeight_comparable hφ` (M08) gives `ψ, w, Cd', K, C` with `hreg : IsRegularWeight ψ w Cd' K`,
`hC : 0 < C`, `hψφ : ∀ z, |ψ z - φ z| ≤ C`, `hρ : ∀ z, C⁻¹ ρ_μ(z) ≤ ρ_ν(z) ∧ ρ_ν(z) ≤ C ρ_μ(z)` and
`hD : ∀ Λ, upperDensity ν Λ = upperDensity μ Λ ∧ lowerDensity ν Λ = lowerDensity μ Λ` (`ν := densityMeasure w`). Then
`(isRhoSeparated_iff_of_comparable hρ hC Λ).1 hsep : IsRhoSeparated ν Λ`, `crit < lowerDensity ν Λ` (rewrite with
`(hD Λ).2`), §4.5 gives `Λ ∈ Samp F^p_ψ`, and `(isSampling_iff_of_comparable hC hφψ hρ p Λ).2` transfers it to `F^p_φ`,
where `hφψ : ∀ z, |φ z - ψ z| ≤ C` (`abs_sub_comm`, `hψφ`). ∎

---

## 5. Lean statements (verbatim copy of `MarcoMassanedaOrtega/SamplingSufficiency.lean`, proofs omitted)

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Inclusions

/-!
# M15 — Sufficient conditions for sampling (paper, §5, p. 903)

Blueprint: `blueprint/M15_SamplingSufficiency.md`.

* The Riesz–Jensen formula for weights with continuous density
  (`circleAverage_sub_eq_integral_log`): `circleAverage φ c R - φ(c) =
  (1/2π) ∫_{D(c,R)} log(R/|c - ζ|) dΔφ(ζ)` (Weyl's lemma, the logarithmic kernel and Fubini).
* Jensen's inequality for `|f| ≤ M e^φ` (`sum_log_le_of_norm_le_mul_exp`, from Mathlib's
  `AnalyticOnNhd.circleAverage_log_norm`), via `sum_log_div_le_circleAverage`; finiteness of
  zero sets in discs (`finite_inter_closedBall_of_eq_zero`).  These two and
  `one_le_divisor_of_eq_zero` are copied, with proofs, from `../MR1682065` (commit `3ac0194`).
* Layer-cake identities for `∑ log(R/|c - u|)` and `∫ log(R/|c - ζ|) dμ`.
* Uniqueness: a set of lower density `> 1/2π` is a uniqueness set for `F^∞_φ`
  (`eq_zero_of_lowerDensity_gt`).
* Sufficiency for regular weights (`sampling_of_lowerDensity_gt_regular`: Lemma 26(b), Lemma 29,
  Theorem 36(c)) and for doubling weights (`sampling_of_lowerDensity_gt`, via M08).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## The Riesz–Jensen formula -/

/-- `s ↦ g(s) log|z - s|` is integrable for continuous compactly supported `g`. -/
private lemma integrable_mul_log_norm_sub {g : ℂ → ℝ} (hg : Continuous g)
    (hgs : HasCompactSupport g) (z : ℂ) :
    Integrable (fun s ↦ g s * Real.log ‖z - s‖) := by
  …

/-- The logarithmic potential `z ↦ ∫ g(s) log|z - s| dm(s)` of a continuous compactly supported
density is continuous (a convolution with the locally integrable `log|·|`). -/
private lemma continuous_integral_mul_log_norm_sub {g : ℂ → ℝ} (hg : Continuous g)
    (hgs : HasCompactSupport g) :
    Continuous (fun z ↦ ∫ s, g s * Real.log ‖z - s‖) := by
  …

/-- `Δ (∫ g(s) log|z - s| dm(s)) = 2π g` weakly. -/
private lemma integral_logPot_mul_laplacian {g : ℂ → ℝ} (hg : Continuous g)
    (hgs : HasCompactSupport g) (hg0 : ∀ s, 0 ≤ g s) (ψ : ℂ → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψs : HasCompactSupport ψ) :
    ∫ z, (∫ s, g s * Real.log ‖z - s‖) * Laplacian.laplacian ψ z =
      2 * Real.pi * ∫ s, g s * ψ s := by
  …

/-- Fubini on the circle: the circle average of the potential is the potential of the circle
averages of `log|· - s|`. -/
private lemma circleAverage_logPot {g : ℂ → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g)
    (c : ℂ) (R : ℝ) :
    Real.circleAverage (fun z ↦ ∫ s, g s * Real.log ‖z - s‖) c R =
      ∫ s, g s * Real.circleAverage (fun z ↦ Real.log ‖z - s‖) c R := by
  …

/-- Integration against the density measure `w⁺ dm` of a continuous `w`. -/
private theorem integral_densityMeasure_eq_max {w : ℂ → ℝ} (hw : Continuous w) (F : ℂ → ℝ) :
    ∫ s, F s ∂(densityMeasure w) = ∫ s, max (w s) 0 * F s := by
  …

/-- **Riesz–Jensen formula** (the "Green's identity" of p. 903) for a weight whose Laplacian has a
continuous density `w`:
`(1/2π) ∫_0^{2π} φ(c + R e^{iθ}) dθ - φ(c) = (1/2π) ∫_{D(c,R)} log(R/|c - ζ|) w(ζ) dm(ζ)`. -/
theorem circleAverage_sub_eq_integral_log {φ w : ℂ → ℝ}
    (hφ : IsSubharmonicWeight univ φ (densityMeasure w)) (hw : Continuous w) (c : ℂ) {R : ℝ}
    (hR : 0 < R) :
    Real.circleAverage φ c R - φ c =
      (2 * Real.pi)⁻¹ * ∫ ζ in ball c R, Real.log (R / dist c ζ) ∂(densityMeasure w) := by
  …

/-! ## Jensen's inequality and layer cakes

The first three lemmas are copied, with their proofs, from the companion project
`../MR1682065` (Ortega-Cerdà–Seip 1999, commit `3ac0194`, namespace `OCS` → `MMO`). -/

/-- At a zero `u` of an entire function `f` with `f c ≠ 0`, the divisor of `f` on a closed ball
containing `u` is `≥ 1`.
(Copied from `../MR1682065/OrtegaCerdaSeip/Necessity/Density.lean`, commit `3ac0194`,
namespace `OCS` → `MMO`.) -/
theorem one_le_divisor_of_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c u : ℂ} (hfc : f c ≠ 0)
    (hfu : f u = 0) {U : Set ℂ} (hU : AnalyticOnNhd ℂ f U) (hu : u ∈ U) :
    1 ≤ MeromorphicOn.divisor f U u := by
  …

/-- **Jensen's inequality for a finite set of zeros** (from Mathlib's
`AnalyticOnNhd.circleAverage_log_norm`; each zero has divisor `≥ 1`, all terms are `≥ 0`).
(Copied from `../MR1682065/OrtegaCerdaSeip/Necessity/Density.lean`, commit `3ac0194`,
namespace `OCS` → `MMO`.) -/
theorem sum_log_div_le_circleAverage {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ}
    (hfc : f c ≠ 0) {A : ℝ} (hA : 0 < A) (Z : Finset ℂ) (hZ : ∀ u ∈ Z, f u = 0 ∧ ‖c - u‖ ≤ A) :
    ∑ u ∈ Z, Real.log (A / ‖c - u‖) ≤
      Real.circleAverage (fun z ↦ Real.log ‖f z‖) c A - Real.log ‖f c‖ := by
  …

/-- The zeros of an entire function `f ≢ 0` in a closed disc form a finite set.
(Copied from `../MR1682065/OrtegaCerdaSeip/Sampling/Sufficiency.lean`, commit `3ac0194`,
namespace `OCS` → `MMO`.) -/
theorem finite_inter_closedBall_of_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ}
    (hfc : f c ≠ 0) {Λ₀ : Set ℂ} (h0 : ∀ w ∈ Λ₀, f w = 0) (z : ℂ) (R : ℝ) :
    (Λ₀ ∩ closedBall z R).Finite := by
  …

/-- **Jensen's inequality** for `|f| ≤ M e^{φ}`: for a finite set `Z` of zeros of `f` in
`D̄(c, R)`, `∑_{u ∈ Z} log(R/|c - u|) ≤ log M + circleAverage φ c R - log |f(c)|`. -/
theorem sum_log_le_of_norm_le_mul_exp {φ : ℂ → ℝ} (hφ : Continuous φ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {M : ℝ} (hM : ∀ z, ‖f z‖ ≤ M * Real.exp (φ z)) {c : ℂ}
    (hfc : f c ≠ 0) {R : ℝ} (hR : 0 < R) (Z : Finset ℂ) (hZ : ∀ u ∈ Z, f u = 0 ∧ dist c u ≤ R) :
    ∑ u ∈ Z, Real.log (R / dist c u) ≤
      Real.log M + Real.circleAverage φ c R - Real.log ‖f c‖ := by
  …

/-- **Layer cake for a finite set**: if `Z ⊆ D̄(c, R) ∖ {c}`, then
`∑_{u ∈ Z} log(R/|c - u|) = ∫_0^R #(Z ∩ D̄(c, t)) dt/t`. -/
theorem sum_log_eq_integral_card {c : ℂ} {R : ℝ} (Z : Finset ℂ)
    (hZ : ∀ u ∈ Z, u ≠ c ∧ dist c u ≤ R) :
    ∑ u ∈ Z, Real.log (R / dist c u) =
      ∫ t in (0 : ℝ)..R, ((Z.filter fun u ↦ dist c u ≤ t).card : ℝ) / t := by
  …

/-- `∫_{(d,R]} dt/t = log(R/d)` for `0 < d ≤ R` (in `ℝ≥0∞`). -/
private lemma lintegral_Ioc_inv {d R : ℝ} (hd : 0 < d) (hdR : d ≤ R) :
    ∫⁻ t in Ioc d R, (ENNReal.ofReal t)⁻¹ = ENNReal.ofReal (Real.log (R / d)) := by
  …

/-- `∫_{(0,R]} 1[d ≤ t] dt/t = log(R/d)` for `0 < d ≤ R` (in `ℝ≥0∞`). -/
private lemma lintegral_Ioc_ite_inv {d R : ℝ} (hd : 0 < d) (hdR : d ≤ R) :
    ∫⁻ t in Ioc 0 R, (if d ≤ t then (ENNReal.ofReal t)⁻¹ else 0) =
      ENNReal.ofReal (Real.log (R / d)) := by
  …

/-- **Layer cake for a measure without atoms at `c`**:
`∫_{D̄(c,R)} log(R/|c - ζ|) dμ(ζ) = ∫_0^R μ(D̄(c, t)) dt/t` (in `ℝ≥0∞`). -/
theorem lintegral_log_eq_lintegral_measure {μ : Measure ℂ} [SFinite μ] {c : ℂ}
    (hc : μ {c} = 0) (R : ℝ) :
    ∫⁻ ζ in closedBall c R, ENNReal.ofReal (Real.log (R / dist c ζ)) ∂μ =
      ∫⁻ t in Ioc 0 R, μ (closedBall c t) / ENNReal.ofReal t := by
  …

/-! ## Uniqueness and sufficiency -/

/-- A function in `F^∞_φ` satisfies `|f| ≤ ‖f‖ e^φ`. -/
private theorem norm_le_fockNorm_top_mul_exp {φ : ℂ → ℝ} {μ : Measure ℂ} {f : ℂ → ℂ}
    (hf : MemFock φ μ ∞ f) (z : ℂ) :
    ‖f z‖ ≤ (fockNorm φ μ ∞ f).toReal * Real.exp (φ z) := by
  …

/-- Finiteness of `∫_{D̄(c,R)} log(R/|c - ζ|) dμ` (Lemma 5(a)). -/
private theorem lintegral_log_closedBall_lt_top {μ : Measure ℂ} {Cd : ℝ≥0}
    (hdm : IsDoublingMeasure μ Cd) (c : ℂ) {R : ℝ} (hR : 0 < R) :
    ∫⁻ ζ in closedBall c R, ENNReal.ofReal (Real.log (R / dist c ζ)) ∂μ < ∞ := by
  …

/-- The Riesz–Jensen integral as the layer-cake integral, for a measure without mass on
`{c}` and on the circle `∂D(c, R)`. -/
private theorem integral_ball_log_eq_toReal {μ : Measure ℂ} [SFinite μ] {c : ℂ} {R : ℝ}
    (hc : μ {c} = 0) (hs : μ (sphere c R) = 0) :
    ∫ ζ in ball c R, Real.log (R / dist c ζ) ∂μ =
      (∫⁻ t in Ioc 0 R, μ (closedBall c t) / ENNReal.ofReal t).toReal := by
  …

/-- Lower bound for the Jensen sum over the zeros `Z` of `f` in `D̄(c, R)`, from a lower bound
`a` for the density of `Λ` beyond `t₀`. -/
private theorem ofReal_mul_lintegral_le_sum_log {μ : Measure ℂ} {c : ℂ} {Λ : Set ℂ}
    {a t₀ R : ℝ} (ht₀pos : 0 < t₀) (Z : Finset ℂ)
    (hZmem : ∀ u, u ∈ Z ↔ u ∈ Λ ∧ u ∈ closedBall c R)
    (hZc : ∀ u ∈ Z, u ≠ c ∧ dist c u ≤ R)
    (hdens : ∀ t, t₀ ≤ t →
      ENNReal.ofReal a * μ (closedBall c t) ≤ ((Λ ∩ closedBall c t).encard : ℝ≥0∞)) :
    ENNReal.ofReal a * ∫⁻ t in Ioc t₀ R, μ (closedBall c t) / ENNReal.ofReal t ≤
      ENNReal.ofReal (∑ u ∈ Z, Real.log (R / dist c u)) := by
  …

/-- The zeros of `f` in `D̄(c, R)` form a finite set `Z`, not containing `c`, when `f(c) ≠ 0`
and `f` vanishes on `Λ`. -/
private theorem exists_zero_finset {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ}
    (hfc : f c ≠ 0) {Λ : Set ℂ} (hfΛ : ∀ a ∈ Λ, f a = 0) (R : ℝ) :
    ∃ Z : Finset ℂ, (∀ u, u ∈ Z ↔ u ∈ Λ ∧ u ∈ closedBall c R) ∧
      ∀ u ∈ Z, u ≠ c ∧ dist c u ≤ R := by
  …

/-- **Uniqueness** (paper, p. 903): if the Laplacian of `φ` has a continuous density and
`D⁻_{Δφ}(Λ) > 1/2π`, then every `f ∈ F^∞_φ` vanishing on `Λ` is `0`. -/
theorem eq_zero_of_lowerDensity_gt {φ w : ℂ → ℝ} (hφ : IsDoublingWeight φ (densityMeasure w))
    (hw : Continuous w) {Λ : Set ℂ}
    (hΛ : criticalDensity < lowerDensity (densityMeasure w) Λ) {f : ℂ → ℂ}
    (hf : MemFock φ (densityMeasure w) ∞ f) (hfΛ : ∀ a ∈ Λ, f a = 0) : f = 0 := by
  …

/-- **Sufficiency for sampling, regular weights** (paper, §5, p. 903): a `ρ`-separated `Λ` with
`D⁻_{Δφ}(Λ) > 1/2π` is in `Samp F^p_φ` for every `p ∈ [1, ∞]`. -/
theorem sampling_of_lowerDensity_gt_regular {Cd : ℝ≥0} {K : ℝ} {φ w : ℂ → ℝ}
    (hφ : IsRegularWeight φ w Cd K) {Λ : Set ℂ} (hsep : IsRhoSeparated (densityMeasure w) Λ)
    (hΛ : criticalDensity < lowerDensity (densityMeasure w) Λ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsSampling φ (densityMeasure w) p Λ := by
  …

/-- **Sufficiency for sampling** (paper, §5, p. 903), doubling weights: a `ρ`-separated `Λ` with
`D⁻_{Δφ}(Λ) > 1/2π` is in `Samp F^p_φ` for every `p ∈ [1, ∞]`. -/
theorem sampling_of_lowerDensity_gt {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) (hΛ : criticalDensity < lowerDensity μ Λ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : IsSampling φ μ p Λ := by
  …

end MMO
```

---

## 6. Implementation notes

- **Imports.** `Inclusions.lean` only: it imports (transitively) `Regularization.lean`/`Transfer.lean` (M08),
  `WeakLimits.lean` (M12) and `SampInt.lean`/`NoSampInt.lean` (M13).
- **`Real.circleAverage`** is `(2π)⁻¹ ∫_0^{2π} f(circleMap c R θ) dθ` (`Real.circleAverage_def`); for continuous `f` it is
  `CircleIntegrable` (`ContinuousOn.circleIntegrable'`).
- **Copied lemmas (§4.0).** `one_le_divisor_of_eq_zero`, `sum_log_div_le_circleAverage` (from
  `../MR1682065/OrtegaCerdaSeip/Necessity/Density.lean`) and `finite_inter_closedBall_of_eq_zero` (from
  `../MR1682065/OrtegaCerdaSeip/Sampling/Sufficiency.lean`), commit `3ac0194`: statements and proofs copied verbatim
  (same toolchain and Mathlib; the `open`s of the OCS files are those of `SamplingSufficiency.lean`), namespace
  `OCS → MMO`, with the provenance line "copied from `../MR1682065/…`, commit `3ac0194`, namespace `OCS` → `MMO`".
- **Weyl's lemma** is used in the continuous form `OC.harmonicOnNhd_of_weakHarmonic` (M01 §4), on the open ball
  `ball c (2R)`; `IsSubharmonicWeight` here is the `MMO` structure, identical to `OC`'s (`isSubharmonicWeight_iff_oc`).
- **Fubini in §4.1 steps 3 and 6.** Both integrands are of the form `log‖x − s‖ · (bounded, compactly supported)`;
  joint integrability on compact sets of `log‖x − s‖` follows from its local integrability and translation invariance
  (or polar coordinates).
- **`ℝ≥0∞` ↔ `ℝ` in §4.4.** Do the density step in `ℝ≥0∞` and convert the counts with `Set.Finite.encard_eq_coe_toFinset_card`;
  `m(t) = (μ (ball c t)).toReal` with `IsDoublingMeasure.measure_ball_lt_top`.

### 6.1 Implementation notes (formal proof, branch `impl/im-sampsuff`)

All declarations of `SamplingSufficiency.lean` are proved; no frozen statement changed. The only `sorryAx` is in
`sampling_of_lowerDensity_gt_regular` and `sampling_of_lowerDensity_gt`, and it comes from M13 `lemma29` and M14
`theorem36c` (sorry in the base of this branch, being proved in parallel). The other five theorems
(`circleAverage_sub_eq_integral_log`, `sum_log_le_of_norm_le_mul_exp`, `sum_log_eq_integral_card`,
`lintegral_log_eq_lintegral_measure`, `eq_zero_of_lowerDensity_gt`) depend only on `propext`, `Classical.choice`,
`Quot.sound`. The frozen statements have no unused hypotheses.

**Auxiliary lemmas** (all `private`, in `SamplingSufficiency.lean`):
`integrable_mul_log_norm_sub` (`s ↦ g(s) log‖z − s‖` is integrable for continuous compactly supported `g`),
`continuous_integral_mul_log_norm_sub` (continuity of `z ↦ ∫ g(s) log‖z − s‖ ds`, written as the convolution `g ⋆[lsmul ℝ ℝ] log‖·‖`,
`HasCompactSupport.continuous_convolution_left`), `integral_logPot_mul_laplacian` (`ΔV = 2π g` weakly),
`circleAverage_logPot` (Fubini on `[0, 2π] × ℂ`), `lintegral_Ioc_inv` (`∫⁻_{(d,R]} dt/t = log(R/d)`),
`lintegral_Ioc_ite_inv` (`∫⁻_{(0,R]} 1[d ≤ t] dt/t = log(R/d)`).

**Upstream names actually used, in addition to §7.** M01 (vendored `OC`): `OC.integral_logPotential_mul_laplacian`
(`Δ ∫ log|z − ζ| dν(ζ) = 2πν` for a finite compactly supported `ν`; it replaces the Fubini argument of §4.1 step 3,
applied to `ν = g dm`), `OC.integrableOn_log_norm_sub_uniform` (uniform bound for the Fubini of step 6),
`OC.continuous_laplacian`, `OC.hasCompactSupport_laplacian`, `OC.locallyIntegrable_log_norm_sub`. M02:
`IsDoublingMeasure.{measure_closedBall_eq, measure_closedBall_lt_top, measure_ball_lt_top}`. M03: `lemma5a`
(finiteness of `∫_{D̄(c,R)} log(R/|c − ζ|) dμ`, §4.4). Not used: `OC.integral_log_norm_sub_mul_laplacian` (only
through `integral_logPotential_mul_laplacian`), `isSubharmonicWeight_iff_oc` (`OC.harmonicOnNhd_of_weakHarmonic`
takes plain hypotheses), `Set.Finite.encard_eq_coe_toFinset_card`. Mathlib: `AnalyticOnNhd.preimage_zero_mem_codiscreteWithin`,
`Filter.codiscreteWithin_mono`, `MeromorphicOn.circleIntegrable_log_norm`, `CircleIntegrable.congr_codiscreteWithin`,
`Real.circleAverage_fun_add`, `Real.circleAverage_fun_smul`, `Real.continuous_posLog`, `Real.posLog_eq_zero_iff`,
`Real.posLog_eq_log`, `ContDiffBump.{one_of_mem_closedBall, hasCompactSupport, continuous, nonneg}`,
`integral_withDensity_eq_integral_toReal_smul`, `isFiniteMeasure_withDensity_ofReal`, `integrable_prod_iff`,
`Measure.count_apply`, `Measure.count_apply_finset`, `lintegral_finset`, `closedBall_sdiff_ball`.

**Deviations from §4.**
- §4.1: the cut-off density is `g = χ · max(w, 0)` with `χ : ContDiffBump c` of radii `2R < 3R` (as planned), and
  `V = (2π)⁻¹ ∫ g(s) log‖z − s‖ ds`. Steps 2–3 use `OC.integral_logPotential_mul_laplacian` with
  `ν = volume.withDensity (ofReal ∘ g)` (finite, carried by `tsupport g`) instead of redoing Fubini. In step 6 the bracket
  is identified directly: for `s ≠ c`, `log R + log⁺(R⁻¹‖c − s‖) − log‖c − s‖ = 1_{D(c,R)}(s) log(R/‖c − s‖)`; the
  integral over `ball c R` against `μ` is turned into a Lebesgue integral with `integral_indicator` and
  `integral_withDensity_eq_integral_toReal_smul` (`(ofReal w).toReal = max w 0`).
- §4.2: `log‖f‖` is replaced on the circle by `min(log‖f‖, log M + φ)`, equal to it off the zeros of `f`
  (codiscrete within the sphere: `AnalyticOnNhd.preimage_zero_mem_codiscreteWithin` on `univ` and
  `Filter.codiscreteWithin_mono`); circle integrability of the `min` from `MeromorphicOn.circleIntegrable_log_norm`
  via `CircleIntegrable.congr_codiscreteWithin`.
- §4.4: the argument is done for **one** radius `R := t₀ e^{K+1}`, `K := max(0, ((2π)⁻¹ I(t₀) + B)/((a − (2π)⁻¹) m(t₀)))`,
  with `I(t) := ∫⁻_{(0,t]} μ(D̄(c,s)) ds/s`. The lower bound for the sum over the zeros is obtained in `ℝ≥0∞` by applying
  the measure layer cake `lintegral_log_eq_lintegral_measure` to the counting measure `ν = count.restrict Z_R` (no atom
  at `c`; `ν(D̄(c,t)) = #(Λ ∩ D̄(c,t))` for `t ≤ R`), which avoids all interval-integrability bookkeeping:
  `ofReal a · ∫⁻_{(t₀,R]} μ(D̄(c,t)) dt/t ≤ ofReal(Σ_{u∈Z_R} log(R/|c − u|))`. Consequently
  `sum_log_eq_integral_card` is proved but **not used** downstream. Finiteness of `I(R)` (needed to pass to `ℝ`) comes
  from Lemma 5(a) (`lemma5a`, with radius `2R`: `log(R/d) ≤ log(4R/d)`) instead of the boundedness of `w`; the
  hypothesis `Continuous w` is used only through §4.1. `∫_{D(c,R)} = ∫_{D̄(c,R)}` because `μ(sphere) = 0`
  (`IsDoublingMeasure.measure_sphere`, `closedBall_sdiff_ball`).
- §4.5–4.6: as planned; `isSampling_iff_of_comparable` (approved form) takes the measurability of both weights, obtained
  from their continuity.

No new [NOTEBOOK] items: the proof confirms §1.1 items 1–4 (in particular, item 3: only `μ(D(c,t₀)) > 0` and the
finiteness of `∫_{D(c,t₀)} log(t₀/|c − ζ|) dμ` are used, the latter from Lemma 5(a)).

---

## 7. Interface: needed from other modules

Resolved: every name below exists in the scaffold with the statement used here (the three OCS copies of §4.0 are M15's
own declarations, added to `SamplingSufficiency.lean`). No upstream object is used in an M15 *statement* beyond M00/`Basic.lean`.
- **M01** (vendored `OC`, `Potential/Weyl.lean`, `Potential/Fundamental.lean`): uses
  `OC.harmonicOnNhd_of_weakHarmonic hΩ hcont h` (§4.1 step 4), `OC.integral_log_norm_sub_mul_laplacian hχ hc ζ`
  (step 3), `OC.locallyIntegrable_log_norm_sub` (step 2).
- **M02** (`Doubling/Basic.lean`): uses `IsDoublingWeight.exists_isDoublingMeasure`,
  `IsDoublingMeasure.{massRadius_pos, measure_ball_pos, measure_singleton, measure_sphere, sigmaFinite}` (§4.4).
- **M08** (`Regularization.lean`, `Transfer.lean`): uses `exists_isRegularWeight_comparable hφ` (including its density
  conjunct), `isRhoSeparated_iff_of_comparable hρ hC Λ` (`.1`), `isSampling_iff_of_comparable hC hφψ hρ p Λ` (`.2`)
  (§4.6).
- **M12** (`WeakLimits.lean`): uses `IsWeakLimit φ w Λ φ* w* Λ*`, `IsWeakLimit.isRegularWeight hφ hL` (fields
  `doublingWeight`, `continuous`), `lemma26b hφ hsep hL hΛ` (separation, weak limit, density, in this order) (§4.5).
- **M13** (`SampInt.lean`): uses `IsUniquenessSet` and `lemma29 hφ h` (no separation hypothesis; `h` is uniqueness of
  every weak limit for `F^∞`) (§4.5).
- **M14** (`Inclusions.lean`): uses `theorem36c hφ.doublingWeight hε hsep h hp` (§4.5).
- **Mathlib**: the names listed in the header.

M19 (Theorem A, sufficiency) uses `sampling_of_lowerDensity_gt` (doubling weights).
