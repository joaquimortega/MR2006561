# M08 — Regularisation of the weight (Theorem 14, Remark 5) and transfer between comparable weights

**Lean files:** `MarcoMassanedaOrtega/Regularization.lean` (Theorem 14, Remark 5, the smoothing
construction), `MarcoMassanedaOrtega/Transfer.lean` (comparable weights; densities with respect to a
general radius function).

**Paper:** §2.2, pp. 876–879: Theorem 14, Remark 5, the proof of Theorem 14 (pp. 877–879). Lemma 15
(p. 876) belongs to M06 and is **not** used here.

**Statements covered.** `theorem14` (main statement, exact copy of `comparator/statements.lean`,
including `ψ ∈ C^∞`), `theorem14_regular` (uniform regular-class form), `remark5`; the smoothness of
`ψ` (`densityLogPot`, `contDiff_densityLogPot`, `integral_densityLogPot_mul_laplacian`,
`contDiff_of_isSubharmonicWeight`, `contDiff_add_smoothingPot`, `smoothedDens_nonneg`); the transfer lemmas
`IsComparableWeight.{fockNorm_le, exists_fockNorm_le, memFock_iff, seqNorm_le, isSampling_iff,
isInterpolating_iff}`, `isRhoSeparated_iff_of_massRadius_le`,
`isFiniteUnionRhoSeparated_iff_of_massRadius_le`; the density lemmas `densityWith_eq_of_comparable`
(bounded rescaling of `ρ`), `densityWith_eq_of_sandwich`, `density_eq_of_sandwich`, `density_smul`
(`D^±_{cμ} = c⁻¹ D^±_μ`); the corollaries in the forms used by M14–M19 (§4.10):
`exists_isRegularWeight_comparable`, `exists_regularWeight_transfer`, `isSampling_iff_of_comparable`,
`isInterpolating_iff_of_comparable`, `isRhoSeparated_iff_of_comparable`, `upperDensity_smul`,
`lowerDensity_smul`, `isRhoSeparated_smul_iff`. (The scaling lemmas `IsRegularWeight.const_mul` and
`densityMeasure_const_mul`, used together with these by M17–M19, are M11's, `Translations.lean`.)

**Depends on** (resolved; every name checked against the scaffold statement).
- **M02** (`Doubling/Basic.lean`): uses `massRadius_nonneg` (§4.1, §4.2, §4.10),
  `massRadius_antitone_measure` (§4.1), `IsDoublingWeight.isDoublingMeasure` (§4.9, §4.10),
  `IsDoublingMeasure.smul` (§4.1), `IsDoublingMeasure.massRadius_pos` (§4.2, §4.3),
  `IsDoublingMeasure.{lipschitzWith_massRadius, continuous_massRadius, sigmaFinite,
  isLocallyFiniteMeasure}` (§4.3, §4.4: `μ_k ≤ μ` is locally finite and σ-finite),
  `IsDoublingMeasure.measure_ball_massRadius` (§4.4, §4.7),
  `IsDoublingMeasure.{measure_ball_lt_one_iff, one_le_measure_ball_iff}` (§4.6),
  `IsDoublingMeasure.{measure_singleton, measure_closedBall_lt_top}` (§4.7),
  `measure_rhoBall_bounds` (§4.4, §4.7), `corollary3` (§4.6, §4.9), `massRadius_comparison` (§4.5),
  `massRadius_smul_comparison` (§4.1, §4.2, §4.10).
- **M03** (`Integrals.lean`): uses `lemma5a` (§4.7), `IsRhoSeparatedWith`, `isRhoSeparated_iff` (§4.1).
- **M04** (`Corona.lean`, imported by `Transfer.lean`): uses `lemma11` (§4.2, only in
  `densityWith_eq_of_sandwich`, hence `remark5` and the density part of `theorem14`; `ε` explicit, no
  sign condition on `ε`).
- **Bridge** (`Bridge.lean`): uses `isSubharmonicWeight_iff_oc` (§4.7, to apply the `OC` lemmas to
  `IsSubharmonicWeight`).
- **Nothing from M05 (partition) or M06 (cell potentials, Lemma 15)** — see §1.1.
- **OC** (vendored, `OrtegaCerdaMultipliers/Potential/{Weyl,Local,Radial,Fundamental}.lean`, all proved):
  uses `OC.bumpKernel`, `OC.contDiff_bumpKernel`, `OC.bumpKernel_nonneg`, `OC.bumpKernel_eq_zero`,
  `OC.integral_bumpKernel`, `OC.bumpKernel_le`, `OC.le_bumpKernel`, `OC.hasCompactSupport_bumpKernel`,
  `OC.kernel_scale` (§4.3, §4.4); `OC.measurable_bumpKernel`,
  `OC.IsLocalPotData.lintegral_ofReal_bumpKernel_le_one` (§4.5; a plain lemma in the `IsLocalPotData`
  namespace: it takes no `IsLocalPotData` argument); `OC.smoothedDensity`, `OC.localPot` (the
  definitions, §2.1); `OC.bumpPot`, `OC.bumpPot_nonneg`, `OC.bumpPot_eq_zero`, `OC.exists_bumpPot_le`,
  `OC.IsLocalPotData` (its fields), `OC.IsLocalPotData.continuousOn_localPot`,
  `OC.IsLocalPotData.integral_localPot_mul_laplacian`, `OC.laplacian_eq_zero_of_notMem_tsupport`,
  `OC.IsSubharmonicWeight.integrable_mul` (§4.7); `OC.locallyIntegrable_log_norm_sub`,
  `OC.integral_logPotential_mul_laplacian`, `OC.harmonicOnNhd_of_weakHarmonic` (Weyl's lemma),
  `OC.continuous_laplacian`, `OC.hasCompactSupport_laplacian` (§4.8).
- **Mathlib**: `HasCompactSupport.contDiff_convolution_right` (no invariance of the measure needed: it is in the
  `WithParam` section of `Analysis/Calculus/ContDiff/Convolution.lean`),
  `HasCompactSupport.contDiff_convolution_left` (needs `[volume.IsAddLeftInvariant]`,
  `[volume.IsNegInvariant]`, both found by `inferInstance` on `ℂ`), `convolution_def`,
  `ContDiffBump.{one_of_mem_closedBall, contDiff, hasCompactSupport, nonneg}`, `HarmonicAt.analyticAt`
  (root namespace: use `HarmonicAt.analyticAt h`, not `h.analyticAt`), `AnalyticAt.contDiffAt`,
  `isFiniteMeasure_withDensity_ofReal`, `Continuous.integrable_of_hasCompactSupport`,
  `hasFDerivAt_convolution_right_with_param`, `hasFDerivAt_integral_of_dominated_of_fderiv_le`,
  `ContDiff.sum`, `ContDiffAt.congr_of_eventuallyEq`, `contDiff_iff_contDiffAt`,
  `Convex.norm_image_sub_le_of_norm_fderiv_le`, `lintegral_lintegral_swap`, `lintegral_sum_measure`,
  `integral_sum_measure`, `Measure.restrict_iUnion`, `withDensity_mono`, `withDensity_smul'`,
  `integral_withDensity_eq_integral_toReal_smul`, `eLpNorm_mono`, `eLpNorm_mono_measure`,
  `eLpNorm_smul_measure_of_ne_top`, `eLpNorm_const_smul_le`, `Real.sInf_nonneg`, `csInf_le_csInf`,
  `ENNReal.mul_iSup`, `ENNReal.mul_iInf_of_ne`, `ENNReal.limsup_const_mul_of_ne_top`,
  `ENNReal.liminf_const_mul_of_ne_zero_of_ne_top`, `limsup_le_limsup`, `Real.logb`, `Int.floor`.

**Used by.**
- **M19** (Theorems A and B for general weights): `exists_regularWeight_transfer` (regularise `φ`,
  then apply the regular-weight theorems), `upperDensity_smul`, `lowerDensity_smul`, `density_smul`,
  `isRhoSeparated_smul_iff`, `densityWith_eq_of_comparable`; also `theorem14_regular`,
  `IsComparableWeight.{isSampling_iff, isInterpolating_iff}`, `isRhoSeparated_iff_of_massRadius_le`,
  `remark5`.
- **M14, M15** (Theorems 35, 36, sampling sufficiency for general weights):
  `exists_isRegularWeight_comparable`, `isSampling_iff_of_comparable`,
  `isRhoSeparated_iff_of_comparable`, `theorem14_regular` (with `smoothingPot`, `smoothedDens`),
  `IsComparableWeight.isSampling_iff`, `isRhoSeparated_iff_of_massRadius_le`; `remark5` (M15);
  `upperDensity_smul`, `lowerDensity_smul` (M14).
- **M16, M17, M18** (the weights `(1 ± ε)φ`): `density_smul`, `upperDensity_smul`,
  `lowerDensity_smul` (M16 only), `isRhoSeparated_smul_iff` (M17, M18).
- **M20**: `theorem14_regular` (`Δφ̃ ≳ ρ⁻²`), `smoothedDens`, `contDiff_smoothedDens`,
  `smoothedDens_bounds`, `smoothedDens_deriv_bounds` (for Lemma 16), `IsComparableWeight`,
  `massRadius_comparison_of_comparable_measure`, `isDoublingWith_of_comparable_measure`.
- Any module that needs a regular weight from a general one.

---

## 1. The paper

**Theorem 14** (p. 876). "Let `φ` be subharmonic with `Δφ` doubling. There exist `ψ ∈ C^∞(ℂ)`
subharmonic and `C > 0` such that `|ψ − φ| ≤ C`, `Δψ` is a doubling measure and
`Δψ ≃ 1/ρ_ψ² ≃ 1/ρ_φ²`. Moreover `|∇(Δψ)| ≲ 1/ρ_φ³`."

**Remark 5** (p. 876). "It follows from the construction below and Lemma 9 that
`D⁺_{Δφ}(Λ) = D⁺_{Δψ}(Λ)` and `D⁻_{Δφ}(Λ) = D⁻_{Δψ}(Λ)` for any given sequence `Λ` in `ℂ`.
Since the spaces of functions and sequences considered do not change if `φ` is replaced by `ψ`, from
now on we will assume that `φ ∈ C^∞(ℂ)`, `Δφ ≃ 1/ρ²` and `|∇(Δφ)| ≲ 1/ρ³`."

**The paper's proof** (pp. 877–879), summarised.
1. Partition `ℂ` into quasi-squares `R_p` with `μ(R_p) = Mk` (Theorem 8, Remark 3); Lemma 15 gives
   `Mk` points `λ_j^{(p)} ∈ CR_p` such that `μ_p = μ|_{R_p}` and `ν_p = ∑_j δ_{λ_j^{(p)}}` have the same
   first `M` moments, and `Λ = {λ_j^{(p)}}` is `ρ`-separated.
2. `ν̃_p = ∑_j X(|z − λ_j|/(rρ(λ_j))) / ∫ X(…)` (normalised radial bumps); "`ν̃_p` and `μ_p` have the
   first `M` moments" by the mean value property; `ν̃ = ∑_p ν̃_p`,
   `ψ = φ + (2π)⁻¹ ∫ log|z − ζ| (ν̃ − Δφ)(ζ)`.
3. "By definition `Δψ = ν̃`"; "`ν̃(z)` is a sum of at most `q` terms of order `1/ρ²(λ_j)`", hence
   `Δψ ≃ ρ_φ⁻²`, `|∇Δψ| ≲ ρ_φ⁻³`, `ρ_φ ≃ ρ_ψ`.
4. `|ψ − φ| ≤ C`: split `2π(ψ − φ)(z)` into `p ∈ I_{p₀}` (near cells, `I₂`, bounded by Lemma 5(a))
   and `p ∉ I_{p₀}` (far cells, `I₁`, Taylor expansion and moment cancellation, estimate (8),
   Lemmas 4(a), 5(b)).
5. Doubling of `ν̃`: at large scales via `F(a,s) ⊆ … ⊆ G(a,s)` (Corollary 10) and Lemma 11; at small
   scales via Corollary 3.

### 1.1 Problems in the printed proof [NOTEBOOK]

The formal proof (§4) follows a different and simpler route (§3.1), so none of the items below is
needed for the formalisation; they are recorded for the corrected version of the paper.

- **[NOTEBOOK S] (route).** The discretisation (Lemma 15, moments, far field) can be avoided
  entirely: smooth `μ` itself at the scale `ρ`, `ν = ∫ k_{s(ζ)}(· − ζ) dμ(ζ)` with `k_s` a radial
  probability density in `D(0, s)` and `s(ζ) ≃ ρ(ζ)`. Since `k_s − δ₀` is radial with total mass
  `0`, its logarithmic potential `G_s` vanishes outside `D(0, s)` (Newton's theorem), so
  `ψ = φ + ∫ G_{s(ζ)}(· − ζ) dμ(ζ)` has `Δψ = ν` and `0 ≤ ψ − φ ≲ ∫_{D(z,ρ(z))} log(2ρ(z)/|z−ζ|) dμ`,
  bounded by Lemma 5(a). There is no far field and no moment condition. This is the construction of
  the companion paper [Or02, Lemma 6] (vendored as `OC.localPot`), with a variable radius.
- **[NOTEBOOK G] moments of `ν̃_p`** (p. 877, "Notice that `ν̃_p` and `μ_p` have the first `M`
  moments. Indeed, by the mean value property …"). The missing argument: if `k` is a radial
  probability density, then `∫ z^l k(z − λ) dm(z) = λ^l` for every `l ≥ 0`, because the average of
  the holomorphic polynomial `z^l` over every circle `|z − λ| = t` equals `λ^l`; integrate in `t`
  against the radial profile. Hence `∫ z^l dν̃_p = ∑_j (λ_j^{(p)})^l = ∫ z^l dν_p = ∫ z^l dμ_p` for
  `l < M`. Only holomorphic moments are needed: the Taylor expansion used in `I₁` is
  `log|z − ζ| = log|z − a_p| − Re ∑_{k ≥ 1} ((ζ − a_p)/(z − a_p))^k / k`, whose truncation is the real
  part of a holomorphic polynomial in `ζ`. Also: "have the first `M` moments" should read "have the
  same first `M` moments" and `∑_{i=1}^{Mk}` should read `∑_{j=1}^{Mk}` (SOURCE_DIFFERENCES B29).
- **[NOTEBOOK G] "`ν̃(z)` is a sum of at most `q` terms"** (p. 877). The paper justifies it "by
  construction of `{R_p}`" for the discs `D^r(λ_j)`, but the bumps are supported in the larger discs
  `D^{2r}(λ_j)` (`X(t) = 0` only for `|t| > 2`). The bound comes from the `ρ`-separation of `Λ`
  (Lemma 15(b)): if `z ∈ D^{2r}(λ)` then `ρ(λ) ≤ A ρ(z)` (Corollary 3) and `λ ∈ D^{2rA}(z)`, so
  `#{λ : z ∈ D^{2r}(λ)} ≤ #(Λ ∩ D^{2rA}(z)) ≤ q(C_μ, δ, r)` (counting for separated sequences,
  `countRho_le`). The lower bound `ν̃(z) ≳ ρ(z)⁻²` needs, in addition, that every `z` lies in the
  plateau `D^r(λ_j)` of some bump: `z ∈ R_p ⊆ CR_p ⊆ D^r(λ_j^{(p)})` (Theorem 8(c), and "for any `p`
  and `j ≤ Mk`" instead of "`i ≤ k`", B29).
- **[NOTEBOOK G] definition and continuity of `ψ`, `Δψ = ν̃`** (p. 877, "By definition
  `Δψ = ν̃`"). The integral `∫ log|z − ζ| (ν̃ − Δφ)(ζ)` is not absolutely convergent (`ν̃ − μ` has
  infinite total variation and `log|z − ζ|` grows). It must be read as the series
  `(2π)⁻¹ ∑_p ∫ log|z − ζ| d(ν̃_p − μ_p)(ζ)`. Each term is continuous (the logarithmic potential of the
  finite measure `μ_p` is continuous by the uniform log-integrability of Lemma 5(a)) and has
  Laplacian `ν̃_p − μ_p` (Fubini and `∫ log|z − ζ| Δχ(z) dm(z) = 2πχ(ζ)`). The far-field estimate
  `I₁` is uniform for `z` in a compact set, so the series converges locally uniformly; this gives
  the continuity of `ψ` and allows exchanging `∑_p` with `∫ · Δχ`, hence `Δψ = ν̃`.
- **[NOTEBOOK G] the remainder in `I₁` and Lemma 5(b) with `d_φ^{δM}`** (p. 878). The Taylor
  expansion is in `ζ` around the centre `a_p` of `R_p`, so the remainder is
  `O((|ζ − a_p|/|z − a_p|)^M) = O((ρ(a_p)/|z − a_p|)^M)`, not `(ρ(z)/|z − ζ|)^M` as printed. To
  integrate it one either uses the decay measured from the variable of integration,
  `(ρ(ζ)/|z − ζ|)^M ≲ (1 + |z − ζ|/ρ(ζ))^{−M}` and Lemma 5(b) in the form `lemma5b'` (M03), or
  converts with Lemma 2, `ρ(a_p) ≲ ρ(z)^δ |z − a_p|^{1−δ}`, which gives
  `(ρ(z)/|z − a_p|)^{δM}` — presumably the origin of the printed `d_φ^{−δM}`. Either way `M` must be
  large in terms of `δ` and the exponent `m₀` of Lemma 5(b). Also `p_M` should be the `(M−1)`-th
  Taylor polynomial (only the moments of order `< M` agree, B31).
- **[NOTEBOOK G] estimate (8) and the index set `I_{p₀}`** (p. 878). In (8), "`z ∈ I_{p₀}`" should be
  "`z ∈ R_{p₀}`" (B30). The inequality `|ζ − a_p| ≤ 3rρ(a_p) ≤ (3/10)|a_p − a_{p₀}|` needs
  `|a_p − a_{p₀}| ≥ 10rρ(a_p)`, which does not follow from `d_φ(a_p, a_{p₀}) > 10r` (the path
  distance is comparable to `|·|/ρ(a_{p₀})` only at bounded scale, Lemma 4). Define instead
  `I_{p₀} = {p : |a_p − a_{p₀}| < 10r max(ρ(a_p), ρ(a_{p₀}))}`. For `p ∉ I_{p₀}`, `ζ ∈ supp ν̃_p ∪ R_p`
  and `z ∈ R_{p₀}`, then `0.4|a_p − a_{p₀}| ≤ |z − ζ| ≤ 1.6|a_p − a_{p₀}|`, which gives (8) because
  `ν̃_p(ℂ) = μ_p(ℂ)`. For `p ∈ I_{p₀}`, Lemma 2 gives `ρ(a_p) ≃ ρ(a_{p₀})`, so the supports lie in
  `D^γ(z)` with `γ = γ(r, C_μ)` and `#I_{p₀}` is bounded.
- **[NOTEBOOK G] the near term `I₂`** (p. 878). Subtracting the constant `log(2γρ(z))` uses the
  `0`-th moment (`ν̃_p(ℂ) = μ_p(ℂ)`); then Lemma 5(a) is applied to `μ` and to `ν̃`. For `ν̃` either its
  doubling (proved later in the same proof) or simply its bounded density `≲ ρ(z)⁻²` on `D^γ(z)`.
- **[NOTEBOOK G] doubling of `ν̃`** (pp. 878–879). (i) `ν̃(R_p) ≃ ∫_{R_p} dσ/ρ²` should read
  `∫_{R_p} dσ` (B32). (ii) The comparison `ν̃(G(a,s)) ≃ μ(G(a,s))` is not literally true, because the
  bumps of the points of `R_p` spill over into neighbouring cells; the correct statement uses the
  enlarged cells `E_p = R_p ∪ supp ν̃_p ⊆ D(a_p, C'ρ(a_p))` and the exact mass identity
  `ν̃_p(ℂ) = μ(R_p)`: `ν̃(D^s(a)) ≤ ∑_{p : E_p ∩ D^s(a) ≠ ∅} μ(R_p) ≤ μ(D^{s+ε(s)}(a))` and
  `ν̃(D^s(a)) ≥ ∑_{p : E_p ⊆ D^s(a)} μ(R_p) ≥ μ(D^{s−ε(s)}(a))`, where the inclusions are Corollary 10
  for the family `{E_p}` (same proof). This gives the large-scale doubling with constant `C_μ²`
  (and even `≤ C_μ(1 + o(1))`). (iii) At small scales (`s ≤ s₀`), Corollary 3 gives `ρ ≃ ρ(a)` on
  `D^{s₀}(a)` with constants depending on `s₀`; this is uniform because `s₀` depends only on `C_μ`
  (through the rate in Lemma 9 / Lemma 11). (iv) The two regimes must be glued: for a disc
  `D(a, t)` use the large-scale bound if `2t ≥ s₀ρ(a)` and the small-scale bound otherwise.
- **[NOTEBOOK G] Remark 5** (p. 876, "It follows from the construction below and Lemma 9"). Two more
  ingredients are needed. (a) Lemma 11 (not only Lemma 9): the sandwich
  `μ(D^{s−ε(s)}(a)) ≤ ν̃(D^s(a)) ≤ μ(D^{s+ε(s)}(a))` of the previous item and Lemma 11 give
  `ν̃(D^s_φ(a)) = (1 + o(1)) μ(D^s_φ(a))` uniformly in `a`. (b) The density `D^±_{Δψ}` is computed
  with the discs `D^s_ψ(a) = D(a, sρ_ψ(a))`, not `D^s_φ(a)`, and `ρ_ψ ≠ ρ_φ`; one needs that a bounded
  rescaling `ρ ↦ c(a)ρ`, `c ∈ [C⁻¹, C]`, does not change `limsup_s sup_a` and `liminf_s inf_a` of the
  density quotient (`densityWith_eq_of_comparable`, §4.2).
- **[NOTEBOOK D, resolved] `ψ ∈ C^∞`** (p. 876, Theorem 14; "By definition `Δψ = ν̃`", p. 877). The
  former design deviation (omitting `ψ ∈ C^∞`) is withdrawn. The paper shows that `Δψ` has a `C^∞`
  density and leaves `ψ ∈ C^∞` implicit; this is standard elliptic regularity (not a gap):
  locally `ψ = u + h` with `u = (2π)⁻¹ log|·| ⋆ (χ_R w)` smooth (convolution of a smooth compactly
  supported function with a locally integrable one) and `h = ψ − u` continuous and weakly harmonic,
  hence harmonic (Weyl's lemma) and smooth. Formalised (`contDiff_of_isSubharmonicWeight`, §4.8), so
  `theorem14` includes `ψ ∈ C^∞` as printed.
- **[NOTEBOOK T]** Lemma 9 as printed has `ε(s) = cr/s^{γ²}`; the proof gives `ε(s) = c r s^{1−γ²}`
  (SOURCE_DIFFERENCES B3; this is M04's, recorded here because Remark 5 relies on it). Only
  `ε(s)/s → 0` matters.

## 2. Design decisions

### 2.1 The construction (simplification, see §1.1)
- `smoothingRadius μ ζ = 2^{⌊log₂ ρ(ζ)⌋ − 1} ∈ (ρ(ζ)/4, ρ(ζ)/2]`. The value is **dyadic** so that
  on every bounded set only finitely many radii occur. Then `ν = ∑_{k ∈ ℤ} k_{2^{k−1}} ⋆ μ|_{A_k}`,
  `A_k = {2^k ≤ ρ < 2^{k+1}}`, is locally a finite sum of convolutions of a locally finite measure
  with a smooth compactly supported kernel. Mathlib's `HasCompactSupport.contDiff_convolution_right`
  does not need an invariant measure, so `w ∈ C^∞` is free.
- `smoothedDens μ = (OC.smoothedDensity μ s ·).toReal` and `smoothingPot μ = OC.localPot μ s` reuse
  the vendored definitions. The vendored API (`OC.IsLocalPotData`) assumes a **bounded** radius
  function; we apply it to each piece `μ|_{A_k}` with the constant radius `2^{k−1}` and sum (locally
  finite sum), see §4.6.
- `ψ = φ + smoothingPot μ` and `w = smoothedDens μ` are **explicit** in `theorem14_regular`
  (not existential), so that downstream modules can refer to them.
- **Smoothness of `ψ`** is a general fact, proved once: a continuous weight whose Laplacian is
  `w dm` with `w ≥ 0` smooth is smooth (`contDiff_of_isSubharmonicWeight`; local logarithmic
  potential `densityLogPot` plus Weyl's lemma, §4.8). It is applied to `ψ = φ + V`
  (`contDiff_add_smoothingPot`).

### 2.2 Transfer
- `IsComparableWeight φ μ ψ ν C` packages `1 ≤ C`, `|φ − ψ| ≤ C`, `ρ_ν ≤ Cρ_μ`, `ρ_μ ≤ Cρ_ν`. It is
  symmetric. No doubling hypothesis is needed for the transfer of norms, `Int`, `Samp`.
- Separation only depends on `ρ` up to constants, so it is stated with the two `massRadius`
  inequalities only (no sign condition on `C` is needed: for `C ≤ 0` both radii vanish identically).
- **Densities.** `densityQuotWith μ ρ Λ r z` allows an arbitrary radius function `ρ`;
  `densityQuot μ = densityQuotWith μ (massRadius μ)` definitionally. Two independent facts:
  (a) bounded rescaling of `ρ` changes nothing (`densityWith_eq_of_comparable`; purely about
  `limsup` over windows `[r/C, rC]`, no measure theory, no corona lemma); (b) replacing `μ` by an
  asymptotically equal `ν` in the denominator changes nothing (`densityWith_eq_of_sandwich`;
  Lemma 11). The hypothesis of (b) is exactly what the construction gives:
  `μ(D^{s−ε(s)}_μ(z)) ≤ ν(D^s_μ(z)) ≤ μ(D^{s+ε(s)}_μ(z))` for all `z` and `s > 0`, with
  `ε(s)/s → 0` (no positivity of `ε` is required).
- `density_smul`: `D^±_{cμ}(Λ) = c⁻¹D^±_μ(Λ)` follows from (a) alone, since `ρ_{cμ} ≃ ρ_μ`
  (`massRadius_smul_comparison`); Lemma 11 is not needed.
- The generic facts `massRadius_nonneg` and `massRadius_antitone_measure` are M02's
  (`Doubling/Basic.lean`); `massRadius_comparison_of_comparable_measure` and
  `isDoublingWith_of_comparable_measure` (which need doubling, resp. are only used here and in M20)
  are in `Transfer.lean`.
- **Downstream forms.** M14–M19 use the transfer facts in specific forms (`*_of_comparable`
  with `C⁻¹ρ₁ ≤ ρ₂ ≤ Cρ₁`, separate `upperDensity_smul`/`lowerDensity_smul`, existential
  regularisations); they are one-line corollaries (§4.10), so that no consumer writes its own
  version.

## 3. Constants and conventions

Throughout `μ` is a doubling measure with constant `Cd` (`IsDoublingMeasure μ Cd`), `ρ = massRadius μ`,
`s = smoothingRadius μ`, `w = smoothedDens μ`, `ν = densityMeasure w`, `V = smoothingPot μ`,
`k_t = OC.bumpKernel t`, `G_t = OC.bumpPot t`. From the core API:
- `(γ, A₄)` from `measure_rhoBall_bounds Cd`: `A₄⁻¹ min(r^γ, r^{1/γ}) ≤ μ(D^r(z)) ≤ A₄ max(r^γ, r^{1/γ})`;
- `(A₃, γ₃)` from `corollary3 Cd`: for `r ≥ 1`, `ζ ∈ D̄(z, rρ(z))`:
  `A₃⁻¹ r^{−γ₃} ≤ ρ(z)/ρ(ζ) ≤ A₃ r^{γ₃}`;
- `(A, δ, η)` from `massRadius_comparison Cd`: `ρ(ζ) ≤ Aρ(z)(1 + |z−ζ|/ρ(z))^{1−δ}`;
- `C₅` from `lemma5a Cd`: `∫_{D(z,R)} log(2R/|z−ζ|) dμ ≤ C₅ μ(D(z,R))`;
- `C₀` from `OC.exists_bumpPot_le`: `G_t(x) ≤ (4π)⁻¹(log(t²/|x|²) + C₀)` for `0 < |x| < t`;
- `M₁ = sup ‖Dk₁‖`, `M₂ = sup ‖D²k₁‖` (finite: `k₁` is smooth with compact support).
All constants below depend only on `Cd` unless stated otherwise.

## 4. Detailed proofs

### 4.1 Transfer of spaces, sampling and interpolation (`Transfer.lean`)

`massRadius_nonneg` (`ρ ≥ 0` for every measure) and `massRadius_antitone_measure` are M02's
(`Doubling/Basic.lean`, proofs in `M02_Doubling.md`).

**`IsComparableWeight.symm`.** Swap the two radius fields; `|ψ − φ| = |φ − ψ|`.

**`fockNorm_le`** (`1 ≤ p`). Pointwise `e^{−ψ(z)} ≤ e^C e^{−φ(z)}` (from `ψ ≥ φ − C`).
- `p = ∞`: `⨆_z ofReal(|f|e^{−ψ}) ≤ ofReal(e^C) ⨆_z ofReal(|f|e^{−φ})` (`ENNReal.mul_iSup`), and
  `e^C ≤ e^C C²` as `C ≥ 1`.
- `p < ∞`: (i) **`σ_ν ≤ C² σ_μ`**: the densities satisfy `(ρ_ν(z)²)⁻¹ ≤ C²(ρ_μ(z)²)⁻¹` for every `z`.
  Indeed if `ρ_ν(z) = 0` the left side is `0` (`0⁻¹ = 0`); if `ρ_ν(z) > 0` then `ρ_μ(z) > 0` (else
  `ρ_ν(z) ≤ Cρ_μ(z) = 0`), and `ρ_μ ≤ Cρ_ν` gives `ρ_μ² ≤ C²ρ_ν²`; both radii are `≥ 0`
  (`massRadius_nonneg`). Hence `withDensity_mono`. (ii) `eLpNorm g p σ_ν ≤ eLpNorm g p (C²σ_μ)`
  (`eLpNorm_mono_measure`) `= (C²)^{1/p} eLpNorm g p σ_μ` (`eLpNorm_smul_measure_of_ne_top`)
  `≤ C² eLpNorm g p σ_μ` (`C² ≥ 1`, `1/p ≤ 1`). (iii) `eLpNorm (f e^{−ψ}) p σ_μ ≤ e^C eLpNorm (f e^{−φ}) p σ_μ`
  (`eLpNorm_mono` with the pointwise bound, `eLpNorm_const_smul_le`). Combine.

**`exists_fockNorm_le`** (every `p`). `p = 0`: `eLpNorm · 0 · = 0`, take `c = 0`. `p = ∞`: `c = e^C`.
`0 < p < ∞`: as above with `c = e^C (C²)^{1/p.toReal}`.

**`memFock_iff`.** `Differentiable ℂ f` is common; finiteness transfers by `exists_fockNorm_le` for
`h` and for `h.symm`.

**`seqNorm_le`.** `p = ∞`: as for `fockNorm`. `p ≠ ∞`, `t = p.toReal`. If `t = 0` (`p = 0`), then
`1/t = 0` in `ℝ` and `x^0 = 1` for every `x : ℝ≥0∞`, so both `seqNorm`s equal `1` and `1 ≤ e^C · 1`. If `t > 0`: termwise `ofReal(|v_a|e^{−ψ(a)})^t ≤ (e^C)^t ofReal(|v_a|e^{−φ(a)})^t`,
sum (`ENNReal.tsum_mul_left`), take the `1/t` power (`ENNReal.mul_rpow_of_nonneg`).

**`isSampling_iff`.** Suppose `IsSampling φ μ p Λ` with constant `C_s`. Let `c` and `c'` be the
constants of `exists_fockNorm_le` for `h` and `h.symm`, `e = e^C`. For `f ∈ F^p_ψ` (`= F^p_φ`,
`memFock_iff`): `‖f‖_ψ ≤ c‖f‖_φ ≤ c C_s ‖f|Λ‖_φ ≤ c C_s e ‖f|Λ‖_ψ` (`seqNorm_le` for `h.symm`), and for
`p ≠ ∞`: `‖f|Λ‖_ψ ≤ e‖f|Λ‖_φ ≤ e C_s ‖f‖_φ ≤ e C_s c' ‖f‖_ψ`. So `IsSampling ψ ν p Λ` with
`max(1, c C_s e, e C_s c')`. The converse is the same statement for `h.symm`.

**`isInterpolating_iff`.** If `‖v‖_{ℓ^p_ψ} < ∞` then `‖v‖_{ℓ^p_φ} ≤ e^C‖v‖_{ℓ^p_ψ} < ∞`
(`seqNorm_le` for `h.symm`), so some `f ∈ F^p_φ` interpolates `v`, and `f ∈ F^p_ψ` (`memFock_iff`).

**`isRhoSeparatedWith_of_massRadius_le`.** For `a ≠ b` in `Λ`: if `δ ≥ 0`,
`(δ/C) max(ρ_ν a, ρ_ν b) ≤ (δ/C) C max(ρ_μ a, ρ_μ b) = δ max(ρ_μ a, ρ_μ b) ≤ |a − b|`; if `δ < 0`, the left
side is `≤ 0 ≤ |a − b|` (`massRadius_nonneg`).

**`isRhoSeparated_iff_of_massRadius_le`.** If `C > 0`: apply the previous lemma both ways
(`isRhoSeparated_iff` of M03 to pass to `IsRhoSeparatedWith`; `δ/C > 0`). If `C ≤ 0`: `ρ_ν ≤ Cρ_μ ≤ 0`
and `ρ_μ ≤ Cρ_ν ≤ 0`, so both radius functions vanish and both sides hold with `δ = 1`.
**`isFiniteUnionRhoSeparated_iff_of_massRadius_le`**: apply this to each `Λ_i`.

**`massRadius_comparison_of_comparable_measure`.** Put `μ_a = ofReal a • μ`, `μ_b = ofReal b • μ`.
`μ_a` is doubling (`IsDoublingMeasure.smul`) so `S_{μ_a}(z) ≠ ∅` and `μ_a ≤ ν` gives
`ρ_ν ≤ ρ_{μ_a} ≤ A(a) ρ_μ` (`massRadius_antitone_measure` of M02, `massRadius_smul_comparison Cd a`). Then
`S_ν(z) ⊇ S_{μ_a}(z) ≠ ∅` and `ν ≤ μ_b` give `ρ_{μ_b} ≤ ρ_ν`; and `ρ_μ ≤ A(b) ρ_{μ_b}`
(`massRadius_smul_comparison Cd b`; if `b ≤ 0` then `ν ≤ 0`, contradicting `ν ≥ μ_a ≠ 0`, so the
hypotheses are inconsistent and anything holds; `b > 0` otherwise). `C = max(A(a), A(b))`.

**`isDoublingWith_of_comparable_measure`.** `ν(D(z,2r)) ≤ b μ(D(z,2r)) ≤ b Cd μ(D(z,r)) ≤ (b/a) Cd ν(D(z,r))`,
using `a μ(D(z,r)) ≤ ν(D(z,r))`. In `ℝ≥0∞`: if `μ(D(z,r)) = ∞` then `ν(D(z,r)) = ∞` and the inequality is
trivial; if `b ≤ 0` then `ν = 0` and the inequality is `0 ≤ 0`.

### 4.2 Densities (`Transfer.lean`)

Write `Q_ρ(r, z) = densityQuotWith μ ρ Λ r z`, `F_ρ(r) = ⨆_z Q_ρ(r,z)`, `F⁻_ρ(r) = ⨅_z Q_ρ(r,z)`.

**`upperDensity_eq_upperDensityWith`, `lowerDensity_eq_lowerDensityWith`.** `rfl` (unfold).

**`densityWith_eq_of_comparable`.** From `ρ > 0`, `C > 0` and `ρ ≤ Cρ'` we get `ρ' > 0`; and
`ρ ≤ Cρ' ≤ C²ρ` gives `C ≥ 1`. Put `c(z) = ρ'(z)/ρ(z) ∈ [C⁻¹, C]`. Then
`Q_{ρ'}(r, z) = Q_ρ(r c(z), z)` (same closed and open discs, `r ρ'(z) = (r c(z)) ρ(z)`).
- *Upper.* For `r > 0`: `F_{ρ'}(r) ≤ sup_{t ∈ [r/C, rC]} F_ρ(t)`. For every `R`, if `r ≥ CR` then
  `[r/C, rC] ⊆ [R, ∞)`, so `F_{ρ'}(r) ≤ sup_{t ≥ R} F_ρ(t)` eventually; hence
  `limsup F_{ρ'} ≤ sup_{t ≥ R} F_ρ(t)` for every `R` (`Filter.limsup_le_of_le` with the eventual bound),
  i.e. `limsup F_{ρ'} ≤ inf_R sup_{t≥R} F_ρ = limsup F_ρ` (`Filter.limsup_eq_iInf_iSup` specialised to
  `atTop` on `ℝ`: `limsup u atTop = ⨅ R, ⨆ t ≥ R, u t`).
  The reverse inequality is the same argument with the roles of `ρ, ρ'` exchanged (`c ↦ 1/c`).
- *Lower.* `F⁻_{ρ'}(r) ≥ inf_{t ∈ [r/C, rC]} F⁻_ρ(t) ≥ inf_{t ≥ R} F⁻_ρ(t)` for `r ≥ CR`, so
  `liminf F⁻_{ρ'} ≥ sup_R inf_{t≥R} F⁻_ρ = liminf F⁻_ρ`; and symmetrically.
No measurability or finiteness is involved: all quantities are in the complete lattice `ℝ≥0∞`.

**`densityWith_eq_of_sandwich`.** Fix `η > 0`. M04's `lemma11 Cd ε hε η hη` (`ε` explicit; valid for
every sign of `ε`) gives `R₀ > 0` with, for all `s ≥ R₀` and all `z`,
`μ(D^{s+ε(s)}(z)) ≤ (1+η)μ(D^s(z))` and `μ(D^s(z)) ≤ (1+η)μ(D^{s−ε(s)}(z))`. With the hypothesis
`hsand` (at `s ≥ R₀ > 0`):
`ν(D^s(z)) ≤ μ(D^{s+ε(s)}(z)) ≤ (1+η)μ(D^s(z))` and
`μ(D^s(z)) ≤ (1+η)μ(D^{s−ε(s)}(z)) ≤ (1+η)ν(D^s(z))`.
Write `N = #(Λ ∩ D̄^s(z))`. In `ℝ≥0∞`, for `a = 1 + η` (`a ≠ 0, ∞`):
`N/ν(D^s) ≤ N/(a⁻¹μ(D^s)) = a·N/μ(D^s)` and `N/ν(D^s) ≥ N/(aμ(D^s)) = a⁻¹ N/μ(D^s)`
(`ENNReal.div_le_div_left`, `ENNReal.mul_inv`; these hold also when `μ(D^s) ∈ {0, ∞}`). So for
`s ≥ s₀` and all `z`: `a⁻¹ Q_μ(s,z) ≤ Q_ν(s,z) ≤ a Q_μ(s,z)` where `Q_ν = densityQuotWith ν (massRadius μ) Λ`.
Take `⨆_z` / `⨅_z` (`ENNReal.mul_iSup`, `ENNReal.mul_iInf_of_ne`) and `limsup`/`liminf`
(`ENNReal.limsup_const_mul_of_ne_top`, `ENNReal.liminf_const_mul_of_ne_zero_of_ne_top`, and
eventual inequalities `limsup_le_limsup`, valid since they hold for `s ≥ R₀`):
`a⁻¹ D⁺_μ ≤ D⁺_{ν,ρ_μ} ≤ a D⁺_μ` and the same for `D⁻`.
Let `η → 0`: if `D⁺_μ = ∞` both are `∞`; otherwise `(1+η)D⁺_μ → D⁺_μ` (`ENNReal.Tendsto.mul_const`).

**`density_eq_of_sandwich`.** First `C > 0` (this is why the scaffold has no hypothesis `hC`):
at any `z`, `0 < ρ_μ(z) ≤ Cρ_ν(z)` (`massRadius_pos`, `h₂`) and `ρ_ν(z) ≥ 0`
(`massRadius_nonneg`), so `Cρ_ν(z) > 0` forces `C > 0` (`pos_of_mul_pos_left`-type argument: if `C ≤ 0`
then `Cρ_ν(z) ≤ 0`). Then `upperDensity ν Λ = upperDensityWith ν ρ_ν Λ`
`= upperDensityWith ν ρ_μ Λ` (`densityWith_eq_of_comparable` with `C > 0`, `ρ = ρ_μ > 0`
(`massRadius_pos`), `ρ' = ρ_ν`, `h₁`, `h₂`) `= upperDensity μ Λ` (`densityWith_eq_of_sandwich`).
Same for `lowerDensity`. (In `densityWith_eq_of_comparable` itself `hC` is necessary: `C = −1`,
`ρ ≡ 1`, `ρ' ≡ −2` satisfy `h₁, h₂`, and all `ρ'`-quotients are `0/0 = 0`.)

**`density_smul`** (`c > 0`). Put `c' = ofReal c ∈ (0, ∞)` and `ρ_c = massRadius (c' • μ)`. Then
`densityQuot (c'μ) Λ r z = c'⁻¹ · densityQuotWith μ ρ_c Λ r z` (`(c' m)⁻¹ = c'⁻¹ m⁻¹` as `c' ≠ 0, ∞`).
Pull `c'⁻¹ ∈ (0, ∞)` out of `⨆`, `⨅`, `limsup`, `liminf` (lemmas above), and use
`densityWith_eq_of_comparable` with `ρ = ρ_μ`, `ρ' = ρ_c` and the constant of
`massRadius_smul_comparison Cd c`.

### 4.3 The smoothing radius and the decomposition (`Regularization.lean`)

**`smoothingRadius_bounds`.** With `ρ = ρ(ζ) > 0` (`massRadius_pos`) and `k = ⌊log₂ ρ⌋`:
`2^k ≤ ρ < 2^{k+1}` (`Int.floor_le`, `Int.lt_floor_add_one`, `Real.rpow_logb`), so
`s(ζ) = 2^{k−1} ∈ (ρ/4, ρ/2]`.

**`measurable_smoothingRadius`.** `ρ` is continuous (`continuous_massRadius`), `Real.logb 2`,
`Int.floor` and `k ↦ 2^(k−1)` are measurable.

**Lemma A (local comparison).** If `|x − ζ| < s(ζ)` then `(2/3)ρ(x) < ρ(ζ) < 2ρ(x)`, `s(ζ) > ρ(x)/6` and
`|x − ζ| < ρ(x)`. *Proof:* `ρ` is 1-Lipschitz (`lipschitzWith_massRadius`) and `s(ζ) ≤ ρ(ζ)/2`:
`ρ(ζ) ≤ ρ(x) + |x−ζ| < ρ(x) + ρ(ζ)/2` and `ρ(x) ≤ ρ(ζ) + |x − ζ| < (3/2)ρ(ζ)`; `s(ζ) > ρ(ζ)/4 > ρ(x)/6`;
`|x − ζ| < ρ(ζ)/2 < ρ(x)`.

**Lemma B.** If `|x − ζ| < ρ(x)/10` then `(9/10)ρ(x) < ρ(ζ) < (11/10)ρ(x)` and `|x − ζ| < s(ζ)/2`
(since `s(ζ)/2 > ρ(ζ)/8 > (9/80)ρ(x)`).

**Decomposition.** `A_k = {ζ : 2^k ≤ ρ(ζ) < 2^{k+1}}`, `k ∈ ℤ`: a countable measurable partition of
`ℂ` on which `s ≡ 2^{k−1}`. `μ_k = μ.restrict A_k`; `μ = Measure.sum μ_k` (`Measure.restrict_iUnion`).
Each `μ_k` is locally finite (`μ_k ≤ μ`) and σ-finite (`IsDoublingMeasure.sigmaFinite`, restriction). **Local finiteness:** for a bounded open `U`
put `K_U = {k : ∃ ζ ∈ A_k, ∃ x ∈ U, |x − ζ| < s(ζ)}`. By Lemma A such `ζ` has
`(2/3)ρ(x) < ρ(ζ) < 2ρ(x)`; `ρ` is bounded on `Ū` by `M_U` and below by `m_U > 0` (continuous and
positive on a compact set), so `2^k ≤ ρ(ζ) < 2M_U` and `2^{k+1} > ρ(ζ) > (2/3)m_U`: `K_U` is finite.
Every `k` with `A_k ∩ U ≠ ∅` is in `K_U`.

**Kernel facts.** For `t > 0`: `k_t` is smooth (`OC.contDiff_bumpKernel`), `≥ 0`, `k_t(x) = 0` for
`|x| ≥ t` (`OC.bumpKernel_eq_zero`), `∫ k_t = 1`, `k_t ≤ 4/(πt²)·1_{D(0,t)}` (`OC.bumpKernel_le`),
`k_t ≥ 1/(πt²)·1_{D(0,t/2)}` (`OC.le_bumpKernel`), and `k_t(x) = t⁻² k_1(x/t)` (`OC.kernel_scale` with
`a = 1/4`, `b = 1`, `ε = t`), hence `‖D^j k_t(x)‖ ≤ M_j t^{−2−j}` for `j = 1, 2`.

### 4.4 The smoothed density

Let `W(x) = OC.smoothedDensity μ s x = ∫⁻ ofReal(k_{s(ζ)}(x − ζ)) dμ(ζ)` and `w = W.toReal`.

**`smoothedDens_nonneg`.** `w(x) = W(x).toReal ≥ 0` (`ENNReal.toReal_nonneg`; no hypothesis on `μ`).

**Upper bound and finiteness.** The integrand vanishes unless `|x − ζ| < s(ζ)`; on that set (Lemma A)
`k_{s(ζ)}(x−ζ) ≤ 4/(πs(ζ)²) < 144/(πρ(x)²)` and the set is contained in `D(x, ρ(x))`, of measure `1`
(`measure_ball_massRadius`). So `W(x) ≤ 144/(πρ(x)²) < ∞` and `w = W.toReal`, `ofReal ∘ w = W`.

**Lower bound.** By Lemma B, for `ζ ∈ D(x, ρ(x)/10)`:
`k_{s(ζ)}(x−ζ) ≥ 1/(πs(ζ)²) ≥ 4/(πρ(ζ)²) ≥ 4/(1.21 π ρ(x)²)`. Hence
`W(x) ≥ (4/(1.21π)) ρ(x)⁻² μ(D^{1/10}(x)) ≥ (4/(1.21π)) A₄⁻¹ 10^{−1/γ} ρ(x)⁻²` (`measure_rhoBall_bounds`,
`r = 1/10 ≤ 1`). **`smoothedDens_bounds`** holds with `K = max(1, 144/π, (1.21π/4) A₄ 10^{1/γ})`.

**`contDiff_smoothedDens`.** Put `w_k(x) = ∫ k_{2^{k−1}}(x − ζ) dμ_k(ζ) = (1 ⋆[lsmul ℝ ℝ, μ_k] k_{2^{k−1}})(x)`
(Mathlib convolution `(f ⋆[L, ν] g)(x) = ∫ L (f t) (g (x − t)) dν(t)` with `f ≡ 1`). By
`HasCompactSupport.contDiff_convolution_right` (`k` compactly supported and smooth, `1` locally
integrable for the locally finite `μ_k`), `w_k ∈ C^∞`. By `lintegral_sum_measure`,
`W(x) = ∑_k ∫⁻ ofReal(k_{2^{k−1}}(x − ζ)) dμ_k(ζ)`; for `x` in a bounded open `U`, the terms with
`k ∉ K_U` vanish (the integrand is `0` on `A_k`), and the others are `ofReal(w_k(x))` (finite,
nonnegative integrand: `ofReal_integral_eq_lintegral_ofReal`). So `w = ∑_{k ∈ K_U} w_k` on `U`, a finite
sum of smooth functions (`ContDiff.sum`), hence `ContDiffAt` at each point of `U`
(`ContDiffAt.congr_of_eventuallyEq`), and `w ∈ C^∞` (`contDiff_iff_contDiffAt`).

**`smoothedDens_deriv_bounds`.** On `U`, `Dw = ∑_{k∈K_U} Dw_k` and `Dw_k(x) = ∫ Dk_{2^{k−1}}(x − ζ) dμ_k(ζ)`
(`hasFDerivAt_convolution_right_with_param` with a trivial parameter, or directly
`hasFDerivAt_integral_of_dominated_of_fderiv_le` with the dominating function
`M₁ 2^{−3(k−1)} 1_{D(x₀, 2^{k−1}+1)}`, integrable since `μ_k` is locally finite). Hence
`‖Dw(x)‖ ≤ ∑_k ∫ ‖Dk_{2^{k−1}}(x−ζ)‖ dμ_k = ∫ ‖Dk_{s(ζ)}(x − ζ)‖ dμ(ζ) ≤ ∫_{|x−ζ|<s(ζ)} M₁ s(ζ)^{−3} dμ(ζ)`
`≤ M₁ 6³ ρ(x)^{−3} μ(D(x, ρ(x))) = 216 M₁ ρ(x)^{−3}` (Lemma A). The same computation one order
higher (apply the derivative formula to `Dk` in place of `k`; `D²w_k(x) = ∫ D²k(x − ζ) dμ_k`) gives
`‖D²w(x)‖ ≤ 6⁴ M₂ ρ(x)^{−4}`. `C = max(216 M₁, 1296 M₂, 1)`.

### 4.5 Sandwich estimates

**`smoothed_ball_sandwich`.** For a measurable `B`:
`ν(B) = ∫⁻_B W dm = ∫⁻_B ∫⁻ ofReal(k_{s(ζ)}(x−ζ)) dμ(ζ) dx = ∫⁻ g_B(ζ) dμ(ζ)`, with
`g_B(ζ) = ∫⁻_B ofReal(k_{s(ζ)}(x − ζ)) dx`, by `lintegral_lintegral_swap` (the integrand is jointly
measurable: `OC.measurable_bumpKernel` composed with `(x, ζ) ↦ (s(ζ), x − ζ)`; `μ` and Lebesgue measure
are σ-finite). Now `0 ≤ g_B ≤ 1` (`OC.IsLocalPotData.lintegral_ofReal_bumpKernel_le_one hs ζ B`,
`hs : 0 < s(ζ)`); `g_B(ζ) = 1` if
`D(ζ, s(ζ)) ⊆ B` (the integrand vanishes off `D(ζ, s(ζ))`, and `∫ k_{s(ζ)}(x − ζ) dx = 1`); `g_B(ζ) = 0` if
`D(ζ, s(ζ)) ∩ B = ∅`. For `B = D(a,t)`: `F = {ζ : |ζ−a| + s(ζ) ≤ t}` is measurable and
`F ⊆ {g_B = 1}` (`D(ζ, s(ζ)) ⊆ D(a, t)` when `|ζ−a| + s(ζ) ≤ t`), so `ν(B) ≥ μ(F)`; and
`{g_B ≠ 0} ⊆ G = {ζ : |ζ − a| < t + s(ζ)}`, measurable, so `ν(B) ≤ μ(G)`.

**`smoothed_rhoBall_sandwich`.** Put `ε(S) = (A/2)(2 + 2S)^{1−δ}`. Since `1 − δ < 1`,
`ε(S)/S → 0`. Fix `a`, `S > 0`, `t = Sρ(a)`.
- *Upper:* if `ζ ∈ G` then `|ζ − a| < Sρ(a) + ρ(ζ)/2 ≤ Sρ(a) + (ρ(a) + |ζ − a|)/2`, so
  `|ζ − a| < (2S + 1)ρ(a)`; then `ρ(ζ) ≤ Aρ(a)(2 + 2S)^{1−δ}` (`massRadius_comparison`), so
  `s(ζ) ≤ ρ(ζ)/2 ≤ ε(S)ρ(a)` and `|ζ − a| < (S + ε(S))ρ(a)`: `G ⊆ D^{S+ε(S)}(a)`.
- *Lower:* if `ζ ∈ D^{S−ε(S)}(a)` (empty if `S ≤ ε(S)`) then `|ζ − a| < Sρ(a)`, so
  `ρ(ζ) ≤ Aρ(a)(1+S)^{1−δ} ≤ Aρ(a)(2+2S)^{1−δ}`, `s(ζ) ≤ ε(S)ρ(a)` and `|ζ − a| + s(ζ) < Sρ(a)`:
  `D^{S−ε(S)}(a) ⊆ F`.
With `smoothed_ball_sandwich` this gives the claim. `ε` depends only on `Cd` (through `A, δ`).

### 4.6 Doubling of `ν` and `ρ_ν ≃ ρ_μ`

**`isDoublingMeasure_smoothed`.** `ν ≠ 0` (`w > 0`); `ν(D(a,t)) ≤ μ(G) < ∞`, because
`G ⊆ D(a, 2t + ρ(a))` (from `s(ζ) ≤ (ρ(a) + |ζ − a|)/2`). Choose `S₀ ≥ 2` with `ε(S') ≤ S'/8` for all `S' ≥ S₀/2` (from
`ε(S)/S → 0`; depends only on `Cd`). Let `a ∈ ℂ`, `t > 0`.
- *Large scale, `2t ≥ S₀ρ(a)`:* with `S = 2t/ρ(a) ≥ S₀`:
  `ν(D(a,2t)) = ν(D^S(a)) ≤ μ(D^{9S/8}(a))` and `ν(D(a,t)) = ν(D^{S/2}(a)) ≥ μ(D^{7S/16}(a))`
  (`S/2 − ε(S/2) ≥ S/2 − S/16`). As `9/8 ≤ 4 · 7/16`, doubling twice:
  `μ(D^{9S/8}(a)) ≤ Cd² μ(D^{7S/16}(a))`. So `ν(D(a,2t)) ≤ Cd² ν(D(a,t))`.
- *Small scale, `2t < S₀ρ(a)`:* `D(a,2t) ⊆ D^{S₀}(a)`, where `ρ ∈ [ρ(a)/L, Lρ(a)]`, `L = A₃S₀^{γ₃}`
  (`corollary3` with `r = S₀`). With `smoothedDens_bounds`: `K⁻¹L⁻²ρ(a)⁻² ≤ w ≤ KL²ρ(a)⁻²` there. So
  `ν(D(a,2t)) ≤ KL²ρ(a)⁻² π(2t)²` and `ν(D(a,t)) ≥ K⁻¹L⁻²ρ(a)⁻² πt²`: ratio `≤ 4K²L⁴`.
`Cd' = max(Cd², 4K²L⁴)` (as `ℝ≥0`).

**`massRadius_smoothed`.** Write `ρ_ν = massRadius ν`; `ν` is doubling, so `measure_ball_lt_one_iff`
applies to it.
- *Lower:* for `t ≤ 1/2` and `ζ ∈ D(z, tρ(z))`, `ρ(ζ) ≥ ρ(z)/2` (Lipschitz), so `w(ζ) ≤ 4Kρ(z)⁻²` and
  `ν(D(z, tρ(z))) ≤ 4Kρ(z)⁻² · πt²ρ(z)² = 4πKt²`. With `t₀ = min(1/2, (8πK)^{−1/2})` this is `≤ 1/2 < 1`,
  so `t₀ρ(z) < ρ_ν(z)`.
- *Upper:* for `ζ ∈ D(z, ρ(z))`: `s(ζ) ≤ ρ(ζ)/2 ≤ (ρ(z) + |ζ − z|)/2 < ρ(z)`, so `|ζ − z| + s(ζ) < 2ρ(z)`:
  `D(z, ρ(z)) ⊆ F` for the disc `D(z, 2ρ(z))`, hence `ν(D(z, 2ρ(z))) ≥ μ(D(z, ρ(z))) = 1`, so
  `ρ_ν(z) ≤ 2ρ(z)` (`one_le_measure_ball_iff` for `ν`).
`C = max(2, 1/t₀)`.

### 4.7 The correction potential `V`

**Pieces.** `V_k = OC.localPot μ_k (fun _ ↦ 2^{k−1})`. Each `(univ, μ_k, const 2^{k−1})` satisfies
`OC.IsLocalPotData`: `isOpen`, `measurable` (constant), `pos`, `bdd` (constant), `ball_subset`
(`Ω = univ`), `carried` (`univᶜ = ∅`), `sFinite` (restriction of a locally finite measure on `ℂ`),
`noAtoms` (`μ_k{z} ≤ μ{z} = 0`, `measure_singleton`), `locFin` (`μ_k(K + D(0, 2^{k−1})) ≤ μ(closed ball) < ∞`,
`measure_closedBall_lt_top`). `logSmall`: given compact `K`, `η > 0`; let `m_K = min_K ρ > 0`. For
`δ ≤ 1/2` and `z ∈ K`, on `D(z, δ)`: `1 + log(1/|z−ζ|) = log(2δ/|z − ζ|) + (1 + log(1/(2δ)))`, both
terms `≥ 0`. By `lemma5a` (with `R = δ`) and `measure_rhoBall_bounds` (`δ/ρ(z) ≤ 1`):
`∫⁻_{D(z,δ)} ofReal(1 + log(1/|z−ζ|)) dμ_k ≤ (C₅ + 1 + log(1/(2δ))) μ(D(z,δ)) ≤ (C₅ + 1 + log(1/(2δ))) A₄ (δ/m_K)^γ`,
which tends to `0` as `δ → 0` (`δ^γ log(1/δ) → 0`); choose `δ` with this `≤ η`.

**`V = ∑_k V_k` locally.** For each `z`, `f_z(ζ) = G_{s(ζ)}(z − ζ)` vanishes unless `|z − ζ| < s(ζ)`
(`OC.bumpPot_eq_zero`), is `≥ 0` `μ`-a.e. (`OC.bumpPot_nonneg`, `μ{z} = 0`), and on
`N_z = {ζ : |z−ζ| < s(ζ)} ⊆ D(z, ρ(z))` satisfies `f_z(ζ) ≤ (4π)⁻¹(log(s(ζ)²/|z−ζ|²) + C₀)`
(`OC.exists_bumpPot_le`). Since `s(ζ) < ρ(z)` on `N_z` (Lemma A), with `R = ρ(z)`:
`log(s²/|z−ζ|²) ≤ 2 log(2R/|z − ζ|)`, so `f_z` is `μ`-integrable (Lemma 5(a)). Hence
`V(z) = ∫ f_z dμ = ∑_k ∫ f_z dμ_k` (`integral_sum_measure`) and `∫ f_z dμ_k = V_k(z)` (`s = 2^{k−1}` on
`A_k`). For `z ∈ U` bounded open, only `k ∈ K_U` contribute: `V = ∑_{k∈K_U} V_k` on `U`.

**`continuous_smoothingPot`.** On each `U`, `V` is a finite sum of the continuous `V_k`
(`OC.IsLocalPotData.continuousOn_localPot` with `Ω = univ`).

**`smoothingPot_nonneg`.** `f_z ≥ 0` a.e.; `integral_nonneg_of_ae`.

**`smoothingPot_le`.** `V(z) ≤ (4π)⁻¹ ∫_{N_z} (2 log(2R/|z−ζ|) + C₀) dμ ≤ (2π)⁻¹ C₅ μ(D(z,R)) + (4π)⁻¹ C₀ μ(D(z,R))`
`= C₅/(2π) + C₀/(4π)` (`lemma5a`, `measure_ball_massRadius`). Take `C = C₅/(2π) + C₀/(4π) + 1`.

**`integral_smoothingPot_mul_laplacian`.** (Note the parentheses in the Lean statement: `∫ z, a - b`
parses as `∫ z, (a - b)`, cf. vendored NOTEBOOK I-03.) Let `U` be an open ball containing `tsupport χ`. Then
`V Δχ = ∑_{k∈K_U} V_k Δχ` everywhere (`Δχ = 0` off `tsupport χ`, `OC.laplacian_eq_zero_of_notMem_tsupport`),
each term integrable (continuous, compact support), so
`∫ V Δχ = ∑_{k ∈ K_U} ∫ V_k Δχ = ∑_{k∈K_U} (∫ χ w_k dm − ∫ χ dμ_k)`
(`OC.IsLocalPotData.integral_localPot_mul_laplacian`; `OC.smoothedDensity μ_k (const) = ofReal ∘ w_k`,
`integral_withDensity_eq_integral_toReal_smul`). Finally `∑_{K_U} ∫ χ w_k = ∫ χ w` (on `U`,
`w = ∑_{K_U} w_k`, and `χ = 0` off `U`) and `∑_{K_U} ∫ χ dμ_k = ∫ χ dμ` (`∫ χ dμ = ∑_k ∫ χ dμ_k`,
`integral_sum_measure`, and `μ_k(U) = 0` for `k ∉ K_U`).

**`isSubharmonicWeight_add_smoothingPot`.** Continuity: `φ` and `V` continuous. `ν(K) < ∞` for compact
`K` (`w` continuous). Carried: trivial. Laplacian: for a test function `χ`,
`∫ (φ + V)Δχ = ∫ φΔχ + ∫ VΔχ` (integrability: `OC.IsSubharmonicWeight.integrable_mul`, and `VΔχ`
continuous with compact support) `= ∫ χ dμ + (∫ χ w − ∫ χ dμ) = ∫ χ w dm = ∫ χ dν`
(`∫ χ dμ` is finite; `integral_withDensity_eq_integral_toReal_smul` with `w ≥ 0`).

### 4.8 Smoothness of `ψ` (elliptic regularity)

Write `L(x) = log‖x‖` and, for `g : ℂ → ℝ`,
`densityLogPot g z = (2π)⁻¹ ∫ g(ζ) log‖z − ζ‖ dm(ζ)`.

**`contDiff_densityLogPot`** (`g ∈ C^∞`, compact support). By `convolution_def` with
`lsmul ℝ ℝ` (`lsmul a b = a • b = a b`), `(g ⋆[lsmul ℝ ℝ, volume] L)(z) = ∫ g(t) log‖z − t‖ dt`, so
`densityLogPot g = fun z ↦ (2π)⁻¹ * (g ⋆[lsmul ℝ ℝ, volume] L) z` (`funext`; checked in Lean by
`simp [densityLogPot, convolution_def]`). `L` is locally integrable: `OC.locallyIntegrable_log_norm_sub 0`
after `sub_zero`. `HasCompactSupport.contDiff_convolution_left (lsmul ℝ ℝ) hc hg hL` (with `n = ⊤ : ℕ∞`;
the instances `[volume.IsAddLeftInvariant]` and `[volume.IsNegInvariant]` on `ℂ` are found by
`inferInstance`) gives `ContDiff ℝ ⊤ (g ⋆ L)`; multiply by the constant `(2π)⁻¹`
(`contDiff_const.mul`). (Checked in Lean, scratch file.)

**`integral_densityLogPot_mul_laplacian`** (`g` continuous, `≥ 0`, compact support; `χ ∈ C^∞_c`).
Let `ν = volume.withDensity (ofReal ∘ g)` and `S = tsupport g` (compact).
1. `ν` is finite: `g` is integrable (`Continuous.integrable_of_hasCompactSupport`), hence
   `IsFiniteMeasure ν` (`isFiniteMeasure_withDensity_ofReal` with `hg.integrable….hasFiniteIntegral`).
2. `ν Sᶜ = 0`: `withDensity_apply` on the measurable `Sᶜ` (`isClosed_tsupport`), and the density
   vanishes on `Sᶜ` (`image_eq_zero_of_notMem_tsupport`), so `∫⁻_{Sᶜ} 0 = 0`.
3. `OC.integral_logPotential_mul_laplacian ν hc (hνS) χ hχ hχc`:
   `∫ z, (∫ ζ, log‖z − ζ‖ ∂ν) · Δχ(z) = 2π ∫ χ dν`.
4. For every `z`, `∫ ζ, log‖z − ζ‖ ∂ν = ∫ ζ, g(ζ) log‖z − ζ‖` and `∫ χ dν = ∫ χ g`:
   `integral_withDensity_eq_integral_toReal_smul` (density `ofReal ∘ g` measurable, as `g` is continuous;
   finite everywhere, `ENNReal.ofReal_lt_top`) and `ENNReal.toReal_ofReal (hg0 ζ)`; `smul_eq_mul`, `mul_comm`.
5. Hence `∫ densityLogPot g · Δχ = ∫ (2π)⁻¹ ((∫ g log‖· − ζ‖) Δχ) = (2π)⁻¹ · 2π ∫ χ g = ∫ χ g`
   (`integral_const_mul`, `mul_assoc`, `inv_mul_cancel₀` with `2π ≠ 0`).
(The signed case would follow by splitting `g = g⁺ − g⁻`; it is not needed.)

**`contDiff_of_isSubharmonicWeight`** (`IsSubharmonicWeight univ ψ (densityMeasure w)`,
`w ∈ C^∞`, `w ≥ 0`). By `contDiff_iff_contDiffAt` it suffices to prove `ContDiffAt ℝ ⊤ ψ z₀` for every
`z₀`. Fix `z₀` and put `R = ‖z₀‖ + 1`, `B = ball 0 R` (open, `z₀ ∈ B`).
1. *Cut-off.* Let `b : ContDiffBump (0 : ℂ)` with `rIn = R`, `rOut = 2R` and `χ_R = ⇑b`: `C^∞`
   (`ContDiffBump.contDiff`), `≥ 0` (`ContDiffBump.nonneg`), compactly supported
   (`ContDiffBump.hasCompactSupport`), `= 1` on `closedBall 0 R ⊇ B` (`ContDiffBump.one_of_mem_closedBall`).
   Put `g = χ_R · w`: `C^∞` (`ContDiff.mul`), `≥ 0`, compactly supported (`HasCompactSupport.mul_right`),
   continuous, and `g = w` on `B`.
2. *Local potential.* `u = densityLogPot g` is `C^∞` (`contDiff_densityLogPot`), in particular
   continuous, and `∫ u Δχ = ∫ χ g` for every `χ ∈ C^∞_c` (`integral_densityLogPot_mul_laplacian`).
3. *`h = ψ − u` is weakly harmonic on `B`.* Let `χ ∈ C^∞` with compact support and `tsupport χ ⊆ B`.
   - `∫ ψ Δχ = ∫ χ d(densityMeasure w)` (`hψ.laplacian_eq χ hχ hc (subset_univ _)`)
     `= ∫ χ w` (`integral_withDensity_eq_integral_toReal_smul`, the density `ofReal ∘ w` is measurable
     since `w` is continuous, `ENNReal.toReal_ofReal (hw0 z)`).
   - `∫ χ g = ∫ χ w`: pointwise, if `z ∈ B` then `g z = w z`; if `z ∉ B` then `z ∉ tsupport χ` and
     `χ z = 0` (`image_eq_zero_of_notMem_tsupport`).
   - `ψΔχ` and `uΔχ` are integrable: `ψ` and `u` are continuous (`hψ.continuousOn` on `univ`,
     `continuousOn_univ`), `Δχ` is continuous with compact support (`OC.continuous_laplacian`,
     `OC.hasCompactSupport_laplacian`), so the products are continuous with compact support
     (`Continuous.integrable_of_hasCompactSupport`, `HasCompactSupport.mul_left`).
   - Hence `∫ (ψ − u) Δχ = ∫ ψΔχ − ∫ uΔχ = ∫ χ w − ∫ χ g = 0` (`sub_mul`, `integral_sub`).
4. *Weyl.* `h` is continuous, so `OC.harmonicOnNhd_of_weakHarmonic isOpen_ball h.continuousOn (3)`
   gives `InnerProductSpace.HarmonicOnNhd h B`. At `z₀ ∈ B`: `HarmonicAt h z₀`, hence
   `AnalyticAt ℝ h z₀` (`HarmonicAt.analyticAt`; note that `HarmonicOnNhd.contDiffOn` would only give
   `C²`, because `HarmonicAt` is *defined* as `ContDiffAt ℝ 2 ∧ Δ = 0`), hence `ContDiffAt ℝ ⊤ h z₀`
   (`AnalyticAt.contDiffAt`). (Checked in Lean: `(HarmonicAt.analyticAt h).contDiffAt`.)
5. `ψ = h + u` (`sub_add_cancel`), so `ContDiffAt ℝ ⊤ ψ z₀` (`ContDiffAt.add` with
   `u`'s `contDiffAt`).
(`0 ≤ w` is necessary: `densityMeasure w` has density `max(w, 0)`; e.g. `w(z) = Re z` and
`ψ(z) = U(Re z)` with `U'' = max(t, 0)` satisfy the other hypotheses, and `ψ ∉ C³`.)

**`contDiff_add_smoothingPot`.** `contDiff_of_isSubharmonicWeight (isSubharmonicWeight_add_smoothingPot hφ hμ)
(contDiff_smoothedDens hμ) smoothedDens_nonneg`.

### 4.9 Theorem 14 and Remark 5

**`theorem14_regular`.** Let `K, C_D, C_V, C_ρ, Cd', ε` be the constants of `smoothedDens_bounds`,
`smoothedDens_deriv_bounds`, `smoothingPot_le`, `massRadius_smoothed`, `isDoublingMeasure_smoothed`,
`smoothed_rhoBall_sandwich` (all depending only on `Cd`). Let `(φ, μ)` be a doubling weight with
`IsDoublingWith μ Cd`; then `IsDoublingMeasure μ Cd` (`IsDoublingWeight.isDoublingMeasure`).
- `IsRegularWeight ψ w Cd' K'` with `K' = max(1, KC_ρ², C_D L₁³ C_ρ³)`, `L₁ = A₃C_ρ^{γ₃}`:
  `doublingWeight` from `isSubharmonicWeight_add_smoothingPot`, `isDoublingMeasure_smoothed` and
  `ν ≠ 0`; `doublingWith`; `continuous` from `contDiff_smoothedDens`; the bounds
  `K'⁻¹ρ_ν⁻² ≤ w ≤ K'ρ_ν⁻²` from `w ≃ ρ_μ⁻²` and `C_ρ⁻¹ρ_μ ≤ ρ_ν ≤ C_ρρ_μ`; **Lipschitz:** if
  `|z − ζ| ≤ ρ_ν(z) ≤ C_ρρ_μ(z)`, the segment `[z, ζ]` lies in `D̄(z, C_ρρ_μ(z))`, where
  `ρ_μ ≥ ρ_μ(z)/L₁` (`corollary3`, `r = C_ρ`), so `‖Dw‖ ≤ C_D L₁³ρ_μ(z)⁻³` on the segment and
  `|w(z) − w(ζ)| ≤ C_D L₁³ |z − ζ| ρ_μ(z)⁻³ ≤ C_D L₁³ C_ρ³ |z−ζ| ρ_ν(z)⁻³`
  (`Convex.norm_image_sub_le_of_norm_fderiv_le` on the convex closed ball).
- `IsComparableWeight φ μ ψ ν C` with `C = max(1, C_V, C_ρ, C_D)`: `|φ − ψ| = V ≤ C_V`.
- `ContDiff ℝ ⊤ w` (`contDiff_smoothedDens hμ`), `ContDiff ℝ ⊤ ψ` (`contDiff_add_smoothingPot hφ.weight hμ`,
  `hμ = hφ.isDoublingMeasure hd`),
  `‖Dw‖ ≤ C_D/ρ_μ³ ≤ C/ρ_μ³`, and the sandwich are the lemmas above.

**`remark5`.** `density_eq_of_sandwich` with `massRadius_smoothed` (`h₁, h₂`) and
`smoothed_rhoBall_sandwich`.

**`theorem14`.** Obtain `Cd` from `hφ.doubling`. Apply `theorem14_regular Cd`; take `ψ = φ + V`,
`w = smoothedDens μ`, `ν = densityMeasure w` (definitionally `volume.withDensity (ofReal ∘ w)`), and
`C = max(K', C)` (≥ 1). Then: `IsDoublingWeight ψ ν` (first field of the regular class);
`ψ ∈ C^∞` and `w ∈ C^∞` (conjuncts of `theorem14_regular`);
`|ψ − φ| ≤ C`; `C⁻¹ρ_μ ≤ ρ_ν` from `ρ_μ ≤ Cρ_ν`, and `ρ_ν ≤ Cρ_μ`; `C⁻¹/ρ_ν² ≤ w ≤ C/ρ_ν²`;
`‖Dw‖ ≤ C/ρ_μ³`; the densities by `remark5`.

### 4.10 Corollaries in the forms used downstream

All are one-line consequences of the statements above (the Lean derivations of
`isSampling_iff_of_comparable`, `isRhoSeparated_smul_iff` and `exists_regularWeight_transfer` were
checked against the scaffold).

**`upperDensity_smul`, `lowerDensity_smul`** (`Transfer.lean`). `(density_smul hμ hc Λ).1`, `.2`.

**`isRhoSeparated_iff_of_comparable`** (`hC : 0 < C`). From `C⁻¹ρ₁ ≤ ρ₂` and `C > 0`:
`ρ₁ ≤ Cρ₂` (`inv_mul_le_iff₀ hC`); with `ρ₂ ≤ Cρ₁` this is
`(isRhoSeparated_iff_of_massRadius_le h₁ h₂ Λ).symm`.

**`isRhoSeparated_smul_iff`.** `A ≥ 1` from `massRadius_smul_comparison Cd c hc`:
`A⁻¹ρ_μ ≤ ρ_{cμ} ≤ Aρ_μ`, so `(isRhoSeparated_iff_of_comparable (fun z ↦ h μ hμ z) (A > 0) Λ).symm`.

**`isSampling_iff_of_comparable`, `isInterpolating_iff_of_comparable`** (`hC : 0 < C`). Put
`C' = max C 1`. Then `IsComparableWeight φ₁ μ₁ φ₂ μ₂ C'`: `1 ≤ C'`; `|φ₁ − φ₂| ≤ C ≤ C'`;
`ρ₂ ≤ Cρ₁ ≤ C'ρ₁` and `ρ₁ ≤ Cρ₂ ≤ C'ρ₂` (as above; `massRadius_nonneg` for the monotonicity in the
constant). Conclude with `(h.isSampling_iff p Λ).symm` and `(h.isInterpolating_iff p Λ).symm`. No
doubling is needed. Some positivity of `C` is necessary: with `C = 0`, `φ₂ = φ₁`, `μ₂ = 0` (so
`ρ₂ ≡ 0`) the other hypotheses hold and, for `1 ≤ p < ∞`, `IsSampling φ₁ 0 p ∅` holds while
`IsSampling φ₁ μ₁ p ∅` fails (so a doubling hypothesis on `(φ₁, μ₁)` alone would not do). Hence
`hC : 0 < C`, as in `isRhoSeparated_iff_of_comparable`; a consumer with doubling weights gets it from
`C⁻¹ρ₁ ≤ ρ₂ ≤ Cρ₁` at one point (`ρ₂ > 0`, `ρ₁ ≥ 0`).

**`exists_isRegularWeight_comparable`** (`Regularization.lean`). Obtain `Cd` with
`IsDoublingWith μ Cd` (`hφ.doubling`) and `Cd', K, C, ε` from `theorem14_regular Cd`, applied to
`(φ, μ)`: `hreg`, `hcomp : IsComparableWeight φ μ ψ ν C` with `ψ = φ + V`, `ν = densityMeasure w`,
`w = smoothedDens μ`. Take `(ψ, w, Cd', K, C)`: `0 < C` (`hcomp.one_le`); `|ψ − φ| ≤ C`
(`abs_sub_comm`, `hcomp.abs_sub_le`); `ρ_ν ≤ Cρ_μ` (`hcomp.massRadius_le`) and `C⁻¹ρ_μ ≤ ρ_ν`
(`hcomp.le_massRadius`, `inv_mul_le_iff₀`); the densities by `remark5 (hφ.isDoublingMeasure hd)`.

**`exists_regularWeight_transfer`.** The same data; `(hcomp.isInterpolating_iff p Λ).symm`,
`(hcomp.isSampling_iff p Λ).symm`,
`(isRhoSeparated_iff_of_massRadius_le hcomp.massRadius_le hcomp.le_massRadius Λ).symm`, and `remark5`.
(`isFiniteUnionRhoSeparated_iff_of_massRadius_le` applies to the same data but is not part of the
statement.)

## 5. Interface: needed from other modules

Resolved; every name exists with the statement used in §4 (signatures as in the scaffold files).

- **M02** (`Doubling/Basic.lean`): uses `massRadius_nonneg` (§4.1, §4.2, §4.10),
  `massRadius_antitone_measure` (§4.1; its hypothesis `∃ r, 0 < r ∧ 1 ≤ μ (ball z r)` comes from the
  doubling of the smaller measure), `IsDoublingWeight.isDoublingMeasure` (§4.9, §4.10),
  `IsDoublingMeasure.smul` (§4.1), `IsDoublingMeasure.massRadius_pos` (§4.2, §4.3),
  `IsDoublingMeasure.{lipschitzWith_massRadius, continuous_massRadius, sigmaFinite,
  isLocallyFiniteMeasure}` (§4.3, §4.4), `IsDoublingMeasure.measure_ball_massRadius` (§4.4, §4.7),
  `IsDoublingMeasure.{measure_ball_lt_one_iff, one_le_measure_ball_iff}` (§4.6),
  `IsDoublingMeasure.{measure_singleton, measure_closedBall_lt_top}` (§4.7), `measure_rhoBall_bounds`
  (§4.4, §4.7), `corollary3` (§4.6, §4.9), `massRadius_comparison` (§4.5), `massRadius_smul_comparison`
  (§4.1, §4.2, §4.10).
- **M03** (`Integrals.lean`): uses `lemma5a` (§4.7), `IsRhoSeparatedWith`, `isRhoSeparated_iff` (§4.1).
- **M04** (`Corona.lean`): uses `lemma11` (§4.2, `densityWith_eq_of_sandwich`), in its uniform form
  `lemma11 Cd ε hε η hη : ∃ R₀, 0 < R₀ ∧ ∀ μ, IsDoublingMeasure μ Cd → ∀ z r, R₀ ≤ r → …`, with `ε`
  explicit and no sign condition on `ε`.
- **Bridge** (`Bridge.lean`): uses `isSubharmonicWeight_iff_oc` (§4.7).
- **OC** (vendored, all proved): the names listed in the header, at the sections given there.
- **Mathlib**: as listed in the header.

Nothing from M05 (partition) or M06 (Lemma 15, cell potentials) is used.

## 6. Lean statements (verbatim copies of the scaffold files)

### 6.1 `MarcoMassanedaOrtega/Transfer.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Corona

/-!
# M08 (part 2) — Transfer between comparable weights

See `blueprint/M08_Regularization.md`, §4.1.  If `|φ - ψ| ≤ C` and `ρ_μ ≃ ρ_ν`, the spaces
`F^p_φ = F^p_ψ` and `ℓ^p_φ(Λ) = ℓ^p_ψ(Λ)` coincide with equivalent norms, so `Int`, `Samp`,
`ρ`-separation and finite unions of separated sequences are the same for both weights.
The densities need more: they are unchanged by a bounded rescaling of the radius function
(`densityWith_eq_of_comparable`), and by replacing `μ` by a measure `ν` that is asymptotically
equal to `μ` on large discs (`density_eq_of_sandwich`; this uses Lemma 11 of M04, `lemma11`).
The last section restates these facts in the forms used by M14–M19.

**Measurability.** The `F^p` part (`p < ∞`) needs `φ` and `ψ` measurable: `eLpNorm` is `∞` for a
function that is not `AEStronglyMeasurable`, and `f e^{-ψ}` need not be when `ψ` is an arbitrary
function with `|φ - ψ| ≤ C`.  The comparison lemmas (`fockNorm_le`, `exists_fockNorm_le`,
`memFock_iff`, `isSampling_iff`, `isInterpolating_iff`, `isSampling_iff_of_comparable`,
`isInterpolating_iff_of_comparable`) therefore assume `Measurable φ`, `Measurable ψ`; this was an
approved change of the frozen statements (NOTEBOOK I-01, blueprint M08 §7.1).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Comparable weights -/

/-- `(φ, μ)` and `(ψ, ν)` are *comparable with constant `C ≥ 1`*: `|φ - ψ| ≤ C` and
`C⁻¹ ρ_μ ≤ ρ_ν ≤ C ρ_μ`. -/
structure IsComparableWeight (φ : ℂ → ℝ) (μ : Measure ℂ) (ψ : ℂ → ℝ) (ν : Measure ℂ)
    (C : ℝ) : Prop where
  one_le : 1 ≤ C
  abs_sub_le : ∀ z, |φ z - ψ z| ≤ C
  massRadius_le : ∀ z, massRadius ν z ≤ C * massRadius μ z
  le_massRadius : ∀ z, massRadius μ z ≤ C * massRadius ν z

namespace IsComparableWeight

variable {φ ψ : ℂ → ℝ} {μ ν : Measure ℂ} {C : ℝ}

theorem symm (h : IsComparableWeight φ μ ψ ν C) : IsComparableWeight ψ ν φ μ C :=
  ⟨h.one_le, fun z ↦ by rw [abs_sub_comm]; exact h.abs_sub_le z, h.le_massRadius, h.massRadius_le⟩

theorem pos (h : IsComparableWeight φ μ ψ ν C) : 0 < C :=
  one_pos.trans_le h.one_le

/-- `e^{-ψ} ≤ e^C e^{-φ}` (from `φ - ψ ≤ C`). -/
theorem exp_neg_le (h : IsComparableWeight φ μ ψ ν C) (z : ℂ) :
    Real.exp (-ψ z) ≤ Real.exp C * Real.exp (-φ z) := by
  …

/-- `|v| e^{-ψ} ≤ e^C |v| e^{-φ}` in `ℝ≥0∞`. -/
theorem ofReal_norm_mul_exp_neg_le (h : IsComparableWeight φ μ ψ ν C) (x : ℝ) (hx : 0 ≤ x)
    (z : ℂ) :
    ENNReal.ofReal (x * Real.exp (-ψ z)) ≤
      ENNReal.ofReal (Real.exp C) * ENNReal.ofReal (x * Real.exp (-φ z)) := by
  …

/-- `σ_ν ≤ C² σ_μ`: the densities satisfy `ρ_ν⁻² ≤ C² ρ_μ⁻²`. -/
theorem sigmaMeasure_le (h : IsComparableWeight φ μ ψ ν C) :
    sigmaMeasure ν ≤ ENNReal.ofReal (C ^ 2) • sigmaMeasure μ := by
  …

/-- The case `p = ∞` of the comparison of norms (no measurability involved). -/
theorem fockNorm_top_le (h : IsComparableWeight φ μ ψ ν C) (f : ℂ → ℂ) :
    fockNorm ψ ν ∞ f ≤ ENNReal.ofReal (Real.exp C) * fockNorm φ μ ∞ f := by
  …

/-- The comparison of the `L^p(σ)` norms for `p < ∞`, under the measurability of `φ` and `ψ`
(needed: `eLpNorm` is `∞` for a non-`AEStronglyMeasurable` function). -/
theorem eLpNorm_le_of_measurable (h : IsComparableWeight φ μ ψ ν C) (hφ : Measurable φ)
    (hψ : Measurable ψ) {p : ℝ≥0∞} (hp : p ≠ ∞) (f : ℂ → ℂ) :
    eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p (sigmaMeasure ν) ≤
      ENNReal.ofReal (C ^ 2) ^ (1 / p).toReal * (ENNReal.ofReal (Real.exp C) *
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p (sigmaMeasure μ)) := by
  …

/-- `‖f‖_{F^p_ψ} ≤ (C²)^{1/p} e^C ‖f‖_{F^p_φ}` for `p < ∞`, `φ, ψ` measurable. -/
theorem fockNorm_le_of_ne_top (h : IsComparableWeight φ μ ψ ν C) (hφ : Measurable φ)
    (hψ : Measurable ψ) {p : ℝ≥0∞} (hp : p ≠ ∞) (f : ℂ → ℂ) :
    fockNorm ψ ν p f ≤
      ENNReal.ofReal (C ^ 2) ^ (1 / p).toReal * (ENNReal.ofReal (Real.exp C) * fockNorm φ μ p f) :=
          by
  simp only [fockNorm, hp, ↓reduceIte]
  exact h.eLpNorm_le_of_measurable hφ hψ hp f

/-- `fockNorm_le` (the weights must be measurable: without it `eLpNorm` of `f e^{-ψ}` may be `∞`;
M08 §7.1). -/
theorem fockNorm_le (h : IsComparableWeight φ μ ψ ν C) (hφ : Measurable φ)
    (hψ : Measurable ψ) {p : ℝ≥0∞} (hp : 1 ≤ p) (f : ℂ → ℂ) :
    fockNorm ψ ν p f ≤ ENNReal.ofReal (Real.exp C * C ^ 2) * fockNorm φ μ p f := by
  …

/-- `exists_fockNorm_le` (the weights must be measurable: without it `eLpNorm` of `f e^{-ψ}` may be
`∞`; M08 §7.1).  For `p = 0` the
constant is `1` (not `0`: `eLpNorm g 0 σ = ∞` if `g` is not `AEStronglyMeasurable`). -/
theorem exists_fockNorm_le (h : IsComparableWeight φ μ ψ ν C) (hφ : Measurable φ)
    (hψ : Measurable ψ) (p : ℝ≥0∞) :
    ∃ c : ℝ≥0, ∀ f : ℂ → ℂ, fockNorm ψ ν p f ≤ c * fockNorm φ μ p f := by
  …

/-- `memFock_iff` (the weights must be measurable: without it `eLpNorm` of `f e^{-ψ}` may be `∞`;
M08 §7.1). -/
theorem memFock_iff (h : IsComparableWeight φ μ ψ ν C) (hφ : Measurable φ)
    (hψ : Measurable ψ) (p : ℝ≥0∞) (f : ℂ → ℂ) : MemFock ψ ν p f ↔ MemFock φ μ p f := by
  …

theorem seqNorm_le (h : IsComparableWeight φ μ ψ ν C) (p : ℝ≥0∞) (Λ : Set ℂ) (v : ℂ → ℂ) :
    seqNorm ψ p Λ v ≤ ENNReal.ofReal (Real.exp C) * seqNorm φ p Λ v := by
  …

/-- Transfer of sampling, one direction, under the measurability of `φ` and `ψ`. -/
theorem isSampling_of_isSampling_of_measurable (h : IsComparableWeight φ μ ψ ν C)
    (hφ : Measurable φ) (hψ : Measurable ψ) {p : ℝ≥0∞} {Λ : Set ℂ}
    (hs : IsSampling φ μ p Λ) : IsSampling ψ ν p Λ := by
  …

/-- `isSampling_iff` (the weights must be measurable: without it `eLpNorm` of `f e^{-ψ}` may be `∞`;
M08 §7.1). -/
theorem isSampling_iff (h : IsComparableWeight φ μ ψ ν C) (hφ : Measurable φ)
    (hψ : Measurable ψ) (p : ℝ≥0∞) (Λ : Set ℂ) : IsSampling ψ ν p Λ ↔ IsSampling φ μ p Λ :=
  ⟨h.symm.isSampling_of_isSampling_of_measurable hψ hφ,
    h.isSampling_of_isSampling_of_measurable hφ hψ⟩

/-- Transfer of interpolation, one direction, under the measurability of `φ` and `ψ`. -/
theorem isInterpolating_of_isInterpolating_of_measurable (h : IsComparableWeight φ μ ψ ν C)
    (hφ : Measurable φ) (hψ : Measurable ψ) {p : ℝ≥0∞} {Λ : Set ℂ}
    (hi : IsInterpolating φ μ p Λ) : IsInterpolating ψ ν p Λ := by
  …

/-- `isInterpolating_iff` (the weights must be measurable: without it `eLpNorm` of `f e^{-ψ}` may be
`∞`; M08 §7.1). -/
theorem isInterpolating_iff (h : IsComparableWeight φ μ ψ ν C)
    (hφ : Measurable φ) (hψ : Measurable ψ) (p : ℝ≥0∞) (Λ : Set ℂ) :
    IsInterpolating ψ ν p Λ ↔ IsInterpolating φ μ p Λ :=
  ⟨h.symm.isInterpolating_of_isInterpolating_of_measurable hψ hφ,
    h.isInterpolating_of_isInterpolating_of_measurable hφ hψ⟩

end IsComparableWeight

/-! ## Separation only depends on `ρ` up to constants -/

theorem isRhoSeparatedWith_of_massRadius_le {μ ν : Measure ℂ} {C δ : ℝ} (hC : 0 < C)
    (h : ∀ z, massRadius ν z ≤ C * massRadius μ z) {Λ : Set ℂ} (hΛ : IsRhoSeparatedWith μ δ Λ) :
    IsRhoSeparatedWith ν (δ / C) Λ := by
  …

theorem isRhoSeparated_iff_of_massRadius_le {μ ν : Measure ℂ} {C : ℝ}
    (h₁ : ∀ z, massRadius ν z ≤ C * massRadius μ z) (h₂ : ∀ z, massRadius μ z ≤ C * massRadius ν z)
    (Λ : Set ℂ) : IsRhoSeparated ν Λ ↔ IsRhoSeparated μ Λ := by
  …

theorem isFiniteUnionRhoSeparated_iff_of_massRadius_le {μ ν : Measure ℂ} {C : ℝ}
    (h₁ : ∀ z, massRadius ν z ≤ C * massRadius μ z) (h₂ : ∀ z, massRadius μ z ≤ C * massRadius ν z)
    (Λ : Set ℂ) : IsFiniteUnionRhoSeparated ν Λ ↔ IsFiniteUnionRhoSeparated μ Λ := by
  …

/-! ## Comparable measures -/

/-- Comparable measures `a μ ≤ ν ≤ b μ` (with `μ` doubling) have comparable mass radii, with a
constant depending only on `Cd, a, b`. -/
theorem massRadius_comparison_of_comparable_measure (Cd : ℝ≥0) (a b : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ μ ν : Measure ℂ, IsDoublingMeasure μ Cd →
      ENNReal.ofReal a • μ ≤ ν → ν ≤ ENNReal.ofReal b • μ →
        ∀ z, massRadius ν z ≤ C * massRadius μ z ∧ massRadius μ z ≤ C * massRadius ν z := by
  …

/-- A measure comparable to a doubling measure is doubling. -/
theorem isDoublingWith_of_comparable_measure {μ ν : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingWith μ Cd) {a b : ℝ} (ha : 0 < a) (h₁ : ENNReal.ofReal a • μ ≤ ν) (h₂ : ν ≤
        ENNReal.ofReal b • μ) :
    IsDoublingWith ν (Cd * Real.toNNReal (b / a)) := by
  …

/-! ## Densities with respect to a general radius function -/

/-- The density quotient with respect to the measure `μ` and an arbitrary radius function `ρ`:
`#(Λ ∩ D̄(z, rρ(z))) / μ(D(z, rρ(z)))`. -/
def densityQuotWith (μ : Measure ℂ) (ρ : ℂ → ℝ) (Λ : Set ℂ) (r : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ((Λ ∩ closedBall z (r * ρ z)).encard : ℝ≥0∞) / μ (ball z (r * ρ z))

/-- `limsup_{r → ∞} sup_z` of `densityQuotWith`. -/
def upperDensityWith (μ : Measure ℂ) (ρ : ℂ → ℝ) (Λ : Set ℂ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ⨆ z : ℂ, densityQuotWith μ ρ Λ r z) atTop

/-- `liminf_{r → ∞} inf_z` of `densityQuotWith`. -/
def lowerDensityWith (μ : Measure ℂ) (ρ : ℂ → ℝ) (Λ : Set ℂ) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ⨅ z : ℂ, densityQuotWith μ ρ Λ r z) atTop

theorem upperDensity_eq_upperDensityWith (μ : Measure ℂ) (Λ : Set ℂ) :
    upperDensity μ Λ = upperDensityWith μ (massRadius μ) Λ := rfl

theorem lowerDensity_eq_lowerDensityWith (μ : Measure ℂ) (Λ : Set ℂ) :
    lowerDensity μ Λ = lowerDensityWith μ (massRadius μ) Λ := rfl

/-- Rescaling the radius inside the density quotient: `Q_{ρ'}(r, z) = Q_ρ(r ρ'(z)/ρ(z), z)`. -/
theorem densityQuotWith_eq_rescale (μ : Measure ℂ) {ρ : ℂ → ℝ} (ρ' : ℂ → ℝ) (Λ : Set ℂ)
    {z : ℂ} (hz : ρ z ≠ 0) (r : ℝ) :
    densityQuotWith μ ρ' Λ r z = densityQuotWith μ ρ Λ (r * ρ' z / ρ z) z := by
  …

/-- One half of `densityWith_eq_of_comparable`: if `ρ ≤ C ρ'` (so the `ρ'`-discs of radius `r`
are `ρ`-discs of radius `≥ r / C`), then `D⁺_{ρ'} ≤ D⁺_ρ` and `D⁻_ρ ≤ D⁻_{ρ'}`. -/
theorem densityWith_le_of_le {μ : Measure ℂ} {ρ ρ' : ℂ → ℝ} {C : ℝ} (hC : 0 < C)
    (hρ : ∀ z, 0 < ρ z) (h : ∀ z, ρ z ≤ C * ρ' z) (Λ : Set ℂ) :
    upperDensityWith μ ρ' Λ ≤ upperDensityWith μ ρ Λ ∧
      lowerDensityWith μ ρ Λ ≤ lowerDensityWith μ ρ' Λ := by
  …

/-- **Bounded rescaling of the radius does not change the densities**: if
`C⁻¹ ρ ≤ ρ' ≤ C ρ` with `ρ > 0`, then `limsup_r sup_z` and `liminf_r inf_z` of the density
quotients for `ρ` and `ρ'` coincide (the measure `μ` in the denominator is the same). -/
theorem densityWith_eq_of_comparable {μ : Measure ℂ} {ρ ρ' : ℂ → ℝ} {C : ℝ} (hC : 0 < C)
    (hρ : ∀ z, 0 < ρ z) (h₁ : ∀ z, ρ' z ≤ C * ρ z) (h₂ : ∀ z, ρ z ≤ C * ρ' z) (Λ : Set ℂ) :
    upperDensityWith μ ρ' Λ = upperDensityWith μ ρ Λ ∧
      lowerDensityWith μ ρ' Λ = lowerDensityWith μ ρ Λ := by
  …

/-- `x ≤ a y` implies `N / y ≤ a (N / x)` in `ℝ≥0∞` (for `a ≠ 0, ∞`). -/
theorem ENNReal_div_le_mul_div_of_le_mul {a x y : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ∞)
    (h : x ≤ a * y) (N : ℝ≥0∞) : N / y ≤ a * (N / x) := by
  …

/-- If `x ≤ (1 + η) y` for every `η > 0`, then `x ≤ y` (in `ℝ≥0∞`). -/
theorem ENNReal_le_of_forall_le_one_add_mul {x y : ℝ≥0∞}
    (h : ∀ η : ℝ, 0 < η → x ≤ ENNReal.ofReal (1 + η) * y) : x ≤ y := by
  …

/-- **Asymptotically equal measures have the same densities** (with the radius `ρ_μ`): if
`μ(D^{s-ε(s)}_μ(z)) ≤ ν(D^s_μ(z)) ≤ μ(D^{s+ε(s)}_μ(z))` with `ε(s) = o(s)`, then the densities
of `Λ` computed with `ν` and the radius `ρ_μ` equal those of `μ` (Lemma 11 of M04). -/
theorem densityWith_eq_of_sandwich {μ ν : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {ε : ℝ → ℝ} (hε : Tendsto (fun s ↦ ε s / s) atTop (𝓝 0))
    (hsand : ∀ (z : ℂ) (s : ℝ), 0 < s →
      μ (rhoBall μ z (s - ε s)) ≤ ν (rhoBall μ z s) ∧ ν (rhoBall μ z s) ≤ μ (rhoBall μ z (s + ε s)))
    (Λ : Set ℂ) :
    upperDensityWith ν (massRadius μ) Λ = upperDensity μ Λ ∧
      lowerDensityWith ν (massRadius μ) Λ = lowerDensity μ Λ := by
  …

/-- **Densities of comparable doubling measures** (Remark 5 in general form): if `ρ_ν ≃ ρ_μ` and
`ν` is asymptotically equal to `μ` on large discs, then `D^±_ν(Λ) = D^±_μ(Λ)` for every `Λ`. -/
theorem density_eq_of_sandwich {μ ν : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {C : ℝ} (h₁ : ∀ z, massRadius ν z ≤ C * massRadius μ z)
    (h₂ : ∀ z, massRadius μ z ≤ C * massRadius ν z)
    {ε : ℝ → ℝ} (hε : Tendsto (fun s ↦ ε s / s) atTop (𝓝 0))
    (hsand : ∀ (z : ℂ) (s : ℝ), 0 < s →
      μ (rhoBall μ z (s - ε s)) ≤ ν (rhoBall μ z s) ∧ ν (rhoBall μ z s) ≤ μ (rhoBall μ z (s + ε s)))
    (Λ : Set ℂ) :
    upperDensity ν Λ = upperDensity μ Λ ∧ lowerDensity ν Λ = lowerDensity μ Λ := by
  …

/-- **Densities for a multiple of the measure** (used in M19 for the weights `(1 ± ε) φ`):
`D^±_{cμ}(Λ) = c⁻¹ D^±_μ(Λ)`, although `ρ_{cμ} ≠ ρ_μ`. -/
theorem density_smul {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {c : ℝ}
    (hc : 0 < c) (Λ : Set ℂ) :
    upperDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * upperDensity μ Λ ∧
      lowerDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * lowerDensity μ Λ := by
  …

/-! ## Corollaries in the forms used downstream (M14–M19) -/

/-- `D⁺_{cμ}(Λ) = c⁻¹ D⁺_μ(Λ)` (first half of `density_smul`). -/
theorem upperDensity_smul {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {c : ℝ}
    (hc : 0 < c) (Λ : Set ℂ) :
    upperDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * upperDensity μ Λ :=
  (density_smul hμ hc Λ).1

/-- `D⁻_{cμ}(Λ) = c⁻¹ D⁻_μ(Λ)` (second half of `density_smul`). -/
theorem lowerDensity_smul {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {c : ℝ}
    (hc : 0 < c) (Λ : Set ℂ) :
    lowerDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * lowerDensity μ Λ :=
  (density_smul hμ hc Λ).2

/-- Separation does not depend on a scaling of the measure (`ρ_{cμ} ≃ ρ_μ`). -/
theorem isRhoSeparated_smul_iff {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {c : ℝ} (hc : 0 < c) (Λ : Set ℂ) :
    IsRhoSeparated (ENNReal.ofReal c • μ) Λ ↔ IsRhoSeparated μ Λ := by
  …

/-- Separation for comparable radius functions `C⁻¹ ρ₁ ≤ ρ₂ ≤ C ρ₁` (`C > 0` is necessary: for
`C = 0` the hypothesis only says `ρ₂ ≡ 0`). -/
theorem isRhoSeparated_iff_of_comparable {μ₁ μ₂ : Measure ℂ} {C : ℝ}
    (hρ : ∀ z, C⁻¹ * massRadius μ₁ z ≤ massRadius μ₂ z ∧ massRadius μ₂ z ≤ C * massRadius μ₁ z)
    (hC : 0 < C) (Λ : Set ℂ) : IsRhoSeparated μ₁ Λ ↔ IsRhoSeparated μ₂ Λ :=
  (isRhoSeparated_iff_of_massRadius_le (fun z ↦ (hρ z).2)
    (fun z ↦ (inv_mul_le_iff₀ hC).mp (hρ z).1) Λ).symm

/-- The hypotheses of `isSampling_iff_of_comparable` give `IsComparableWeight` with the
constant `max C 1`. -/
theorem isComparableWeight_of_comparable {φ₁ φ₂ : ℂ → ℝ} {μ₁ μ₂ : Measure ℂ} {C : ℝ}
    (hC : 0 < C) (hφ : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (hρ : ∀ z, C⁻¹ * massRadius μ₁ z ≤ massRadius μ₂ z ∧ massRadius μ₂ z ≤ C * massRadius μ₁ z) :
    IsComparableWeight φ₁ μ₁ φ₂ μ₂ (max C 1) where
  one_le := le_max_right _ _
  abs_sub_le z := (hφ z).trans (le_max_left _ _)
  massRadius_le z :=
    (hρ z).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (massRadius_nonneg μ₁ z))
  le_massRadius z := ((inv_mul_le_iff₀ hC).mp (hρ z).1).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (massRadius_nonneg μ₂ z))

/-- `isSampling_iff_of_comparable` (the weights must be measurable; M08 §7.1). -/
theorem isSampling_iff_of_comparable {φ₁ φ₂ : ℂ → ℝ} {μ₁ μ₂ : Measure ℂ} {C : ℝ}
    (hC : 0 < C) (hφ : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (hρ : ∀ z, C⁻¹ * massRadius μ₁ z ≤ massRadius μ₂ z ∧ massRadius μ₂ z ≤ C * massRadius μ₁ z)
    (hm₁ : Measurable φ₁) (hm₂ : Measurable φ₂) (p : ℝ≥0∞) (Λ : Set ℂ) :
    IsSampling φ₁ μ₁ p Λ ↔ IsSampling φ₂ μ₂ p Λ :=
  ((isComparableWeight_of_comparable hC hφ hρ).isSampling_iff hm₁ hm₂ p Λ).symm

/-- `isInterpolating_iff_of_comparable` (the weights must be measurable; M08 §7.1). -/
theorem isInterpolating_iff_of_comparable {φ₁ φ₂ : ℂ → ℝ} {μ₁ μ₂ : Measure ℂ}
    {C : ℝ} (hC : 0 < C) (hφ : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (hρ : ∀ z, C⁻¹ * massRadius μ₁ z ≤ massRadius μ₂ z ∧ massRadius μ₂ z ≤ C * massRadius μ₁ z)
    (hm₁ : Measurable φ₁) (hm₂ : Measurable φ₂) (p : ℝ≥0∞) (Λ : Set ℂ) :
    IsInterpolating φ₁ μ₁ p Λ ↔ IsInterpolating φ₂ μ₂ p Λ :=
  ((isComparableWeight_of_comparable hC hφ hρ).isInterpolating_iff hm₁ hm₂ p
    Λ).symm

end MMO
```

### 6.2 `MarcoMassanedaOrtega/Regularization.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Transfer
import MarcoMassanedaOrtega.Bridge
import MarcoMassanedaOrtega.Regularization.Kernel

/-!
# M08 (part 1) — Regularisation of the weight: Theorem 14 and Remark 5 (paper, pp. 876–879)

See `blueprint/M08_Regularization.md`.

**Construction (simplification of the paper's proof, NOTEBOOK).**  Instead of discretising `μ`
(Lemma 15) and smoothing the point masses, we smooth `μ` itself at the scale of `ρ`:
`ν = ∫ k_{s(ζ)}(· - ζ) dμ(ζ)`, where `k_s = OC.bumpKernel s` is a smooth radial probability
density supported in `D(0, s)` and `s(ζ) ∈ (ρ(ζ)/4, ρ(ζ)/2]` is a *dyadic* value
(`smoothingRadius`).  The potential of `k_s - δ₀` is compactly supported (`OC.bumpPot`), so
`ψ = φ + V` with `V(z) = ∫ G_{s(ζ)}(z - ζ) dμ(ζ)` (`OC.localPot`) satisfies `Δψ = ν`, and
`0 ≤ V ≤ C` by Lemma 5(a).  No moment cancellation, no partition and no far field are needed.
Since `s` takes locally finitely many values, the density of `ν` is locally a finite sum of
convolutions of finite measures with smooth compactly supported kernels, hence `C^∞`; and `ψ` is
then `C^∞` by Weyl's lemma (`contDiff_of_isSubharmonicWeight`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-- The smoothing radius `s(ζ) = 2^{⌊log₂ ρ(ζ)⌋ - 1} ∈ (ρ(ζ)/4, ρ(ζ)/2]`.  It is dyadic, so it
takes only finitely many values on each bounded set. -/
def smoothingRadius (μ : Measure ℂ) (ζ : ℂ) : ℝ :=
  (2 : ℝ) ^ (⌊Real.logb 2 (massRadius μ ζ)⌋ - 1)

/-- The density `w(x) = ∫ k_{s(ζ)}(x - ζ) dμ(ζ)` of the regularised Laplacian. -/
def smoothedDens (μ : Measure ℂ) (x : ℂ) : ℝ :=
  (OC.smoothedDensity μ (smoothingRadius μ) x).toReal

/-- The correction `V(z) = ∫ G_{s(ζ)}(z - ζ) dμ(ζ)`, with `ΔV = w dm - μ` and `0 ≤ V ≤ C`. -/
def smoothingPot (μ : Measure ℂ) (z : ℂ) : ℝ :=
  OC.localPot μ (smoothingRadius μ) z

variable {μ : Measure ℂ} {Cd : ℝ≥0}

/-- The dyadic index `⌊log₂ ρ(ζ)⌋`, so that `s(ζ) = 2^{index - 1}`. -/
def smoothingIndex (μ : Measure ℂ) (ζ : ℂ) : ℤ :=
  ⌊Real.logb 2 (massRadius μ ζ)⌋

/-- The piece `A_k = {ζ : ⌊log₂ ρ(ζ)⌋ = k}`, on which `s ≡ 2^{k-1}`. -/
def dyadicPiece (μ : Measure ℂ) (k : ℤ) : Set ℂ :=
  smoothingIndex μ ⁻¹' {k}

theorem smoothingRadius_eq_of_mem {k : ℤ} {ζ : ℂ} (hζ : ζ ∈ dyadicPiece μ k) :
    smoothingRadius μ ζ = (2 : ℝ) ^ (k - 1) := by
  …

theorem smoothingRadius_pos (ζ : ℂ) : 0 < smoothingRadius μ ζ :=
  zpow_pos two_pos _

theorem smoothingRadius_bounds (hμ : IsDoublingMeasure μ Cd) (ζ : ℂ) :
    massRadius μ ζ / 4 < smoothingRadius μ ζ ∧ smoothingRadius μ ζ ≤ massRadius μ ζ / 2 := by
  …

theorem measurable_smoothingIndex (hμ : IsDoublingMeasure μ Cd) :
    Measurable (smoothingIndex μ) :=
  Int.measurable_floor.comp
    ((Real.measurable_log.div_const _).comp hμ.continuous_massRadius.measurable)

theorem measurable_smoothingRadius (hμ : IsDoublingMeasure μ Cd) :
    Measurable (smoothingRadius μ) :=
  (measurable_from_top (f := fun k : ℤ ↦ (2 : ℝ) ^ (k - 1))).comp
    (measurable_smoothingIndex hμ)

theorem measurableSet_dyadicPiece (hμ : IsDoublingMeasure μ Cd) (k : ℤ) :
    MeasurableSet (dyadicPiece μ k) :=
  measurable_smoothingIndex hμ (measurableSet_singleton k)

theorem pairwiseDisjoint_dyadicPiece (μ : Measure ℂ) (T : Set ℤ) :
    T.Pairwise (Function.onFun Disjoint (dyadicPiece μ)) := fun _ _ _ _ hij ↦
  Disjoint.preimage _ (disjoint_singleton.2 hij)

/-- **Lemma A** (closed form): if `|x - ζ| ≤ s(ζ)` then `ρ(ζ) ≤ 2ρ(x)`, `2ρ(x) ≤ 3ρ(ζ)`,
`ρ(x) < 6 s(ζ)` and `s(ζ) ≤ ρ(x)`. -/
theorem smoothingRadius_local (hμ : IsDoublingMeasure μ Cd) {x ζ : ℂ}
    (h : dist x ζ ≤ smoothingRadius μ ζ) :
    massRadius μ ζ ≤ 2 * massRadius μ x ∧ 2 * massRadius μ x ≤ 3 * massRadius μ ζ ∧
      massRadius μ x < 6 * smoothingRadius μ ζ ∧ smoothingRadius μ ζ ≤ massRadius μ x := by
  …

/-- **Finiteness of the relevant pieces**: on a bounded set only finitely many dyadic indices
occur among the `ζ` whose smoothing disc reaches it. -/
theorem exists_finset_smoothingIndex (hμ : IsDoublingMeasure μ Cd) (R : ℝ) :
    ∃ F : Finset ℤ, ∀ x ∈ closedBall (0 : ℂ) R, ∀ ζ : ℂ, dist x ζ ≤ smoothingRadius μ ζ →
      smoothingIndex μ ζ ∈ F := by
  …

/-- Decomposition of a lintegral along the pieces. -/
theorem lintegral_eq_sum_dyadicPiece (hμ : IsDoublingMeasure μ Cd) {F : Finset ℤ}
    {f : ℂ → ℝ≥0∞} (hf : ∀ ζ, f ζ ≠ 0 → smoothingIndex μ ζ ∈ F) :
    ∫⁻ ζ, f ζ ∂μ = ∑ k ∈ F, ∫⁻ ζ in dyadicPiece μ k, f ζ ∂μ := by
  …

/-- Decomposition of a Bochner integral along the pieces. -/
theorem integral_eq_sum_dyadicPiece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hμ : IsDoublingMeasure μ Cd) {F : Finset ℤ} {f : ℂ → E}
    (hf : ∀ ζ, f ζ ≠ 0 → smoothingIndex μ ζ ∈ F)
    (hint : ∀ k ∈ F, IntegrableOn f (dyadicPiece μ k) μ) :
    ∫ ζ, f ζ ∂μ = ∑ k ∈ F, ∫ ζ in dyadicPiece μ k, f ζ ∂μ := by
  …

/-! ## The smoothed density -/

theorem smoothedDens_nonneg (x : ℂ) : 0 ≤ smoothedDens μ x := ENNReal.toReal_nonneg

theorem measurable_smoothedKernel (hμ : IsDoublingMeasure μ Cd) :
    Measurable (fun p : ℂ × ℂ ↦ OC.bumpKernel (smoothingRadius μ p.2) (p.1 - p.2)) := by
  …

/-- `W(x) ≤ 144/(π ρ(x)²)`; in particular `W(x) < ∞`. -/
theorem smoothedDensity_le (hμ : IsDoublingMeasure μ Cd) (x : ℂ) :
    OC.smoothedDensity μ (smoothingRadius μ) x ≤
      ENNReal.ofReal (144 / (Real.pi * massRadius μ x ^ 2)) := by
  …

theorem smoothedDensity_ne_top (hμ : IsDoublingMeasure μ Cd) (x : ℂ) :
    OC.smoothedDensity μ (smoothingRadius μ) x ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (smoothedDensity_le hμ x)

theorem ofReal_smoothedDens (hμ : IsDoublingMeasure μ Cd) (x : ℂ) :
    ENNReal.ofReal (smoothedDens μ x) = OC.smoothedDensity μ (smoothingRadius μ) x :=
  ENNReal.ofReal_toReal (smoothedDensity_ne_top hμ x)

theorem densityMeasure_smoothedDens (hμ : IsDoublingMeasure μ Cd) :
    densityMeasure (smoothedDens μ) =
      volume.withDensity (OC.smoothedDensity μ (smoothingRadius μ)) := by
  …

/-- `∫ f d(w dm) = ∫ f w dm` for a measurable `w ≥ 0`. -/
theorem integral_densityMeasure {w : ℂ → ℝ} (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z)
    (f : ℂ → ℝ) : ∫ z, f z ∂(densityMeasure w) = ∫ z, f z * w z := by
  …

/-- The smooth piece `w_k(x) = ∫_{A_k} k_{2^{k-1}}(x - ζ) dμ(ζ)`. -/
def pieceDens (μ : Measure ℂ) (k : ℤ) (x : ℂ) : ℝ :=
  ∫ ζ, OC.bumpKernel ((2 : ℝ) ^ (k - 1)) (x - ζ) ∂(μ.restrict (dyadicPiece μ k))

theorem pieceDens_nonneg (k : ℤ) (x : ℂ) : 0 ≤ pieceDens μ k x :=
  integral_nonneg fun _ ↦ OC.bumpKernel_nonneg (zpow_pos two_pos _) _

theorem contDiff_pieceDens (hμ : IsDoublingMeasure μ Cd) (k : ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (pieceDens μ k) := by
  …

theorem integrable_bumpKernel_comp_sub (hμ : IsDoublingMeasure μ Cd) {t : ℝ} (ht : 0 < t)
    (A : Set ℂ) (x : ℂ) :
    Integrable (fun ζ ↦ OC.bumpKernel t (x - ζ)) (μ.restrict A) := by
  …

theorem eventually_mem_closedBall_norm_add_one (x₀ : ℂ) :
    ∀ᶠ x in 𝓝 x₀, x ∈ closedBall (0 : ℂ) (‖x₀‖ + 1) := by
  …

/-- Locally, `W = ∑_{k ∈ F} w_k`. -/
theorem smoothedDensity_eq_sum (hμ : IsDoublingMeasure μ Cd) {R : ℝ} {F : Finset ℤ}
    (hF : ∀ x ∈ closedBall (0 : ℂ) R, ∀ ζ : ℂ, dist x ζ ≤ smoothingRadius μ ζ →
      smoothingIndex μ ζ ∈ F) {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) R) :
    OC.smoothedDensity μ (smoothingRadius μ) x = ∑ k ∈ F, ENNReal.ofReal (pieceDens μ k x) := by
  …

theorem smoothedDens_eq_sum (hμ : IsDoublingMeasure μ Cd) {R : ℝ} {F : Finset ℤ}
    (hF : ∀ x ∈ closedBall (0 : ℂ) R, ∀ ζ : ℂ, dist x ζ ≤ smoothingRadius μ ζ →
      smoothingIndex μ ζ ∈ F) {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) R) :
    smoothedDens μ x = ∑ k ∈ F, pieceDens μ k x := by
  …

theorem smoothedDens_eventuallyEq_sum (hμ : IsDoublingMeasure μ Cd) (x₀ : ℂ) :
    ∃ F : Finset ℤ, smoothedDens μ =ᶠ[𝓝 x₀] fun x ↦ ∑ k ∈ F, pieceDens μ k x := by
  …

theorem contDiff_smoothedDens (hμ : IsDoublingMeasure μ Cd) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothedDens μ) := by
  …

/-- `‖D^j w(x)‖ ≤ M_j 6^{j+2} ρ(x)^{-j-2}` from `‖D^j k_t‖ ≤ M_j t^{-j-2}`. -/
theorem norm_iteratedFDeriv_smoothedDens_le (hμ : IsDoublingMeasure μ Cd) {j : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hk : ∀ t : ℝ, 0 < t → ∀ y : ℂ,
      ‖iteratedFDeriv ℝ j (OC.bumpKernel t) y‖ ≤ M / t ^ (j + 2)) (x : ℂ) :
    ‖iteratedFDeriv ℝ j (smoothedDens μ) x‖ ≤ M * 6 ^ (j + 2) / massRadius μ x ^ (j + 2) := by
  …

/-- `W(x) ≥ (π ρ(x)²)⁻¹ μ(D(x, ρ(x)/10))`. -/
theorem smoothedDensity_ge (hμ : IsDoublingMeasure μ Cd) (x : ℂ) :
    ENNReal.ofReal (1 / (Real.pi * massRadius μ x ^ 2)) * μ (ball x (1 / 10 * massRadius μ x)) ≤
      OC.smoothedDensity μ (smoothingRadius μ) x := by
  …

/-- `w ≃ ρ_μ⁻²`, with constants depending only on `Cd`. -/
theorem smoothedDens_bounds (Cd : ℝ≥0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ x : ℂ,
      K⁻¹ / massRadius μ x ^ 2 ≤ smoothedDens μ x ∧ smoothedDens μ x ≤ K / massRadius μ x ^ 2 := by
  …

/-- `|∇w| ≲ ρ_μ⁻³` and `|∇²w| ≲ ρ_μ⁻⁴`, with constants depending only on `Cd` (the second bound
is used for Lemma 16, M20). -/
theorem smoothedDens_deriv_bounds (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ x : ℂ,
      ‖fderiv ℝ (smoothedDens μ) x‖ ≤ C / massRadius μ x ^ 3 ∧
        ‖iteratedFDeriv ℝ 2 (smoothedDens μ) x‖ ≤ C / massRadius μ x ^ 4 := by
  …

/-- **Sandwich for discs**:
`μ{ζ : D(ζ, s(ζ)) ⊆ D(a, t)} ≤ ν(D(a, t)) ≤ μ{ζ : D(ζ, s(ζ)) ∩ D(a, t) ≠ ∅}`,
with the two sets written as (measurable) inequalities. -/
theorem smoothed_ball_sandwich (hμ : IsDoublingMeasure μ Cd) (a : ℂ) (t : ℝ) :
    μ {ζ | dist ζ a + smoothingRadius μ ζ ≤ t} ≤ densityMeasure (smoothedDens μ) (ball a t) ∧
      densityMeasure (smoothedDens μ) (ball a t) ≤ μ {ζ | dist ζ a < t + smoothingRadius μ ζ} := by
  …

/-- `1 ≤ ν(D(z, 2ρ(z)))`. -/
theorem one_le_smoothed_ball (hμ : IsDoublingMeasure μ Cd) (z : ℂ) :
    1 ≤ densityMeasure (smoothedDens μ) (ball z (2 * massRadius μ z)) := by
  …

theorem smoothed_ball_lt_top (hμ : IsDoublingMeasure μ Cd) (z : ℂ) (r : ℝ) :
    densityMeasure (smoothedDens μ) (ball z r) < ∞ := by
  …

/-- Lower bound of `ν` on discs of radius `≤ ρ(a)` from the lower bound of the density. -/
theorem smoothed_ball_ge {K : ℝ} (hμ : IsDoublingMeasure μ Cd)
    (hK : ∀ x, K⁻¹ / massRadius μ x ^ 2 ≤ smoothedDens μ x) (hK0 : 0 < K) (a : ℂ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ massRadius μ a) :
    ENNReal.ofReal (K⁻¹ / (4 * massRadius μ a ^ 2) * (Real.pi * r ^ 2)) ≤
      densityMeasure (smoothedDens μ) (ball a r) := by
  …

/-- Upper bound of `ν` on discs of radius `≤ ρ(a)/2` from the upper bound of the density. -/
theorem smoothed_ball_le {K : ℝ} (hμ : IsDoublingMeasure μ Cd)
    (hK : ∀ x, smoothedDens μ x ≤ K / massRadius μ x ^ 2) (hK0 : 0 < K) (a : ℂ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ massRadius μ a / 2) :
    densityMeasure (smoothedDens μ) (ball a r) ≤
      ENNReal.ofReal (4 * K / massRadius μ a ^ 2 * (Real.pi * r ^ 2)) := by
  …

/-- **Asymptotic equality on large discs**: `μ(D^{s-ε(s)}(z)) ≤ ν(D^s(z)) ≤ μ(D^{s+ε(s)}(z))`
with `ε(s) = o(s)` depending only on `Cd` (here `ε(s) = (A/2)(2 + 2s)^{1-δ}`, Lemma 2). -/
theorem smoothed_rhoBall_sandwich (Cd : ℝ≥0) :
    ∃ ε : ℝ → ℝ, Tendsto (fun s ↦ ε s / s) atTop (𝓝 0) ∧ ∀ μ : Measure ℂ,
      IsDoublingMeasure μ Cd → ∀ (z : ℂ) (s : ℝ), 0 < s →
        μ (rhoBall μ z (s - ε s)) ≤ densityMeasure (smoothedDens μ) (rhoBall μ z s) ∧
          densityMeasure (smoothedDens μ) (rhoBall μ z s) ≤ μ (rhoBall μ z (s + ε s)) := by
  …

/-- `ν = w dm` is doubling, with a constant depending only on `Cd`. -/
theorem isDoublingMeasure_smoothed (Cd : ℝ≥0) :
    ∃ Cd' : ℝ≥0, ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      IsDoublingMeasure (densityMeasure (smoothedDens μ)) Cd' := by
  …

/-- `ρ_ν ≃ ρ_μ`, with a constant depending only on `Cd`. -/
theorem massRadius_smoothed (Cd : ℝ≥0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ,
      massRadius (densityMeasure (smoothedDens μ)) z ≤ C * massRadius μ z ∧
        massRadius μ z ≤ C * massRadius (densityMeasure (smoothedDens μ)) z := by
  …

/-! ## The correction potential -/


theorem ae_ne_of_isDoublingMeasure (hμ : IsDoublingMeasure μ Cd) (z : ℂ) : ∀ᵐ ζ ∂μ, ζ ≠ z := by
  …

theorem measurable_smoothingPot_integrand (hμ : IsDoublingMeasure μ Cd) (z : ℂ) :
    Measurable (fun ζ ↦ OC.bumpPot (smoothingRadius μ ζ) (z - ζ)) := by
  …

theorem smoothingPot_integrand_nonneg (hμ : IsDoublingMeasure μ Cd) (z : ℂ) :
    0 ≤ᵐ[μ] fun ζ ↦ OC.bumpPot (smoothingRadius μ ζ) (z - ζ) := by
  …

theorem smoothingPot_nonneg (hμ : IsDoublingMeasure μ Cd) (z : ℂ) : 0 ≤ smoothingPot μ z :=
  integral_nonneg_of_ae (smoothingPot_integrand_nonneg hμ z)

/-- `∫ G_{s(ζ)}(z - ζ) dμ(ζ) ≤ C(Cd)`, by Lemma 5(a). -/
theorem exists_lintegral_bumpPot_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ,
      ∫⁻ ζ, ENNReal.ofReal (OC.bumpPot (smoothingRadius μ ζ) (z - ζ)) ∂μ ≤ ENNReal.ofReal C := by
  …

theorem integrable_smoothingPot_integrand (hμ : IsDoublingMeasure μ Cd) (z : ℂ) :
    Integrable (fun ζ ↦ OC.bumpPot (smoothingRadius μ ζ) (z - ζ)) μ := by
  …

/-- `V ≤ C(Cd)` (the estimate `|ψ - φ| ≤ C` of Theorem 14), by Lemma 5(a). -/
theorem smoothingPot_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ, smoothingPot μ z ≤ C := by
  …

/-- The piece `V_k(z) = ∫_{A_k} G_{2^{k-1}}(z - ζ) dμ(ζ)` of the correction potential. -/
def piecePot (μ : Measure ℂ) (k : ℤ) (z : ℂ) : ℝ :=
  OC.localPot (μ.restrict (dyadicPiece μ k)) (fun _ ↦ (2 : ℝ) ^ (k - 1)) z

/-- Each piece `(μ|_{A_k}, 2^{k-1})` satisfies the hypotheses of the vendored local potentials
(constant, hence bounded, radius). -/
theorem isLocalPotData_piece (hμ : IsDoublingMeasure μ Cd) (k : ℤ) :
    OC.IsLocalPotData univ (μ.restrict (dyadicPiece μ k)) (fun _ ↦ (2 : ℝ) ^ (k - 1)) where
  isOpen := isOpen_univ
  measurable := measurable_const
  pos := fun _ _ ↦ zpow_pos two_pos _
  bdd := ⟨_, fun _ ↦ le_rfl⟩
  ball_subset := fun _ _ ↦ subset_univ _
  carried := by simp
  sFinite := by
  …

theorem continuous_piecePot (hμ : IsDoublingMeasure μ Cd) (k : ℤ) :
    Continuous (piecePot μ k) :=
  continuousOn_univ.mp (isLocalPotData_piece hμ k).continuousOn_localPot

/-- Locally, `V = ∑_{k ∈ F} V_k`. -/
theorem smoothingPot_eq_sum (hμ : IsDoublingMeasure μ Cd) {R : ℝ} {F : Finset ℤ}
    (hF : ∀ x ∈ closedBall (0 : ℂ) R, ∀ ζ : ℂ, dist x ζ ≤ smoothingRadius μ ζ →
      smoothingIndex μ ζ ∈ F) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    smoothingPot μ z = ∑ k ∈ F, piecePot μ k z := by
  …

theorem continuous_smoothingPot (hμ : IsDoublingMeasure μ Cd) : Continuous (smoothingPot μ) := by
  …

/-- **`ΔV = w dm - μ`** in the sense of distributions. -/
theorem integral_smoothingPot_mul_laplacian (hμ : IsDoublingMeasure μ Cd) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∫ z, smoothingPot μ z * Laplacian.laplacian χ z =
      (∫ z, χ z * smoothedDens μ z) - ∫ z, χ z ∂μ := by
  …

/-- `Δ(φ + V) = w dm`. -/
theorem isSubharmonicWeight_add_smoothingPot {φ : ℂ → ℝ} (hφ : IsSubharmonicWeight univ φ μ)
    (hμ : IsDoublingMeasure μ Cd) :
    IsSubharmonicWeight univ (fun z ↦ φ z + smoothingPot μ z) (densityMeasure (smoothedDens μ))
    where
  continuousOn := hφ.continuousOn.add (continuous_smoothingPot hμ).continuousOn
  finite_of_compact := fun K _ hK ↦ by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    exact (measure_mono hR).trans_lt (smoothed_ball_lt_top hμ 0 R)
  carried := by simp
  laplacian_eq := fun χ hχ hc _ ↦ by
    have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
    have hΔc := OC.continuous_laplacian hχ2
    have hΔs := OC.hasCompactSupport_laplacian hc
    have hi1 : Integrable (fun z ↦ φ z * Laplacian.laplacian χ z) :=
      (isSubharmonicWeight_iff_oc.1 hφ).integrable_mul isOpen_univ hΔc hΔs (subset_univ _)
    have hi2 : Integrable (fun z ↦ smoothingPot μ z * Laplacian.laplacian χ z) :=
      ((continuous_smoothingPot hμ).mul hΔc).integrable_of_hasCompactSupport hΔs.mul_left
    change ∫ z, (φ z + smoothingPot μ z) * Laplacian.laplacian χ z = _
    simp_rw [add_mul]
    rw [integral_add hi1 hi2, hφ.laplacian_eq χ hχ hc (subset_univ _),
      integral_smoothingPot_mul_laplacian hμ hχ2 hc,
      integral_densityMeasure (contDiff_smoothedDens hμ).continuous.measurable smoothedDens_nonneg]
    ring

/-! ## Smoothness of `ψ = φ + V`

Locally `ψ` is the logarithmic potential of a smooth compactly supported cut-off of `w` plus a
harmonic function (Weyl's lemma). -/

/-- The logarithmic potential `(2π)⁻¹ ∫ g(ζ) log |z - ζ| dm(ζ)` of a function `g`.  For `g`
continuous with compact support, `Δ (densityLogPot g) = g`
(`integral_densityLogPot_mul_laplacian`). -/
def densityLogPot (g : ℂ → ℝ) (z : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ ζ, g ζ * Real.log ‖z - ζ‖

/-- The logarithmic potential of a smooth compactly supported function is smooth: it is
`(2π)⁻¹ (g ⋆ log |·|)`, the convolution of `g` with a locally integrable function. -/
theorem contDiff_densityLogPot {g : ℂ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) : ContDiff ℝ (⊤ : ℕ∞) (densityLogPot g) := by
  …

/-- `Δ (densityLogPot g) = g` in the sense of distributions, for `g ≥ 0` continuous with compact
support. -/
theorem integral_densityLogPot_mul_laplacian {g : ℂ → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) (hg0 : ∀ z, 0 ≤ g z) {χ : ℂ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) :
    ∫ z, densityLogPot g z * Laplacian.laplacian χ z = ∫ z, χ z * g z := by
  …

/-- **Elliptic regularity for weights**: a weight whose Laplacian has a nonnegative `C^∞` density
is `C^∞`.  (`0 ≤ w` is needed: `densityMeasure w` only sees `max w 0`.) -/
theorem contDiff_of_isSubharmonicWeight {ψ w : ℂ → ℝ}
    (hψ : IsSubharmonicWeight univ ψ (densityMeasure w)) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw0 : ∀ z, 0 ≤ w z) : ContDiff ℝ (⊤ : ℕ∞) ψ := by
  …

/-- The regularised weight `ψ = φ + V` is `C^∞`. -/
theorem contDiff_add_smoothingPot {φ : ℂ → ℝ} (hφ : IsSubharmonicWeight univ φ μ)
    (hμ : IsDoublingMeasure μ Cd) : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ φ z + smoothingPot μ z) :=
  contDiff_of_isSubharmonicWeight (isSubharmonicWeight_add_smoothingPot hφ hμ)
    (contDiff_smoothedDens hμ) smoothedDens_nonneg

/-! ## Theorem 14 and Remark 5 -/

/-- The Lipschitz bound of the smoothed density at the scale `ρ_ν` (in `theorem14_regular`). -/
private theorem theorem14_regular_lipschitz {μ : Measure ℂ} {Cd Cd' : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) (hνd : IsDoublingMeasure (densityMeasure (smoothedDens μ)) Cd')
    {A η Cρ CD L K' : ℝ} (hA : 0 < A) (hη : 0 < η) (hCρ : 0 < Cρ) (hCD : 0 < CD)
    (hwc : ContDiff ℝ (⊤ : ℕ∞) (smoothedDens μ))
    (hD : ∀ y, ‖fderiv ℝ (smoothedDens μ) y‖ ≤ CD / massRadius μ y ^ 3)
    {z ζ : ℂ} (hcomp : ∀ y, massRadius μ z ≤ A * massRadius μ y * (1 + qdist μ z y) ^ η)
    (h1 : massRadius (densityMeasure (smoothedDens μ)) z ≤ Cρ * massRadius μ z)
    (hLdef : L = A * (1 + Cρ) ^ η) (hK'2 : CD * L ^ 3 * Cρ ^ 3 ≤ K')
    (hzζ : dist z ζ ≤ massRadius (densityMeasure (smoothedDens μ)) z) :
    |smoothedDens μ z - smoothedDens μ ζ| ≤
      K' * dist z ζ / massRadius (densityMeasure (smoothedDens μ)) z ^ 3 := by
  …

/-- **Theorem 14, uniform regular-class form**: `ψ = φ + V` is a regular weight whose constants
`Cd', K` depend only on `Cd`; `(φ, μ)` and `(ψ, w dm)` are comparable with a constant `C(Cd)`;
`w, ψ ∈ C^∞`, `|∇w| ≲ ρ_μ⁻³`; and `w dm` is asymptotically equal to `μ` on large discs. -/
theorem theorem14_regular (Cd : ℝ≥0) :
    ∃ (Cd' : ℝ≥0) (K C : ℝ) (ε : ℝ → ℝ), Tendsto (fun s ↦ ε s / s) atTop (𝓝 0) ∧
      ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
        IsRegularWeight (fun z ↦ φ z + smoothingPot μ z) (smoothedDens μ) Cd' K ∧
        IsComparableWeight φ μ (fun z ↦ φ z + smoothingPot μ z)
          (densityMeasure (smoothedDens μ)) C ∧
        ContDiff ℝ (⊤ : ℕ∞) (smoothedDens μ) ∧
        ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ φ z + smoothingPot μ z) ∧
        (∀ z, ‖fderiv ℝ (smoothedDens μ) z‖ ≤ C / massRadius μ z ^ 3) ∧
        ∀ (z : ℂ) (s : ℝ), 0 < s →
          μ (rhoBall μ z (s - ε s)) ≤ densityMeasure (smoothedDens μ) (rhoBall μ z s) ∧
            densityMeasure (smoothedDens μ) (rhoBall μ z s) ≤ μ (rhoBall μ z (s + ε s)) := by
  …

/-- **Remark 5** (p. 876): the regularisation does not change the densities of any `Λ`. -/
theorem remark5 (hμ : IsDoublingMeasure μ Cd) (Λ : Set ℂ) :
    upperDensity (densityMeasure (smoothedDens μ)) Λ = upperDensity μ Λ ∧
      lowerDensity (densityMeasure (smoothedDens μ)) Λ = lowerDensity μ Λ := by
  …

/-- **Theorem 14 and Remark 5** (paper, p. 876): regularisation of the weight.  There is a
subharmonic `ψ` with `|ψ - φ| ≤ C` whose Laplacian `ν = w dm` is doubling, with a smooth density
`w ≃ ρ_ψ⁻² ≃ ρ_φ⁻²` and `|∇w| ≲ ρ_φ⁻³`, and `ψ ∈ C^∞`; moreover `D^±_{Δψ}(Λ) = D^±_{Δφ}(Λ)` for
every `Λ`. -/
theorem theorem14 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) :
    ∃ (ψ w : ℂ → ℝ) (ν : Measure ℂ) (C : ℝ), 0 < C ∧
      ν = volume.withDensity (fun z ↦ ENNReal.ofReal (w z)) ∧ IsDoublingWeight ψ ν ∧
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ ContDiff ℝ (⊤ : ℕ∞) w ∧ (∀ z, |ψ z - φ z| ≤ C) ∧
      (∀ z, C⁻¹ * massRadius μ z ≤ massRadius ν z ∧ massRadius ν z ≤ C * massRadius μ z) ∧
      (∀ z, C⁻¹ / massRadius ν z ^ 2 ≤ w z ∧ w z ≤ C / massRadius ν z ^ 2) ∧
      (∀ z, ‖fderiv ℝ w z‖ ≤ C / massRadius μ z ^ 3) ∧
      ∀ Λ : Set ℂ, upperDensity ν Λ = upperDensity μ Λ ∧ lowerDensity ν Λ = lowerDensity μ Λ := by
  …

/-! ## Corollaries in the forms used downstream (M14, M15, M19) -/

/-- A regular weight comparable to a doubling weight, with the same densities (M14, M15). -/
theorem exists_isRegularWeight_comparable {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) :
    ∃ (ψ w : ℂ → ℝ) (Cd : ℝ≥0) (K C : ℝ), IsRegularWeight ψ w Cd K ∧ 0 < C ∧
      (∀ z, |ψ z - φ z| ≤ C) ∧
      (∀ z, C⁻¹ * massRadius μ z ≤ massRadius (densityMeasure w) z ∧
        massRadius (densityMeasure w) z ≤ C * massRadius μ z) ∧
      ∀ Λ : Set ℂ, upperDensity (densityMeasure w) Λ = upperDensity μ Λ ∧
        lowerDensity (densityMeasure w) Λ = lowerDensity μ Λ := by
  …

/-- **Regularisation and transfer** (Theorem 14 and Remark 5, M19): a regular weight with the same
interpolating and sampling sequences (every `p`), the same `ρ`-separated sequences and the same
densities. -/
theorem exists_regularWeight_transfer (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) :
    ∃ (ψ w : ℂ → ℝ) (Cd : ℝ≥0) (K : ℝ), IsRegularWeight ψ w Cd K ∧
      (∀ p Λ, IsInterpolating φ μ p Λ ↔ IsInterpolating ψ (densityMeasure w) p Λ) ∧
      (∀ p Λ, IsSampling φ μ p Λ ↔ IsSampling ψ (densityMeasure w) p Λ) ∧
      (∀ Λ, IsRhoSeparated μ Λ ↔ IsRhoSeparated (densityMeasure w) Λ) ∧
      ∀ Λ, upperDensity (densityMeasure w) Λ = upperDensity μ Λ ∧
        lowerDensity (densityMeasure w) Λ = lowerDensity μ Λ := by
  …

end MMO
```

## 7. Implementation notes

- **File order.** `Transfer.lean` (imports `Corona`, for `lemma11`; `Corona` imports only
  `Integrals`, so there is no cycle) → `Regularization.lean` (imports `Transfer`, `Bridge`).
- **Using the vendored local potentials with an unbounded radius.** Never apply `OC.IsLocalPotData`
  to `(μ, smoothingRadius μ)` directly (`bdd` fails). Work with the pieces `μ_k = μ.restrict A_k`
  and constant radii `2^{k−1}` (§4.3, §4.7), and prove once a private helper lemma (to be written; not
  part of the scaffold) `∀ R, ∃ F : Finset ℤ, ∀ k ∉ F, ∀ ζ ∈ A_k, ∀ x ∈ ball 0 R, 2^{k−1} ≤ ‖x − ζ‖`
  (finiteness of `K_U`); everything else (smoothness, the derivative bounds, `V = ∑ V_k`, the weak
  Laplacian) is a finite sum over `F` on `ball 0 R`. Do not use the `OC.*_plane` lemmas of
  `Doubling/Export.lean` (they assume bounded `ρ`).
- **The field `logSmall` of `OC.IsLocalPotData` for `μ_k`.** From `lemma5a` and `measure_rhoBall_bounds` as in §4.7; it is convenient
  to prove it once for `μ` (it is monotone in the measure).
- **Smoothness.** `smoothedDens μ x = ∑_{k∈F} (1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ_k] k_{2^{k−1}}) x`
  on `ball 0 R`; `HasCompactSupport.contDiff_convolution_right` gives `ContDiff ℝ ⊤` (its `n : ℕ∞`
  is coerced, take `n = ⊤`).
- **Derivative bounds.** For `fderiv` use `HasFDerivAt.fderiv` of the convolution
  (`hasFDerivAt_convolution_right_with_param` with `P = Unit`-like trivial parameter, or the direct
  `hasFDerivAt_integral_of_dominated_of_fderiv_le`), then the scaling `k_t = t⁻² k₁(·/t)` (`OC.kernel_scale`)
  to bound `‖D k_t‖ ≤ M₁ t⁻³`. For `iteratedFDeriv ℝ 2` iterate (`iteratedFDeriv_succ_eq_comp_left`,
  `norm_iteratedFDeriv_fderiv`).
- **`toReal`.** `smoothedDens μ = (OC.smoothedDensity …).toReal`; the upper bound of §4.4 shows the
  `ℝ≥0∞` value is finite, so `ENNReal.ofReal (smoothedDens μ x) = OC.smoothedDensity μ s x`
  (`ENNReal.ofReal_toReal`); use this to identify `densityMeasure (smoothedDens μ)` with
  `volume.withDensity (OC.smoothedDensity μ s)`.
- **Densities.** `densityQuot μ = densityQuotWith μ (massRadius μ)` is definitional. For the window
  argument use `Filter.limsup_eq_iInf_iSup` (and its dual for `liminf`), `Filter.eventually_atTop`
  and `iSup₂_le`; everything is in the complete lattice `ℝ≥0∞`. ENNReal arithmetic:
  `ENNReal.div_le_div_left`, `ENNReal.mul_inv`, `ENNReal.mul_iSup`, `ENNReal.mul_iInf_of_ne`,
  `ENNReal.tsum_mul_left`, `ENNReal.mul_rpow_of_nonneg`.
- **Generic lemmas.** `massRadius_nonneg` and `massRadius_antitone_measure` are M02's; do not re-prove
  them in `Transfer.lean`.
- **Smoothness of `ψ`.** Write `densityLogPot` as `(2π)⁻¹ * (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] L)`
  (`open scoped Convolution` for the notation; the identity is `simp [densityLogPot, convolution_def]`).
  Use `HarmonicAt.analyticAt h` (root namespace; dot notation on `h : InnerProductSpace.HarmonicAt f x`
  does not find it) and then `.contDiffAt`. `OC.harmonicOnNhd_of_weakHarmonic` and
  `OC.integral_logPotential_mul_laplacian` take test functions in `C^∞` (`ContDiff ℝ (⊤ : ℕ∞)`), which
  is what `IsSubharmonicWeight.laplacian_eq` provides, so `integral_densityLogPot_mul_laplacian` is
  stated for `C^∞` test functions.
- **Corollaries (§4.10).** `IsDoublingWeight.doubling` is `∃ Cd, IsDoublingWith μ Cd`; destructure
  `theorem14_regular` as `⟨Cd', K, C, ε, -, h⟩` and `h φ μ hφ hd` as
  `⟨hreg, hcomp, hw, hψ, hD, hsand⟩`.

### 7.1 Implementation notes for `Transfer.lean` (formal proof, branch `impl/im-transfer`)

**Status.** 17 of the 24 frozen statements are proved; the other 7 are **false as stated** and keep
their `sorry` (below). Every proved theorem depends only on `propext`, `Classical.choice`,
`Quot.sound` and on upstream `sorry`s: `massRadius_nonneg`, `massRadius_antitone_measure`,
`massRadius_smul_comparison`, `IsDoublingMeasure.{smul, massRadius_pos, one_le_measure_ball_iff}` (M02)
and `lemma11` (M04). `isRhoSeparated_iff` (M03) is not used: `IsRhoSeparated μ Λ` is definitionally
`∃ δ, 0 < δ ∧ IsRhoSeparatedWith μ δ Λ`.

**False frozen statements: measurability of the weights.** `IsComparableWeight φ μ ψ ν C` says
nothing about the measurability of `φ, ψ`, and in this Mathlib `eLpNorm g p μ = ∞` whenever `g` is
not `AEStronglyMeasurable` (also for `p = 0`); `eLpNorm_mono` needs the measurability of the smaller
function. Counterexample: `μ = ν = volume` (so `ρ_μ = ρ_ν ≡ π^{-1/2}`, `σ = π·volume`), `C = 1`,
`φ = |z|²`, `ψ = φ + 1_V` with `V ⊂ ℂ` not Lebesgue measurable. All four fields of
`IsComparableWeight φ μ ψ ν 1` hold. For an entire `f ≢ 0`, `f e^{-ψ}` is not a.e. equal to a
measurable function (otherwise `e^{-1_V} = (f e^{-ψ}) e^{φ}/f` a.e. would make `V` null-measurable),
so `fockNorm ψ ν p f = ∞` for every `p < ∞` and `F^p_ψ = {0}`. Hence:
- `fockNorm_le` (`p = 1`, `f = 1`: left side `∞`, right side `e·π²`), `exists_fockNorm_le`
  (`p = 2`, `f = 1`), `memFock_iff` (`f = 1`, `p = 2`) are false;
- `isSampling_iff` (`p = 2`, `Λ = ∅`: `IsSampling ψ ν 2 ∅` holds since `F^2_ψ = {0}`, while
  `IsSampling φ μ 2 ∅` fails for `f = 1`) and `isInterpolating_iff` (`p = 2`, `Λ = {0}`, `v = 1`:
  no `f ∈ F^2_ψ = {0}` interpolates it, while constants interpolate in `F^2_φ`) are false;
- `isSampling_iff_of_comparable`, `isInterpolating_iff_of_comparable` are false by the same example.

The `p = ∞` cases are true without measurability (`fockNorm_top_le`). **Proposed correction**: add
`(hφ : Measurable φ) (hψ : Measurable ψ)` to the five `IsComparableWeight.*` lemmas and
`(hm₁ : Measurable φ₁) (hm₂ : Measurable φ₂)` to the two `*_of_comparable` lemmas (every consumer has
continuous weights: `IsDoublingWeight.weight.continuousOn`, `IsRegularWeight.doublingWeight`, so
`continuousOn_univ.mp … |>.measurable`). An alternative is a field `measurable_sub :
Measurable (fun z ↦ φ z - ψ z)` of `IsComparableWeight` (this is all the proof uses; it would have to be
supplied by `theorem14_regular`). The corrected statements are **proved** under the names
`IsComparableWeight.{fockNorm_le_of_measurable, exists_fockNorm_le_of_measurable,
memFock_iff_of_measurable, isSampling_iff_of_measurable, isInterpolating_iff_of_measurable}`,
`isSampling_iff_of_comparable_of_measurable`, `isInterpolating_iff_of_comparable_of_measurable`
(measurability hypotheses inserted after `h`, resp. after `hρ`), so after the statement change each frozen
proof is one line. Downstream (`exists_regularWeight_transfer` in `Regularization.lean`, M14, M15, M19)
must then pass the measurability of the two weights.

**Deviations from §4.1–§4.2.**
- `exists_fockNorm_le`: the constant for `p = 0` is not `0` (`0 · ∞ = 0` but `eLpNorm g 0 σ = ∞` for
  non-measurable `g`); one formula `c = (C²)^{(1/p).toReal} e^C` covers every `p < ∞`
  (`(1/0).toReal = 0`). The core estimate is `eLpNorm_le_of_measurable`: if `f e^{-φ}` is not
  `AEStronglyMeasurable` for `σ_μ` the right side is `∞`; otherwise
  `f e^{-ψ} = (f e^{-φ}) e^{φ-ψ}` is, and it transfers to `σ_ν` through
  `eLpNorm_mono_measure` (no measurability needed) and `eLpNorm_smul_measure_of_ne_top`
  (needs it for `σ_μ`), with `σ_ν ≤ C² σ_μ` (`sigmaMeasure_le`, `withDensity_smul'`, `withDensity_mono`).
- `isRhoSeparated_iff_of_massRadius_le` works with the definitions directly (no `isRhoSeparated_iff`).
- `densityWith_eq_of_comparable`: instead of `limsup_eq_iInf_iSup` and windows `[r/C, rC]`, the
  one-sided lemma `densityWith_le_of_le` (`ρ ≤ Cρ'`, `ρ > 0` ⟹ `D⁺_{ρ'} ≤ D⁺_ρ` and
  `D⁻_ρ ≤ D⁻_{ρ'}`) compares the sets of eventual bounds in `Filter.limsup_eq` / `Filter.liminf_eq`
  (`sInf_le_sInf`, `sSup_le_sSup`): an eventual bound `F_ρ(t) ≤ a` for `t ≥ R` gives
  `F_{ρ'}(r) ≤ a` for `r ≥ max(CR, 0)`, since `Q_{ρ'}(r,z) = Q_ρ(rρ'(z)/ρ(z), z)`
  (`densityQuotWith_eq_rescale`) and `rρ'(z)/ρ(z) ≥ r/C ≥ R`. Only the lower bound
  `ρ'/ρ ≥ C⁻¹` is used in each direction; the theorem applies the lemma twice.
- `densityWith_eq_of_sandwich`: the pointwise comparison is the helper
  `ENNReal_div_le_mul_div_of_le_mul` (`x ≤ a y ⟹ N/y ≤ a (N/x)`), used symmetrically for
  `μ(D^s) ≤ (1+η)ν(D^s)` and `ν(D^s) ≤ (1+η)μ(D^s)`; the limit `η → 0` is
  `ENNReal_le_of_forall_le_one_add_mul` (`ge_of_tendsto` along `𝓝[>] 0`).
- `density_smul`: `densityQuot (c'μ) Λ r z = c'⁻¹ · densityQuotWith μ ρ_{c'μ} Λ r z`, then
  `ENNReal.mul_iSup` / `mul_iInf_of_ne`, `ENNReal.limsup_const_mul_of_ne_top` /
  `liminf_const_mul_of_ne_zero_of_ne_top`, and `densityWith_eq_of_comparable`.
- `isRhoSeparated_smul_iff` is derived from `isRhoSeparated_iff_of_massRadius_le` directly (it precedes
  `isRhoSeparated_iff_of_comparable` in the file).

**Auxiliary declarations added** (all in `Transfer.lean`): `IsComparableWeight.{pos, exp_neg_le,
ofReal_norm_mul_exp_neg_le, sigmaMeasure_le, fockNorm_top_le, eLpNorm_le_of_measurable,
fockNorm_le_of_ne_top, isSampling_of_isSampling_of_measurable,
isInterpolating_of_isInterpolating_of_measurable}`, the seven `*_of_measurable` corrected forms
listed above, `isComparableWeight_of_comparable` (the hypotheses of `*_of_comparable` give
`IsComparableWeight … (max C 1)`), `densityQuotWith_eq_rescale`, `densityWith_le_of_le`,
`ENNReal_div_le_mul_div_of_le_mul`, `ENNReal_le_of_forall_le_one_add_mul`.

No new problem of the paper was found in this part (the transfer of the spaces in Remark 5 concerns
continuous weights, where the measurability issue does not arise).

### 7.2 Implementation notes for `Regularization.lean` (formal proof, branch `impl/im-regular`)

**Status.** All 24 frozen statements are proved; no statement changed
(`scripts/check_statements.py scaffold-reviewed .`). `theorem14` is character-identical to
`comparator/statements.lean`. Axioms: `propext`, `Classical.choice`, `Quot.sound`, plus `sorryAx`
coming only from the upstream `lemma5a` (M03, still `sorry`), which enters through
`exists_lintegral_bumpPot_le` (the uniform bound `V ≤ C`, and the integrability of
`ζ ↦ G_{s(ζ)}(z − ζ)` used to split `V` into pieces). Hence `smoothingPot_le`,
`continuous_smoothingPot`, `integral_smoothingPot_mul_laplacian`,
`isSubharmonicWeight_add_smoothingPot`, `contDiff_add_smoothingPot`, `theorem14_regular`,
`theorem14` and the two corollaries depend on `lemma5a`; everything else (density bounds and
smoothness, derivative bounds, sandwiches, doubling of `ν`, `ρ_ν ≃ ρ_μ`, `remark5`, the elliptic
regularity lemmas) is `sorry`-free (`lemma11` and all of M02 are proved).

**New file** `MarcoMassanedaOrtega/Regularization/Kernel.lean` (general analysis, no reference to
`μ`'s doubling): `integral_comp_sub_eq_convolution`, `contDiff_integral_comp_sub`,
`hasFDerivAt_integral_comp_sub`, `fderiv_integral_comp_sub`,
`norm_iteratedFDeriv_integral_comp_sub_le` (for `ν` locally finite and `g` smooth with compact
support, `‖D^n(∫ g(· − ζ) dν)(x)‖ ≤ ∫ ‖D^n g(x − ζ)‖ dν(ζ)`, by induction on `n`, generalising the
target space), `bumpKernel_eq_comp` (`k_t = t⁻² k_1(t⁻¹ ·)`, from `OC.kernel_scale`),
`tsupport_bumpKernel_subset`, `iteratedFDeriv_bumpKernel_eq_zero` (outside `D̄(0, t)`),
`exists_norm_iteratedFDeriv_bumpKernel_le` (`‖D^j k_t‖ ≤ M_j t^{−j−2}`, via
`iteratedFDeriv_const_smul_apply`, `ContinuousLinearMap.iteratedFDeriv_comp_right`,
`norm_compContinuousLinearMap_le`).

**Deviations from §4.3–§4.9.**
- *Pieces.* `A_k := dyadicPiece μ k = smoothingIndex μ ⁻¹' {k}` with
  `smoothingIndex μ ζ = ⌊log₂ ρ(ζ)⌋` (fibres, so `s ≡ 2^{k−1}` on `A_k` by `rfl`-rewriting,
  disjointness and measurability are immediate). The finiteness helper is
  `exists_finset_smoothingIndex`: `∀ R, ∃ F, ∀ x ∈ D̄(0,R), ∀ ζ, |x − ζ| ≤ s(ζ) → ⌊log₂ ρ(ζ)⌋ ∈ F`,
  with `F = Icc ⌊log₂(2m/3)⌋ ⌊log₂(2M)⌋` (`m = min ρ` on the compact disc, `M = ρ(0) + R` by the
  Lipschitz bound) and the closed form of Lemma A (`smoothingRadius_local`:
  `|x − ζ| ≤ s(ζ) ⟹ ρ(ζ) ≤ 2ρ(x)`, `2ρ(x) ≤ 3ρ(ζ)`, `ρ(x) < 6s(ζ)`, `s(ζ) ≤ ρ(x)`). Integrals are
  split with `lintegral_eq_sum_dyadicPiece` / `integral_eq_sum_dyadicPiece`
  (`lintegral_biUnion_finset`, `integral_biUnion_finset`), not with `Measure.sum`.
- *`w`.* `pieceDens μ k x = ∫_{A_k} k_{2^{k−1}}(x − ζ) dμ`; `smoothedDens_eq_sum`: `w = ∑_{k∈F} w_k`
  on `D̄(0,R)`. This also gives `W(x) < ∞`, but the identification
  `densityMeasure w = volume.withDensity W` (`densityMeasure_smoothedDens`) uses the explicit upper
  bound `W(x) ≤ 144/(πρ(x)²)` (`smoothedDensity_le`). Lower bound: `smoothedDensity_ge`,
  `W(x) ≥ (πρ(x)²)⁻¹ μ(D(x, ρ(x)/10))` (on `D(x, ρ(x)/10)`: `s(ζ) ≤ ρ(x)` and `|x − ζ| < s(ζ)/2`);
  `K = max(1, 144/π, π/c₀)`, `c₀ = A⁻¹ min(10^{−γ}, 10^{−1/γ})`.
- *Derivatives.* `HasCompactSupport.hasFDerivAt_convolution_right` needs an invariant measure, so
  the derivative of `w_k` is computed by `hasFDerivAt_integral_of_dominated_of_fderiv_le` (bound
  `M · 1_{D̄(x₀, T+1)}`, `tsupport g ⊆ D̄(0,T)`); `contDiff_integral_comp_sub` still uses Mathlib's
  `HasCompactSupport.contDiff_convolution_right` (no invariance needed). Both bounds of
  `smoothedDens_deriv_bounds` come from one lemma, `norm_iteratedFDeriv_smoothedDens_le`
  (`‖D^j w(x)‖ ≤ M_j 6^{j+2} ρ(x)^{−j−2}`), with `j = 1` (`norm_iteratedFDeriv_one`) and `j = 2`;
  the pointwise bound is `‖D^j k_{s(ζ)}(x − ζ)‖ ≤ M_j 6^{j+2}ρ(x)^{−j−2} 1_{D̄(x, ρ(x))}(ζ)` and
  `μ(D̄(x, ρ(x))) = 1`. `C = 216 M₁ + 1296 M₂ + 1`.
- *Sandwich.* As in §4.5 (`lintegral_lintegral_swap`, joint measurability as in
  `OC.IsLocalPotData.measurable_kernel_prod` with `measurable_smoothingRadius`); the identity
  `∫ k_s(x − ζ) dx = 1` is `OC.integral_kernel_bump_sub`.
- *Doubling of `ν`* (`isDoublingMeasure_smoothed`) uses three regimes and **no** `ε(s)/s → 0`, no
  `corollary3`: (i) `t ≥ ρ(a)`: `ν(D(a,2t)) ≤ μ(D(a, 4t + ρ(a))) ≤ μ(D(a, 2⁴·t/3)) ≤ C_d⁴ μ(D(a,t/3))
  ≤ C_d⁴ ν(D(a,t))` (the sandwich; `D(a, t/3) ⊆ F(a,t)` since `s(ζ) ≤ (ρ(a) + |ζ − a|)/2`);
  (ii) `t < ρ(a)/4`: `w ≤ 4K/ρ(a)²` on `D(a,2t)` and `w ≥ K⁻¹/(4ρ(a)²)` on `D(a,t)` (Lipschitz
  `ρ`; `smoothed_ball_le`, `smoothed_ball_ge`), ratio `64K²`; (iii) `ρ(a)/4 ≤ t < ρ(a)`:
  `ν(D(a,2t)) ≤ μ(D(a, 5ρ(a))) ≤ C_d³` and `ν(D(a,t)) ≥ ν(D(a, ρ(a)/4)) ≥ π/(64K)`.
  `C_d' = C_d⁴ + 64K² + 64 C_d³ K/π`. `ν ≠ 0` and `ν(D) < ∞` from `one_le_smoothed_ball`
  (`ν(D(z, 2ρ(z))) ≥ μ(D(z, ρ(z))) = 1`) and `smoothed_ball_lt_top`.
- *`massRadius_smoothed`* with `C = 4K`, directly from the definition of `massRadius` as an
  infimum (`csInf_le`, `le_csInf`), without the doubling of `ν`: `ρ_ν ≤ 2ρ_μ` by
  `one_le_smoothed_ball`, and `ν(D(z, ρ(z)/(4K))) ≤ π/(4K) < 1` by `smoothed_ball_le`.
- *`smoothed_rhoBall_sandwich`*: `ε(S) = (A/2)(2 + 2S)^{1−δ}` as in §4.5; `ε(S)/S → 0` by
  comparison with `(A/2)4^{1−δ} S^{−δ}` for `S ≥ 1`.
- *`V`.* `smoothingPot_nonneg` needs only `μ{z} = 0` (`ae_ne_of_isDoublingMeasure`).
  `exists_lintegral_bumpPot_le` is the pattern of `OC.exists_localPot_le` with
  `log(s²/|z−ζ|²) ≤ 2 log(2ρ(z)/|z − ζ|)` on `{|z − ζ| < s(ζ)} ⊆ D(z, ρ(z))` and `lemma5a`
  (`C = (2π)⁻¹C₅ + (4π)⁻¹C₀ + 1`); it gives both `smoothingPot_le` and
  `integrable_smoothingPot_integrand`. `piecePot μ k = OC.localPot (μ|_{A_k}) (const 2^{k−1})`,
  `isLocalPotData_piece` (the field `logSmall` from **`OC.logSmall_plane`** for `μ` and
  monotonicity in the measure; `locFin` from `measure_closedBall_lt_top`), `smoothingPot_eq_sum`.
- *`integral_smoothingPot_mul_laplacian`*: `∫ V_k Δχ = ∫ χ w_k − ∫_{A_k} χ dμ`, using
  `OC.smoothedDensity (μ|_{A_k}) (const) = ofReal ∘ w_k` and the helper `integral_densityMeasure`
  (`∫ f d(w dm) = ∫ f w` for measurable `w ≥ 0`, via `integral_withDensity_eq_integral_smul`).
- *Elliptic regularity* exactly as §4.8 (`ContDiffBump` with `rIn = ‖z₀‖ + 1`, `rOut = 2rIn`).
- *Lipschitz field of `theorem14_regular`*: the lower bound `ρ_μ(y) ≥ ρ_μ(z)/L` on
  `D̄(z, C_ρ ρ_μ(z))` uses the second inequality of `massRadius_comparison`
  (`L = A(1 + C_ρ)^η`) instead of `corollary3`. `K' = max(1, K C_ρ², C_D L³ C_ρ³)`,
  `C = max(1, C_V, C_ρ, C_D)`; `theorem14` uses `max K' C`.
- *`exists_regularWeight_transfer`* passes the measurability of `φ`
  (`hφ.weight.continuousOn` + `continuousOn_univ`) and of `ψ = φ + V` (`ψ ∈ C^∞`) to the corrected
  `IsComparableWeight.{isSampling_iff, isInterpolating_iff}` (NOTEBOOK I-01).

**Hypotheses of frozen statements.** None is unused in Lean. One is logically redundant:
`hμ` of `measurable_smoothingRadius` (only the continuity of `massRadius μ` is used, which holds
for every measure, `continuous_massRadius_any`). (`hg0` of `integral_densityLogPot_mul_laplacian`
is used, but could be removed by splitting `g = g⁺ − g⁻`.)

No new problem of the paper was found in this part (the route of §1.1 [NOTEBOOK S] works as
planned; the doubling of `ν` is simpler than the paper's, see above).
