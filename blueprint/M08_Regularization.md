# M08 — Regularisation of the weight (Theorem 14, Remark 5) and transfer between comparable weights

**Lean files:** `MarcoMassanedaOrtega/Regularization.lean` (Theorem 14, Remark 5, the smoothing
construction), `MarcoMassanedaOrtega/Transfer.lean` (comparable weights; densities with respect to a
general radius function).

**Paper:** §2.2, pp. 876–879: Theorem 14, Remark 5, the proof of Theorem 14 (pp. 877–879). Lemma 15
(p. 876) belongs to M06 and is **not** used here.

**Statements covered.** `theorem14` (main statement, exact copy of `comparator/statements.lean`),
`theorem14_regular` (uniform regular-class form), `remark5`; the transfer lemmas
`IsComparableWeight.{fockNorm_le, exists_fockNorm_le, memFock_iff, seqNorm_le, isSampling_iff,
isInterpolating_iff}`, `isRhoSeparated_iff_of_massRadius_le`,
`isFiniteUnionRhoSeparated_iff_of_massRadius_le`; the density lemmas `densityWith_eq_of_comparable`
(bounded rescaling of `ρ`), `densityWith_eq_of_sandwich`, `density_eq_of_sandwich`, `density_smul`
(`D^±_{cμ} = c⁻¹ D^±_μ`).

**Depends on.**
- **M02** (`Doubling/Basic.lean`, core API): `IsDoublingWeight.isDoublingMeasure`,
  `IsDoublingWeight.exists_isDoublingMeasure`, `IsDoublingMeasure.{measure_ball_pos,
  measure_closedBall_lt_top, isLocallyFiniteMeasure, measure_singleton, massRadius_pos,
  measure_ball_massRadius, measure_ball_lt_one_iff, one_le_measure_ball_iff, lipschitzWith_massRadius,
  continuous_massRadius, sigmaFinite, smul}`, `measure_rhoBall_bounds`, `corollary3`, `massRadius_comparison`, `massRadius_smul_comparison`.
- **M03** (`Integrals.lean`, core API): `lemma5a`, `IsRhoSeparatedWith`, `isRhoSeparated_iff`.
- **M04**: Lemma 11 in the uniform form of §7 (proposed name `lemma11`); used only in
  `densityWith_eq_of_sandwich` (hence `remark5` and the density part of `theorem14`).
- **Nothing from M05 (partition) or M06 (cell potentials, Lemma 15)** — see §3.1.
- **Vendored OC** (`OrtegaCerdaMultipliers/Potential/{Weyl,Local,Radial,Fundamental}.lean`, all proved):
  `OC.bumpKernel`, `OC.contDiff_bumpKernel`, `OC.bumpKernel_nonneg`, `OC.bumpKernel_eq_zero`,
  `OC.integral_bumpKernel`, `OC.bumpKernel_le`, `OC.le_bumpKernel`, `OC.hasCompactSupport_bumpKernel`,
  `OC.measurable_bumpKernel`, `OC.kernel_scale`, `OC.bumpPot`, `OC.bumpPot_nonneg`,
  `OC.bumpPot_eq_zero`, `OC.exists_bumpPot_le`, `OC.smoothedDensity`, `OC.localPot`,
  `OC.IsLocalPotData`, `OC.IsLocalPotData.continuousOn_localPot`,
  `OC.IsLocalPotData.integral_localPot_mul_laplacian`, `OC.lintegral_ofReal_bumpKernel_le_one`,
  `OC.IsSubharmonicWeight.integrable_mul`; bridge `MMO.isSubharmonicWeight_iff_oc`.
- **Mathlib** (names checked by `grep` in `.lake/packages/mathlib/Mathlib`):
  `HasCompactSupport.contDiff_convolution_right` (no invariance of the measure needed: it is in the
  `WithParam` section of `Analysis/Calculus/ContDiff/Convolution.lean`),
  `hasFDerivAt_convolution_right_with_param`, `hasFDerivAt_integral_of_dominated_of_fderiv_le`,
  `ContDiff.sum`, `ContDiffAt.congr_of_eventuallyEq`, `contDiff_iff_contDiffAt`,
  `Convex.norm_image_sub_le_of_norm_fderiv_le`, `lintegral_lintegral_swap`, `lintegral_sum_measure`,
  `integral_sum_measure`, `Measure.restrict_iUnion`, `withDensity_mono`, `withDensity_smul'`,
  `integral_withDensity_eq_integral_toReal_smul`, `eLpNorm_mono`, `eLpNorm_mono_measure`,
  `eLpNorm_smul_measure_of_ne_top`, `eLpNorm_const_smul_le`, `Real.sInf_nonneg`, `csInf_le_csInf`,
  `ENNReal.mul_iSup`, `ENNReal.mul_iInf_of_ne`, `ENNReal.limsup_const_mul_of_ne_top`,
  `ENNReal.liminf_const_mul_of_ne_zero_of_ne_top`, `limsup_le_limsup`, `Real.logb`, `Int.floor`.

**Used by.**
- **M19** (Theorems A and B for general weights): `theorem14_regular` (regularise `φ`, then apply the
  regular-weight theorems), `IsComparableWeight.{isSampling_iff, isInterpolating_iff}`,
  `isRhoSeparated_iff_of_massRadius_le`, `isFiniteUnionRhoSeparated_iff_of_massRadius_le`, `remark5`
  (the densities of every `Λ'`), `density_smul` (densities for `(1 ± ε) μ`).
- **M14** (Theorems 35, 36 are stated for general weights): regularise `φ` and `(1+ε)φ`; the
  regularisations `φ + V_μ` and `(1+ε)φ + V_{(1+ε)μ}` of the two weights are comparable to `φ`,
  resp. `(1+ε)φ`, so `IsComparableWeight.*` transfers `Int`/`Samp`.
- **M20**: `theorem14_regular` (`Δφ̃ ≳ ρ⁻²`), `smoothedDens_bounds`, `smoothedDens_deriv_bounds` (for
  Lemma 16), `massRadius_comparison_of_comparable_measure`, `isDoublingWith_of_comparable_measure`.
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
- **[NOTEBOOK D] `ψ ∈ C^∞`.** We prove that `Δψ = w dm` with `w ∈ C^∞` and the bounds, which is all
  that is used (README §4). (`ψ ∈ C^∞` also holds: `ψ − u` is harmonic for any smooth local solution
  `u` of `Δu = w`, by Weyl's lemma.)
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
- Generic measure lemmas (`zero_le_massRadius`, `massRadius_antitone_measure`,
  `massRadius_comparison_of_comparable_measure`, `isDoublingWith_of_comparable_measure`) are in
  `Transfer.lean` with distinctive names, to avoid clashes with M02 at merge time; they may be moved to
  M02 later.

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

**`zero_le_massRadius`.** `massRadius μ z = sInf S` with `S ⊆ (0, ∞)`; `Real.sInf_nonneg` (which also
covers `S = ∅`, `sInf ∅ = 0`).

**`IsComparableWeight.symm`.** Swap the two radius fields; `|ψ − φ| = |φ − ψ|`.

**`fockNorm_le`** (`1 ≤ p`). Pointwise `e^{−ψ(z)} ≤ e^C e^{−φ(z)}` (from `ψ ≥ φ − C`).
- `p = ∞`: `⨆_z ofReal(|f|e^{−ψ}) ≤ ofReal(e^C) ⨆_z ofReal(|f|e^{−φ})` (`ENNReal.mul_iSup`), and
  `e^C ≤ e^C C²` as `C ≥ 1`.
- `p < ∞`: (i) **`σ_ν ≤ C² σ_μ`**: the densities satisfy `(ρ_ν(z)²)⁻¹ ≤ C²(ρ_μ(z)²)⁻¹` for every `z`.
  Indeed if `ρ_ν(z) = 0` the left side is `0` (`0⁻¹ = 0`); if `ρ_ν(z) > 0` then `ρ_μ(z) > 0` (else
  `ρ_ν(z) ≤ Cρ_μ(z) = 0`), and `ρ_μ ≤ Cρ_ν` gives `ρ_μ² ≤ C²ρ_ν²`; both radii are `≥ 0`
  (`zero_le_massRadius`). Hence `withDensity_mono`. (ii) `eLpNorm g p σ_ν ≤ eLpNorm g p (C²σ_μ)`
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
side is `≤ 0 ≤ |a − b|` (`zero_le_massRadius`).

**`isRhoSeparated_iff_of_massRadius_le`.** If `C > 0`: apply the previous lemma both ways
(`isRhoSeparated_iff` of M03 to pass to `IsRhoSeparatedWith`; `δ/C > 0`). If `C ≤ 0`: `ρ_ν ≤ Cρ_μ ≤ 0`
and `ρ_μ ≤ Cρ_ν ≤ 0`, so both radius functions vanish and both sides hold with `δ = 1`.
**`isFiniteUnionRhoSeparated_iff_of_massRadius_le`**: apply this to each `Λ_i`.

**`massRadius_antitone_measure`.** `S_μ = {r > 0 : 1 ≤ μ(D(z,r))} ⊆ S_ν` since `μ ≤ ν`; `S_μ ≠ ∅` by
`hz`; `S_ν` is bounded below by `0`. `csInf_le_csInf`.

**`massRadius_comparison_of_comparable_measure`.** Put `μ_a = ofReal a • μ`, `μ_b = ofReal b • μ`.
`μ_a` is doubling (`IsDoublingMeasure.smul`) so `S_{μ_a}(z) ≠ ∅` and `μ_a ≤ ν` gives
`ρ_ν ≤ ρ_{μ_a} ≤ A(a) ρ_μ` (`massRadius_antitone_measure`, `massRadius_smul_comparison Cd a`). Then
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

**`densityWith_eq_of_sandwich`.** Fix `η > 0`. Apply Lemma 11 (§7) to `|ε|` (`|ε(s)|/s → 0`) and `η`:
there is `s₀ > 0` with, for all `s ≥ s₀` and all `z`,
`μ(D^{s+|ε(s)|}(z)) ≤ (1+η)μ(D^s(z))` and `μ(D^s(z)) ≤ (1+η)μ(D^{s−|ε(s)|}(z))`. With the hypothesis and
monotonicity of `t ↦ μ(D^t(z))`:
`ν(D^s(z)) ≤ μ(D^{s+ε(s)}(z)) ≤ μ(D^{s+|ε(s)|}(z)) ≤ (1+η)μ(D^s(z))` and
`μ(D^s(z)) ≤ (1+η)μ(D^{s−|ε(s)|}(z)) ≤ (1+η)μ(D^{s−ε(s)}(z)) ≤ (1+η)ν(D^s(z))`.
Write `N = #(Λ ∩ D̄^s(z))`. In `ℝ≥0∞`, for `a = 1 + η` (`a ≠ 0, ∞`):
`N/ν(D^s) ≤ N/(a⁻¹μ(D^s)) = a·N/μ(D^s)` and `N/ν(D^s) ≥ N/(aμ(D^s)) = a⁻¹ N/μ(D^s)`
(`ENNReal.div_le_div_left`, `ENNReal.mul_inv`; these hold also when `μ(D^s) ∈ {0, ∞}`). So for
`s ≥ s₀` and all `z`: `a⁻¹ Q_μ(s,z) ≤ Q_ν(s,z) ≤ a Q_μ(s,z)` where `Q_ν = densityQuotWith ν (massRadius μ) Λ`.
Take `⨆_z` / `⨅_z` (`ENNReal.mul_iSup`, `ENNReal.mul_iInf_of_ne`) and `limsup`/`liminf`
(`ENNReal.limsup_const_mul_of_ne_top`, `ENNReal.liminf_const_mul_of_ne_zero_of_ne_top`, and
eventual inequalities `limsup_le_limsup`): `a⁻¹ D⁺_μ ≤ D⁺_{ν,ρ_μ} ≤ a D⁺_μ` and the same for `D⁻`.
Let `η → 0`: if `D⁺_μ = ∞` both are `∞`; otherwise `(1+η)D⁺_μ → D⁺_μ` (`ENNReal.Tendsto.mul_const`).

**`density_eq_of_sandwich`.** `upperDensity ν Λ = upperDensityWith ν ρ_ν Λ`
`= upperDensityWith ν ρ_μ Λ` (`densityWith_eq_of_comparable` with `ρ = ρ_μ > 0`
(`massRadius_pos`), `ρ' = ρ_ν`, `h₁`, `h₂`) `= upperDensity μ Λ` (`densityWith_eq_of_sandwich`).
Same for `lowerDensity`.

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
are σ-finite). Now `0 ≤ g_B ≤ 1` (`OC.lintegral_ofReal_bumpKernel_le_one`); `g_B(ζ) = 1` if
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

### 4.8 Theorem 14 and Remark 5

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
- `ContDiff`, `‖Dw‖ ≤ C_D/ρ_μ³ ≤ C/ρ_μ³`, and the sandwich are the lemmas above.

**`remark5`.** `density_eq_of_sandwich` with `massRadius_smoothed` (`h₁, h₂`) and
`smoothed_rhoBall_sandwich`.

**`theorem14`.** Obtain `Cd` from `hφ.doubling`. Apply `theorem14_regular Cd`; take `ψ = φ + V`,
`w = smoothedDens μ`, `ν = densityMeasure w` (definitionally `volume.withDensity (ofReal ∘ w)`), and
`C = max(K', C)` (≥ 1). Then: `IsDoublingWeight ψ ν` (first field of the regular class);
`|ψ − φ| ≤ C`; `C⁻¹ρ_μ ≤ ρ_ν` from `ρ_μ ≤ Cρ_ν`, and `ρ_ν ≤ Cρ_μ`; `C⁻¹/ρ_ν² ≤ w ≤ C/ρ_ν²`;
`‖Dw‖ ≤ C/ρ_μ³`; the densities by `remark5`.

## 5. Interface: needed from other modules

Only one statement is needed beyond the core API, from **M04** (Lemma 11, uniform form). Proposed
name and exact statement:

```lean
/-- **Lemma 11** (p. 874), uniform form: for `ε(s) = o(s)` and `η > 0` there is `s₀` depending only
on `Cd, ε, η` such that `μ(D^{s+ε(s)}(z)) ≤ (1+η) μ(D^s(z))` and `μ(D^s(z)) ≤ (1+η) μ(D^{s-ε(s)}(z))`
for all `s ≥ s₀`, all `z` and all doubling `μ` with constant `Cd`. -/
theorem lemma11 (Cd : ℝ≥0) {ε : ℝ → ℝ} (hε : Tendsto (fun s ↦ ε s / s) atTop (𝓝 0)) (η : ℝ)
    (hη : 0 < η) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (s : ℝ), s₀ ≤ s →
      μ (rhoBall μ z (s + ε s)) ≤ ENNReal.ofReal (1 + η) * μ (rhoBall μ z s) ∧
        μ (rhoBall μ z s) ≤ ENNReal.ofReal (1 + η) * μ (rhoBall μ z (s - ε s))
```

Uniformity in `μ` comes from Lemma 12: the projected measure `ν_z` on `ℝ⁺` is doubling with constant
`≤ K·C_μ` (`K` absolute), and the one-dimensional reverse-doubling exponent `γ` of Lemma 1 for `ν_z`
depends only on that constant, so `μ(D^{s+ε} \ D^s)/μ(D^s) ≤ K'(ε(s)/s)^γ` with `K', γ` depending only
on `Cd`. If M04 states Lemma 11 only for positive `ε`, apply it to `|ε| + 1` (still `o(s)`); for
negative `ε` the inequalities are implied by monotonicity.

**Nothing from M05 (partition) or M06 (Lemma 15, cell potentials) is used.** README §3 (M06 "shared
by Theorems 14, 17, 41") and the dependency graph (`M05 ── M06 ─┬─ M08`) should be updated: M08
depends on M02, M03, M04 (Lemma 11 only) and the vendored OC potentials.

## 6. Lean statements (verbatim copy of the scaffold)

### 6.1 `Transfer.lean`

```lean
import MarcoMassanedaOrtega.Integrals

/-!
# M08 (part 2) — Transfer between comparable weights

See `blueprint/M08_Regularization.md`, §4.1.  If `|φ - ψ| ≤ C` and `ρ_μ ≃ ρ_ν`, the spaces
`F^p_φ = F^p_ψ` and `ℓ^p_φ(Λ) = ℓ^p_ψ(Λ)` coincide with equivalent norms, so `Int`, `Samp`,
`ρ`-separation and finite unions of separated sequences are the same for both weights.
The densities need more: they are unchanged by a bounded rescaling of the radius function
(`densityWith_eq_of_comparable`), and by replacing `μ` by a measure `ν` that is asymptotically
equal to `μ` on large discs (`density_eq_of_sandwich`; this uses Lemma 11 of M04).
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

theorem zero_le_massRadius (μ : Measure ℂ) (z : ℂ) : 0 ≤ massRadius μ z := sorry

namespace IsComparableWeight

variable {φ ψ : ℂ → ℝ} {μ ν : Measure ℂ} {C : ℝ}

theorem symm (h : IsComparableWeight φ μ ψ ν C) : IsComparableWeight ψ ν φ μ C := sorry

/-- `‖f‖_{F^p_ψ} ≤ e^C C² ‖f‖_{F^p_φ}` for `p ≥ 1`. -/
theorem fockNorm_le (h : IsComparableWeight φ μ ψ ν C) {p : ℝ≥0∞} (hp : 1 ≤ p) (f : ℂ → ℂ) :
    fockNorm ψ ν p f ≤ ENNReal.ofReal (Real.exp C * C ^ 2) * fockNorm φ μ p f := sorry

/-- For every `p` (with a `p`-dependent constant). -/
theorem exists_fockNorm_le (h : IsComparableWeight φ μ ψ ν C) (p : ℝ≥0∞) :
    ∃ c : ℝ≥0, ∀ f : ℂ → ℂ, fockNorm ψ ν p f ≤ c * fockNorm φ μ p f := sorry

theorem memFock_iff (h : IsComparableWeight φ μ ψ ν C) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    MemFock ψ ν p f ↔ MemFock φ μ p f := sorry

theorem seqNorm_le (h : IsComparableWeight φ μ ψ ν C) (p : ℝ≥0∞) (Λ : Set ℂ) (v : ℂ → ℂ) :
    seqNorm ψ p Λ v ≤ ENNReal.ofReal (Real.exp C) * seqNorm φ p Λ v := sorry

theorem isSampling_iff (h : IsComparableWeight φ μ ψ ν C) (p : ℝ≥0∞) (Λ : Set ℂ) :
    IsSampling ψ ν p Λ ↔ IsSampling φ μ p Λ := sorry

theorem isInterpolating_iff (h : IsComparableWeight φ μ ψ ν C) (p : ℝ≥0∞) (Λ : Set ℂ) :
    IsInterpolating ψ ν p Λ ↔ IsInterpolating φ μ p Λ := sorry

end IsComparableWeight

/-! ## Separation only depends on `ρ` up to constants -/

theorem isRhoSeparatedWith_of_massRadius_le {μ ν : Measure ℂ} {C δ : ℝ} (hC : 0 < C)
    (h : ∀ z, massRadius ν z ≤ C * massRadius μ z) {Λ : Set ℂ} (hΛ : IsRhoSeparatedWith μ δ Λ) :
    IsRhoSeparatedWith ν (δ / C) Λ := sorry

theorem isRhoSeparated_iff_of_massRadius_le {μ ν : Measure ℂ} {C : ℝ}
    (h₁ : ∀ z, massRadius ν z ≤ C * massRadius μ z) (h₂ : ∀ z, massRadius μ z ≤ C * massRadius ν z)
    (Λ : Set ℂ) : IsRhoSeparated ν Λ ↔ IsRhoSeparated μ Λ := sorry

theorem isFiniteUnionRhoSeparated_iff_of_massRadius_le {μ ν : Measure ℂ} {C : ℝ}
    (h₁ : ∀ z, massRadius ν z ≤ C * massRadius μ z) (h₂ : ∀ z, massRadius μ z ≤ C * massRadius ν z)
    (Λ : Set ℂ) : IsFiniteUnionRhoSeparated ν Λ ↔ IsFiniteUnionRhoSeparated μ Λ := sorry

/-! ## Comparable measures -/

/-- A larger measure has a smaller mass radius. -/
theorem massRadius_antitone_measure {μ ν : Measure ℂ} (h : μ ≤ ν) {z : ℂ}
    (hz : ∃ r : ℝ, 0 < r ∧ 1 ≤ μ (ball z r)) : massRadius ν z ≤ massRadius μ z := sorry

/-- Comparable measures `a μ ≤ ν ≤ b μ` (with `μ` doubling) have comparable mass radii, with a
constant depending only on `Cd, a, b`. -/
theorem massRadius_comparison_of_comparable_measure (Cd : ℝ≥0) (a b : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ μ ν : Measure ℂ, IsDoublingMeasure μ Cd →
      ENNReal.ofReal a • μ ≤ ν → ν ≤ ENNReal.ofReal b • μ →
        ∀ z, massRadius ν z ≤ C * massRadius μ z ∧ massRadius μ z ≤ C * massRadius ν z := sorry

/-- A measure comparable to a doubling measure is doubling. -/
theorem isDoublingWith_of_comparable_measure {μ ν : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingWith μ Cd) {a b : ℝ} (ha : 0 < a) (h₁ : ENNReal.ofReal a • μ ≤ ν) (h₂ : ν ≤ ENNReal.ofReal b • μ) :
    IsDoublingWith ν (Cd * Real.toNNReal (b / a)) := sorry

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
    upperDensity μ Λ = upperDensityWith μ (massRadius μ) Λ := sorry

theorem lowerDensity_eq_lowerDensityWith (μ : Measure ℂ) (Λ : Set ℂ) :
    lowerDensity μ Λ = lowerDensityWith μ (massRadius μ) Λ := sorry

/-- **Bounded rescaling of the radius does not change the densities**: if
`C⁻¹ ρ ≤ ρ' ≤ C ρ` with `ρ > 0`, then `limsup_r sup_z` and `liminf_r inf_z` of the density
quotients for `ρ` and `ρ'` coincide (the measure `μ` in the denominator is the same). -/
theorem densityWith_eq_of_comparable {μ : Measure ℂ} {ρ ρ' : ℂ → ℝ} {C : ℝ} (hC : 0 < C)
    (hρ : ∀ z, 0 < ρ z) (h₁ : ∀ z, ρ' z ≤ C * ρ z) (h₂ : ∀ z, ρ z ≤ C * ρ' z) (Λ : Set ℂ) :
    upperDensityWith μ ρ' Λ = upperDensityWith μ ρ Λ ∧
      lowerDensityWith μ ρ' Λ = lowerDensityWith μ ρ Λ := sorry

/-- **Asymptotically equal measures have the same densities** (with the radius `ρ_μ`): if
`μ(D^{s-ε(s)}_μ(z)) ≤ ν(D^s_μ(z)) ≤ μ(D^{s+ε(s)}_μ(z))` with `ε(s) = o(s)`, then the densities
of `Λ` computed with `ν` and the radius `ρ_μ` equal those of `μ` (Lemma 11 of M04). -/
theorem densityWith_eq_of_sandwich {μ ν : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {ε : ℝ → ℝ} (hε : Tendsto (fun s ↦ ε s / s) atTop (𝓝 0))
    (hsand : ∀ (z : ℂ) (s : ℝ), 0 < s →
      μ (rhoBall μ z (s - ε s)) ≤ ν (rhoBall μ z s) ∧ ν (rhoBall μ z s) ≤ μ (rhoBall μ z (s + ε s)))
    (Λ : Set ℂ) :
    upperDensityWith ν (massRadius μ) Λ = upperDensity μ Λ ∧
      lowerDensityWith ν (massRadius μ) Λ = lowerDensity μ Λ := sorry

/-- **Densities of comparable doubling measures** (Remark 5 in general form): if `ρ_ν ≃ ρ_μ` and
`ν` is asymptotically equal to `μ` on large discs, then `D^±_ν(Λ) = D^±_μ(Λ)` for every `Λ`. -/
theorem density_eq_of_sandwich {μ ν : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {C : ℝ} (hC : 0 < C) (h₁ : ∀ z, massRadius ν z ≤ C * massRadius μ z)
    (h₂ : ∀ z, massRadius μ z ≤ C * massRadius ν z)
    {ε : ℝ → ℝ} (hε : Tendsto (fun s ↦ ε s / s) atTop (𝓝 0))
    (hsand : ∀ (z : ℂ) (s : ℝ), 0 < s →
      μ (rhoBall μ z (s - ε s)) ≤ ν (rhoBall μ z s) ∧ ν (rhoBall μ z s) ≤ μ (rhoBall μ z (s + ε s)))
    (Λ : Set ℂ) :
    upperDensity ν Λ = upperDensity μ Λ ∧ lowerDensity ν Λ = lowerDensity μ Λ := sorry

/-- **Densities for a multiple of the measure** (used in M19 for the weights `(1 ± ε) φ`):
`D^±_{cμ}(Λ) = c⁻¹ D^±_μ(Λ)`, although `ρ_{cμ} ≠ ρ_μ`. -/
theorem density_smul {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {c : ℝ}
    (hc : 0 < c) (Λ : Set ℂ) :
    upperDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * upperDensity μ Λ ∧
      lowerDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * lowerDensity μ Λ := sorry

end MMO
```

### 6.2 `Regularization.lean`

```lean
import MarcoMassanedaOrtega.Transfer
import MarcoMassanedaOrtega.Bridge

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
convolutions of finite measures with smooth compactly supported kernels, hence `C^∞`.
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

theorem smoothingRadius_bounds (hμ : IsDoublingMeasure μ Cd) (ζ : ℂ) :
    massRadius μ ζ / 4 < smoothingRadius μ ζ ∧ smoothingRadius μ ζ ≤ massRadius μ ζ / 2 := sorry

theorem measurable_smoothingRadius (hμ : IsDoublingMeasure μ Cd) :
    Measurable (smoothingRadius μ) := sorry

/-! ## The smoothed density -/

theorem contDiff_smoothedDens (hμ : IsDoublingMeasure μ Cd) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothedDens μ) := sorry

/-- `w ≃ ρ_μ⁻²`, with constants depending only on `Cd`. -/
theorem smoothedDens_bounds (Cd : ℝ≥0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ x : ℂ,
      K⁻¹ / massRadius μ x ^ 2 ≤ smoothedDens μ x ∧ smoothedDens μ x ≤ K / massRadius μ x ^ 2 :=
  sorry

/-- `|∇w| ≲ ρ_μ⁻³` and `|∇²w| ≲ ρ_μ⁻⁴`, with constants depending only on `Cd` (the second bound
is used for Lemma 16, M20). -/
theorem smoothedDens_deriv_bounds (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ x : ℂ,
      ‖fderiv ℝ (smoothedDens μ) x‖ ≤ C / massRadius μ x ^ 3 ∧
        ‖iteratedFDeriv ℝ 2 (smoothedDens μ) x‖ ≤ C / massRadius μ x ^ 4 := sorry

/-- **Sandwich for discs**: `μ{ζ : D(ζ, s(ζ)) ⊆ D(a, t)} ≤ ν(D(a, t)) ≤ μ{ζ : D(ζ, s(ζ)) ∩ D(a, t) ≠ ∅}`,
with the two sets written as (measurable) inequalities. -/
theorem smoothed_ball_sandwich (hμ : IsDoublingMeasure μ Cd) (a : ℂ) (t : ℝ) :
    μ {ζ | dist ζ a + smoothingRadius μ ζ ≤ t} ≤ densityMeasure (smoothedDens μ) (ball a t) ∧
      densityMeasure (smoothedDens μ) (ball a t) ≤ μ {ζ | dist ζ a < t + smoothingRadius μ ζ} :=
  sorry

/-- **Asymptotic equality on large discs**: `μ(D^{s-ε(s)}(z)) ≤ ν(D^s(z)) ≤ μ(D^{s+ε(s)}(z))`
with `ε(s) = o(s)` depending only on `Cd` (here `ε(s) = (A/2)(2 + 2s)^{1-δ}`, Lemma 2). -/
theorem smoothed_rhoBall_sandwich (Cd : ℝ≥0) :
    ∃ ε : ℝ → ℝ, Tendsto (fun s ↦ ε s / s) atTop (𝓝 0) ∧ ∀ μ : Measure ℂ,
      IsDoublingMeasure μ Cd → ∀ (z : ℂ) (s : ℝ), 0 < s →
        μ (rhoBall μ z (s - ε s)) ≤ densityMeasure (smoothedDens μ) (rhoBall μ z s) ∧
          densityMeasure (smoothedDens μ) (rhoBall μ z s) ≤ μ (rhoBall μ z (s + ε s)) := sorry

/-- `ν = w dm` is doubling, with a constant depending only on `Cd`. -/
theorem isDoublingMeasure_smoothed (Cd : ℝ≥0) :
    ∃ Cd' : ℝ≥0, ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      IsDoublingMeasure (densityMeasure (smoothedDens μ)) Cd' := sorry

/-- `ρ_ν ≃ ρ_μ`, with a constant depending only on `Cd`. -/
theorem massRadius_smoothed (Cd : ℝ≥0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ,
      massRadius (densityMeasure (smoothedDens μ)) z ≤ C * massRadius μ z ∧
        massRadius μ z ≤ C * massRadius (densityMeasure (smoothedDens μ)) z := sorry

/-! ## The correction potential -/

theorem continuous_smoothingPot (hμ : IsDoublingMeasure μ Cd) : Continuous (smoothingPot μ) :=
  sorry

theorem smoothingPot_nonneg (hμ : IsDoublingMeasure μ Cd) (z : ℂ) : 0 ≤ smoothingPot μ z := sorry

/-- `V ≤ C(Cd)` (the estimate `|ψ - φ| ≤ C` of Theorem 14), by Lemma 5(a). -/
theorem smoothingPot_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ, smoothingPot μ z ≤ C :=
  sorry

/-- **`ΔV = w dm - μ`** in the sense of distributions. -/
theorem integral_smoothingPot_mul_laplacian (hμ : IsDoublingMeasure μ Cd) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∫ z, smoothingPot μ z * Laplacian.laplacian χ z =
      (∫ z, χ z * smoothedDens μ z) - ∫ z, χ z ∂μ := sorry

/-- `Δ(φ + V) = w dm`. -/
theorem isSubharmonicWeight_add_smoothingPot {φ : ℂ → ℝ} (hφ : IsSubharmonicWeight univ φ μ)
    (hμ : IsDoublingMeasure μ Cd) :
    IsSubharmonicWeight univ (fun z ↦ φ z + smoothingPot μ z) (densityMeasure (smoothedDens μ)) :=
  sorry

/-! ## Theorem 14 and Remark 5 -/

/-- **Theorem 14, uniform regular-class form**: `ψ = φ + V` is a regular weight whose constants
`Cd', K` depend only on `Cd`; `(φ, μ)` and `(ψ, w dm)` are comparable with a constant `C(Cd)`;
`w ∈ C^∞`, `|∇w| ≲ ρ_μ⁻³`; and `w dm` is asymptotically equal to `μ` on large discs. -/
theorem theorem14_regular (Cd : ℝ≥0) :
    ∃ (Cd' : ℝ≥0) (K C : ℝ) (ε : ℝ → ℝ), Tendsto (fun s ↦ ε s / s) atTop (𝓝 0) ∧
      ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
        IsRegularWeight (fun z ↦ φ z + smoothingPot μ z) (smoothedDens μ) Cd' K ∧
        IsComparableWeight φ μ (fun z ↦ φ z + smoothingPot μ z)
          (densityMeasure (smoothedDens μ)) C ∧
        ContDiff ℝ (⊤ : ℕ∞) (smoothedDens μ) ∧
        (∀ z, ‖fderiv ℝ (smoothedDens μ) z‖ ≤ C / massRadius μ z ^ 3) ∧
        ∀ (z : ℂ) (s : ℝ), 0 < s →
          μ (rhoBall μ z (s - ε s)) ≤ densityMeasure (smoothedDens μ) (rhoBall μ z s) ∧
            densityMeasure (smoothedDens μ) (rhoBall μ z s) ≤ μ (rhoBall μ z (s + ε s)) := sorry

/-- **Remark 5** (p. 876): the regularisation does not change the densities of any `Λ`. -/
theorem remark5 (hμ : IsDoublingMeasure μ Cd) (Λ : Set ℂ) :
    upperDensity (densityMeasure (smoothedDens μ)) Λ = upperDensity μ Λ ∧
      lowerDensity (densityMeasure (smoothedDens μ)) Λ = lowerDensity μ Λ := sorry

/-- **Theorem 14 and Remark 5** (paper, p. 876): regularisation of the weight.  There is a
subharmonic `ψ` with `|ψ - φ| ≤ C` whose Laplacian `ν = w dm` is doubling, with a smooth density
`w ≃ ρ_ψ⁻² ≃ ρ_φ⁻²` and `|∇w| ≲ ρ_φ⁻³`; moreover `D^±_{Δψ}(Λ) = D^±_{Δφ}(Λ)` for every `Λ`.
(The paper also states `ψ ∈ C^∞`; we prove the smoothness of `Δψ`, which is what is used —
see NOTEBOOK.) -/
theorem theorem14 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) :
    ∃ (ψ w : ℂ → ℝ) (ν : Measure ℂ) (C : ℝ), 0 < C ∧
      ν = volume.withDensity (fun z ↦ ENNReal.ofReal (w z)) ∧ IsDoublingWeight ψ ν ∧
      ContDiff ℝ (⊤ : ℕ∞) w ∧ (∀ z, |ψ z - φ z| ≤ C) ∧
      (∀ z, C⁻¹ * massRadius μ z ≤ massRadius ν z ∧ massRadius ν z ≤ C * massRadius μ z) ∧
      (∀ z, C⁻¹ / massRadius ν z ^ 2 ≤ w z ∧ w z ≤ C / massRadius ν z ^ 2) ∧
      (∀ z, ‖fderiv ℝ w z‖ ≤ C / massRadius μ z ^ 3) ∧
      ∀ Λ : Set ℂ, upperDensity ν Λ = upperDensity μ Λ ∧ lowerDensity ν Λ = lowerDensity μ Λ :=
  sorry

end MMO
```

## 7. Implementation notes

- **File order.** `Transfer.lean` (imports `Integrals`; add `import MarcoMassanedaOrtega.Corona` for
  Lemma 11 when M04 lands) → `Regularization.lean` (imports `Transfer`, `Bridge`).
- **Using the vendored local potentials with an unbounded radius.** Never apply `OC.IsLocalPotData`
  to `(μ, smoothingRadius μ)` directly (`bdd` fails). Work with the pieces `μ_k = μ.restrict A_k`
  and constant radii `2^{k−1}` (§4.3, §4.7), and prove once a helper
  `exists_finset_eq_on_ball : ∀ R, ∃ F : Finset ℤ, ∀ k ∉ F, ∀ ζ ∈ A_k, ∀ x ∈ ball 0 R, ‖x − ζ‖ ≥ 2^{k−1}`
  (finiteness of `K_U`); everything else (smoothness, the derivative bounds, `V = ∑ V_k`, the weak
  Laplacian) is a finite sum over `F` on `ball 0 R`. Do not use the `OC.*_plane` lemmas of
  `Doubling/Export.lean` (they assume bounded `ρ`).
- **`logSmall` for `μ_k`.** From `lemma5a` and `measure_rhoBall_bounds` as in §4.7; it is convenient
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
- **Generic lemmas** (`zero_le_massRadius`, `massRadius_antitone_measure`,
  `massRadius_comparison_of_comparable_measure`, `isDoublingWith_of_comparable_measure`) may be moved to
  `Doubling/` at merge time; M02 mentions a private `massRadius_nonneg` with the same content.
