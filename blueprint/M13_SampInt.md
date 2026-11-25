# M13 — Preliminary properties of sampling and interpolating sequences (§4.1–4.3)

**Lean files:** `MarcoMassanedaOrtega/SampInt.lean` (§4 start and §4.1: interpolation constant, Lemma 27,
Proposition 28, Lemma 29, Corollary 30; imports `WeakLimits` (M12) and `TheoremC` (M10, hence M09 `Peak`, M07 `Local`)),
`MarcoMassanedaOrtega/NoSampInt.lean` (§4.2 and end of §4.1: Theorem 31, Corollary 32, `σ`, Lemma 33).
`IsSamplingWith`, `IsInterpolatingWith` are in `Basic.lean`; translates are M11's objects (M12 §3.2).

**Paper:** p. 864 (interpolation constant via the closed graph theorem), pp. 890–897: the introduction of §4
(Lemma 27), §4.1 (weak limits: Proposition 28, Lemma 29, Corollary 30) and §4.2 (Theorem 31, Corollary 32, `σ`,
Lemma 33) of the printed paper (the blueprint README calls this range §4.1–4.3).

**Statements covered.** `IsUniquenessSet`, `isSampling_iff_exists_isSamplingWith`,
`IsInterpolatingWith.isInterpolating`, `IsInterpolating.exists_isInterpolatingWith` (interpolation constant),
`IsSampling.isUniquenessSet`, `isSampling_of_isInterpolating_of_isUniquenessSet`; `lemma27a_uniform`, `lemma27a`,
`lemma27c_count`, `lemma27c`, `lemma27b`, `lemma27d`; `exists_cutoff`, `isWeakDbarSol_mul_smooth`,
`exists_approx_of_tendstoWeak`, `isSampling_of_tendstoWeak`, `isInterpolatingWith_of_tendstoWeak`, `proposition28a`,
`proposition28b`; `exists_isWeakLimit_not_isUniquenessSet`, `lemma29`, `corollary30`; `sum_massRadius_mul_div_sq_le`
((15)), `exists_sum_massRadius_mul_div_sq_gt`, **`theorem31`** (main statement), `corollary32`, `beurlingSigma`,
`beurlingSigma_pos`, `beurling_insert`, `isInterpolating_insert`, `beurlingSigma_transl`, `lemma33_beurlingSigma`,
`lemma33`, `lemma33_uniform`.

**Depends on** (§7 lists the exact uses).
- M00: `IsSampling`, `IsInterpolating`, `IsSamplingWith`, `IsInterpolatingWith`, `MemFock`, `fockNorm`, `seqNorm`,
  `IsRhoSeparated`, `IsFiniteUnionRhoSeparated`, `rhoBall`, `massRadius`, `qdist`, `sigmaMeasure`, `dbar`,
  `IsWeakDbarSol`, `IsDoublingWeight`, `IsRegularWeight`, `densityMeasure`.
- M01 (`Bridge.lean`): `isWeakDbarSol_eq_oc`, `dbar_eq_oc`.
- M02: `IsDoublingWeight.{isDoublingMeasure, exists_isDoublingMeasure}`, `IsDoublingMeasure.{massRadius_pos,
  continuous_massRadius, lipschitzWith_massRadius}`, `corollary3`, `remark1_five`, `massRadius_comparison`.
- M03: `lemma5b_sigma`, `corollary7`, `IsRhoSeparatedWith`, `isRhoSeparated_iff`, `IsRhoSeparatedWith.{mono,
  pairwiseDisjoint}`, `encard_setOf_mem_rhoBall_le`.
- M07 (`Local.lean`): `lemma19a`, `lemma19c`, `oscillation`, `lemma20`, `lemma20_radius`, `norm_le_fockNorm`, `bessel`,
  `bessel_local`, `exists_subseq_tendsto_fock`, `fockNorm_add_le`, `fockNorm_const_mul`, `MemFock.of_norm_le`,
  `fockNorm_top_eq_eLpNorm`, and the `seqNorm` API `seqNorm_mono`, `seqNorm_union_le`, `seqNorm_iUnion_le`,
  `ofReal_le_seqNorm`, `seqNorm_eq_zero_iff`, `seqNorm_const_mul`.
- M09 (`Peak.lean`): `theorem18_strong` (with `ε = 1`).
- M10 (`TheoremC.lean`): `theoremC_sigma_uniform`.
- M11 (`Translations.lean`), mostly through the M12 wrappers: `tau`, `pullbackDensity`, `transOp`, `transOpInv`,
  `transOp_transOpInv`, `tau_tauInv`. (The weights `(1+ε)φ` occur only with `p = ∞`, where no regularity of `(1+ε)φ`
  is needed.)
- M12: `TendstoWeak`, `IsWeakLimit`, `TendstoCompactwise.{comp, union, exists_tendsto, eventually_tsum_le}`,
  `exists_subseq_tendstoCompactwise`, `TendstoWeak.comp`, `tendstoLocallyUniformly_massRadius`,
  `isRhoSeparatedWith_of_tendstoWeak`, `lemma24`, `corollary25`, `IsWeakLimit.isRegularWeight`,
  `exists_subseq_tendsto_of_norm_mul_exp_le`, `exists_subseq_tendsto_of_fockNorm_le`, and the wrappers
  `IsRegularWeight.transl`, `isRhoSeparatedWith_transl_iff`, `fockNorm_transl`, `memFock_transl_iff`,
  `isSamplingWith_transl_iff`, `isInterpolatingWith_transl_iff`.
- OC (vendored): `OC.IsWeakDbarSol.{sub, congr, exists_holomorphic}`, `OC.isWeakDbarSol_of_contDiffOn`, `OC.dbar_mul`,
  `OC.dbar_eq_zero_of_differentiableAt`.
- Mathlib (checked): `lp`, `lp.norm_eq_tsum_rpow`, `lp.norm_apply_le_norm`, `lp.completeSpace` (instance),
  `nonempty_interior_of_iUnion_of_closed` (Baire), `isClosed_of_closure_subset`, `mem_closure_iff_seq_limit`,
  `zorn_subset_nonempty`, `Countable.exists_injective_nat`, `Set.countable_iUnion`, `Set.Finite.countable`,
  `IsCompact.elim_finite_subcover`, `Nat.find`, `Real.smoothTransition` (`.zero_of_nonpos`, `.one_of_one_le`,
  `.nonneg`, `.le_one`), `dslope`, `differentiableOn_dslope`, `Finset.exists_max_image`,
  `ENNReal.lt_iff_exists_nnreal_btwn`, `ENNReal.le_of_forall_pos_le_add`, `MeasureTheory.eLpNorm_add_le`,
  `eLpNorm_indicator_eq_eLpNorm_restrict`, `eLpNorm_mono_measure`, `eLpNormEssSup_le_of_ae_enorm_bound`,
  `Measure.restrict_le_self`, `Measure.eqOn_open_of_ae_eq`, `exists_lt_of_lt_ciSup`,
  `AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff` (order of a zero), `Set.Finite.induction_on`,
  `Finset.induction_on`, `Complex.norm_exp`.

**Used by:** M14 (`lemma27a`, `IsInterpolating.exists_isInterpolatingWith`, `IsUniquenessSet`,
`IsSampling.isUniquenessSet`, `corollary32`, `proposition28a`, `lemma29`; Corollary 30 is not used there), M15
(`lemma29`, `IsUniquenessSet`), M16 (`lemma27a`), M18 (`lemma27a`, `IsInterpolating.exists_isInterpolatingWith`,
`lemma33_uniform`), M19 (`lemma27a`, `lemma27b`, `lemma27c`).

---

## 1. The paper

**p. 864.** *"If `Λ` is an interpolating sequence, then by the closed graph theorem there exists `M > 0` such that the
interpolating function `f` can be chosen with `‖f‖ ≤ M‖v‖`; the smallest such constant is `M^p_φ(Λ)`."*

**Lemma 27** (p. 891). *Let `Λ ⊂ ℂ`. (a) If `Λ ∈ Int F^p_φ`, then `Λ` is `ρ`-separated. (b) If `Λ ∈ Samp F^p_φ`,
there exists a `ρ`-separated subsequence `Λ' ⊂ Λ` such that `Λ' ∈ Samp F^p_φ`. (c) If `p < ∞` and
`Λ ∈ Samp F^p_φ`, then `Λ` is a finite union of `ρ`-separated sequences. (d) Let `Λ ∈ Samp F^p_φ` be `ρ`-separated.
There exists `r > 0` such that `ℂ = ∪_{λ∈Λ} D^r(λ)`.*

**Proposition 28** (p. 892). *Let `φ` a subharmonic function with doubling Laplacian and `Λ` be a `ρ`-separated
sequence. Assume `(Λ*, φ*) ∈ W(Λ, φ)`. (a) If `Λ ∈ Samp F^p_φ` then `Λ* ∈ Samp F^p_{φ*}`. (b) If `Λ ∈ Int F^p_φ`
then `Λ* ∈ Int F^p_{φ*}`.*

**Lemma 29** (p. 894). *Suppose that for every weak limit `(Λ*, φ*) ∈ W(Λ, φ)` the sequence `Λ*` is a uniqueness set
for `F^∞_{φ*}`. Then there exists `ε > 0` such that `Λ` is sampling for `F^∞_{(1+ε)φ}`.*

**Corollary 30** (p. 894). *Let `φ` a subharmonic function with doubling Laplacian and let `Λ` be a `ρ`-separated
sequence. The sequence `Λ` is in `Samp F^∞_φ` if and only if for all weak limit `(Λ*, φ*) ∈ W(Λ, φ)`, the sequence
`Λ*` is a uniqueness set for `F^∞_{φ*}`.*

**Theorem 31** (p. 894). *There is no sequence `Λ` both sampling and interpolating for `F^p_φ`, `p ∈ [1, ∞]`.*

**Corollary 32** (p. 895). *Any sequence obtained by deleting a finite number of points of `Λ ∈ Samp F^p_φ` is still
in `Samp F^p_φ`.*

**`σ`** (p. 896). *`σ^p_φ(z, Λ) := sup{|f(z)| e^{−φ(z)} : ‖f‖_{F^p_φ} ≤ 1, f|Λ ≡ 0}`. If `Λ` is interpolating and
`z ∉ Λ` this is strictly positive.*

**Lemma 33** (p. 896). *Let `Λ ∈ Int F^p_φ`. Then `Λ ∪ {z} ∈ Int F^p_φ` for all `z ∉ Λ`. Furthermore, for all
`ε > 0` there exists `C > 0` such that `d_φ(Λ, z) ≥ ε` implies `M^p_φ(Λ ∪ {z}) ≤ C M^p_φ(Λ)`.*

### Problems found ([NOTEBOOK])
- **S-1 (G), p. 891, Lemma 27(a).** The proof bounds `||f(λ)|e^{−φ(λ)} − |f(μ)|e^{−φ(μ)}|` by the gradient of
  `|f|e^{−φ}` (`φ` is not differentiable for general weights) and uses Lemma 19(b), whose statement misses the factor
  `1/ρ(z)` (SOURCE_DIFFERENCES B4). We use Lemma 19(c) for `f/(z − μ)` (§4.3); the oscillation estimate would also do.
- **S-2 (G), p. 891, Lemma 27(b).** The proof is a reference to Beurling ("using Lemma 19(b) instead of Bernstein's
  theorem"). For `p < ∞` the argument needs the bounded overlap of the discs `D(λ)`, `λ ∈ Λ`, which comes from (c);
  so (b) must be proved after (c). Full proof in §4.7.
- **S-3 (T), p. 891, Lemma 27(c) (= B39).** `D^η(z)` → `D^r(z)` (`η` undefined); `e^φ(z)P_z(ζ)` → `e^{φ(z)}P_z(ζ)`;
  `≳ e^φ(ζ)` → `e^{φ(ζ)}`; `#(D^r(z) ∩ Λ) ≤ ‖f_z|Λ‖ ≤ CL(Λ)` → `#(D^r(z) ∩ Λ) ≲ ‖f_z|Λ‖^p ≤ (CL(Λ))^p`.
- **S-4 (G), p. 891, Lemma 27(c).** "It is enough to show `#(D^r(z) ∩ Λ) ≤ M`": the reduction (a set with uniformly
  bounded counts in `ρ`-discs is a finite union of `ρ`-separated sets) is a graph-colouring argument, omitted (§4.6).
  The lower bound `|f_z| ≳ e^{φ}` on `D^r(z)` "for `r` small enough" needs the lower bound of the peak functions
  (Theorem 18 strong form, M09) or the oscillation estimate.
- **S-5 (S), pp. 891–892, Lemma 27(d).** Corollary 7 (tails of the sums of Lemma 6) gives the tail estimate directly,
  without Lemma 9 and Remark 2.
- **S-6 (G), p. 893, Prop. 28(a).** Theorem C is stated with Lebesgue measure (`‖ue^{−φ}‖_{L^p(dm)}`, pp. 867, 885), but
  p. 883 announces estimates "with norms `‖·‖_{F^p_φ}`" and p. 893 applies it to the norms of `F^p_φ`, which use
  `dσ = ρ^{−2}dm`. The Lebesgue version does not control `F^p` norms (`ρ` may decay like `|z|^{−η}`, Remark 1(5)), and
  the `σ`-version is not a corollary of it. Its proof is the same Schur test with one extra column estimate (from
  `massRadius_comparison`); M10 provides it as `theoremC_sigma_uniform` (rv6 F1). (In the TeX the reference is
  "Theorem 1", a broken `\ref`, D1.)
- **S-7 (G), p. 893, Prop. 28(a).** "`‖u_n|Λ̃‖ ≤ ‖u_n‖` by Lemma 19 since `u` is holomorphic in `D_n ∪ (ℂ∖D̃_n)`": the
  discs around points of `Λ̃` near `∂D_n` or `∂D̃_n` leave the region of holomorphy; the regions must be shrunk, and the
  annulus where `G_n` is estimated enlarged accordingly (§4.10).
- **S-8 (G), Prop. 28(a).** Only the upper sampling inequality for `Λ*` is proved; the lower one follows from the Bessel
  inequality, because `Λ*` is `ρ*`-separated (Corollary 25).
- **S-9 (G), Prop. 28(a), `p = ∞`.** The proof uses `‖f_n|D_n‖ ≥ 1 − ε_n` and the smallness of `f_n` on the annulus, which
  fail for `p = ∞`. For `p = ∞` the annulus needs no smallness: on the compact `D̃_n` the values of `f_n` on `Λ_j` are
  controlled by uniform continuity and (W2). Our construction (§4.10) covers all `p`.
- **S-10 (T), p. 893 (= B12).** In (b), `v ∈ ℓ^p_φ(Λ*)` should be `v ∈ ℓ^p_{φ*}(Λ*)`.
- **S-11 (T), p. 894 (= B13).** `G_n = f_n ∂̄(X_n) − u_n` should be `G_n = f_n X_n − u_n`.
- **S-12 (S), Prop. 28(b).** Neither the cut-off, nor Theorem C, nor (14) is needed: the interpolants `f_n ∈ F^p_{φ_{j_n}}`
  converge (normal families for converging weights) to `G ∈ F^p_{φ*}` with `‖G‖ ≤ liminf ‖f_n‖` (Fatou), and `G`
  interpolates `v`. This also shows that the interpolation constant does not increase (§4.12).
- **S-13 (S), Prop. 28.** The hypothesis "`Λ` `ρ`-separated" is automatic in (b) (Lemma 27(a)).
- **S-14 (D), p. 893 (= D1).** In the TeX the proof of Proposition 28(a) cites "Theorem 1" (broken `\ref` to
  Theorem C); the print has "Theorem C".
- **S-15 (G), p. 894, Lemma 29.** The proof translates by `τ^{ψ_n}_{z_n}`, `ψ_n = (1+ε_n)φ`, and writes
  `ψ_{n,z_n} = (1+ε_n)φ_{z_n}`. This is false in general: `τ^{ψ_n}_{z_n}` uses the scale `ρ_{ψ_n}(z_n)`, which is not
  `ρ_φ(z_n)`, so the limit is not obviously in `W(Λ, φ)`. Fix: translate with `τ^φ_{z_n}` and multiply by
  `e^{−(1+ε_n)H_n}`, which is an isometry of the `F^∞` and `ℓ^∞` spaces (M12 §3.2). The same issue occurs in Theorem
  36(b), p. 900 (`T^φ_{z_n}f_n` should carry the factor `e^{−(1+ε_n)H}`; SOURCE_DIFFERENCES §3c).
- **S-16 (G), p. 894, Corollary 30.** The "if" direction does not follow from Lemma 29 alone, which gives sampling for
  `F^∞_{(1+ε)φ}`; one needs the passage to `F^∞_φ` (as in Theorem 36(c)), or, more simply, the proof of Lemma 29 with
  `ε_n = 0` (§4.14).
- **S-17 (E/G), p. 895, Theorem 31.** The function `F(z) = ∑_{λ ≠ λ*} ρ(λ) g(z)(z−λ*)/((z−λ)\overline{(λ*−λ)})` need
  not exist: for `φ = |z|²` and a lattice the terms are `≈ ρ²/|λ|²` and the series diverges (logarithmically); indeed
  `F'(λ*) = ∑ ρ(λ)/|λ − λ*|²` is the quantity whose finiteness is in question. (For growing `ρ` the series may converge
  for each fixed `λ*`, but its convergence and the termwise derivative are never justified.) Fix: use the finite partial
  sums `F_E`, `E ⊂ Λ ∖ {λ*}` finite; every estimate is uniform in `E` (§4.16).
- **S-18 (T), p. 894 (= B40).** `‖g‖ ≲ e^{−pφ(λ*)}` should be `‖g‖ ≲ e^{−φ(λ*)}`.
- **S-19 (T), p. 895 (= B41).** `∫_{D(λ)} |F|^p e^{−pφ} dσ ≲ e^{−pφ(λ*)}(λ*)` should be
  `∫_{D(λ*)} |F|^p e^{−pφ} dσ ≲ e^{−pφ(λ*)}`.
- **S-20 (G), p. 895 (= B42 and more).** In the final argument, `λ*_M ∈ D(0, M)` with `ρ(λ*_M) ≥ ρ(λ)` for
  `λ ∈ Λ ∩ D(0, M)` is not enough: the sum runs over all `λ` whose discs `D^r(λ)` meet `D(0, M)`, some outside
  `D(0, M)`. Fix: maximise `ρ` over `A_M = {λ : D^r(λ) ∩ D(0, M) ≠ ∅}` (finite); then `ρ(λ*_M) = O(M^β)`, `β < 1`, by
  Corollary 3 and Remark 1(5), and `λ*_M` is within `rρ(λ*_M) = o(M)` of `D(0,M)`, which is what makes the left side
  `≳ log(M/ρ(λ*_M)) → ∞` (§4.17). The summation index is `λ ∉ D^{r₀}(λ*_M)`. The denominator `1 + |z − λ*|²` is
  harmless, but `|z − λ*|²` is the natural (scale-invariant) choice and is used here.
- **S-21 (S), p. 895, Theorem 31, `p = ∞`.** "The obvious modifications": with the finite sums `F_E` the proof is
  literally the same for `p = ∞` (sup norms, Lemma 20 for `p = ∞`); no reduction to `p = 2` via
  Theorems 35, 36 is needed (that route would be circular: Theorem 36 uses Corollary 32, which uses Theorem 31).
- **S-22 (NOTE), p. 895.** "`∑_λ ∫_{D(λ)} |g|^p e^{−pφ} dσ ≲ ‖g‖^p` since `Λ` is `ρ`-separated": this uses the bounded
  overlap of the discs `D(λ)` for a `ρ`-separated `Λ`, which is standard (M03 `encard_setOf_mem_rhoBall_le`); the paper
  is fine. (In the formalisation the discs of radius `δ/2` are even disjoint, `IsRhoSeparatedWith.pairwiseDisjoint`,
  which is what §4.16 uses with Lemma 20 at radius `δ/2`.)
- **S-23 (T), p. 896 (= B15, B43).** In Corollary 32, `‖f|Λ'‖ ≤ 1/n` → `‖f_n|Λ'‖ ≤ 1/n`; `k` must be the multiplicity
  of `f(z)(z − λ)` at `μ` (equivalently `g_λ = f`), otherwise `g_λ(λ) = 0`.
- **S-24 (G), p. 896, Corollary 32.** "Since `Λ` is sampling `h = ∑ v_λ g_λ/g_λ(λ) ∈ F^p_φ`": the convergence of the
  series is not justified (for `p = ∞` the tails do not tend to `0`). Fix: finite partial sums are bounded by the
  sampling inequality; normal families give a limit; `Λ ∖ {λ}` is contained in the zero set of `f ≢ 0`, hence `Λ` is
  countable and can be exhausted by finite sets (§4.19).
- **S-25 (G), p. 896.** "Λ is not a uniqueness sequence, otherwise Λ would be also sampling": interpolating + uniqueness
  ⇒ sampling needs the interpolation constant (the interpolant of `f|Λ` is `f`) and the Bessel inequality.
- **S-26 (G, minor), p. 896.** Beurling's bound `M(Λ∪{z}) ≤ (1 + 2M(Λ))/σ(z, Λ)` is obtained by an argument that uses
  `|f(z)|e^{−φ(z)} ≤ ‖f‖` (then also `σ ≤ 1`), which holds for `p = ∞` only. For `p < ∞` the printed bound is not
  proved by that argument (it is not shown to be false); the argument gives
  `M(Λ ∪ {z}) ≤ M(Λ) + (1 + C₀ M(Λ))/σ(z, Λ)`, with `C₀` the norm of the point evaluation (Lemma 19(a)). This is
  qualitatively the same and is all that Lemma 33 needs.
- **S-27 (E, degenerate), p. 896, Lemma 33.** `M(Λ ∪ {z}) ≤ C M(Λ)` is false for `Λ = ∅` (`M(∅) = 0`,
  `M({z}) > 0`). We state `M(Λ ∪ {z}) ≤ C (1 + M(Λ))`.
- **S-28 (T), p. 896 (= B44).** "(see section 22)" should be "(see §3.4 / Lemma 22)".
- **S-29 (G), p. 897, Lemma 33.** "By Proposition 28, `Λ* ∪ {0} ∈ Int F^p_{φ*}`": Proposition 28 gives `Λ* ∈ Int`; the
  point `0` is added by the first part of Lemma 33 *for the limit weight `φ*`* (which uses Theorem 31 for `φ*`), using
  `0 ∉ Λ*` (`|λ| ≥ ε` on `Λ_n` passes to the limit).
- **S-30 (G), p. 909, use of Lemma 33 in Lemma 45 (M18).** The proof of Lemma 45 adds to `Λ` a bounded number of points
  near each `λ_k` (`σ_j` and `c_j`) and needs an interpolation constant **uniform in `k`**; Lemma 33 as printed gives a
  constant depending on the enlarged set. The weak-limit proof of Lemma 33 gives the uniform statement
  `lemma33_uniform`: adding at most `N` points that are `ε`-separated from each other and from `Λ` multiplies the
  constant by at most `C(N, ε, Λ)`, with no condition on where the points are (§4.26). (M18 uses it for the bounded
  cluster around `z_k` and removes the far points by linear factors, rv3 finding 1.)
- **S-31 (G), p. 864.** The closed graph theorem needs `F^p_φ` complete (not shown in the paper). We avoid it: Baire's
  theorem in the Banach space `ℓ^p(Λ)`, with normal families and Fatou (§4.2). (M07's `memFock_complete` would allow the
  closed graph route as well.)

## 2. Design decisions

1. **Constants.** `IsSamplingWith φ μ p Λ C` and `IsInterpolatingWith φ μ p Λ M` (`Basic.lean`) carry explicit
   constants; the paper's optimal `M(Λ)`, `L(Λ)` are never used. The interpolation constant is a theorem
   (`IsInterpolating.exists_isInterpolatingWith`).
2. **Which weights.** Statements without weak limits (interpolation constant, Lemma 27, Theorem 31, Corollary 32,
   `σ`, the first part of Lemma 33) are for general doubling weights `IsDoublingWeight φ μ`: Theorem 31 is a main
   statement for general weights and M19 uses Lemma 27 for general weights (regular-weight consumers pass
   `hφ.doublingWeight`). Statements with weak limits (Proposition 28, Lemma 29, Corollary 30, Lemma 33) are for regular
   weights `IsRegularWeight φ w Cd K`, `μ = densityMeasure w`.
3. **Abstract forms.** Proposition 28 is proved for an arbitrary weakly convergent family with uniform constants
   (`isSampling_of_tendstoWeak`, `isInterpolatingWith_of_tendstoWeak`), and the two transfer directions are separate
   lemmas: limit → approximants (`exists_approx_of_tendstoWeak`, used in 28(a) and Lemma 33) and approximants → limit
   (normal families, used in 28(b), Lemma 29). M14 (Theorem 36(b)) can use the abstract forms for `(1+ε_n)φ`.
4. **`(1+ε)φ`.** For `p = ∞` the measure does not enter `fockNorm` or `MemFock`; we use the measure
   `ENNReal.ofReal (1 + ε) • densityMeasure w` to match `theorem35`/`theorem36`.
5. **Theorem 31 without reduction.** Proved directly for all `p ∈ [1, ∞]` (S-17, S-21); no dependence on M14.
6. **Lemma 33.** `d_φ(Λ, z) ≥ ε` becomes `∀ λ ∈ Λ, ε ρ(z) ≤ |z − λ|` (README §2.5; comparable by Lemma 4(a));
   conclusion with `C (1 + M)` (S-27); a uniform version for finite sets of `≤ N` separated points for M18 (S-30).
7. **Weak limits** are `IsWeakLimit φ w Λ φ' w' Λ'` (M12), quantified as `∀ (φ' w' : ℂ → ℝ) (Λ' : Set ℂ)` in
   Lemma 29 and Corollary 30 (the form in which M14 and M15 use `lemma29`). Translates are M11's objects with the
   scale `ρ(x)`; the M12 wrappers (`isSamplingWith_transl_iff`, …) do the bookkeeping.
8. **`beurling_insert` takes `Continuous φ`.** Its proof needs the triangle inequality for `fockNorm`, which M07 states
   with `Continuous φ` (`fockNorm_add_le`; without measurability of `φ` the `p < ∞` branch is a triangle inequality
   for lower integrals, not available from `eLpNorm_add_le`, rv6 F3). Every application has a doubling weight, hence a
   continuous `φ`.

## 3. Notation and constants
`μ = Δφ`, `ρ = massRadius μ`, `σ = sigmaMeasure μ`, `‖f‖ = fockNorm φ μ p f`, `‖f|Λ‖ = seqNorm φ p Λ f`,
`F(z) := |f(z)| e^{−φ(z)}`. `Cd` a doubling constant of `μ` (`IsDoublingWeight.exists_isDoublingMeasure`). The local
norm on a ball `D` is `‖f‖_{L^p(σ|D)} := eLpNorm (f e^{−φ}) p (σ.restrict D)`
(`= eLpNorm (D.indicator (f e^{−φ})) p σ`, `eLpNorm_indicator_eq_eLpNorm_restrict`), and `‖f‖_{L^p(σ|D)} ≤ ‖f‖`
(`p < ∞`: `eLpNorm_mono_measure`, `Measure.restrict_le_self`; `p = ∞`: the essential sup is `≤` the pointwise sup,
`eLpNormEssSup_le_of_ae_enorm_bound`).

Constants for `Cd` (all uniform in `p ∈ [1, ∞]` and in the weight; `ofReal C` in M07's statements):
- `C₁₉(r)`: M07 `lemma19a Cd r`, `F(z) ≤ C₁₉(r) ‖f‖_{L^p(σ|D^r(z))}` for `f` holomorphic on `D^r(z)`;
- `C₁₉c(r, s)`: M07 `lemma19c Cd r s`, the same with the annulus `D^s(z) ∖ D^r(z)`;
- `C₂₀`: M07 `lemma20 Cd` (radius `1`); `C₂₀(s)`: M07 `lemma20_radius Cd s` (radius `s`);
- `(C_osc, κ)`: M07 `oscillation Cd 1`;
- `C_B(δ)`: M07 `bessel Cd δ` (entire `f`, global norm); `C_BL(δ)`: M07 `bessel_local Cd δ` (`f` holomorphic on a set
  `U`; only the points `a` with `D^{δ/2}(a) ⊆ U` are summed, against the norm in `L^p(σ|U)`);
- `C_ev`: M07 `norm_le_fockNorm Cd`, `F(z) ≤ C_ev ‖f‖` for every `f ∈ F^p_φ` (as an `ℝ≥0`: `C_ev := C.toNNReal`);
- `(C_T, c_T, r_T)`: M09 `theorem18_strong Cd 1 one_pos m`;
- `C_C`: M10 `theoremC_sigma_uniform Cd` (`C_C : ℝ≥0`).

Elementary facts used throughout: `fockNorm` is a seminorm for `p ≥ 1` and continuous `φ`, on continuous functions
(M07 `fockNorm_add_le`, `fockNorm_const_mul`); `seqNorm` is monotone in the set (M07 `seqNorm_mono`), subadditive
under unions (`seqNorm_union_le`, `seqNorm_iUnion_le`, `p ≥ 1`), `ofReal(F(a)) ≤ seqNorm φ p Λ f` for `a ∈ Λ`
(`ofReal_le_seqNorm`), `seqNorm φ p Λ v = 0 ⇔ v = 0 on Λ` (`seqNorm_eq_zero_iff`), and homogeneous
(`seqNorm_const_mul`); for `p = ∞` and continuous `f`, `fockNorm φ μ ∞ f = eLpNorm (f e^{−φ}) ∞ σ` (M07
`fockNorm_top_eq_eLpNorm`, for a doubling weight).

## 4. Detailed proofs

### 4.1 Trivialities
- `isSampling_iff_exists_isSamplingWith`: unfold; the two sides are the same formula.
- `IsInterpolatingWith.isInterpolating`: forget the bound.
- `IsSampling.isUniquenessSet`: let `f ∈ F^p`, `f = 0` on `Λ`. Then `‖f|Λ‖ = 0`, so `‖f‖ ≤ C·0 = 0`. For `p = ∞`,
  `⨆_z ofReal(F(z)) = 0` gives `f = 0`. For `p < ∞`, `eLpNorm (f e^{−φ}) p σ = 0` gives `f e^{−φ} = 0` `σ`-a.e.;
  `σ = vol.withDensity(ofReal ρ^{−2})` with `ρ > 0` (`IsDoublingMeasure.massRadius_pos`, needs `hφ`), so `f = 0`
  Lebesgue-a.e., and
  `f = 0` by continuity (`Measure.eqOn_open_of_ae_eq` on `univ`). (Without `hφ` the claim is false: for `μ = 0`,
  `ρ ≡ 0`, `σ = 0`, and `∅` is sampling but not a uniqueness set; checked in Lean by rv7.)
- `isSampling_of_isInterpolating_of_isUniquenessSet`: `Λ` is `δ`-separated (`lemma27a`, `isRhoSeparated_iff`), `M` an
  interpolation constant (§4.2), `C_B := C_B(δ)` (M07 `bessel`). For `f ∈ F^p`: `‖f|Λ‖ ≤ C_B‖f‖ < ∞`; the interpolant
  `g` of `f|Λ` has `‖g‖ ≤ M‖f|Λ‖`; `f − g ∈ F^p` (`fockNorm_add_le`, `fockNorm_const_mul`) vanishes on `Λ`, so `f = g`.
  Hence `‖f‖ ≤ M‖f|Λ‖` and `C_B⁻¹‖f|Λ‖ ≤ ‖f‖`; `C := max(M, C_B, 1)`.

### 4.2 `IsInterpolating.exists_isInterpolatingWith` (Baire)
Let `E := lp (fun _ : Λ ↦ ℂ) p` (Banach: `p ≥ 1`, instance `Fact (1 ≤ p)`). For `u ∈ E` let `v_u(a) := u(a) e^{φ(a)}`
for `a ∈ Λ`, `0` off `Λ`. Then `seqNorm φ p Λ v_u = ofReal ‖u‖` (`p < ∞`: `lp.norm_eq_tsum_rpow`,
`ENNReal.ofReal_tsum_of_nonneg`, `ENNReal.ofReal_rpow_of_nonneg`; `p = ∞`: `lp.norm_eq_ciSup`); conversely every `v`
with `seqNorm φ p Λ v < ∞` agrees on `Λ` with `v_u`, `u(a) := v(a)e^{−φ(a)} ∈ E`.

`A_n := {u ∈ E | ∃ f, MemFock φ μ p f ∧ (∀ a ∈ Λ, f a = v_u a) ∧ fockNorm φ μ p f ≤ n}`, `n ∈ ℕ`.
1. `⋃_n A_n = E`: interpolate `v_u`, and `fockNorm f < ∞` is `≤` some `n`.
2. `A_n` is closed: let `u_k ∈ A_n`, `u_k → u` (`isClosed_of_closure_subset`, `mem_closure_iff_seq_limit`), with
   interpolants `f_k`, `‖f_k‖ ≤ n`. M07 `exists_subseq_tendsto_fock Cd hp` with the **constant** sequences
   `φs k := φ`, `μs k := μ` (hypotheses: `hφ`, the doubling constant, locally uniform convergence of the constant
   sequence (immediate from the definition), `hρ := fun z ↦ tendsto_const_nhds`, `f_k` entire, bound `n`) gives a
   subsequence converging locally uniformly to an entire `f` with `‖f‖ ≤ liminf_k ‖f_k‖ ≤ n`. Coordinates converge: `|u_k(a) − u(a)| ≤ ‖u_k − u‖`
   (`lp.norm_apply_le_norm`), so `f(a) = lim f_{k_j}(a) = lim u_{k_j}(a)e^{φ(a)} = v_u(a)`. So `u ∈ A_n`.
3. Baire (`nonempty_interior_of_iUnion_of_closed`, `E` complete metric): some `A_n ⊇ ball u₀ r`, `r > 0`.
4. `A_n` is symmetric (`f ↦ −f`, `fockNorm_const_mul`) and midpoint-convex (`(f + f')/2`, `fockNorm_add_le` with
   `Continuous φ` from `hφ`, `fockNorm_const_mul`; `v` is linear in `u`). For `‖u‖ < r`: `u₀ + u ∈ A_n`,
   `−(u₀ − u) ∈ A_n`, so `u = ((u₀ + u) + (u − u₀))/2 ∈ A_n`.
5. Given `v` with `s := seqNorm φ p Λ v < ∞`. If `s = 0`, `v = 0` on `Λ` and `f = 0` works. If `s > 0`, let `u` with
   `v = v_u` on `Λ`, `‖u‖ = s.toReal`, and `u' := (r/(2‖u‖)) u ∈ ball 0 r ⊆ A_n` with interpolant `f'`, `‖f'‖ ≤ n`.
   Then `f := (2‖u‖/r) f'` interpolates `v` and `‖f‖ ≤ (2n/r) s`. So `M := 2n/r`. ∎

### 4.3 `lemma27a_uniform`
Let `C₁ := C₁₉c(1/2, 1)` (M07 `lemma19c Cd (1/2) 1`, annulus `D^1(z) ∖ D^{1/2}(z)`, uniform in `Cd`, `p`) and
`δ := 1/(4 max(1, C₁ M))`. Let `Λ` interpolate with constant `M`, `a ≠ b ∈ Λ`. We show `|a − b| ≥ δρ(a)`; by symmetry
also `≥ δρ(b)`, so `δ max(ρ(a), ρ(b)) ≤ |a − b|`.
If `|a − b| ≥ ρ(a)/4 ≥ δρ(a)`, done. Otherwise let `v := e^{φ(a)} 1_{\{a\}}`; `‖v|Λ‖ = 1` (one term
`e^{φ(a)}e^{−φ(a)}`). Let `f` interpolate `v`: `f(a) = e^{φ(a)}`, `f(b) = 0`, `‖f‖ ≤ M`. `g := dslope f b` is entire
(`differentiableOn_dslope`) and `g(z) = f(z)/(z − b)` for `z ≠ b`. On `ann := D^1(a) ∖ D^{1/2}(a)`,
`|z − b| ≥ |z − a| − |a − b| ≥ ρ(a)/2 − ρ(a)/4 = ρ(a)/4`, so `|g| ≤ 4|f|/ρ(a)` there. Lemma 19(c) at `a`:
`1/|a − b| = |g(a)|e^{−φ(a)} ≤ C₁ ‖g‖_{L^p(σ|ann)} ≤ (4C₁/ρ(a)) ‖f‖_{L^p(σ|ann)} ≤ 4C₁ ‖f‖/ρ(a) ≤ 4C₁M/ρ(a)`
(pointwise bound on `ann`, `eLpNorm_mono_ae` with `ae_restrict_of_forall_mem`; local `≤` global, §3).
So `|a − b| ≥ ρ(a)/(4C₁M) ≥ δρ(a)` (if `C₁M = 0` the inequality `1/|a−b| ≤ 0` is impossible, so this case does not
occur). ∎

`lemma27a`: interpolation constant (§4.2) + `lemma27a_uniform` (with `Cd` from `exists_isDoublingMeasure`) +
`isRhoSeparated_iff`.

### 4.4 Peak functions at `z`
Fix `m ∈ ℕ`, `m ≥ max(m₀(lemma5b_sigma), m₀(corollary7 Cd δ))` (when `δ` is around). M09 `theorem18_strong Cd 1 one_pos m`:
`C_T, c_T, r_T > 0` and for every `z` an entire `P_z`, `P_z(z) = 1`,
`|P_z(ζ)| ≤ C_T e^{φ(ζ)−φ(z)}/(1 + |ζ−z|/ρ(z))^m` and `|P_z(ζ)| ≥ c_T e^{φ(ζ)−φ(z)}` on `D^{r_T}(z)` (with `ε = 1`,
`1 * (φ ζ − φ z) = φ ζ − φ z`). Let `f_z := e^{φ(z)} P_z`. Then:
- `F_z(ζ) := |f_z(ζ)|e^{−φ(ζ)} ≤ C_T (1 + qdist μ z ζ)^{−m}`, `F_z ≥ c_T` on `D^{r_T}(z)`, `F_z(z) = 1`;
- `‖f_z‖ ≤ B := C_T C₅^{1/p}` for `p < ∞` (`lemma5b_sigma` with exponent `mp ≥ m`, first conjunct, bound `C₅`),
  `‖f_z‖ ≤ C_T` for `p = ∞`;
- `‖f_z‖ ≥ 1/C₁₉(1)` (Lemma 19(a) at `z`, local norm `≤` global).
`f_z ∈ F^p_φ` (entire, finite norm).

### 4.5 `lemma27c_count`
`p < ∞`, `Λ` sampling with constant `C_s`. With §4.4: `c_T^p #(Λ ∩ D^{r_T}(z)) ≤ ∑_{a ∈ Λ ∩ D^{r_T}(z)} F_z(a)^p
≤ ‖f_z|Λ‖^p ≤ (C_s ‖f_z‖)^p ≤ (C_s B)^p` (left sampling inequality). So `#(Λ ∩ D^{r_T}(z)) ≤ N := ⌊(C_s B/c_T)^p⌋`
for all `z`; `r := r_T`. (In `ℕ∞`: the inequality shows finiteness first.) ∎

### 4.6 `lemma27c` (greedy colouring, written by hand)
Let `r, N` from §4.5 and `δ' := r/(1 + r) ∈ (0, 1)`.
*Claim.* If `a ≠ b ∈ Λ` and `|a − b| < δ' max(ρ(a), ρ(b))` then `b ∈ D^r(a)`. If `ρ(b) ≤ ρ(a)`:
`|a − b| < δ'ρ(a) ≤ rρ(a)`. If `ρ(b) > ρ(a)`: `|a − b| < δ'ρ(b) ≤ δ'(ρ(a) + |a − b|)` (1-Lipschitz), so
`|a − b| < δ'ρ(a)/(1 − δ') = rρ(a)`.
*Graph.* `a ~ b :⇔ a ≠ b ∧ |a − b| < δ' max(ρ(a), ρ(b))` on `Λ` (symmetric). By the claim the neighbours of `a` lie in
`(Λ ∩ D^r(a)) ∖ {a}`, and `a ∈ D^r(a)` (`ρ(a) > 0`), so `a` has at most `N − 1` neighbours. If `N = 0`, `Λ = ∅`
(`z ∈ Λ` would give `#(Λ ∩ D^r(z)) ≥ 1`) and `n = 0` works.
*Countability.* `Λ ∩ closedBall 0 k` is finite for every `k ∈ ℕ`: the compact `closedBall 0 k` is covered by finitely
many discs `D^r(z_j)` (`IsCompact.elim_finite_subcover`, open discs, `ρ > 0`), each containing at most `N` points of
`Λ`. So `Λ = ⋃_k (Λ ∩ closedBall 0 k)` is countable (`Set.countable_iUnion`, `Set.Finite.countable`); let
`e : Λ → ℕ` be injective (`Countable.exists_injective_nat`).
*Colouring.* Define `c : Λ → ℕ` by well-founded recursion on `e a` (`termination_by e a`, or
`WellFounded.fix (InvImage.wf e wellFounded_lt)`): `c(a) := Nat.find` of "`k ∉ U(a)`", where
`U(a) := {c(b) | b ∈ Λ, b ~ a, e b < e a}` (a finite set, `#U(a) ≤ N − 1`; `Nat.find` applies because `U(a)` is
finite). Since `0, …, c(a) − 1 ∈ U(a)`, `c(a) ≤ #U(a) ≤ N − 1`. If `a ~ b` with `e b < e a` then `c(b) ∈ U(a)`, so
`c(a) ≠ c(b)`; by symmetry and injectivity of `e`, adjacent points get different colours.
*Conclusion.* `Λ_i := {a ∈ Λ | c(a) = i}`, `i : Fin N`, are independent sets, i.e. `δ'`-separated: for `a ≠ b` in
`Λ_i`, `¬(a ~ b)` gives `δ' max(ρ(a), ρ(b)) ≤ |a − b|`. So each `Λ_i` is `ρ`-separated (`δ' > 0`) and
`Λ = ⋃_i Λ_i`: `IsFiniteUnionRhoSeparated μ Λ`. ∎ (S-4; no graph-colouring library is needed.)

### 4.7 `lemma27b`
Let `C_s` be a sampling constant, `θ ∈ (0, 1/3]` to be fixed, and `Λ' ⊆ Λ` a maximal `θ`-separated subset
(`zorn_subset_nonempty` on `{S ⊆ Λ | IsRhoSeparatedWith μ θ S}`; chains have separated unions; `∅` is separated).
*Covering property.* For `a ∈ Λ` there is `b(a) ∈ Λ'` (choice; `b(a) = a` if `a ∈ Λ'`) with
`|a − b(a)| < θ max(ρ(a), ρ(b(a)))` or `b(a) = a`: if `a ∉ Λ'`, `Λ' ∪ {a}` is not `θ`-separated by maximality. As in
§4.6, `|a − b(a)| ≤ θρ(a)/(1 − θ) ≤ ρ(a)/2` and `|a − b(a)| ≤ θρ(b)/(1−θ)`.
*Oscillation* (M07 `oscillation Cd 1`, applicable since `|b(a) − a| ≤ ρ(a)/2`):
`|F(a) − F(b(a))| ≤ C_osc (|a − b(a)|/ρ(a))^κ ‖f‖_{L^p(σ|D^1(a))} ≤ C_osc (2θ)^κ ‖f‖_{L^p(σ|D^1(a))}`.
- `p = ∞`: `‖f|Λ‖ ≤ ‖f|Λ'‖ + C_osc(2θ)^κ ‖f‖`, so `‖f‖ ≤ C_s‖f|Λ‖ ≤ C_s‖f|Λ'‖ + C_s C_osc(2θ)^κ‖f‖`. With
  `C_s C_osc (2θ)^κ ≤ 1/2` and `‖f‖ < ∞`: `‖f‖ ≤ 2C_s‖f|Λ'‖`.
- `p < ∞`: by §4.5–4.6, `#(Λ ∩ D^r(z)) ≤ N` and `Λ = ⋃_{i<n} Λ_i`, `Λ_i` `δ_i`-separated. *Fibres:* if `b(a) = b`
  then `a ∈ D^r(b)` once `θ/(1 − θ) ≤ r`, so each fibre has `≤ N` points. *Overlap:* `N'' := ∑_i N_i`,
  `N_i := encard_setOf_mem_rhoBall_le Cd δ_i 1` (a point lies in at most `N_i` discs `D^1(a)`, `a ∈ Λ_i`); hence
  `∑_{a ∈ Λ} ‖f‖^p_{L^p(σ|D^1(a))} ≤ N''‖f‖^p` (`lintegral_tsum`, pointwise `∑_a 1_{D^1(a)} ≤ N''`). Then
  `‖f|Λ‖^p = ∑_a F(a)^p ≤ 2^{p−1} ∑_a F(b(a))^p + 2^{p−1} ∑_a |F(a) − F(b(a))|^p
  ≤ 2^{p−1} N ‖f|Λ'‖^p + 2^{p−1} C_osc^p (2θ)^{κp} N'' ‖f‖^p`.
  With `C_s^p 2^{p−1} C_osc^p (2θ)^{κp} N'' ≤ 1/2`: `‖f‖^p ≤ C_s^p‖f|Λ‖^p ≤ 2^p C_s^p N ‖f|Λ'‖^p`. `N, N''` do not depend
  on `θ`, so such `θ` exists.
Left inequality: `‖f|Λ'‖ ≤ ‖f|Λ‖ ≤ C_s‖f‖`. So `Λ'` is sampling with `max(C_s, 2 C_s N^{1/p})`, and `θ`-separated. ∎

### 4.8 `lemma27d`
`Λ` `δ`-separated, sampling with `C_s`. §4.4 with `m` as there.
- `p = ∞`: `1 = F_z(z) ≤ ‖f_z‖ ≤ C_s sup_{a∈Λ} F_z(a) ≤ C_s C_T sup_{a ∈ Λ}(1 + |a−z|/ρ(z))^{−m}`. Let
  `s ≥ 1` with `C_s C_T (1 + s)^{−m} < 1`. Then some `a ∈ Λ` has `|a − z| < sρ(z)`.
- `p < ∞`: `‖f_z|Λ‖ ≥ ‖f_z‖/C_s ≥ 1/(C_s C₁₉(1))`. `corollary7 Cd δ` with exponent `mp` and
  `ε := (C_s C₁₉(1))^{−p}/(2C_T^p)`: `R` with `∑_{a ∈ Λ ∖ D^R(z)} (1+qdist μ z a)^{−mp} ≤ ε`, hence
  `∑_{a ∈ Λ ∖ D^R(z)} F_z(a)^p ≤ (C_s C₁₉(1))^{−p}/2`, and `∑_{a ∈ Λ ∩ D^R(z)} F_z(a)^p ≥ (C_s C₁₉(1))^{−p}/2 > 0`. So
  `Λ ∩ D^s(z) ≠ ∅` with `s := max(R, 1)`.
In both cases: `a ∈ Λ`, `|a − z| < sρ(z)`. By `corollary3 Cd` (`A₃, γ₃`, with `r = s`, `dist z a ≤ sρ(z)`):
`ρ(z) ≤ A₃ s^{γ₃} ρ(a)`, so `z ∈ D^{r}(a)` with `r := A₃ s^{1+γ₃} > 0`. Hence `⋃_{a∈Λ} D^r(a) = ℂ`. ∎

### 4.9 `exists_cutoff`, `isWeakDbarSol_mul_smooth`
`exists_cutoff`: `X(z) := Real.smoothTransition((R₂ − ‖z‖)/(R₂ − R₁))`. For `‖z‖ ≤ R₁` the argument is `≥ 1`, `X = 1`; for
`‖z‖ ≥ R₂` it is `≤ 0`, `X = 0`; `0 ≤ X ≤ 1`. `X` is smooth: `‖·‖` is smooth on `ℂ ∖ {0}` and `X ≡ 1` on
`ball 0 R₁ ∋ 0` (`R₁ > 0`). `C₀ := sup |deriv Real.smoothTransition|` (finite: the derivative is continuous and vanishes off
`[0,1]`); the chain rule gives `‖fderiv ℝ X z‖ ≤ C₀/(R₂ − R₁)` and `|∂̄X| ≤ ‖fderiv ℝ X z‖` (`dbar` is
`½(∂_x + i ∂_y)`). ∎

`isWeakDbarSol_mul_smooth`: `u := f·X` is `C¹` (product of a
holomorphic and a smooth function), so `OC.isWeakDbarSol_of_contDiffOn isOpen_univ` gives
`IsWeakDbarSol univ u (dbar u)` (`isWeakDbarSol_eq_oc`, `dbar_eq_oc`). By `OC.dbar_mul`,
`dbar u = dbar f · X + f · dbar X`, and `dbar f = 0` (`OC.dbar_eq_zero_of_differentiableAt`), so
`dbar u = f · dbar X` everywhere; `OC.IsWeakDbarSol.congr isOpen_univ` changes the right-hand side. ∎

### 4.10 `exists_approx_of_tendstoWeak` (limit → approximants; the construction of Proposition 28(a))
Data: `(φ_i, w_i)` regular with `Cd, K`, `(φ', w')` regular with `Cd, K`, `Λ_i` `δ`-separated (wlog `δ ≤ 1`,
`IsRhoSeparatedWith.mono`), `TendstoWeak Λs φs ws l Λ' φ' w'`, `f ∈ F^p_{φ'}`, `F := ‖f‖_{φ'} < ∞`, `η > 0`, `R`.
Notation `μ_i, ρ_i, σ_i, ‖·‖_i` and `μ', ρ', σ', ‖·‖'`.

**Step 0 (uniform facts).** By M12 `tendstoLocallyUniformly_massRadius`, `ρ_i → ρ'` locally uniformly; `ρ' > 0` is
continuous. Hence on any compact `L`, eventually `ρ_i ≤ 2ρ'`, `|φ_i − φ'| ≤ θ`, and
`e^{−pφ_i}ρ_i^{−2} ≤ (1 + θ) e^{−pφ'}ρ'^{−2}`, `e^{−pφ'}ρ'^{−2} ≤ (1+θ) e^{−pφ_i}ρ_i^{−2}` (for any `θ > 0`); for
`p = ∞`, `e^{−φ_i} ≤ e^{θ}e^{−φ'}` and conversely. Put `b := 2ρ'(0)`; eventually `ρ_i(0) ≤ b`, hence
`ρ_i(z) ≤ b + |z|` for all `z` (1-Lipschitz). *Sublinear growth of `ρ'`:* by `massRadius_comparison` (first inequality
at `(0, z)`), `ρ'(z) ≤ A_c ρ'(0)(1 + |z|/ρ'(0))^{1−δ_c}`; together with `ρ'(z) ≤ ρ'(0) + 1` for `|z| ≤ 1` this gives
`ρ'(z) ≤ C_g max(1, |z|)^{1−δ_c}` for all `z`, with `C_g = C_g(Cd, ρ'(0))`.

**Step 1 (radii).** Choose `η₁, η₂ > 0` small (fixed at the end) and `R₁ ≥ max(4, 4b, 2R + b + 1)` so large that:
(i) (`p < ∞`) `‖1_{\{|z| ≥ R₁/8\}} f e^{−φ'}‖_{L^p(σ')} ≤ η₁` (tail of a finite integral; monotone convergence);
(`p = ∞`) some `z₀` with `|z₀| < R₁/2` has `F'(z₀) := |f(z₀)|e^{−φ'(z₀)} ≥ F − η₁` (`exists_lt_of_lt_ciSup`);
(ii) with `R₂ := R₁²`: `2 C₀ C_g R₂^{1−δ_c} / (R₂ − R₁) ≤ η₂` (possible since `R₁^{2(1−δ_c)}/(R₁² − R₁) → 0`; this is
the only place where the sublinear growth of `ρ'` is used);
(iii) the conditions `R₁ ≥ 4b` and `R₁ > 2R + b` (already imposed; note `R₂ ≥ R₁ > b`).
Split `Λ_i` into `Λ^{in} := Λ_i ∩ closedBall 0 (R₁/2)`, `Λ^{out} := Λ_i ∖ ball 0 (3R₂)`,
`Λ^{ann} := Λ_i ∖ (Λ^{in} ∪ Λ^{out})` (so `R₁/2 < |a| < 3R₂`). Since `δ ≤ 1`, the disc `D_i^{δ/2}(a)` has radius
`≤ ρ_i(a)/2 ≤ (b + |a|)/2`, so every `z` in it satisfies `(|a| − b)/2 < |z| < (3|a| + b)/2`. Hence (eventually in `i`):
- `a ∈ Λ^{in}`: `|z| < (3R₁/2 + b)/2 ≤ R₁` (`R₁ ≥ 2b`), so `D_i^{δ/2}(a) ⊆ ball 0 R₁`;
- `a ∈ Λ^{out}`: `|z| > (3R₂ − b)/2 ≥ R₂` (`R₂ ≥ b`), so `D_i^{δ/2}(a) ⊆ (closedBall 0 R₂)ᶜ`;
- `a ∈ Λ^{ann}`: `|z| > (R₁/2 − b)/2 ≥ R₁/8` (`R₁ ≥ 4b`) and `|z| < (9R₂ + b)/2 ≤ 6R₂`, so
  `D_i^{δ/2}(a) ⊆ U_ann := {R₁/8 < |z| < 6R₂}`.
So `D_i^{δ/2}(a) ⊆ U_hol := ball 0 R₁ ∪ (closedBall 0 R₂)ᶜ` for `a ∈ Λ^{in} ∪ Λ^{out}`. Moreover, for `|z| ≤ R`,
`D_i^1(z) ⊆ ball 0 (R + b + R) ⊆ ball 0 R₁`. (Only the 1-Lipschitz bound `ρ_i ≤ b + |·|` is needed for these
inclusions.)

**Step 2 (the correction `u`).** `X` from `exists_cutoff` with `R₁ < R₂`. `h := f · ∂̄X`: smooth, supported in
`R₁ ≤ |z| ≤ R₂`, `|h| ≤ |f| C₀/(R₂ − R₁)`. Eventually (Step 0 on `closedBall 0 R₂`, `θ ≤ 1`, `ρ_i ≤ 2ρ' ≤ 2C_g R₂^{1−δ_c}`
there):
`‖h ρ_i e^{−φ_i}‖_{L^p(σ_i)} ≤ (C₀/(R₂−R₁)) · 2C_g R₂^{1−δ_c} · 2 ‖1_{\{R₁≤|z|≤R₂\}} f e^{−φ'}‖_{L^p(σ')} ≤ 2η₂ F`.
Theorem C in `L^p(σ)` (M10 `theoremC_sigma_uniform Cd`: one constant `C_C : ℝ≥0` for all weights with
`IsDoublingWith μ Cd`), applied to the doubling weight `(φ_i, μ_i)` (`(hreg i).doublingWeight`, `(hreg i).doublingWith`)
and the datum `h`: `h` is continuous, hence `AEStronglyMeasurable h volume`, and the admissibility hypothesis
`∃ p₀ ≥ 1, ‖h e^{−φ_i}ρ_i‖_{L^{p₀}(σ_i)} < ∞` holds with `p₀ = p` by the bound just proved (`F < ∞`). It gives `u_i`
with `IsWeakDbarSol univ u_i h` and, taking the conclusion at the exponent `p`,
`E_i := ‖u_i e^{−φ_i}‖_{L^p(σ_i)} ≤ C_C ‖h ρ_i e^{−φ_i}‖_{L^p(σ_i)} ≤ 2 C_C η₂ F`.

**Step 3 (`G`).** `IsWeakDbarSol univ (f X) h` (`isWeakDbarSol_mul_smooth`, §4.9). By `OC.IsWeakDbarSol.sub` and
`.congr`, `IsWeakDbarSol univ (fX − u_i) 0`; `OC.IsWeakDbarSol.exists_holomorphic isOpen_univ` gives an entire `G_i`
with `G_i = fX − u_i` a.e. Put `ũ_i := fX − G_i`: continuous, `= u_i` a.e. (so `‖ũ_i e^{−φ_i}‖_{L^p(σ_i)} = E_i`,
`σ_i ≪ vol`), and holomorphic on `U_hol` (there `fX` is `f` or `0`). For `p = ∞`, `|ũ_i(z)|e^{−φ_i(z)} ≤ E_i` for
**every** `z` (M07 `fockNorm_top_eq_eLpNorm` for the doubling weight `(φ_i, μ_i)` and the continuous `ũ_i`: the
pointwise sup equals the essential sup).

**Step 4 (estimates; eventually in `i`).**
- (a) *Upper norm.* `‖G_i‖_i ≤ ‖fX‖_i + E_i ≤ (1+θ)^{1/p}‖1_{\{|z|≤R₂\}} f‖' + E_i ≤ (1+θ)F + 2C_Cη₂F`
  (`fockNorm_add_le`; `0 ≤ X ≤ 1`, support of `X` in `closedBall 0 R₂`, Step 0; for `p = ∞`, `e^{θ}`).
- (b) *Lower norm.* `‖G_i‖_i ≥ ‖1_{ball 0 R₁} G_i‖ = ‖1_{ball 0 R₁}(f − ũ_i)‖ ≥ ‖1_{ball 0 R₁} f‖_i − E_i
  ≥ (1+θ)^{−1/p}(F − η₁) − E_i` (`p < ∞`, by (i), since `ball 0 R₁ ⊇ ball 0 (R₁/8)`); for `p = ∞`,
  `|G_i(z₀)|e^{−φ_i(z₀)} ≥ e^{−θ}F'(z₀) − E_i ≥ e^{−θ}(F − η₁) − E_i`.
- (c) *Values on `Λ_i`.* `‖G_i|Λ_i‖_i ≤ ‖G_i|Λ^{in}‖ + ‖G_i|Λ^{ann}‖ + ‖G_i|Λ^{out}‖`.
  - `Λ^{in}`: `G_i = f − ũ_i` there (`X = 1`). `‖ũ_i|Λ^{in}‖_i ≤ C_BL E_i` (M07 `bessel_local` with `U = U_hol`, `ũ_i`
    holomorphic there, `Λ^{in} ⊆ {a ∈ Λ_i | D_i^{δ/2}(a) ⊆ U_hol}`). And
    `‖f|Λ_i ∩ closedBall 0 (R₁/2)‖_i^p ≤ ∑_{z ∈ Λ' ∩ closedBall 0 (R₁/2 + 1)} F'(z)^p + η₃` eventually, by
    `TendstoCompactwise.eventually_tsum_le` with `g_i(z) := (|f(z)|e^{−φ_i(z)})^p`, `g'(z) := F'(z)^p` (uniform
    convergence on `closedBall 0 (R₁/2+1)` from Step 0), `s :=` Euclidean separation of `Λ_i` on that ball (from `δ` and
    `ρ_i ≥ ρ'/2 ≥ c > 0` there, eventually), `hfin` from the separation of `Λ'` (M12 `isRhoSeparatedWith_of_tendstoWeak`).
    So `‖f|Λ^{in}‖_i ≤ (‖f|Λ'‖'^p + η₃)^{1/p} ≤ ‖f|Λ'‖' + η₃^{1/p}`. For `p = ∞`: by (W2) and the uniform continuity of
    `F'` on `closedBall 0 (R₂ + 1)`, `F_i(a) ≤ ‖f|Λ'‖' + η₃` for all `a ∈ Λ_i ∩ closedBall 0 R₂` eventually, and
    `|ũ_i(a)|e^{−φ_i(a)} ≤ E_i` for all `a` (Step 3) — so for `p = ∞` the three-part split is not needed:
    `‖G_i|Λ_i‖_i ≤ ‖f|Λ'‖' + η₃ + E_i`.
  - `Λ^{out}` (`p < ∞`): `G_i = −ũ_i` there (`X = 0`), `‖ũ_i|Λ^{out}‖_i ≤ C_BL E_i` (`bessel_local` on `U_hol`).
  - `Λ^{ann}` (`p < ∞`): `G_i` is entire; `bessel_local` on `U_ann`:
    `‖G_i|Λ^{ann}‖_i ≤ C_BL‖1_{U_ann} G_i e^{−φ_i}‖_{L^p(σ_i)} ≤ C_BL(‖1_{U_ann} f X e^{−φ_i}‖ + E_i)
    ≤ C_BL((1+θ)^{1/p} η₁ + E_i)` (`fX` vanishes for `|z| ≥ R₂`; Step 0 on `closedBall 0 R₂`; (i) with `R₁/8`).
  Total (`p < ∞`): `‖G_i|Λ_i‖_i ≤ ‖f|Λ'‖' + η₃^{1/p} + 3C_BL E_i + 2C_BL η₁`.
- (d) *Values on `closedBall 0 R`.* For `|z| ≤ R`: `G_i(z) − f(z) = −ũ_i(z)`, `ũ_i` holomorphic on
  `D^1_i(z) ⊆ ball 0 R₁` (Step 1), so M07 `lemma19a Cd 1`: `|ũ_i(z)| e^{−φ_i(z)} ≤ C₁₉(1) ‖ũ_i‖_{L^p(σ_i|D_i^1(z))}
  ≤ C₁₉(1) E_i`, hence `|ũ_i(z)| ≤ C₁₉(1) e^{M_R + 1} E_i` with `M_R := sup_{|z|≤R} φ'` (eventually `φ_i ≤ φ' + 1` there).
**Choice of the parameters.** Given `η`: choose `η₂` with `2C_C η₂ F (1 + 3C_BL + C₁₉(1)e^{M_R+1}) ≤ η/4` (if `F = 0`
everything is `0`), `η₁` with `2C_BL η₁ + η₁ ≤ η/4`, then `R₁` (Step 1), then `θ, η₃` small and `i` eventually. Then
(a) `‖G_i‖_i ≤ F + η`, (b) `F ≤ ‖G_i‖_i + η`, (c) `‖G_i|Λ_i‖_i ≤ ‖f|Λ'‖' + η`, (d) `|G_i − f| ≤ η` on
`closedBall 0 R`. `G_i` is entire with finite norm: `MemFock`. (In `ℝ≥0∞`: all quantities are finite, `F < ∞`.) ∎

### 4.11 `isSampling_of_tendstoWeak` (Proposition 28(a), abstract)
*Upper inequality, constant `C`.* Let `f ∈ F^p_{φ'}`, `η > 0`. §4.10 with `R := 0` holds eventually, hence for some
`i` (`l` nontrivial): `‖f‖' ≤ ‖G‖_i + η ≤ C‖G|Λ_i‖_i + η ≤ C(‖f|Λ'‖' + η) + η`. As `η → 0`
(`ENNReal.le_of_forall_pos_le_add`): `‖f‖' ≤ C‖f|Λ'‖'`.
*Lower inequality (`p < ∞`).* `Λ'` is `δ`-separated for `μ'` (M12 `isRhoSeparatedWith_of_tendstoWeak`), so M07
`bessel Cd δ` gives `‖f|Λ'‖' ≤ C_B ‖f‖'`.
So `Λ'` is sampling with constant `max(C, C_B, 1) > 0`. ∎

### 4.12 `isInterpolatingWith_of_tendstoWeak` (Proposition 28(b), abstract; approximants → limit)
*Separation.* `lemma27a_uniform Cd p hp M` gives `δ > 0` with every `Λ_n` `δ`-separated for `μ_n`; hence `Λ'` is
`δ`-separated for `μ'` (M12), and on every ball `closedBall 0 R` there is `s_R > 0` such that `Λ'` and (eventually)
all `Λ_n` are Euclidean `s_R`-separated there (`ρ_n, ρ' ≥ c_R > 0` eventually on the ball).
Let `v` with `V := ‖v|Λ'‖' < ∞`. If `V = 0`, `v = 0` on `Λ'`, take `f = 0`. Let `V > 0`.
For `k ∈ ℕ`: `Z_k := Λ' ∩ closedBall 0 k` (finite), `θ_k := min(s_{k+1}/3, 1/(k+1))`. Eventually in `n`:
(1) every `z ∈ Z_k` has a point `π_n(z) ∈ Λ_n` with `|π_n(z) − z| < θ_k` (W1, finitely many `z`); it is the unique
such point, and `π_n` is injective on `Z_k`;
(2) `∑_{z ∈ Z_k} (|v(z)| e^{−φ_n(π_n z)})^p ≤ (1 + 1/(k+1))^p ∑_{z∈Z_k} (|v(z)|e^{−φ'(z)})^p` (finitely many terms,
`φ_n(π_n z) → φ'(z)` by locally uniform convergence and continuity of `φ'`); for `p = ∞` with `max`.
Choose `n_k` strictly increasing with (1), (2). Data on `Λ_{n_k}`: `v_k(π_{n_k} z) := v(z)` for `z ∈ Z_k`, `0` else
(well defined by injectivity). Then `‖v_k|Λ_{n_k}‖_{n_k} ≤ (1 + 1/(k+1)) V`, and `hI` gives `f_k ∈ F^p_{φ_{n_k}}`
with `f_k = v_k` on `Λ_{n_k}` and `‖f_k‖_{n_k} ≤ M(1 + 1/(k+1))V ≤ 2MV`.
`TendstoWeak` along `n_k` (`TendstoWeak.comp`, `StrictMono.tendsto_atTop`). M12
`exists_subseq_tendsto_of_fockNorm_le` (sequence `k ↦ f_k`, weights `φ_{n_k}`, bound `2MV < ∞`): `ks`,
`g ∈ F^p_{φ'}`, `f_{ks j} → g` locally uniformly, `‖g‖' ≤ liminf_k ‖f_k‖_{n_k} ≤ liminf_k M(1 + 1/(k+1))V = MV`.
*Interpolation.* Let `z ∈ Λ'`. For `j` large, `k := ks j ≥ |z|`, so `z ∈ Z_k` and `f_k(π_{n_k} z) = v(z)`, with
`|π_{n_k} z − z| < 1/(k+1) → 0`. By `TendstoLocallyUniformly.tendsto_comp`, `f_{ks j}(π z) → g(z)`. So `g(z) = v(z)`.
Hence `IsInterpolatingWith φ' μ' p Λ' M`. ∎

### 4.13 `proposition28a`, `proposition28b`
Let `IsWeakLimit φ w Λ φ' w' Λ'` via `x, H`. The translates `(φ∘τ_{x_n} − Re H_n, w_{x_n})` are regular with `Cd, K`
(M12 `IsRegularWeight.transl`); the limit is regular with `Cd, K` (M12 `IsWeakLimit.isRegularWeight`).
- (a) `C` a sampling constant of `Λ` (`isSampling_iff_exists_isSamplingWith`) and `δ > 0` its separation constant. By
  M12 `isSamplingWith_transl_iff` and `isRhoSeparatedWith_transl_iff`, every `Λ_{x_n}` is sampling with `C` and
  `δ`-separated for its weight. Apply §4.11 with `l = atTop`.
- (b) `M` an interpolation constant of `Λ` (§4.2); by `isInterpolatingWith_transl_iff` all `Λ_{x_n}` interpolate with
  `M`; §4.12 gives `IsInterpolatingWith φ' μ' p Λ' M`, hence `IsInterpolating`. ∎

### 4.14 `exists_isWeakLimit_not_isUniquenessSet`, `lemma29`, `corollary30`
Core lemma. Put `ψ_n := (1+ε_n)φ`. `hns n` (for `p = ∞` the first conjunct of `IsSamplingWith` is vacuous) gives
`f_n ∈ F^∞_{ψ_n}` with `‖f_n‖ > (n+1)‖f_n|Λ‖`; so `0 < N_n := ‖f_n‖ < ∞` and `‖f_n|Λ‖ < N_n/(n+1)`. Choose `z_n`
with `c_n := |f_n(z_n)| e^{−ψ_n(z_n)} > N_n/2` (`lt_iSup_iff`) and put `F_n := f_n/c_n` (complex scalar). Then
`|F_n(z_n)|e^{−ψ_n(z_n)} = 1`, `‖F_n‖ < 2`, `‖F_n|Λ‖ < 2/(n+1)`.
M12 `lemma24` for `z`: `ns₁`, `H`, `(φ', w')` regular, `φ_k := φ∘τ_k − Re H_k → φ'` with
`τ_k := tau (z (ns₁ k)) (ρ (z (ns₁ k)))`. Since `φ_k` is locally bounded uniformly in `k` (convergent, `φ'` continuous)
and `ε → 0`, `ψ'_k := (1 + ε_{ns₁ k}) φ_k → φ'` locally uniformly.
`g_k := transOp (z (ns₁ k)) (ρ (z (ns₁ k))) ((1 + ε_{ns₁ k}) • H_k) F_{ns₁ k}`, i.e.
`g_k(ζ) = F_{ns₁ k}(τ_k ζ) · exp(−(1 + ε_{ns₁ k}) H_k(ζ))`, is entire and (M12 §3.2; `Complex.norm_exp`)
`|g_k(ζ)| e^{−ψ'_k(ζ)} = |F_{ns₁ k}(τ_k ζ)| e^{−ψ_{ns₁ k}(τ_k ζ)}`; hence `≤ 2` everywhere, `= 1` at `ζ = 0`
(`τ_k 0 = z(ns₁ k)`), and `≤ 2/(ns₁ k + 1)` on `Λ_k := τ_k ⁻¹' Λ`.
`exists_subseq_tendstoCompactwise` for `Λ_k`: `ns₂`, `Λ'`. M12 `exists_subseq_tendsto_of_norm_mul_exp_le` for
`g_{ns₂ j}` with weights `ψ'_{ns₂ j} → φ'` (`hφ' : Continuous φ'` from the regularity of `(φ', w')` given by `lemma24`:
`.doublingWeight.weight.continuousOn` and `continuousOn_univ`; bound `C := 2`): `ns₃`, entire `g`,
`|g| e^{−φ'} ≤ 2`, `g_{ns₂ ns₃ j} → g`.
- `IsWeakLimit φ w Λ φ' w' Λ'` with `x j := z(ns₁ ns₂ ns₃ j)`, `H' j := H(ns₂ ns₃ j)` (compositions).
- `g ∈ F^∞_{φ'}` (bounded); `|g(0)|e^{−φ'(0)} = lim 1 = 1`, so `g ≠ 0`.
- `g = 0` on `Λ'`: for `z' ∈ Λ'` take `a_j ∈ Λ_{ns₂ ns₃ j}`, `a_j → z'` (M12 `exists_tendsto`); then
  `|g_j(a_j)| e^{−ψ'_j(a_j)} ≤ 2/(… + 1) → 0`, `g_j(a_j) → g(z')`, `ψ'_j(a_j) → φ'(z')`. So `g(z') = 0`.
Hence `¬ IsUniquenessSet φ' μ' ∞ Λ'`, with the witnesses in the order `φ' w' Λ'`. ∎

`lemma29`: if no `ε > 0` works, take `ε_n := 1/(n+1)`; `¬IsSampling` ⇒ `¬IsSamplingWith … (n+1)`
(`isSampling_iff_exists_isSamplingWith`, `n + 1 > 0`). The core lemma contradicts `h`. ∎

`corollary30`: (⇒) `proposition28a` with `p = ∞` gives `Λ'` sampling for `F^∞_{φ'}`, hence a uniqueness set
(`IsSampling.isUniquenessSet`, with `IsDoublingWeight` from the regularity of the limit). (⇐) If `Λ` is not sampling
for `F^∞_φ`, it is not sampling with constant `n + 1` for any `n`; with `ε_n := 0`
(`(1 + 0)φ = φ`, `ofReal 1 • μ = μ`) the core lemma contradicts the hypothesis. ∎

### 4.15 Interlude: point evaluations
For `IsDoublingWeight φ μ` with `IsDoublingWith μ Cd`, `p ≥ 1`: M07 `norm_le_fockNorm Cd` gives `C > 0` with
`ofReal(F(z)) ≤ ofReal C · ‖f‖` for every entire `f` and every `z`; `C_ev := C.toNNReal` (uniform in the weight).

### 4.16 `sum_massRadius_mul_div_sq_le` (the key estimate (15))
`Λ` sampling (constant `C_s`) and interpolating. By `lemma27a`, `Λ` is `δ`-separated, `δ ∈ (0,1]`; `M` an interpolation
constant (§4.2); `C₂₀(δ/2)` (M07 `lemma20_radius Cd (δ/2)`) and `C₂₀ := ` M07 `lemma20 Cd` (radius `1`).
Fix `b ∈ Λ` (the paper's `λ*`) and a finite `E ⊆ Λ ∖ {b}`.
1. *`g`.* Datum `v := 1_{\{b\}}`: `‖v|Λ‖ = e^{−φ(b)}`; interpolant `g ∈ F^p`, `g(b) = 1`, `g = 0` on `Λ ∖ {b}`,
   `‖g‖ ≤ M e^{−φ(b)}` (S-18).
2. *`F_E`.* `F_E(z) := (z − b) ∑_{a ∈ E} c_a · dslope g a z`, `c_a := ρ(a)/\overline{(b − a)}`. Entire
   (`differentiableOn_dslope`). Values: for `a' ∈ Λ ∖ (E ∪ {b})`, `dslope g a a' = (g a' − g a)/(a' − a) = 0`; at `b`
   the factor vanishes; at `a ∈ E`, `dslope g a a = g'(a)` and `dslope g a'' a = 0` for `a'' ∈ E ∖ {a}`. So
   `F_E = 0` on `Λ ∖ E` and `|F_E(a)| = |a − b| ρ(a) |g'(a)| / |b − a| = ρ(a)|g'(a)|` for `a ∈ E`.
3. *`F_E ∈ F^p`.* For `|z| ≥ R_E := 1 + 2 max_{a ∈ E ∪ {b}} |a|`: `|z − b|/|z − a| ≤ 3`, so
   `|F_E(z)| ≤ 3 (∑_a |c_a|) |g(z)|`; M07 `MemFock.of_norm_le`.
4. *Sampling and Lemma 20.* `‖F_E‖ ≤ C_s ‖F_E|Λ‖ = C_s ‖(ρ(a)|g'(a)|e^{−φ(a)})_{a∈E}‖_{ℓ^p}`. Lemma 20 at `a ∈ E`
   (`g(a) = 0`), radius `δ/2`: `ρ(a)|g'(a)|e^{−φ(a)} ≤ C₂₀(δ/2) ‖g‖_{L^p(σ|D^{δ/2}(a))}`. The discs
   `D^{δ/2}(a)` are pairwise disjoint (`IsRhoSeparatedWith.pairwiseDisjoint`), so
   `∑_{a∈E} ‖g‖^p_{L^p(σ|D^{δ/2}(a))} ≤ ‖g‖^p` (`p < ∞`; additivity of `∫⁻` over a finite disjoint union), resp.
   `max_a … ≤ ‖g‖` (`p = ∞`). Hence `‖F_E‖ ≤ C_s C₂₀(δ/2) M e^{−φ(b)}` (S-22).
5. *At `b`.* `F_E(b) = 0`; M07 `lemma20` at `b`, radius `1`:
   `ρ(b)|F_E'(b)| e^{−φ(b)} ≤ C₂₀ ‖F_E‖_{L^p(σ|D^1(b))} ≤ C₂₀ ‖F_E‖ ≤ C₂₀ C_s C₂₀(δ/2) M e^{−φ(b)}` (S-19). And
   `F_E'(b) = ∑_{a ∈ E} c_a dslope g a b = ∑_a (ρ(a)/\overline{(b−a)}) (g(b) − g(a))/(b − a) = ∑_{a∈E} ρ(a)/|b − a|²`
   (derivative of `(z − b)h(z)` at `b` is `h(b)`; `g(b) = 1`, `g(a) = 0`).
So `∑_{a∈E} ρ(a)ρ(b)/|a − b|² ≤ S := C₂₀ C_s C₂₀(δ/2) M`, independent of `b` and `E`. ∎ (S-17, S-21: the same for
`p = ∞`.)

### 4.17 `exists_sum_massRadius_mul_div_sq_gt` (the geometric half)
`μ` doubling with `Cd`, `Λ` `δ`-separated (`δ > 0`), `⋃_{a∈Λ} D^r(a) = ℂ` (then `r > 0`; wlog `r ≥ 1` since
`D^r(a)` grows with `r`). Suppose, for a contradiction, that all partial sums are `≤ S` (wlog `S ≥ 0`).
*Constants:* `(A₃, γ₃)` from `corollary3 Cd`; `(C₀, β)` from `remark1_five` (`β < 1`), `ρ_max := max_{|w|≤1} ρ(w)`,
`B := max(C₀, ρ_max)`, so `ρ(w) ≤ B M^β` for `|w| < M`, `M ≥ 1`; `B' := A₃ r^{γ₃} B`.
Fix `M ≥ 1` (large, chosen at the end). `A_M := {a ∈ Λ | D^r(a) ∩ ball 0 M ≠ ∅}`.
1. *Bounds on `A_M`.* For `a ∈ A_M` pick `w ∈ ball 0 M` with `|w − a| < rρ(a)`; `corollary3` (`z = a`, `ζ = w`,
   `r ≥ 1`) gives `ρ(a) ≤ A₃ r^{γ₃} ρ(w) ≤ B' M^β`, and `|a| ≤ M + r B' M^β ≤ 2M` for `M ≥ M₁`.
   `A_M ⊆ Λ ∩ closedBall 0 (2M)` is finite (Euclidean separation on the ball, start of M12 §4) and nonempty (`0` is
   covered). Choose `b ∈ A_M` maximising `ρ` (`Finset.exists_max_image`); `ρ* := ρ(b) ≤ B'M^β`.
2. *Upper bound.* `ball 0 M ⊆ ⋃_{a∈A_M} D^r(a)`, so with `L(M) := ∫_{ball 0 M ∖ ball b (4rρ*)} |z − b|^{−2} dm`:
   `L(M) ≤ ∑_{a ∈ A_M} ∫_{D^r(a) ∖ ball b (4rρ*)} |z − b|^{−2} dm`. For `a = b` the set is empty. For `a ≠ b` with a
   point `z ∈ D^r(a)`, `|z − b| ≥ 4rρ*`: `|a − b| ≥ 4rρ* − rρ(a) ≥ 3rρ*`, and every `z ∈ D^r(a)` has
   `|z − b| ≥ |a − b| − rρ* ≥ (2/3)|a − b|`; so the integral is `≤ πr²ρ(a)² · (9/4)/|a − b|² ≤ (9πr²/4) ρ(a)ρ*/|a − b|²`
   (`ρ(a) ≤ ρ*`). With `E := A_M ∖ {b}`: `L(M) ≤ (9πr²/4) S`.
3. *Lower bound.* Pick `w ∈ ball 0 M` with `|w − b| < rρ*`. For `t ∈ [20rρ*, M]`: let `c := w − (t/2) w/|w|` if
   `|w| ≥ t/2`, `c := 0` otherwise; then `D(c, t/2) ⊆ ball 0 M ∩ ball w t`. On `D(c,t/2) ∖ ball w (t/4)` (area
   `≥ 3πt²/16`): `|z − b| ≥ t/4 − rρ* ≥ 4rρ*` and `|z − b| ≤ t + rρ* ≤ 2t`. So this set lies in
   `ball 0 M ∖ ball b (4rρ*)` and contributes `≥ 3π/64` to `L(M)`. For `t_k := 4^k · 20rρ*`, `k = 0, …, K`,
   `t_K ≤ M`, these sets are disjoint (they lie in the disjoint annuli `t_k/4 ≤ |z − w| < t_k`). Hence
   `L(M) ≥ (3π/64)(K + 1) ≥ (3π/64) log₄(M/(20rρ*))` when `M ≥ 20rρ*`.
4. *Contradiction.* `log₄(M/(20rρ*)) ≤ 48 r² S`, i.e. `M/ρ* ≤ 20r·4^{48r²S}`; but `M/ρ* ≥ M^{1−β}/B' → ∞`. Choose
   `M` large. ∎ (S-20.)

### 4.18 `theorem31`
Suppose `Λ` sampling and interpolating. `Cd` from `exists_isDoublingMeasure`. `Λ` is `ρ`-separated (`lemma27a`),
so `lemma27d` gives `r` with `⋃ D^r(a) = ℂ`; §4.16 gives `S`; §4.17 with this `S` gives `b, E` with sum `> S`:
contradiction. ∎

### 4.19 `corollary32`
Induction on the finite set `F` (`Set.Finite.induction_on`): `Λ ∖ ∅ = Λ`, `Λ ∖ insert a F' = (Λ ∖ F') ∖ {a}`. So it
suffices to remove one point `λ₀` from a sampling `Λ₀` (if `λ₀ ∉ Λ₀` nothing changes). Let `Λ₁ := Λ₀ ∖ {λ₀}` and
suppose `Λ₁` is not sampling. The left inequality holds for `Λ₁` (`‖f|Λ₁‖ ≤ ‖f|Λ₀‖`), so for every `n` there is
`f_n ∈ F^p` with `‖f_n‖ = 1` (normalise; `‖f_n‖ ∈ (0,∞)`) and `‖f_n|Λ₁‖ < 1/(n+1)`. Sampling of `Λ₀`:
`1 ≤ C_s(‖f_n|Λ₁‖ + F_n(λ₀))`, so `F_n(λ₀) ≥ 1/C_s − 1/(n+1)`. Normal families (M07 `exists_subseq_tendsto_fock` with
constant weights, as in §4.2): `f_{n_k} → f ∈ F^p` locally uniformly, `‖f‖ ≤ 1`, `F(λ₀) ≥ 1/C_s > 0`, `f = 0` on `Λ₁`
(`F_n(a) ≤ ‖f_n|Λ₁‖ → 0`). So `f ≢ 0`, `Λ₁` lies in the zero set of `f`, hence is discrete, closed, countable; so is
`Λ₀`.
*`Λ₀` is interpolating.* For `μ' ∈ Λ₁`, `f(z)(z − λ₀)` has a zero of finite order `k ≥ 1` at `μ'`
(`AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff`): `f(z)(z−λ₀) = (z − μ')^k h(z)` near `μ'`, `h(μ') ≠ 0`; let
`g_{μ'}` be the entire function equal to `f(z)(z − λ₀)/(z − μ')^k` off `μ'` and `h(μ')` at `μ'` (S-23). Let
`g_{λ₀} := f`. Each `g_μ ∈ F^p` (`MemFock.of_norm_le`: `|g_μ| ≤ 2|f|` for `|z|` large), `g_μ(μ) ≠ 0`, `g_μ = 0` on
`Λ₀ ∖ {μ}`. Given `v` with `‖v|Λ₀‖ < ∞`, enumerate `Λ₀` (countable) and let `E_j` be the first `j` points;
`h_j := ∑_{μ ∈ E_j} v(μ) g_μ/g_μ(μ) ∈ F^p` equals `v` on `E_j`, `0` on `Λ₀ ∖ E_j`, so by sampling
`‖h_j‖ ≤ C_s ‖h_j|Λ₀‖ ≤ C_s ‖v|Λ₀‖`. Normal families: a subsequence `h_{j_i} → h ∈ F^p`, and `h(μ) = v(μ)` for every
`μ ∈ Λ₀` (`h_j(μ) = v(μ)` once `μ ∈ E_j`) (S-24). So `Λ₀` is sampling and interpolating, contradicting `theorem31`. ∎

### 4.20 `beurlingSigma_pos`
If `Λ` were a uniqueness set it would be sampling (§4.1), contradicting `theorem31`. So there is `f ∈ F^p`, `f ≠ 0`,
`f = 0` on `Λ`. Let `k` be the order of the zero of `f` at `z` (finite, `f ≢ 0`) and `g` the entire function
`f(ζ)/(ζ − z)^k` (removable at `z`): `g(z) ≠ 0`, `g = 0` on `Λ` (`z ∉ Λ`), `g ∈ F^p` (`|g| ≤ |f|` for `|ζ − z| ≥ 1`,
`MemFock.of_norm_le`), `0 < ‖g‖ < ∞` (§4.1). The competitor `g/‖g‖` gives `σ ≥ F_g(z)/‖g‖ > 0` (S-25). ∎

### 4.21 `beurling_insert`
From `hσ`: `g ∈ F^p`, `‖g‖ ≤ 1`, `g = 0` on `Λ`, `F_g(z) > c` (`lt_iSup_iff`, twice). Let `v` with
`s := ‖v|insert z Λ‖ < ∞`. Then `‖v|Λ‖ ≤ s` and `|v(z)| e^{−φ(z)} ≤ s`. `f` interpolates `v|Λ`, `‖f‖ ≤ M s`.
`k := (v(z) − f(z))/g(z)` and `h := f + k g`: entire, `h = v` on `Λ` (`g = 0` there) and at `z`.
`|k| = |v(z) − f(z)| e^{−φ(z)} / F_g(z) ≤ (s + C₀ M s)/c` (point evaluation `hC₀`). So
`‖h‖ ≤ ‖f‖ + |k|‖g‖ ≤ (M + (1 + C₀M)/c) s` (M07 `fockNorm_add_le` with `hφ : Continuous φ` and the continuous `f`, `kg`;
`fockNorm_const_mul`; `p ≥ 1`). ∎ (S-26)

### 4.22 `isInterpolating_insert`
If `z ∈ Λ`, `insert z Λ = Λ`. Otherwise: `M` (§4.2), `C₀ := C_ev` (§4.15), `σ > 0` (§4.20), `c ∈ (0, σ)` real
(`ENNReal.lt_iff_exists_nnreal_btwn`), and §4.21 (`Continuous φ` from `hφ.weight.continuousOn` and
`continuousOn_univ`: `IsSubharmonicWeight` is continuous on `univ`). ∎

### 4.23 `beurlingSigma_transl`
Write `s := ρ(x)`, `τ := tau x s`, `ψ := fun ζ ↦ φ(τ ζ) − Re H(ζ)`, `μ_x := densityMeasure (pullbackDensity w x s)`,
`T := transOp x s H`, `T⁻¹ := transOpInv x s H`.
- For a competitor `f` of `σ_φ(τ z, Λ)` (`f ∈ F^p_φ`, `‖f‖ ≤ 1`, `f = 0` on `Λ`), `T f` is a competitor of
  `σ_ψ(z, τ⁻¹Λ)`: `MemFock` by M12 `memFock_transl_iff` (`hH`), same norm by `fockNorm_transl`, and
  `T f(a) = f(τ a) e^{−H(a)} = 0` for `τ a ∈ Λ`. Its value: `|T f(z)| e^{−ψ(z)} = |f(τ z)| e^{−φ(τ z)}`
  (`Complex.norm_exp`: `|e^{−H}| = e^{−Re H}`).
- Conversely, for a competitor `g` of `σ_ψ(z, τ⁻¹Λ)`, `f := T⁻¹ g` has `T f = g` (`transOp_transOpInv`, `s ≠ 0`), so
  `f ∈ F^p_φ` with the same norm (the two wrappers again), and `f(λ) = g(τ⁻¹λ) e^{H(τ⁻¹λ)} = 0` for `λ ∈ Λ`
  (`τ(τ⁻¹ λ) = λ`, `tau_tauInv`). Its value at `τ z` equals the value of `g` at `z` by the first item.
So the two suprema range over the same set of values (`le_antisymm`, `iSup₂_le`, `le_iSup₂_of_le`). ∎

### 4.24 `lemma33_beurlingSigma`
Suppose not: for every `n` some `z_n` with `|z_n − a| ≥ ερ(z_n)` (`a ∈ Λ`) and `σ(z_n, Λ) ≤ 1/(n+1)`. `Λ` is
`δ`-separated (`lemma27a`), `M₀` an interpolation constant. M12 `corollary25` for `z_n`: `ns, H, φ', w', Λ'`,
`TendstoWeak` of `Λ_k := τ_k ⁻¹' Λ` (`τ_k := tau (z (ns k)) (ρ (z (ns k)))`), `ψ_k := φ∘τ_k − Re H_k`,
`w_k := pullbackDensity w (z (ns k)) (ρ (z (ns k)))`.
1. `Λ_k` interpolate with `M₀` (`isInterpolatingWith_transl_iff`) and are `δ`-separated; so `Λ'` interpolates with
   `M₀` for `F^p_{φ'}` (§4.12).
2. `0 ∉ Λ'`: for `a' ∈ Λ_k`, `|a'| = |τ_k a' − z(ns k)|/ρ(z(ns k)) ≥ ε`; by (W1) every point of `Λ'` has `|·| ≥ ε`.
3. `insert 0 Λ'` is interpolating (§4.22 for the doubling weight `(φ', μ')`, S-29): `f₀ ∈ F^p_{φ'}` with
   `f₀ = 0` on `Λ'`, `f₀(0) = e^{φ'(0)}` (datum `e^{φ'(0)} 1_{\{0\}}`).
4. §4.10 (`R = 0`) with `η_j := 1/(j+1)`: indices `k_j` strictly increasing and `G_j ∈ F^p_{ψ_{k_j}}` with
   `‖G_j‖ ≤ ‖f₀‖' + 1`, `‖G_j|Λ_{k_j}‖ ≤ ‖f₀|Λ'‖' + η_j = η_j`, `|G_j(0) − f₀(0)| ≤ η_j`.
5. `g_j` interpolates `G_j|Λ_{k_j}` with `‖g_j‖ ≤ M₀ η_j`; `h_j := G_j − g_j` vanishes on `Λ_{k_j}`,
   `‖h_j‖ ≤ B := ‖f₀‖' + 1 + M₀` (`fockNorm_add_le`; `ψ_{k_j}` is continuous, being regular), and `|h_j(0)| e^{−ψ_{k_j}(0)} ≥ (e^{φ'(0)} − η_j) e^{−ψ_{k_j}(0)} − C_ev M₀ η_j → 1`
   (`ψ_{k_j}(0) → φ'(0)`; `C_ev` uniform in `Cd`, §4.15). For `j` large it is `≥ 1/2`, and `h_j/B` is a competitor:
   `σ_{ψ_{k_j}}(0, Λ_{k_j}) ≥ 1/(2B)`.
6. By §4.23, `σ_φ(z(ns k_j), Λ) = σ_{ψ_{k_j}}(0, Λ_{k_j}) ≥ 1/(2B)` (`τ_k 0 = z(ns k)`), contradicting
   `≤ 1/(ns k_j + 1)`.
So some `A > 0` (take it in `ℝ≥0`, below the bound obtained) works. ∎

### 4.25 `lemma33`
First part: §4.22. Second part: `A` from §4.24, `C₀ := C_ev`; for `M` and `z` as in the statement, §4.21 with
`c := A` gives the constant `M + (1 + C₀M)/A ≤ (1 + (1 + C₀)/A)(1 + M)`; `C := 1 + (1 + C₀)/A`, and
`IsInterpolatingWith` is monotone in the constant. ∎ (S-27)

### 4.26 `lemma33_uniform` (adding at most `N` separated points; for M18)
Call a finite set `F` *admissible* if `#F ≤ N` and `ε ρ(b) ≤ |a − b|` for all `b ∈ F`, `a ∈ Λ ∪ F`, `a ≠ b`. Subsets
of admissible sets are admissible (with the same or a smaller `N`). We prove by induction on `N` that there is
`C_N ≥ 1`, depending on `N, ε, Λ` (and `φ, w, p`) but not on `M` or `F`, with
`IsInterpolatingWith φ μ p (Λ ∪ F) (C_N(1 + M))` whenever `Λ` interpolates with `M` and `F` is admissible.
(`IsInterpolatingWith` is monotone in the constant.)
*`N = 0`:* `F = ∅`, `Λ ∪ ∅ = Λ`, `C_0 := 1`.
*Step `N − 1 → N`.* **Claim:** there is `c_N > 0` with `c_N < σ(b, Λ ∪ (F ∖ {b}))` for every admissible `F` and every
`b ∈ F ∖ Λ`. Given the claim, let `F` be admissible. If `F ⊆ Λ`, then `Λ ∪ F = Λ` and `C_N ≥ 1` suffices. Otherwise pick
`b ∈ F ∖ Λ`: `Λ ∪ F = insert b (Λ ∪ (F ∖ {b}))`; `F ∖ {b}` is admissible with `N − 1`, so `Λ ∪ (F ∖ {b})` interpolates
with `M₁ := C_{N−1}(1 + M)`; §4.21 (`C₀ := C_ev`, `c := c_N`, `Continuous φ` from the regularity of `(φ, w)`) gives the constant
`M₁ + (1 + C₀M₁)/c_N ≤ C_N(1 + M)` with `C_N := C_{N−1}(1 + C₀/c_N) + 1/c_N ≥ 1`.

*Proof of the claim* (as §4.24, with the sets `Λ̃ := Λ ∪ (F ∖ {b})`). Suppose not: for every `n` there are an admissible
`F_n` and `b_n ∈ F_n ∖ Λ` with `σ(b_n, Λ̃_n) ≤ 1/(n+1)`, `Λ̃_n := Λ ∪ (F_n ∖ {b_n})`. Let `M₀` be an interpolation
constant of `Λ` (§4.2) and `δ ∈ (0, 1]` its separation constant (`lemma27a`).
- *Uniform separation.* For `a ≠ a'` in `Λ ∪ F_n`: if both are in `Λ`, `|a − a'| ≥ δ max(ρ(a), ρ(a'))`. Otherwise one
  of them, say `a'`, is in `F_n`, so `|a − a'| ≥ ερ(a')` and `max(ρ(a), ρ(a')) ≤ ρ(a') + |a − a'| ≤ (1 + 1/ε)|a − a'|`
  (1-Lipschitz). So `Λ̃_n ⊆ Λ ∪ F_n` is `δ''`-separated, `δ'' := min(δ, ε/(1+ε))`, uniformly in `n`.
- *Away from `b_n`.* Every `a ∈ Λ̃_n` is `≠ b_n` (`b_n ∉ Λ`), so `ερ(b_n) ≤ |a − b_n|` (admissibility at `b := b_n`).
  With `τ_n := tau b_n (ρ(b_n))`, every point `a'` of `Λ̃'_n := τ_n ⁻¹' Λ̃_n` has `|a'| = |τ_n a' − b_n|/ρ(b_n) ≥ ε`.
- *Limits.* M12 `corollary25` for `Λ` along `b_n`: `ns₁, H, φ', w', Λ'`. `exists_subseq_tendstoCompactwise` for
  `k ↦ τ_{ns₁ k} ⁻¹' (F_{ns₁ k} ∖ {b_{ns₁ k}})`: `ns₂, F*`. Along `ns := ns₁ ∘ ns₂` (`TendstoWeak.comp`,
  `TendstoCompactwise.comp`, `StrictMono.tendsto_atTop`) and with `Λ̃'_n = τ_n⁻¹'Λ ∪ τ_n⁻¹'(F_n ∖ {b_n})`
  (`Set.preimage_union`), `TendstoCompactwise.union` gives `TendstoWeak (Λ̃'_{ns k}) ψ_k w_k atTop (Λ' ∪ F*) φ' w'`,
  where `ψ_k := φ ∘ τ_{ns k} − Re H_{ns₂ k}` and `w_k` the translated density. The `(ψ_k, w_k)` are regular with
  `Cd, K` (`IsRegularWeight.transl`), the `Λ̃'_{ns k}` are `δ''`-separated for `w_k` (`isRhoSeparatedWith_transl_iff`).
  (No finiteness of `F*` is needed.)
- *The limit set interpolates.* By the induction hypothesis (with `M₀`), every `Λ̃_n` interpolates with
  `M₁ := C_{N−1}(1 + M₀)` (`F_n ∖ {b_n}` is admissible with `N − 1`), hence so does `Λ̃'_n` for `(ψ, w)`
  (`isInterpolatingWith_transl_iff`), and §4.12 gives `IsInterpolatingWith φ' μ' p (Λ' ∪ F*) M₁`.
- `0 ∉ Λ' ∪ F*`: every point of `Λ̃'_n` has `|·| ≥ ε`, and by (W1) so does every point of the limit. So
  `insert 0 (Λ' ∪ F*)` interpolates (§4.22 for the doubling weight `(φ', μ')`): `f₀ ∈ F^p_{φ'}` with `f₀ = 0` on
  `Λ' ∪ F*` and `f₀(0) = e^{φ'(0)}`.
- *Correction.* §4.10 (`R = 0`, separation `δ''`) with `η_j := 1/(j+1)`: indices `k_j` strictly increasing and
  `G_j ∈ F^p_{ψ_{k_j}}` with `‖G_j‖ ≤ ‖f₀‖' + 1`, `‖G_j|Λ̃'_{ns k_j}‖ ≤ η_j`, `|G_j(0) − f₀(0)| ≤ η_j`. Interpolating
  `G_j|Λ̃'_{ns k_j}` with constant `M₁` and subtracting, as in §4.24 step 5:
  `σ_{ψ_{k_j}}(0, Λ̃'_{ns k_j}) ≥ 1/(2B)` for `j` large, `B := ‖f₀‖' + 1 + M₁`.
- By §4.23, `σ_φ(b_{ns k_j}, Λ̃_{ns k_j}) ≥ 1/(2B)` (`τ_n 0 = b_n`), contradicting `≤ 1/(ns k_j + 1)`. ∎
(S-30. No locality hypothesis on the added points is needed, since the argument never uses finiteness of `F*`;
M18's use — a bounded cluster around `z_k` — is a special case.)

## 5. Lean statements (verbatim copies of the scaffold files)

### 5.1 `MarcoMassanedaOrtega/SampInt.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.SampInt.Lemma27b
import MarcoMassanedaOrtega.SampInt.Cutoff
import MarcoMassanedaOrtega.SampInt.Interp
import MarcoMassanedaOrtega.SampInt.Lemma29
import MarcoMassanedaOrtega.SampInt.ApproxMain

/-!
# M13, part 1 — Preliminary properties of sampling and interpolating sequences
(paper, §4 and §4.1, pp. 890–894)

Blueprint: `blueprint/M13_SampInt.md`.

* The interpolation constant (`IsInterpolating.exists_isInterpolatingWith`, Baire category
  in `ℓ^p(Λ)`; the paper's "closed graph theorem", p. 864).
* Lemma 27 (a)–(d), with gradient-free proofs.
* The two transfer lemmas between a weak limit and its approximants
  (`exists_approx_of_tendstoWeak`, limit → approximants, via Theorem C in `L^p(σ)`;
  `isInterpolatingWith_of_tendstoWeak`, approximants → limit, via normal families and Fatou),
  and Proposition 28 (a), (b) in the abstract form (`isSampling_of_tendstoWeak`) and as printed.
* Lemma 29 and Corollary 30 (Beurling's characterisation of `Samp F^∞_φ`).

Lemma 27 and the interpolation constant are stated for general doubling weights (they are used
in Theorem 31, which is a main statement for general weights); everything involving weak
limits is stated for regular weights (`IsRegularWeight`, blueprint README §2.7).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-- `Λ` is a *uniqueness set* for `F^p_φ`: the only `f ∈ F^p_φ` vanishing on `Λ` is `0`. -/
def IsUniquenessSet (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (Λ : Set ℂ) : Prop :=
  ∀ f : ℂ → ℂ, MemFock φ μ p f → (∀ a ∈ Λ, f a = 0) → f = 0

theorem isSampling_iff_exists_isSamplingWith (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞)
    (Λ : Set ℂ) : IsSampling φ μ p Λ ↔ ∃ C : ℝ≥0, 0 < C ∧ IsSamplingWith φ μ p Λ C := Iff.rfl

theorem IsInterpolatingWith.isInterpolating {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞}
    {Λ : Set ℂ} {M : ℝ≥0} (h : IsInterpolatingWith φ μ p Λ M) : IsInterpolating φ μ p Λ :=
  fun v hv ↦ (h v hv).imp fun _ hf ↦ ⟨hf.1, hf.2.1⟩

/-- **The interpolation constant** (paper, p. 864): an interpolating sequence interpolates with
a bound `‖f‖ ≤ M ‖v‖`.  Proof by the Baire category theorem in `ℓ^p(Λ)`, normal families and
Fatou's lemma. -/
theorem IsInterpolating.exists_isInterpolatingWith {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞}
    {Λ : Set ℂ} (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsInterpolating φ μ p Λ) :
    ∃ M : ℝ≥0, IsInterpolatingWith φ μ p Λ M :=
  SampIntAux.exists_isInterpolatingWith_of_isInterpolating hφ hp h

/-- A sampling sequence is a uniqueness set.  (The weight hypothesis matters: for `μ = 0` the
measure `σ` vanishes and `∅` is sampling for every `p < ∞`.) -/
theorem IsSampling.isUniquenessSet {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (h : IsSampling φ μ p Λ) : IsUniquenessSet φ μ p Λ := by
  …

/-! ## Lemma 27 -/

/-- **Lemma 27(a)**, uniform form: an interpolating sequence with constant `M` is
`δ`-separated, `δ = δ(Cd, p, M)`. -/
theorem lemma27a_uniform (Cd : ℝ≥0) (p : ℝ≥0∞) (hp : 1 ≤ p) (M : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ Λ : Set ℂ, IsInterpolatingWith φ μ p Λ M → IsRhoSeparatedWith μ δ Λ := by
  …

/-- **Lemma 27(a)** (p. 891): interpolating sequences are `ρ`-separated. -/
theorem lemma27a {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsInterpolating φ μ p Λ) :
    IsRhoSeparated μ Λ := by
  …

/-- An interpolating uniqueness set is sampling (paper, p. 896: "otherwise `Λ` would also be
sampling"): the interpolant of `f|Λ` is `f` itself. -/
theorem isSampling_of_isInterpolating_of_isUniquenessSet {φ : ℂ → ℝ} {μ : Measure ℂ}
    {p : ℝ≥0∞} {Λ : Set ℂ} (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p)
    (hI : IsInterpolating φ μ p Λ) (hU : IsUniquenessSet φ μ p Λ) : IsSampling φ μ p Λ := by
  …

/-- The counting bound in the proof of **Lemma 27(c)**: for `p < ∞`, a sampling sequence has at
most `N` points in every disc `D^r(z)`, for some `r > 0`. -/
theorem lemma27c_count {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hp' : p ≠ ∞) (h : IsSampling φ μ p Λ) :
    ∃ (r : ℝ) (N : ℕ), 0 < r ∧ ∀ z : ℂ, (Λ ∩ rhoBall μ z r).encard ≤ N := by
  …

/-- **Lemma 27(c)** (p. 891): for `p < ∞`, a sampling sequence is a finite union of `ρ`-separated
sequences. -/
theorem lemma27c {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hp' : p ≠ ∞) (h : IsSampling φ μ p Λ) :
    IsFiniteUnionRhoSeparated μ Λ := by
  …

/-- **Lemma 27(b)** (p. 891): a sampling sequence contains a `ρ`-separated sampling
subsequence. -/
theorem lemma27b {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsSampling φ μ p Λ) :
    ∃ Λ' ⊆ Λ, IsRhoSeparated μ Λ' ∧ IsSampling φ μ p Λ' :=
  SampIntAux.lemma27b_aux hφ hp h (fun hpt ↦ lemma27c_count hφ hp hpt h)
    (fun hpt ↦ lemma27c hφ hp hpt h)

/-- Lemma 27(d), step 1 for `p = ∞`: every point is at `ρ`-distance `< s` from `Λ`. -/
private theorem lemma27d_top {φ : ℂ → ℝ} {μ : Measure ℂ} {Λ : Set ℂ} {Cd Cs : ℝ≥0} {C : ℝ}
    {m : ℕ} (hμ : IsDoublingMeasure μ Cd) (hCs : 0 < Cs) (hC : 0 < C) (hm1 : (1 : ℝ) ≤ m)
    (hpkz : ∀ z, ∃ f : ℂ → ℂ, MemFock φ μ ∞ f ∧ ‖f z‖ * Real.exp (-φ z) = 1 ∧
      ∀ a, ‖f a‖ * Real.exp (-φ a) ≤ C * (1 + qdist μ z a) ^ (-(m : ℝ)))
    (hS : ∀ f, MemFock φ μ ∞ f → fockNorm φ μ ∞ f ≤ Cs * seqNorm φ ∞ Λ f) :
    ∃ s : ℝ, 1 ≤ s ∧ ∀ z, ∃ a ∈ Λ, dist z a < s * massRadius μ z := by
  …

/-- Lemma 27(d), step 1 for `p < ∞`: every point is at `ρ`-distance `< s` from `Λ`. -/
private theorem lemma27d_fin {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ} {Cd Cs : ℝ≥0}
    {C Cev δ : ℝ} {m : ℕ} (hp : 1 ≤ p) (hpt : p ≠ ∞) (hμ : IsDoublingMeasure μ Cd)
    (hCs : 0 < Cs) (hC : 0 < C) (hCev : 0 < Cev)
    (hsepδ : IsRhoSeparatedWith μ δ Λ)
    (hev : ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ z : ℂ,
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal Cev * fockNorm φ μ p f)
    (hpkz : ∀ z, ∃ f : ℂ → ℂ, MemFock φ μ p f ∧ ‖f z‖ * Real.exp (-φ z) = 1 ∧
      ∀ a, ‖f a‖ * Real.exp (-φ a) ≤ C * (1 + qdist μ z a) ^ (-(m : ℝ)))
    (hS : ∀ f, MemFock φ μ p f → fockNorm φ μ p f ≤ Cs * seqNorm φ p Λ f)
    (h7 : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ μ' : Measure ℂ, IsDoublingMeasure μ' Cd →
      ∀ Λ' : Set ℂ, IsRhoSeparatedWith μ' δ Λ' → ∀ z : ℂ,
        ∑' a : ↥(Λ' \ rhoBall μ' z R), ENNReal.ofReal ((1 + qdist μ' z a) ^ (-(m * p.toReal))) ≤
          ENNReal.ofReal ε) :
    ∃ s : ℝ, 1 ≤ s ∧ ∀ z, ∃ a ∈ Λ, dist z a < s * massRadius μ z := by
  …

/-- **Lemma 27(d)** (p. 891): the discs `D^r(λ)`, `λ` in a `ρ`-separated sampling sequence,
cover `ℂ` for some `r > 0`. -/
theorem lemma27d {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsSampling φ μ p Λ)
    (hsep : IsRhoSeparated μ Λ) : ∃ r : ℝ, 0 < r ∧ ⋃ a ∈ Λ, rhoBall μ a r = univ := by
  …

/-! ## Transfer between a weak limit and its approximants -/

/-- A smooth radial cut-off: `X = 1` on `‖z‖ ≤ R₁`, `X = 0` on `‖z‖ ≥ R₂`,
`|∂̄X| ≤ C₀/(R₂ - R₁)` (paper, proof of Proposition 28). -/
theorem exists_cutoff : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ R₁ R₂ : ℝ, 0 < R₁ → R₁ < R₂ →
    ∃ X : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) X ∧ (∀ z, 0 ≤ X z ∧ X z ≤ 1) ∧
      (∀ z, ‖z‖ ≤ R₁ → X z = 1) ∧ (∀ z, R₂ ≤ ‖z‖ → X z = 0) ∧
      ∀ z, ‖dbar (fun ζ ↦ (X ζ : ℂ)) z‖ ≤ C₀ / (R₂ - R₁) :=
  SampIntAux.exists_cutoff_aux

/-- The product rule for `∂̄` with a smooth real cut-off (proof of Proposition 28(a)):
`∂̄(f X) = f ∂̄X` weakly on `ℂ` for `f` entire and `X` smooth.  (From the vendored
`OC.isWeakDbarSol_of_contDiffOn`, `OC.dbar_mul`, `OC.dbar_eq_zero_of_differentiableAt`.) -/
theorem isWeakDbarSol_mul_smooth {f : ℂ → ℂ} (hf : Differentiable ℂ f) {X : ℂ → ℝ}
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) :
    IsWeakDbarSol univ (fun z ↦ f z * (X z : ℂ)) (fun z ↦ f z * dbar (fun ζ ↦ (X ζ : ℂ)) z) :=
  SampIntAux.isWeakDbarSol_mul_smooth_aux hf hX

/-- **Transfer from the limit to the approximants** (the construction in the proof of
Proposition 28(a), p. 892, and of Lemma 33, p. 897): a function `f ∈ F^p_{φ'}` of the limit space
is approximated, for `i` eventually, by `G ∈ F^p_{φs i}` with almost the same norm, almost
the same `ℓ^p` norm on the sets, and almost the same values on a given disc. -/
theorem exists_approx_of_tendstoWeak {ι : Type*} {l : Filter ι} {Λs : ι → Set ℂ}
    {φs ws : ι → ℂ → ℝ} {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K δ : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hreg : ∀ i, IsRegularWeight (φs i) (ws i) Cd K)
    (hreg' : IsRegularWeight φ' w' Cd K) (hδ : 0 < δ)
    (hsep : ∀ i, IsRhoSeparatedWith (densityMeasure (ws i)) δ (Λs i))
    (hlim : TendstoWeak Λs φs ws l Λ' φ' w') {f : ℂ → ℂ}
    (hf : MemFock φ' (densityMeasure w') p f) {η : ℝ} (hη : 0 < η) (R : ℝ) :
    ∀ᶠ i in l, ∃ G : ℂ → ℂ, MemFock (φs i) (densityMeasure (ws i)) p G ∧
      fockNorm φ' (densityMeasure w') p f ≤
        fockNorm (φs i) (densityMeasure (ws i)) p G + ENNReal.ofReal η ∧
      fockNorm (φs i) (densityMeasure (ws i)) p G ≤
        fockNorm φ' (densityMeasure w') p f + ENNReal.ofReal η ∧
      seqNorm (φs i) p (Λs i) G ≤ seqNorm φ' p Λ' f + ENNReal.ofReal η ∧
      ∀ z, ‖z‖ ≤ R → ‖G z - f z‖ ≤ η :=
  SampIntAux.exists_approx_of_tendstoWeak_aux hp hreg hreg' hδ hsep hlim hf hη R

/-- **Proposition 28(a), abstract form**: weak limits of uniformly separated sequences that are
sampling with a common constant are sampling. -/
theorem isSampling_of_tendstoWeak {ι : Type*} {l : Filter ι} [l.NeBot] {Λs : ι → Set ℂ}
    {φs ws : ι → ℂ → ℝ} {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K δ : ℝ} {p : ℝ≥0∞}
    {C : ℝ≥0} (hp : 1 ≤ p) (hreg : ∀ i, IsRegularWeight (φs i) (ws i) Cd K)
    (hreg' : IsRegularWeight φ' w' Cd K) (hδ : 0 < δ)
    (hsep : ∀ i, IsRhoSeparatedWith (densityMeasure (ws i)) δ (Λs i))
    (hS : ∀ i, IsSamplingWith (φs i) (densityMeasure (ws i)) p (Λs i) C)
    (hlim : TendstoWeak Λs φs ws l Λ' φ' w') :
    IsSampling φ' (densityMeasure w') p Λ' := by
  …

/-- **Proposition 28(b), abstract form** (transfer from the approximants to the limit): weak
limits of sequences that are interpolating with a common constant `M` are interpolating with
the same constant. -/
theorem isInterpolatingWith_of_tendstoWeak {Λs : ℕ → Set ℂ} {φs ws : ℕ → ℂ → ℝ}
    {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {M : ℝ≥0} (hp : 1 ≤ p)
    (hreg : ∀ n, IsRegularWeight (φs n) (ws n) Cd K) (hreg' : IsRegularWeight φ' w' Cd K)
    (hI : ∀ n, IsInterpolatingWith (φs n) (densityMeasure (ws n)) p (Λs n) M)
    (hlim : TendstoWeak Λs φs ws atTop Λ' φ' w') :
    IsInterpolatingWith φ' (densityMeasure w') p Λ' M := by
  …

/-- **Proposition 28(a)** (p. 892). -/
theorem proposition28a {φ w φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ}
    (hφ : IsRegularWeight φ w Cd K) (hp : 1 ≤ p) (hsep : IsRhoSeparated (densityMeasure w) Λ)
    (hS : IsSampling φ (densityMeasure w) p Λ) (hL : IsWeakLimit φ w Λ φ' w' Λ') :
    IsSampling φ' (densityMeasure w') p Λ' := by
  …

/-- **Proposition 28(b)** (p. 892).  (The printed hypothesis "`Λ` `ρ`-separated" is automatic,
Lemma 27(a).) -/
theorem proposition28b {φ w φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ}
    (hφ : IsRegularWeight φ w Cd K) (hp : 1 ≤ p) (hI : IsInterpolating φ (densityMeasure w) p Λ)
    (hL : IsWeakLimit φ w Λ φ' w' Λ') : IsInterpolating φ' (densityMeasure w') p Λ' := by
  …

/-! ## Lemma 29 and Corollary 30 -/

/-- The common core of Lemma 29 and Corollary 30: if `Λ` fails to be sampling for
`F^∞_{(1+ε_n)φ}` with constant `n + 1`, `ε_n → 0`, some weak limit of `Λ` is not a uniqueness set
for `F^∞_{φ'}`. -/
theorem exists_isWeakLimit_not_isUniquenessSet {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) {Λ : Set ℂ} (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hns : ∀ n : ℕ, ¬ IsSamplingWith (fun z ↦ (1 + ε n) * φ z)
      (ENNReal.ofReal (1 + ε n) • densityMeasure w) ∞ Λ ((n : ℝ≥0) + 1)) :
    ∃ (φ' w' : ℂ → ℝ) (Λ' : Set ℂ), IsWeakLimit φ w Λ φ' w' Λ' ∧
      ¬ IsUniquenessSet φ' (densityMeasure w') ∞ Λ' :=
  SampIntAux.exists_isWeakLimit_not_isUniquenessSet_aux hφ ε hε hns

/-- **Lemma 29** (p. 894). -/
theorem lemma29 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K) {Λ : Set ℂ}
    (h : ∀ (φ' w' : ℂ → ℝ) (Λ' : Set ℂ), IsWeakLimit φ w Λ φ' w' Λ' →
      IsUniquenessSet φ' (densityMeasure w') ∞ Λ') :
    ∃ ε : ℝ, 0 < ε ∧
      IsSampling (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • densityMeasure w) ∞ Λ := by
  …

/-- **Corollary 30** (p. 894). -/
theorem corollary30 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    {Λ : Set ℂ} (hsep : IsRhoSeparated (densityMeasure w) Λ) :
    IsSampling φ (densityMeasure w) ∞ Λ ↔ ∀ (φ' w' : ℂ → ℝ) (Λ' : Set ℂ),
      IsWeakLimit φ w Λ φ' w' Λ' → IsUniquenessSet φ' (densityMeasure w') ∞ Λ' := by
  …

end MMO
```

### 5.2 `MarcoMassanedaOrtega/NoSampIntTheorem31.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.SampInt

/-!
# M13, part 2a — Theorem 31 (no sequence is sampling and interpolating)

Split off from `MarcoMassanedaOrtega/NoSampInt.lean` to keep files short; see the docstring there.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Auxiliary lemmas -/

/-- Factoring out the zero at `z` of an entire function that does not vanish identically:
`f(ζ) = (ζ - z)^k q(ζ)` with `q` entire and `q(z) ≠ 0`. -/
theorem NSI.exists_eq_pow_mul_of_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w : ℂ}
    (hw : f w ≠ 0) (z : ℂ) :
    ∃ (k : ℕ) (q : ℂ → ℂ), Differentiable ℂ q ∧ q z ≠ 0 ∧ ∀ ζ, f ζ = (ζ - z) ^ k * q ζ := by
  …

/-- The quotient `q = f/(ζ - z)^k` of a function `f ∈ F^p_φ` is in `F^p_φ`. -/
theorem NSI.memFock_of_eq_pow_mul {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞}
    (hφ : IsDoublingWeight φ μ) {f q : ℂ → ℂ} (hf : MemFock φ μ p f) (hq : Differentiable ℂ q)
    {z : ℂ} {k : ℕ} (hfq : ∀ ζ, f ζ = (ζ - z) ^ k * q ζ) : MemFock φ μ p q := by
  …

/-- `‖v|Λ‖ ≤ ‖v|S‖` when `v` vanishes on `Λ ∖ S`. -/
theorem NSI.seqNorm_le_of_eq_zero {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ S : Set ℂ}
    {v : ℂ → ℂ} (hv : ∀ a ∈ Λ, a ∉ S → v a = 0) : seqNorm φ p Λ v ≤ seqNorm φ p S v := by
  …

/-- The `ℓ^p_φ` norm on a singleton. -/
theorem NSI.seqNorm_singleton {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0) (a : ℂ) (v : ℂ → ℂ) :
    seqNorm φ p {a} v = ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) := by
  …

/-- Summing local bounds over the disjoint discs `D^{δ/2}(a)`, `a` in a `δ`-separated set. -/
private theorem NSI.seqNorm_le_of_local {φ : ℂ → ℝ} {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ) {S : Set ℂ}
    (hS : IsRhoSeparatedWith μ δ S) {u G : ℂ → ℂ} (hG : Continuous G) {C : ℝ≥0∞}
    (hloc : ∀ a ∈ S, ENNReal.ofReal (‖u a‖ * Real.exp (-φ a)) ≤
      C * eLpNorm G p ((sigmaMeasure μ).restrict (rhoBall μ a (δ / 2)))) :
    seqNorm φ p S u ≤ C * eLpNorm G p (sigmaMeasure μ) := by
  …

/-! ## Theorem 31 -/

/-- The auxiliary function `F_E` of the key estimate (15) belongs to `F^p_φ`. -/
private theorem NSI.memFock_FE {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞}
    (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ} (hgm : MemFock φ μ p g) {F : Finset ℂ} (b : ℂ)
    (hFg : ∀ a ∈ F, g a = 0) (c : ℂ → ℂ)
    (hFE : Differentiable ℂ fun ζ ↦ (ζ - b) * ∑ a ∈ F, c a * dslope g a ζ) :
    MemFock φ μ p (fun ζ ↦ (ζ - b) * ∑ a ∈ F, c a * dslope g a ζ) := by
  …

/-- The derivative of `(ζ - b) h(ζ)` at `b` is `h(b)`. -/
private theorem NSI.deriv_mul_sub_self {h : ℂ → ℂ} {b : ℂ} (hh : DifferentiableAt ℂ h b) :
    deriv (fun ζ ↦ (ζ - b) * h ζ) b = h b := by
  …

/-- The value at `b` of the auxiliary sum of divided slopes in the key estimate (15). -/
private theorem NSI.sum_dslope_at {μ : Measure ℂ} {g : ℂ → ℂ} {F : Finset ℂ} {b : ℂ}
    (hgb : g b = 1) (hFg : ∀ a ∈ F, g a = 0) (hFb : ∀ a ∈ F, a ≠ b) :
    (∑ a ∈ F, (massRadius μ a : ℂ) / (starRingEnd ℂ) (b - a) * dslope g a b) =
      ((∑ a ∈ F, massRadius μ a / ‖a - b‖ ^ 2 : ℝ) : ℂ) := by
  …

/-- A product of `ENNReal.ofReal`s and `ℝ≥0`-constants as a single `ENNReal.ofReal`. -/
private theorem NSI.ofReal_mul_chain {C1 C2 E : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2) (Cs M : ℝ≥0) :
    ENNReal.ofReal C1 * (Cs * (ENNReal.ofReal C2 * (M * ENNReal.ofReal E))) =
      ENNReal.ofReal (C1 * Cs * C2 * M * E) := by
  …

/-- Pulling `ρ(b)` out of the sum in the key estimate (15). -/
private theorem NSI.sum_mul_massRadius_div_sq {μ : Measure ℂ} {F : Finset ℂ} {b : ℂ} :
    ∑ a ∈ F, massRadius μ a * massRadius μ b / ‖a - b‖ ^ 2 =
      (∑ a ∈ F, massRadius μ a / ‖a - b‖ ^ 2) * massRadius μ b := by
  …

/-- **The key estimate (15)** (p. 894): if `Λ` is sampling and interpolating, then
`sup_{λ* ∈ Λ} ∑_{λ ≠ λ*} ρ(λ) ρ(λ*) / |λ - λ*|² < ∞`, in the form of a bound on all finite partial
sums (the series of the paper's auxiliary function `F` need not converge). -/
theorem sum_massRadius_mul_div_sq_le {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hS : IsSampling φ μ p Λ)
    (hI : IsInterpolating φ μ p Λ) :
    ∃ S : ℝ, ∀ b ∈ Λ, ∀ F : Finset ℂ, (↑F : Set ℂ) ⊆ Λ → b ∉ F →
      ∑ a ∈ F, massRadius μ a * massRadius μ b / ‖a - b‖ ^ 2 ≤ S := by
  …

/-- The contribution of one disc to the sum (15) in `NSI.geom_scale`. -/
private theorem NSI.geom_term {r t ρs ρa d : ℝ} (hr : 0 < r) (ht : 0 < t) (hρa0 : 0 ≤ ρa)
    (hρa : ρa ≤ ρs) (h1 : t / 8 < d) (h2 : d < 2 * t) :
    Real.pi * (r * ρa) ^ 2 / (4 * Real.pi * r ^ 2 * t ^ 2) ≤ ρa * ρs / d ^ 2 := by
  …

/-- One dyadic scale of the geometric half of Theorem 31 (blueprint §4.17, steps 2–3): the discs
`D^r(a)`, `ρ(a) ≤ ρ(b)`, covering `D(c, t/2) ∖ D(w, t/4) ⊆ D(0, M)` lie at distance `≍ t` from
`b` and contribute at least `3/(64 r²)` to the sum (15). -/
private theorem NSI.geom_scale {μ : Measure ℂ} {r M ρs t : ℝ} {b w : ℂ} (T : Finset ℂ)
    (hr : 0 < r) (hM : 0 < M) (hw : ‖w‖ < M) (hwb : dist w b < r * ρs) (hρs : 0 < ρs)
    (ht1 : 16 * r * ρs ≤ t) (ht2 : t ≤ M)
    (hcovT : ∀ z, ‖z‖ < M → ∃ a ∈ T, dist z a < r * massRadius μ a)
    (hmax : ∀ a ∈ T, massRadius μ a ≤ ρs) :
    3 / (64 * r ^ 2) ≤ ∑ a ∈ T.filter (fun a ↦ t / 8 < dist a b ∧ dist a b < 2 * t),
      massRadius μ a * ρs / ‖a - b‖ ^ 2 := by
  …

/-- Sublinear growth of the radius function: `ρ(w) ≤ B M^β` for `|w| < M`, `M ≥ 1`. -/
private theorem NSI.exists_growth_bound {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) :
    ∃ B β : ℝ, 0 < B ∧ 0 < β ∧ β < 1 ∧
      ∀ M : ℝ, 1 ≤ M → ∀ w : ℂ, ‖w‖ < M → massRadius μ w ≤ B * M ^ β := by
  …

/-- A set of points of a `ρ`-separated set `Λ`, within `D^r` of a bounded set and with bounded
radius, is finite. -/
private theorem NSI.finite_of_bounded {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hΛ : IsRhoSeparatedWith μ δ Λ) {AM : Set ℂ} {r M Rb : ℝ} (hAMΛ : ∀ a ∈ AM, a ∈ Λ)
    (hz : ∀ a ∈ AM, ∃ z : ℂ, ‖z‖ < M ∧ dist z a < r * massRadius μ a)
    (hρ : ∀ a ∈ AM, massRadius μ a ≤ Rb) (hr0 : 0 ≤ r) : AM.Finite := by
  …

/-- For `X > 0` and `0 < β < 1` there is `M ≥ 1` with `X M^β ≤ M`. -/
private theorem NSI.exists_scale {X β : ℝ} (hX0 : 0 < X) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ M : ℝ, 1 ≤ M ∧ X * M ^ β ≤ M := by
  …

/-- The geometric half of Theorem 31 for `r ≥ 1` and the covering in pointwise form. -/
private theorem NSI.exists_sum_gt_aux {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hΛ : IsRhoSeparatedWith μ δ Λ) {r : ℝ} (hr : 1 ≤ r)
    (hcov : ∀ z, ∃ a ∈ Λ, dist z a < r * massRadius μ a) (S : ℝ) :
    ∃ b ∈ Λ, ∃ F : Finset ℂ, (↑F : Set ℂ) ⊆ Λ ∧ b ∉ F ∧
      S < ∑ a ∈ F, massRadius μ a * massRadius μ b / ‖a - b‖ ^ 2 := by
  …

/-- **The geometric half of Theorem 31** (p. 895): if the discs `D^r(λ)` of a `ρ`-separated `Λ`
cover `ℂ`, the partial sums of (15) are unbounded. -/
theorem exists_sum_massRadius_mul_div_sq_gt {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) {r : ℝ}
    (hcov : ⋃ a ∈ Λ, rhoBall μ a r = univ) (S : ℝ) :
    ∃ b ∈ Λ, ∃ F : Finset ℂ, (↑F : Set ℂ) ⊆ Λ ∧ b ∉ F ∧
      S < ∑ a ∈ F, massRadius μ a * massRadius μ b / ‖a - b‖ ^ 2 := by
  …

/-- **Theorem 31** (paper, p. 894).  There is no sequence that is both sampling and
interpolating for `F^p_φ`, `p ∈ [1, ∞]`. -/
theorem theorem31 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (Λ : Set ℂ) :
    ¬ (IsSampling φ μ p Λ ∧ IsInterpolating φ μ p Λ) := by
  …

end MMO
```

### 5.3 `MarcoMassanedaOrtega/NoSampInt.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.SampInt
import MarcoMassanedaOrtega.NoSampIntTheorem31

/-!
# M13, part 2 — No sequence is both sampling and interpolating; adding and deleting points
(paper, §4.2 and the end of §4.1, pp. 894–897)

Blueprint: `blueprint/M13_SampInt.md`.

* Theorem 31 (main statement `theorem31`, for general doubling weights and all
  `p ∈ [1, ∞]`), through the key estimate (15) (`sum_massRadius_mul_div_sq_le`, proved with finite
  partial sums) and the geometric contradiction (`exists_sum_massRadius_mul_div_sq_gt`).
* Corollary 32 (deleting finitely many points of a sampling sequence).
* Beurling's `σ^p_φ(z, Λ)` (`beurlingSigma`), its positivity, Beurling's insertion bound,
  Lemma 33 and a uniform version for adding a bounded number of separated points (used in §8).

Auxiliary lemmas are `private`, in the namespace `MMO.NSI`; the record of the formal proof is
`blueprint/M13_SampInt.md`, §8.2.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Corollary 32 -/

/-- `seqNorm` is monotone in the moduli of the values. -/
private theorem NSI.seqNorm_le_of_norm_le {φ : ℂ → ℝ} {p : ℝ≥0∞} {Λ : Set ℂ} {u v : ℂ → ℂ}
    (h : ∀ a ∈ Λ, ‖u a‖ ≤ ‖v a‖) : seqNorm φ p Λ u ≤ seqNorm φ p Λ v := by
  …

/-- Finite sums of functions of `F^p_φ` are in `F^p_φ` (`1 ≤ p`). -/
private theorem NSI.memFock_sum {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) {ι : Type*}
    (E : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i ∈ E, MemFock φ μ p (f i)) :
    MemFock φ μ p (fun ζ ↦ ∑ i ∈ E, f i ζ) := by
  …

/-- The zero set of an entire function that does not vanish identically is countable. -/
private theorem NSI.countable_setOf_eq_zero {G : ℂ → ℂ} (hG : Differentiable ℂ G) {w : ℂ}
    (hw : G w ≠ 0) : {z | G z = 0}.Countable := by
  …

/-- Locally uniform convergence implies pointwise convergence. -/
private theorem NSI.tendsto_apply_of_tendstoLocallyUniformly {ι β : Type*} [UniformSpace β]
    {l : Filter ι} {F : ι → ℂ → β} {f : ℂ → β} (h : TendstoLocallyUniformly F f l) (z : ℂ) :
    Tendsto (fun i ↦ F i z) l (𝓝 (f z)) :=
  (tendstoLocallyUniformlyOn_univ.2 h).tendsto_at (mem_univ z)

/-- The constant sequence of weights converges locally uniformly. -/
private theorem NSI.tendstoLocallyUniformly_const' (φ : ℂ → ℝ) :
    TendstoLocallyUniformly (fun _ : ℕ ↦ φ) φ atTop :=
  fun _ hu _ ↦ ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hu⟩

/-- If `G ∈ F^p_φ` vanishes on `Λ ∖ {b}` and `G(b) ≠ 0`, every point of `Λ` has a function of
`F^p_φ` that is `1` there and vanishes at the other points of `Λ` (blueprint §4.19). -/
private theorem NSI.exists_delta_function {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞}
    (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ} {b : ℂ} {G : ℂ → ℂ} (hG : MemFock φ μ p G)
    (hGb : G b ≠ 0) (hG0 : ∀ a ∈ Λ, a ≠ b → G a = 0) {m : ℂ} (hm : m ∈ Λ) :
    ∃ e : ℂ → ℂ, MemFock φ μ p e ∧ e m = 1 ∧ ∀ a ∈ Λ, a ≠ m → e a = 0 := by
  …

/-- Step A of `NSI.isSampling_diff_singleton`: if `Λ ∖ {b}` is not sampling, there are
functions of norm `≤ 1` with arbitrarily small values on `Λ ∖ {b}` and `‖g|Λ‖` bounded below. -/
private theorem NSI.isSampling_diff_singleton_small {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞}
    {Λ : Set ℂ} (hp : 1 ≤ p) {b : ℂ} {Cs : ℝ≥0}
    (hCs : ∀ f : ℂ → ℂ, MemFock φ μ p f →
      (p ≠ ∞ → (Cs : ℝ≥0∞)⁻¹ * seqNorm φ p Λ f ≤ fockNorm φ μ p f) ∧
        fockNorm φ μ p f ≤ Cs * seqNorm φ p Λ f)
    (hns : ¬ IsSampling φ μ p (Λ \ {b})) :
    ∀ n : ℕ, ∃ g : ℂ → ℂ, MemFock φ μ p g ∧ fockNorm φ μ p g ≤ 1 ∧
      (∀ a ∈ Λ \ {b}, ‖g a‖ * Real.exp (-φ a) ≤ 1 / (n + 1)) ∧
      1 ≤ (Cs : ℝ) * (1 / (n + 1) + ‖g b‖ * Real.exp (-φ b)) := by
  …

/-- Step B of `NSI.isSampling_diff_singleton`: a sampling sequence `Λ` carrying a function
`G ∈ F^p_φ` vanishing on `Λ ∖ {b}` with `G(b) ≠ 0` is interpolating. -/
private theorem NSI.isSampling_diff_singleton_interp {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞}
    {Λ : Set ℂ} {Cd : ℝ≥0} (hφ : IsDoublingWeight φ μ) (hμ : IsDoublingMeasure μ Cd)
    (hp : 1 ≤ p) {b : ℂ} (hb : b ∈ Λ) {Cs : ℝ≥0}
    (hCs : ∀ f : ℂ → ℂ, MemFock φ μ p f →
      (p ≠ ∞ → (Cs : ℝ≥0∞)⁻¹ * seqNorm φ p Λ f ≤ fockNorm φ μ p f) ∧
        fockNorm φ μ p f ≤ Cs * seqNorm φ p Λ f)
    {G : ℂ → ℂ} (hGm : MemFock φ μ p G) (hGb : G b ≠ 0) (hG0 : ∀ a ∈ Λ, a ≠ b → G a = 0)
    (hcount : Λ.Countable) : IsInterpolating φ μ p Λ := by
  …

/-- Removing one point from a sampling sequence (the core of Corollary 32, blueprint §4.19). -/
private theorem NSI.isSampling_diff_singleton {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hS : IsSampling φ μ p Λ) (b : ℂ) :
    IsSampling φ μ p (Λ \ {b}) := by
  …

/-- **Corollary 32** (p. 895): deleting finitely many points of a sampling sequence leaves a
sampling sequence. -/
theorem corollary32 {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hS : IsSampling φ μ p Λ) {F : Set ℂ}
    (hF : F.Finite) : IsSampling φ μ p (Λ \ F) := by
  …

/-! ## Beurling's `σ` and Lemma 33 -/

/-- **Beurling's `σ^p_φ(z, Λ)`** (paper, p. 896, after [Beu, pp. 352–354]):
`sup {|f(z)| e^{-φ(z)} : ‖f‖_{F^p_φ} ≤ 1, f|Λ ≡ 0}`. -/
def beurlingSigma (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (z : ℂ) (Λ : Set ℂ) : ℝ≥0∞ :=
  ⨆ (f : ℂ → ℂ) (_ : MemFock φ μ p f ∧ fockNorm φ μ p f ≤ 1 ∧ ∀ a ∈ Λ, f a = 0),
    ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))

/-- `σ^p_φ(z, Λ) > 0` for interpolating `Λ` and `z ∉ Λ` (p. 896; uses Theorem 31). -/
theorem beurlingSigma_pos {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hI : IsInterpolating φ μ p Λ) {z : ℂ}
    (hz : z ∉ Λ) : 0 < beurlingSigma φ μ p z Λ := by
  …

/-- **Beurling's insertion bound** ([Beu, Lemma 4, p. 353]; paper, proof of Lemma 33):
`M(Λ ∪ {z}) ≤ M(Λ) + (1 + C₀ M(Λ)) / c` whenever `σ(z, Λ) > c > 0`, where `C₀` bounds the
point evaluation at `z` (`C₀ = 1` for `p = ∞`; the paper's `(1 + 2M)/σ` is the case `C₀ = 1`).
(`hφ` makes the triangle inequality `fockNorm_add_le` of M07 available.) -/
theorem beurling_insert {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ} {M C₀ c : ℝ≥0}
    {z : ℂ} (hp : 1 ≤ p) (hM : IsInterpolatingWith φ μ p Λ M)
    (hC₀ : ∀ f : ℂ → ℂ, MemFock φ μ p f →
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ C₀ * fockNorm φ μ p f)
    (hc : 0 < c) (hσ : (c : ℝ≥0∞) < beurlingSigma φ μ p z Λ) :
    IsInterpolatingWith φ μ p (insert z Λ) (M + (1 + C₀ * M) / c) := by
  …

/-- **Lemma 33**, first part (p. 896), for general doubling weights.  (For `z ∈ Λ` there is
nothing to prove, so the printed hypothesis `z ∉ Λ` is dropped.) -/
theorem isInterpolating_insert {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hI : IsInterpolating φ μ p Λ) (z : ℂ) :
    IsInterpolating φ μ p (insert z Λ) := by
  …

/-- Translation invariance of `σ` (Lemma 22(b) applied to the competitors), for the standard
translate `τ_x = tau x (ρ(x))` (M11) and any entire `H`. -/
theorem beurlingSigma_transl {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℂ) {H : ℂ → ℂ} (hH : Differentiable ℂ H) (p : ℝ≥0∞) (z : ℂ) (Λ : Set ℂ) :
    beurlingSigma (fun ζ ↦ φ (tau x (massRadius (densityMeasure w) x) ζ) - (H ζ).re)
        (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) p z
        (tau x (massRadius (densityMeasure w) x) ⁻¹' Λ) =
      beurlingSigma φ (densityMeasure w) p (tau x (massRadius (densityMeasure w) x) z) Λ := by
  …

/-- Reindexing a locally uniformly convergent sequence along a strictly increasing map. -/
private theorem NSI.tendstoLocallyUniformly_comp_strictMono {β : Type*} [UniformSpace β]
    {F : ℕ → ℂ → β} {f : ℂ → β} (h : TendstoLocallyUniformly F f atTop) {ns : ℕ → ℕ}
    (hns : StrictMono ns) : TendstoLocallyUniformly (fun k ↦ F (ns k)) f atTop :=
  fun u hu x ↦ let ⟨t, ht, h'⟩ := h u hu x; ⟨t, ht, hns.tendsto_atTop.eventually h'⟩

/-- The core of the weak-limit argument of Lemma 33: if `G` approximates the limit function
`f₀` (with `f₀(0) = e^{φ(0)}`) and vanishes almost on `Λ`, then `σ(0, Λ)` is bounded below. -/
private theorem NSI.beurlingSigma_ge_of_approx {ψ : ℂ → ℝ} {ν : Measure ℂ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) {M : ℝ≥0} {Λ : Set ℂ} {φ0 Cev η E0 N0 B : ℝ} {f₀ G : ℂ → ℂ}
    (hCev : 0 < Cev) (hE0pos : 0 < E0) (hE0 : E0 = Real.exp φ0) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hηE : η ≤ E0 / 2) (hηC : Cev * M * η ≤ 1 / 8) (hN0nn : 0 ≤ N0) (hB : B = N0 + 1 + M)
    (hBpos : 0 < B)
    (hev : ∀ g : ℂ → ℂ, Differentiable ℂ g →
      ENNReal.ofReal (‖g 0‖ * Real.exp (-ψ 0)) ≤ ENNReal.ofReal Cev * fockNorm ψ ν p g)
    (hI : IsInterpolatingWith ψ ν p Λ M) (hψk : ψ 0 < φ0 + Real.log 2)
    (hf₀0 : f₀ 0 = E0) (hGm : MemFock ψ ν p G)
    (hGn : fockNorm ψ ν p G ≤ ENNReal.ofReal N0 + ENNReal.ofReal η)
    (hGs : seqNorm ψ p Λ G ≤ ENNReal.ofReal η) (hG0 : ‖G 0 - f₀ 0‖ ≤ η) :
    ENNReal.ofReal (1 / (8 * B)) ≤ beurlingSigma ψ ν p 0 Λ := by
  …

/-- Choice of the small parameter `η` in the weak-limit argument of Lemma 33. -/
private theorem NSI.exists_small_eta {E0 Cev : ℝ} (hE0pos : 0 < E0) (hCev : 0 < Cev) (M : ℝ≥0) :
    ∃ η : ℝ, 0 < η ∧ η ≤ E0 / 2 ∧ η ≤ 1 ∧ Cev * M * η ≤ 1 / 8 := by
  …

/-- **The weak-limit argument of Lemma 33** (blueprint §4.24, §4.26), for a sequence of sets:
if the sets `Λs n` are uniformly `ρ`-separated, interpolating with a common constant `M` and at
`ρ`-distance `≥ ε` from the points `b n`, then `σ(b n, Λs n)` does not tend to `0`. -/
private theorem NSI.frequently_le_beurlingSigma {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞}
    (hφ : IsRegularWeight φ w Cd K) (hp : 1 ≤ p) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {M : ℝ≥0} (b : ℕ → ℂ) (Λs : ℕ → Set ℂ)
    (hsep : ∀ n, IsRhoSeparatedWith (densityMeasure w) δ (Λs n))
    (hI : ∀ n, IsInterpolatingWith φ (densityMeasure w) p (Λs n) M)
    (hfar : ∀ n, ∀ a ∈ Λs n, ε * massRadius (densityMeasure w) (b n) ≤ dist (b n) a) :
    ∃ c : ℝ≥0, 0 < c ∧ ∃ᶠ n in atTop,
      (c : ℝ≥0∞) ≤ beurlingSigma φ (densityMeasure w) p (b n) (Λs n) := by
  …

/-- Eventually `1/(n+1) < c`. -/
private theorem NSI.eventually_toNNReal_one_div_lt {c : ℝ≥0} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (((1 / ((n : ℝ) + 1)).toNNReal : ℝ≥0) : ℝ≥0∞) < c := by
  …

/-- `IsInterpolatingWith` is monotone in the constant. -/
private theorem NSI.interpolatingWith_mono {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞}
    {Λ : Set ℂ} {M M' : ℝ≥0} (h : IsInterpolatingWith φ μ p Λ M) (hMM : M ≤ M') :
    IsInterpolatingWith φ μ p Λ M' := fun v hv ↦
  let ⟨f, hf, hfv, hfn⟩ := h v hv
  ⟨f, hf, hfv, hfn.trans (by gcongr)⟩

/-- A point `x` with `ε ρ(x) ≤ |x - y|` is `ε/(1+ε)`-separated from `y` in the sense of
`IsRhoSeparatedWith` (1-Lipschitz property of `ρ`). -/
private theorem NSI.mul_max_massRadius_le {μ : Measure ℂ} {ε : ℝ} (hε : 0 < ε) {x y : ℂ}
    (h : ε * massRadius μ x ≤ dist x y) :
    ε / (1 + ε) * max (massRadius μ x) (massRadius μ y) ≤ dist x y := by
  …

/-- The lower bound for `σ` in the proof of Lemma 33 (p. 896): `σ(z, Λ) ≥ A > 0` whenever
`|z - λ| ≥ ε ρ(z)` for all `λ ∈ Λ` (the paper's `d_φ(z, Λ) ≥ ε`). -/
theorem lemma33_beurlingSigma {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsRegularWeight φ w Cd K) (hp : 1 ≤ p)
    (hI : IsInterpolating φ (densityMeasure w) p Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ≥0, 0 < A ∧ ∀ z : ℂ, (∀ a ∈ Λ, ε * massRadius (densityMeasure w) z ≤ dist z a) →
      (A : ℝ≥0∞) < beurlingSigma φ (densityMeasure w) p z Λ := by
  …

/-- **Lemma 33** (p. 896).  Adding a point to an interpolating sequence gives an interpolating
sequence, and at `ρ`-distance `≥ ε` the interpolation constant grows at most by a constant
factor: `M(Λ ∪ {z}) ≤ C (1 + M(Λ))`.  (The printed `C M(Λ)` fails for `Λ = ∅`, where `M(∅) = 0`.) -/
theorem lemma33 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsRegularWeight φ w Cd K) (hp : 1 ≤ p)
    (hI : IsInterpolating φ (densityMeasure w) p Λ) :
    (∀ z ∉ Λ, IsInterpolating φ (densityMeasure w) p (insert z Λ)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ≥0, ∀ M : ℝ≥0, IsInterpolatingWith φ (densityMeasure w) p Λ M →
        ∀ z : ℂ, (∀ a ∈ Λ, ε * massRadius (densityMeasure w) z ≤ dist z a) →
          IsInterpolatingWith φ (densityMeasure w) p (insert z Λ) (C * (1 + M)) := by
  …

/-- The uniform lower bound for `σ` in Lemma 33 (blueprint §4.26): for admissible sets `F`
of at most `N + 1` points, `σ(b, Λ ∪ (F ∖ {b}))` is bounded below uniformly. -/
private theorem NSI.lemma33_uniform_claim {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞}
    {Λ : Set ℂ} (hφ : IsRegularWeight φ w Cd K) (hp : 1 ≤ p) {δ'' ε : ℝ} (hδ''0 : 0 < δ'')
    (hε : 0 < ε) {M₀ : ℝ≥0} (hM₀ : IsInterpolatingWith φ (densityMeasure w) p Λ M₀) (N : ℕ)
    {CN : ℝ≥0}
    (hCN : ∀ M : ℝ≥0, IsInterpolatingWith φ (densityMeasure w) p Λ M →
      ∀ F : Finset ℂ, F.card ≤ N →
        (∀ b ∈ F, ∀ a ∈ Λ ∪ ↑F, a ≠ b → ε * massRadius (densityMeasure w) b ≤ dist a b) →
        IsInterpolatingWith φ (densityMeasure w) p (Λ ∪ ↑F) (CN * (1 + M)))
    (hsepF : ∀ F : Finset ℂ,
      (∀ b ∈ F, ∀ a ∈ Λ ∪ ↑F, a ≠ b → ε * massRadius (densityMeasure w) b ≤ dist a b) →
      IsRhoSeparatedWith (densityMeasure w) δ'' (Λ ∪ ↑F))
    (hadm_erase : ∀ (F : Finset ℂ) (b : ℂ),
      (∀ b ∈ F, ∀ a ∈ Λ ∪ ↑F, a ≠ b → ε * massRadius (densityMeasure w) b ≤ dist a b) →
      ∀ b' ∈ F.erase b, ∀ a ∈ Λ ∪ ↑(F.erase b), a ≠ b' →
        ε * massRadius (densityMeasure w) b' ≤ dist a b') :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ F : Finset ℂ, F.card ≤ N + 1 →
    (∀ b ∈ F, ∀ a ∈ Λ ∪ ↑F, a ≠ b → ε * massRadius (densityMeasure w) b ≤ dist a b) →
    ∀ b ∈ F, b ∉ Λ →
      (c : ℝ≥0∞) < beurlingSigma φ (densityMeasure w) p b (Λ ∪ ↑(F.erase b)) := by
  …

/-- **Lemma 33, uniform version for finite sets** (needed in the proof of Lemma 45, p. 909):
adding at most `N` points, `ε`-separated from each other and from `Λ`
(`ε ρ(b) ≤ |a - b|`), gives an interpolating sequence with constant `C (1 + M)`, where
`C = C(N, ε, Λ)` does not depend on the added points nor on the interpolation constant `M` of `Λ`.
(No bound on the diameter of the added set is needed.) -/
theorem lemma33_uniform {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsRegularWeight φ w Cd K) (hp : 1 ≤ p)
    (hI : IsInterpolating φ (densityMeasure w) p Λ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ M : ℝ≥0, IsInterpolatingWith φ (densityMeasure w) p Λ M →
      ∀ F : Finset ℂ, F.card ≤ N →
        (∀ b ∈ F, ∀ a ∈ Λ ∪ ↑F, a ≠ b → ε * massRadius (densityMeasure w) b ≤ dist a b) →
        IsInterpolatingWith φ (densityMeasure w) p (Λ ∪ ↑F) (C * (1 + M)) := by
  …

end MMO
```

## 6. Degenerate cases checked
- `Λ = ∅`: interpolating with every `M` (all data vanish on `∅`), and not sampling for a doubling weight (a peak
  function `f_z` of §4.4 has `‖f_z‖ > 0 = C‖f_z|∅‖`); in the proof of Theorem 31 this case is `lemma27d` (no disc
  covers `ℂ`).
  `IsSampling.isUniquenessSet` needs `IsDoublingWeight` (for `μ = 0`, `∅` is sampling: §4.1).
- `M = 0` in `lemma27a_uniform`: only `Λ = ∅` interpolates with constant `0`; the proof handles it.
- `z ∈ Λ`: `isInterpolating_insert` is trivial (no hypothesis `z ∉ Λ`); `beurlingSigma_pos` needs `z ∉ Λ`.
- `c = 0` in `beurling_insert` would make the constant `M` (division by `0` in `ℝ≥0`): excluded by `hc`.
- `ε_n = 0` in the core lemma of §4.14: allowed (no sign hypothesis on `ε`; used by `corollary30`).
- `p = ∞` everywhere: `seqNorm`, `fockNorm` are suprema; the first conjunct of `IsSamplingWith` is vacuous.
- Lemma 33 with `Λ = ∅`: the constant `C(1 + M)` (not `CM`) handles it (S-27).
- `lemma33_uniform`: `N = 0` (only `F = ∅`), `F ⊆ Λ` (nothing is added), `b ∈ F ∩ Λ` (such `b` are never inserted),
  points of `F` arbitrarily far from each other (allowed: no diameter bound is needed, §4.26).
- `N = 0` in `lemma27c_count`/`lemma27c`: then `Λ = ∅` (§4.6).

## 7. Interface: what is used from other modules

- **M00** (`Defs.lean`, `Basic.lean`): as listed in the header.
- **M01** (`Bridge.lean`): `isWeakDbarSol_eq_oc`, `dbar_eq_oc` (§4.9, §4.10 step 3).
- **M02** (`Doubling/Basic.lean`): `IsDoublingWeight.exists_isDoublingMeasure` (§3, §4.3, §4.18),
  `IsDoublingWeight.isDoublingMeasure` (regular weights, §4.10–4.14), `IsDoublingMeasure.massRadius_pos` (§4.1, §4.6),
  `IsDoublingMeasure.continuous_massRadius` (§4.10 step 0), `IsDoublingMeasure.lipschitzWith_massRadius` (§4.6,
  §4.10 step 0, §4.26), `corollary3` (§4.8, §4.17), `remark1_five` (§4.17), `massRadius_comparison` (§4.10 step 0).
- **M03** (`Integrals.lean`): `lemma5b_sigma` (§4.4), `corollary7` (§4.8), `IsRhoSeparatedWith` and
  `isRhoSeparated_iff` (§4.1, §4.3, §4.13, §4.24), `IsRhoSeparatedWith.mono` (§4.10), `IsRhoSeparatedWith.pairwiseDisjoint`
  (§4.16), `encard_setOf_mem_rhoBall_le` (§4.7).
- **M07** (`Local.lean`): `lemma19a Cd r hr` (§4.4, §4.10 step 4(d)), `lemma19c Cd (1/2) 1` (§4.3),
  `oscillation Cd 1` (§4.7), `lemma20 Cd` (§4.16 step 5), `lemma20_radius Cd (δ/2)` (§4.16 step 4),
  `norm_le_fockNorm Cd` (§4.15, §4.21–4.26), `bessel Cd δ` (§4.1, §4.11), `bessel_local Cd δ` (§4.10 step 4(c), with
  `U = U_hol` and `U = U_ann`), `exists_subseq_tendsto_fock Cd hp` (§4.2, §4.19, constant weights), `fockNorm_add_le`
  (with `Continuous φ`; §4.1, §4.2, §4.10, §4.21, §4.24), `fockNorm_const_mul` (`‖c‖ₑ`; §4.1, §4.2, §4.21),
  `MemFock.of_norm_le` (§4.16, §4.19, §4.20), `fockNorm_top_eq_eLpNorm` (§4.10 step 3), and the `seqNorm` API
  `seqNorm_mono`, `seqNorm_union_le`, `seqNorm_iUnion_le`, `ofReal_le_seqNorm`, `seqNorm_eq_zero_iff`,
  `seqNorm_const_mul` (§3). The local norms of M07 are restricted-measure norms; convert with
  `eLpNorm_indicator_eq_eLpNorm_restrict` where an indicator form is convenient.
- **M09** (`Peak.lean`): `theorem18_strong Cd 1 one_pos m` (§4.4; decay `(1 + |z−η|/ρ(η))^{−m}`, lower bound
  `c e^{φ(z)−φ(η)}` on `D^r(η)`).
- **M10** (`TheoremC.lean`): `theoremC_sigma_uniform Cd` (§4.10 step 2; admissibility and estimate in `L^p(σ)`, one
  solution `u` for all `p ≥ 1`, constant `C_C : ℝ≥0` uniform over the weights with doubling constant `Cd`).
- **M11** (`Translations.lean`): `tau`, `pullbackDensity`, `transOp` (§4.13–4.14, §4.23–4.26), `transOpInv`,
  `transOp_transOpInv`, `tau_tauInv` (§4.23); everything else through M12.
- **M12** (`WeakLimits.lean`): `TendstoWeak`, `IsWeakLimit` (statements, §4.10–4.14, §4.24–4.26),
  `TendstoCompactwise.eventually_tsum_le` (§4.10 step 4(c)), `TendstoCompactwise.exists_tendsto` (§4.14),
  `TendstoCompactwise.comp`, `TendstoCompactwise.union` (§4.26), `exists_subseq_tendstoCompactwise` (§4.14, §4.26),
  `TendstoWeak.comp` (§4.12, §4.26), `tendstoLocallyUniformly_massRadius` (§4.10 step 0),
  `isRhoSeparatedWith_of_tendstoWeak` (§4.10–4.12), `lemma24` (§4.14), `corollary25` (§4.24, §4.26),
  `IsWeakLimit.isRegularWeight` (§4.13, §4.14), `exists_subseq_tendsto_of_norm_mul_exp_le` (§4.14),
  `exists_subseq_tendsto_of_fockNorm_le` (§4.12), and the wrappers `IsRegularWeight.transl` (§4.13, §4.26),
  `isRhoSeparatedWith_transl_iff` (§4.13, §4.24, §4.26), `isSamplingWith_transl_iff` (§4.13),
  `isInterpolatingWith_transl_iff` (§4.13, §4.24, §4.26), `fockNorm_transl`, `memFock_transl_iff` (§4.23).
- **OC** (vendored): `OC.isWeakDbarSol_of_contDiffOn`, `OC.dbar_mul`, `OC.dbar_eq_zero_of_differentiableAt` (§4.9),
  `OC.IsWeakDbarSol.sub`, `OC.IsWeakDbarSol.congr`, `OC.IsWeakDbarSol.exists_holomorphic` (§4.9, §4.10 step 3), with
  `isOpen_univ` where an open set is required.
- Mathlib: as listed in the header.

**For consumers.**
- M14: `lemma27a`, `IsInterpolating.exists_isInterpolatingWith` (constant `M : ℝ≥0`), `IsUniquenessSet` (unfolds
  definitionally to `∀ f, MemFock … → (∀ a ∈ Λ', f a = 0) → f = 0`), `IsSampling.isUniquenessSet`, `corollary32`,
  `proposition28a`, `lemma29` (no separation hypothesis; binders `∀ (φ' w' : ℂ → ℝ) (Λ' : Set ℂ)`).
- M15: `lemma29`, `IsUniquenessSet`.
- M16, M19: `lemma27a` (M19 also `lemma27b`, `lemma27c`) for doubling weights; regular-weight consumers pass
  `hφ.doublingWeight`.
- M18: `lemma27a`, `IsInterpolating.exists_isInterpolatingWith` (pass `hφ.doublingWeight`), and `lemma33_uniform` in the
  form of §5 (no centre, no radius hypothesis). Its separation hypothesis is global: every `b ∈ F` must satisfy
  `ε ρ(b) ≤ |a − b|` for **all** `a ∈ Λ ∪ F`, `a ≠ b`, not only for the points of `Λ` near the added cluster.

## 8. Implementation notes
- File split: `SampInt.lean` — §4.1–4.14 (imports `WeakLimits.lean` and `TheoremC.lean`); `NoSampInt.lean` —
  §4.15–4.26. Theorem 31 (§4.16–4.18) does not use weak limits; if import order matters (M19 for general weights),
  §4.16–4.18 could move to a file importing only M07/M09.
- The order of proofs in `SampInt.lean`: interpolation constant → 27(a) → 27(c) count → 27(c) → 27(b) → 27(d) → cut-off
  and product rule → §4.10 → §4.11 → §4.12 → 28 → §4.14.
- §4.10 is the longest proof: introduce the parameters `η₁, η₂, θ, η₃, R₁` as `obtain`s in this order, and collect the
  "eventually" facts with `Filter.Eventually.and` before choosing `G`.
- `dslope` gives the divided differences `f(z)/(z − b)` as entire functions without case analysis; for higher-order
  zeros (§4.19, §4.20) use `AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff` and glue with `Function.update`.
- In §4.17 avoid integrals of `|z − b|^{−2}` if convenient: replace `L(M)` by the area-weighted count
  `∑_k vol(E_{t_k})/t_k²`, comparing each `E_{t_k}` with the discs `D^r(a)` that meet it.
- §4.6: the colouring is a `def` by well-founded recursion on `e a`; the bound `c(a) < N` comes from
  `Nat.find_min'`-style reasoning (`0, …, c(a)−1 ∈ U(a)`) and `Finset.card_le_card`.

### 8.1 Implementation notes for `SampInt.lean` (formal proof, branch `impl/im-sampint`)

All 21 declarations of `SampInt.lean` are proved; no frozen statement changed
(`scripts/check_statements.py` reports no change; `isSampling_of_isInterpolating_of_isUniquenessSet` was moved after
`lemma27a`, which it uses). The proofs depend on `sorryAx` only through upstream declarations that are still
`sorry` in main at the time of writing: M09 `theorem18_strong` (via M06 `CellPotentials`), used by
`lemma27c_count`, `lemma27c`, `lemma27b`, `lemma27d`, and M10 `theoremC_sigma_uniform` (same origin), used by
`exists_approx_of_tendstoWeak`, `isSampling_of_tendstoWeak`, `proposition28a`, `corollary30`. All other theorems
(including the Baire argument, Lemma 27(a), Proposition 28(b), Lemma 29) depend only on
`propext, Classical.choice, Quot.sound`.

**Files.** The frozen statements stay in `SampInt.lean`, whose proofs are short; the work is in seven auxiliary
files under `MarcoMassanedaOrtega/SampInt/` (all names in the namespace `MMO.SampIntAux`, to avoid clashes):
- `Basic.lean`: `continuous_of_isDoublingWeight`, `eLpNorm_restrict_le_fockNorm` (local norm ≤ global norm; needs
  continuity, since a non-measurable function has infinite `eLpNorm`), `eq_zero_of_fockNorm_eq_zero`, `seqNorm_congr`,
  `fockNorm_zero`, `memFock_zero`, the `ℓ^p` bridge `lpData`, `seqNorm_lpData`, `exists_lp_of_seqNorm_lt_top`, the Baire
  proof `isClosed_interpSet`, `exists_isInterpolatingWith_of_isInterpolating`, `seqNorm_le_of_eq_zero_of_ne`,
  `differentiable_dslope`, peak functions `exists_peak` and `fockNorm_le_of_le_decay` (§4.4), `encard_le_floor_of_le_ofReal`,
  `seqNorm_rpow`, `exists_maximal_rhoSeparated` (Zorn).
- `Lemma27b.lean`: `tsum_ite_eq_encard_mul`, `tsum_comp_le_of_mem_rhoBall` (bounded fibres),
  `tsum_setLIntegral_le` (bounded overlap), `exists_near_of_maximal`, `eLpNorm_rpow_toReal`, `le_two_mul_of_le_add_mul`,
  `lemma27b_aux` (Lemma 27(b) with the two consequences of 27(c) as hypotheses).
- `Cutoff.lean`: `exists_abs_deriv_smoothTransition_le`, `norm_dbar_le`, `exists_cutoff_aux`,
  `isWeakDbarSol_mul_smooth_aux`.
- `Limits.lean`: `tlu_reindex`, `tlu_mul_of_tendsto_one`, `exists_pos_eventually_le`,
  `finite_inter_closedBall_of_sep`, `finite_inter_closedBall_zero`, `seqNorm_le_of_injOn`.
- `Interp.lean`: `isInterpolatingWith_of_tendstoWeak_aux` (§4.12, with the separation of the `Λ_n` as hypothesis).
- `Lemma29.lean`: `exists_normalized_of_not_isSamplingWith`, `exists_isWeakLimit_not_isUniquenessSet_aux` (§4.14).
- `Approx.lean`: `tsum_rpow_add_le` (Minkowski for `ℝ≥0∞` series), `seqNorm_le_add` (triangle inequality for
  `seqNorm`, not in M07), `sq_le_of_abs_sub_le`, `eventually_close`, `eLpNorm_compare` (comparison of local norms of two
  close weights), `exists_massRadius_le_rpow`, `exists_tail_le`, `dbar_eq_zero_of_eventuallyEq`, `exists_correction`
  (§4.10 steps 2–3 for one weight), `fockNorm_eq_eLpNorm_of_continuous`, `eLpNorm_le_restrict_add_compl`;
  `ApproxMain.lean`: `approx_values_fin` (estimate (c) of §4.10 for `p < ∞`, extracted to keep each declaration
  within the default heartbeat budget), `exists_approx_of_tendstoWeak_aux` (§4.10).

**Deviations from §4.**
- §4.1, `IsSampling.isUniquenessSet`: the statement has no hypothesis `1 ≤ p`; the case `p = 0` is degenerate and
  handled separately (`seqNorm φ 0 Λ f = 1`, `fockNorm φ μ 0 f = 0`, so no sequence is sampling for `p = 0`).
- §4.2: as in the blueprint (Baire in `lp (fun _ : Λ ↦ ℂ) p`); the symmetrisation uses `(f₁ − f₂)/2` with the
  interpolants of `u₀ ± u`; the final constant is `(2n/r).toNNReal`.
- §4.3: Lemma 19(c) at the centre `a` on the annulus `D^1(a) ∖ D^{1/2}(a)`, as planned; `δ = 1/(4 max(1, C₁M))`.
- §4.4–4.5: the peak functions are normalised once and for all (`exists_peak`); the decay is written with
  `(1 + qdist)^{-m}` (real exponent) to match `lemma5b_sigma` and `corollary7`; the norm bound `fockNorm_le_of_le_decay`
  is uniform in the weight for fixed `(Cd, p, m, C)`.
- §4.6 (`lemma27c`): **no graph colouring.** Iterated maximal `δ'`-separated subsets (`δ' = r/(1+r)`):
  `R₀ = Λ`, `R_{k+1} = R_k ∖ M(R_k)`, `M(T)` a maximal `δ'`-separated subset of `T` (Zorn). If `a ∈ R_N`, maximality
  gives a `δ'`-neighbour `b_k ∈ M(R_k)` for each `k < N`; these are pairwise distinct and together with `a` lie in
  `Λ ∩ D^r(a)`, contradicting `#(Λ ∩ D^r(a)) ≤ N`. So `R_N = ∅` and `Λ = ⋃_{k<N} M(R_k)`. No countability argument is
  needed.
- §4.7 (`lemma27b`): the fibre bound is proved by `∑_a G(b(a)) ≤ ∑_a ∑_{c∈Λ'} 1[a ∈ D^r(c)] G(c)` and swapping the
  sums (`ENNReal.tsum_comm`), not with `Equiv.sigmaFiberEquiv`; `θ = min(1/4, r/4, (ε₀/C_osc)^{1/κ}/2)` with
  `ε₀ = 1/(2C_s(N''+1))`; the sampling constant of `Λ'` is `2C_s(N + 1)`.
- §4.8: `s = max(R, 1)` resp. `max(1, 2C_sC)`; `m` must also satisfy `m ≥ 1` for the case `p = ∞`.
- §4.9 (`exists_cutoff`): **the blueprint's cut-off `smoothTransition((R₂ − |z|)/(R₂ − R₁))` is not smooth at
  `z = 0` as a composition** (`|·|` is not differentiable there; it is constant near `0`, but this needs gluing).
  We use `X(z) = smoothTransition((R₂² − |z|²)/(R₂² − R₁²))`, globally smooth; `|∂̄X| ≤ ‖DX‖ ≤ 2M R₂/(R₂² − R₁²)
  ≤ 2M/(R₂ − R₁)` on the annulus (`M = sup |smoothTransition'|`), `0` elsewhere; `C₀ = 2M + 1`.
- §4.10 (`exists_approx_of_tendstoWeak`):
  * the case `l = ⊥` is trivial (the statement has no `[l.NeBot]`);
  * **`R₂ = 2R₁` instead of `R₁²`, with the growth bound `ρ'(z) ≤ B R^β` on `D̄(0, R)`, `β < 1`, from M02
    `remark1_five`** (`exists_massRadius_le_rpow`) instead of `massRadius_comparison`: then `|∂̄X| ρ' ≲ R₁^{β−1} → 0`;
  * Theorem C is applied in the form `exists_correction` (admissibility with `p₀ = ∞`: the datum is continuous with
    compact support); `G` is the holomorphic representative of `fX − u` (`OC.IsWeakDbarSol.exists_holomorphic`), and
    `ũ = fX − G` is continuous, `= u` a.e.;
  * all comparisons of the two weights on `D̄(0, 10R₁)` are packaged in `eventually_close` and `eLpNorm_compare`
    (factor `e^θ(1+θ) ≤ 1 + ε`); a single error parameter `ε = min(1, η/(2F + 5 + S + 5C_BL))` controls all terms;
  * (c) for `p < ∞`: the decomposition `Λ^{in} = Λ_i ∩ D̄(0, R₁/2)`, `Λ^{ann}`, `Λ^{out} = {|a| ≥ 6R₁}` (`3R₂`), with
    the Euclidean separation for `eventually_tsum_le` from `exists_pos_eventually_le`; the sum over `Λ^{in}` is
    compared at the level of `p`-th powers and `(a^p + b^p)^{1/p} ≤ a + b` (`ENNReal.rpow_add_le_add_rpow`);
  * (c) for `p = ∞`, (b) for `p = ∞`: as in the blueprint (uniform continuity of `F'` on `D̄(0, R₂ + 1)`, (W2), and a
    near-maximum point `z₀`).
- §4.12: the transported data are `v(z) e^{φ_n(a) − φ'(z)}` at the point `a ∈ Λ_n` near `z ∈ Λ' ∩ D̄(0,k)`, so that
  `‖v_k|Λ_n‖_{φ_n} ≤ ‖v|Λ'‖_{φ'}` exactly (`seqNorm_le_of_injOn`) and no factor `(1 + 1/(k+1))` is needed; the values
  converge because `φ_n(a) → φ'(z)`.
- §4.14: no sign hypothesis on `ε_n` is needed (only `ε_n → 0` in the limit; `tlu_mul_of_tendsto_one`); the identity
  `|g_k| e^{−(1+ε)ψ_k} = |F(τζ)| e^{−(1+ε)φ(τζ)}` is checked directly from `Complex.norm_exp`.

**[NOTEBOOK] candidates.** No new errata of the paper beyond S-1–S-31. Two remarks on the *blueprint* (not the
paper): the cut-off of §4.9 must be built from `|z|²` (or glued near `0`) to be smooth; the choice `R₂ = R₁²` of §4.10
is unnecessary (`R₂ = 2R₁` works with the sublinear growth of `ρ`).

**Unused hypotheses of frozen statements.** None (the build has no linter warnings).

### 8.2 Implementation record: `NoSampInt.lean` (worktree `im-nosampint`, 2026-11-04)

`NoSampInt.lean` is fully proved (no `sorry`). `#print axioms`: `exists_sum_massRadius_mul_div_sq_gt`,
`beurling_insert`, `beurlingSigma_transl` depend only on `propext`, `Classical.choice`, `Quot.sound`; the other eight
theorems (`sum_massRadius_mul_div_sq_le`, `theorem31`, `corollary32`, `beurlingSigma_pos`, `isInterpolating_insert`,
`lemma33_beurlingSigma`, `lemma33`, `lemma33_uniform`) in addition on `sorryAx`, coming only from the upstream
`SampInt.lean` (proved in parallel): `lemma27a`, `lemma27d`, `IsInterpolating.exists_isInterpolatingWith`,
`IsInterpolatingWith.isInterpolating`, `isSampling_of_isInterpolating_of_isUniquenessSet`,
`exists_approx_of_tendstoWeak`, `isInterpolatingWith_of_tendstoWeak`. No frozen statement was changed.

**Unused hypothesis of a frozen statement.** `beurling_insert`: `hφ : Continuous φ` (design decision 8) is no longer
used, since M07's `fockNorm_add_le` lost its continuity hypotheses (approved change, NOTEBOOK I-03). It is left in place
(linter warning "unused variable `hφ`"), for central removal.

**Auxiliary lemmas** (all `private`, in the namespace `MMO.NSI` to avoid clashes with helpers of `SampInt.lean`).
- Zeros: `exists_eq_pow_mul_of_ne_zero` (`f = (ζ − z)^k q` globally, `q` entire, `q(z) ≠ 0`, from
  `AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff` and the identity theorem, glued by an `if`),
  `memFock_of_eq_pow_mul` (`q ∈ F^p` by `MemFock.of_norm_le` with `R = |z| + 1`), `countable_setOf_eq_zero` (zero
  set of an entire `G ≢ 0`: `eqOn_zero_or_eventually_ne_zero_of_preconnected`, then
  `IsCompact.finite_sdiff_of_mem_codiscreteWithin` on the discs `D̄(0, n)`).
- Norms: `seqNorm_le_of_eq_zero` (`‖v|Λ‖ ≤ ‖v|S‖` if `v = 0` on `Λ ∖ S`), `seqNorm_singleton`,
  `seqNorm_le_of_norm_le`, `fockNorm_eq_eLpNorm_of_continuous`, `eLpNorm_restrict_le_fockNorm`, `memFock_zero`,
  `memFock_sum`, `interpolatingWith_mono`, and `seqNorm_le_of_local`: for a `δ`-separated `S` and local bounds
  `F(a) ≤ C‖G‖_{L^p(σ|D^{δ/2}(a))}`, `‖F|S‖_{ℓ^p} ≤ C‖G‖_{L^p(σ)}` (sum over the disjoint discs with
  `IsRhoSeparatedWith.tsum_setLIntegral_le`; sup for `p = ∞`).
- Convergence: `tendsto_apply_of_tendstoLocallyUniformly`, `tendstoLocallyUniformly_const'`,
  `tendstoLocallyUniformly_comp_strictMono`, `eventually_toNNReal_one_div_lt`.
- Geometry: `geom_scale`, `exists_sum_gt_aux`, `mul_max_massRadius_le` (`ερ(x) ≤ |x − y|` ⇒
  `ε/(1+ε)·max(ρ(x), ρ(y)) ≤ |x − y|`).
- Proof steps: `exists_delta_function`, `isSampling_diff_singleton` (Corollary 32), `frequently_le_beurlingSigma`
  (Lemma 33).

**Deviations from §4.**
- **§4.16.** `F_E(ζ) = (ζ − b)∑_{a∈E} c_a dslope g a ζ` as planned. Membership in `F^p`: `MemFock.of_norm_le` with
  `R = 1 + 2(|b| + ∑_{a∈E}|a|)`, `C = 3∑|c_a|` (termwise `|ζ − b||dslope g a ζ| ≤ 3|g(ζ)|`). Step 4 is
  `seqNorm_le_of_local` with `lemma20_radius Cd (δ/2)`; step 5 uses `lemma20` and local `≤` global norm.
  `F_E'(b) = h(b)` from `HasDerivAt.mul`, and `c_a dslope g a b = ρ(a)/|a − b|²` from `Complex.conj_mul'`.
  `S = C₂₀ C_s C₂₀(δ/2) M` as in the blueprint.
- **§4.17 (no integrals).** Reduction to `r ≥ 1` (`max r 1`) and to the covering in pointwise form. The quantity `L(M)`
  is replaced by one area comparison per scale (`geom_scale`): for `16rρ* ≤ t ≤ M`, with the centre
  `c = (1 − t/(2M)) w` (no case distinction: `D(c, t/2) ⊆ D(0, M) ∩ D(w, t)` because `|w| < M`), the set
  `D(c, t/2) ∖ D(w, t/4)` (area `≥ 3πt²/16`) is covered by the discs `D^r(a)`, `a ∈ A_M`, and these satisfy
  `t/8 < |a − b| < 2t`; hence `∑_{t/8<|a−b|<2t} ρ(a)ρ*/|a − b|² ≥ 3/(64 r²)`. The scales `t_k = 16^k·16rρ*`,
  `k ≤ K = ⌈64r²S/3⌉`, give disjoint ranges `(t_k/8, 2t_k)`; `M = max(1, (16^{K+1} r B')^{1/(1−β)})`,
  `B' = A r^γ (C₀ + ρ(0) + 1)` (`corollary3`, `remark1_five`). `A_M` is finite by `countRho_le` on `D̄(0, R'ρ(0))`;
  `b` maximises `ρ` on it (`Finset.exists_max_image`).
- **§4.19.** One construction for every `m ∈ Λ₀`, including `λ₀`: factor `f₀(ζ) = (ζ − λ₀)G(ζ)` at `m`
  (`exists_delta_function`; the order is `≥ 1` because `f₀(m) = 0`, and `|q| ≤ 3|G|` for `|ζ| ≥ 1 + 2(|λ₀| + |m|)`).
  Non-sampling of `Λ₁` is used with the constants `C_s + n + 1` (the lower inequality holds automatically), and the
  normalised `g_n` satisfy, in real form, `|g_n| e^{−φ} ≤ 1/(n+1)` on `Λ₁` and `1 ≤ C_s(1/(n+1) + |g_n(λ₀)|e^{−φ(λ₀)})`.
  The exhaustion uses `Set.Countable.exists_eq_range` (an enumeration with repetitions) and
  `E_j = enum '' [0, j)`; the limit interpolates `v` because the values at a fixed point are eventually constant.
  The induction over the finite set is `Set.Finite.induction_on` with `Λ ∖ insert a s = (Λ ∖ s) ∖ {a}`.
- **§4.20.** The competitor is `q/(‖q‖ + 1)` (no case `‖q‖ = 0`).
- **§4.24 and the claim of §4.26: one lemma.** `frequently_le_beurlingSigma` treats a *sequence of sets* `Λs n`
  (uniformly `δ`-separated, interpolating with a common `M`, at distance `≥ ερ(b_n)` from `b_n`) and concludes
  `∃ c > 0, ∃ᶠ n, c ≤ σ(b_n, Λs n)`. Weights: `lemma24` along `b_n`; sets: `exists_subseq_tendstoCompactwise` along
  that subsequence (instead of `corollary25` plus `TendstoCompactwise.union`; finiteness of `F*` is never needed).
  A single `η = min(e^{φ'(0)}/2, 1, 1/(8C_ev(M+1)))` replaces the sequence `η_j`: for all large `k` (also
  `ψ_k(0) < φ'(0) + log 2`), `h = G − g` gives `σ_{ψ_k}(0, Λ_k) ≥ 1/(8B)`, `B = ‖f₀‖ + 1 + M`, and
  `beurlingSigma_transl` (with `tau_zero`) transfers it to `σ(b_{n_k}, Λs n_k)`. `lemma33_beurlingSigma` is the case
  `Λs n = Λ`; the claim of §4.26 is the case `Λs n = Λ ∪ (F_n ∖ {b_n})`, separated with `δ'' = min(δ, ε/(1+ε))`.
- **§4.25–4.26 constants.** `lemma33`: `C = 1 + (1 + C₀)/A`; `lemma33_uniform`: `C_0 = 1` (case `N = 0`),
  `C_{N+1} = max(1, C_N(1 + C₀/c) + 1/c)`, with `C₀ = C_ev` (`norm_le_fockNorm`) in both.

**[NOTEBOOK] candidates.**
- **(S), p. 895, end of the proof of Theorem 31.** Printed: "`∫_{D(0,M) ∖ D(λ*_M, r₀ρ(λ*_M))} dm(z)/(1+|z − λ*_M|²)`
  `≳ log(M/ρ(λ*_M))`", compared with the sum (15). No integral is needed: on each dyadic scale `t` (ratio 16) the
  discs `D^r(λ)` covering a disc of radius `t/2` inside `D(0, M)`, at distance `≍ t` from `λ*`, have
  `∑ρ(λ)² ≳ t²`, hence contribute `≳ 1/r²` to `∑ρ(λ)ρ(λ*)/|λ − λ*|²`; the number of scales is
  `≳ log(M/ρ(λ*))` (§8.2, `geom_scale`).
- **(S), p. 896, Corollary 32.** The functions `g_λ` can be produced by one formula for all `λ ∈ Λ`, including the
  deleted point `λ₀`: `f(z)(z − λ₀)/(z − λ)^k`, `k` the order of the zero at `λ` (`k ≥ 1` always).
- **(S), p. 897, proof of Lemma 33.** The contradiction argument needs one approximant (one `η`), not a sequence; and
  the same argument with variable sets gives the uniform version needed in Lemma 45 (S-30).
