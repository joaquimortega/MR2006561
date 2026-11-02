# M13 — Preliminary properties of sampling and interpolating sequences (§4.1–4.3)

**Lean files:** `MarcoMassanedaOrtega/SampInt.lean` (§4 start and §4.1: interpolation constant, Lemma 27,
Proposition 28, Lemma 29, Corollary 30), `MarcoMassanedaOrtega/NoSampInt.lean` (§4.2 and end of §4.1: Theorem 31,
Corollary 32, `σ`, Lemma 33). Provisional definitions: `MarcoMassanedaOrtega/Interface/WeakLimits.lean`.

**Paper:** p. 864 (interpolation constant via the closed graph theorem), pp. 890–897: the introduction of §4
(Lemma 27), §4.1 (weak limits: Proposition 28, Lemma 29, Corollary 30) and §4.2 (Theorem 31, Corollary 32, `σ`,
Lemma 33) of the printed paper (the blueprint README calls this range §4.1–4.3).

**Statements covered.** `IsUniquenessSet`, `isSampling_iff_exists_isSamplingWith`,
`IsInterpolatingWith.isInterpolating`, `IsInterpolating.exists_isInterpolatingWith` (interpolation constant),
`IsSampling.isUniquenessSet`, `isSampling_of_isInterpolating_of_isUniquenessSet`; `lemma27a_uniform`, `lemma27a`,
`lemma27c_count`, `lemma27c`, `lemma27b`, `lemma27d`; `exists_cutoff`, `exists_approx_of_tendstoWeak`,
`isSampling_of_tendstoWeak`, `isInterpolatingWith_of_tendstoWeak`, `proposition28a`, `proposition28b`;
`exists_isWeakLimit_not_isUniquenessSet`, `lemma29`, `corollary30`; `sum_massRadius_mul_div_sq_le` ((15)),
`exists_sum_massRadius_mul_div_sq_gt`, **`theorem31`** (main statement), `corollary32`, `beurlingSigma`,
`beurlingSigma_pos`, `beurling_insert`, `isInterpolating_insert`, `beurlingSigma_transl`, `lemma33_beurlingSigma`,
`lemma33`, `lemma33_uniform`.

**Depends on.**
- M00: `IsSampling`, `IsInterpolating`, `MemFock`, `fockNorm`, `seqNorm`, `IsRhoSeparated`,
  `IsFiniteUnionRhoSeparated`, `rhoBall`, `massRadius`, `sigmaMeasure`, `dbar`, `IsWeakDbarSol`, `IsRegularWeight`,
  `densityMeasure`.
- M01: `exists_subseq_tendstoLocallyUniformly_of_differentiable`; vendored `OC.IsWeakDbarSol.{sub, congr,
  exists_holomorphic}`, `OC.dbar_mul`, `OC.dbar_eq_zero_of_differentiableAt`.
- M02: `IsDoublingWeight.{isDoublingMeasure, exists_isDoublingMeasure}`, `IsDoublingMeasure.{massRadius_pos,
  continuous_massRadius, lipschitzWith_massRadius}`, `corollary3`, `remark1_five`, `massRadius_comparison`.
- M03: `lemma5b_sigma`, `corollary7`, `IsRhoSeparatedWith`, `isRhoSeparated_iff`, `IsRhoSeparatedWith.{mono,
  pairwiseDisjoint, countable}`, `encard_setOf_mem_rhoBall_le`, `sigma_rhoBall_bounds`.
- M12: `TendstoWeak`, `IsWeakLimit`, `TendstoCompactwise.{comp, union, exists_tendsto, eventually_tsum_le}`,
  `exists_subseq_tendstoCompactwise`, `TendstoWeak.comp`, `tendstoLocallyUniformly_massRadius`,
  `isRhoSeparatedWith_of_tendstoWeak`, `lemma24`, `corollary25`, `IsWeakLimit.{isRegularWeight, isRhoSeparatedWith}`,
  `exists_subseq_tendsto_of_norm_mul_exp_le`, `exists_subseq_tendsto_of_fockNorm_le`.
- M07, M09, M10, M11 (agents "analytic", "regular"): §7 (Interface).
- Mathlib (checked): `lp`, `lp.norm_eq_tsum_rpow`, `lp.norm_apply_le_norm`, `lp.completeSpace` (instance),
  `nonempty_interior_of_iUnion_of_closed` (Baire), `isClosed_of_closure_subset`, `mem_closure_iff_seq_limit`,
  `zorn_subset_nonempty`, `SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom`, `Real.smoothTransition`
  (`.zero_of_nonpos`, `.one_of_one_le`, `.nonneg`, `.le_one`), `dslope`, `differentiableOn_dslope`,
  `Finset.exists_max_image`, `ENNReal.lt_iff_exists_nnreal_btwn`, `ENNReal.le_of_forall_pos_le_add`,
  `MeasureTheory.eLpNorm_add_le`, `Measure.eqOn_open_of_ae_eq`, `exists_lt_of_lt_ciSup`,
  `AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff` (order of a zero), `Set.Finite.induction_on`,
  `Finset.induction_on`.

**Used by:** M14 (Theorem 35: interpolation constant; Theorem 36: Proposition 28(a), Corollary 30, Corollary 32;
Lemma 38: Corollary 30), M15 (Corollary 30, Lemma 27(b),(d)), M16 (Lemma 27(b),(c)), M18 (Lemma 33 / `lemma33_uniform`,
Theorem 31, Lemma 27(a)), M19 (Theorems A, B: Lemma 27, Theorem 31).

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
- **S-6 (G), p. 893, Prop. 28(a).** Theorem C is stated with Lebesgue measure (`‖ue^{−φ}‖_{L^p(dm)}`), but it is applied
  to the norms of `F^p_φ`, which use `dσ = ρ^{−2}dm`. The proof of Theorem C (Schur test) gives the `σ`-version with the
  same argument (or apply Theorem C to the weight of Lemma 16). We request it from M10 (§7). (In the TeX the reference
  is "Theorem 1", a broken `\ref`, D1.)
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
  `F'(λ*) = ∑ ρ(λ)/|λ − λ*|²` is the quantity whose finiteness is in question. Fix: use the finite partial sums
  `F_E`, `E ⊂ Λ ∖ {λ*}` finite; every estimate is uniform in `E` (§4.16).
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
  literally the same for `p = ∞` (sup norms, Lemma 20 for `p = ∞` from `p = 1`); no reduction to `p = 2` via
  Theorems 35, 36 is needed (that route would be circular: Theorem 36 uses Corollary 32, which uses Theorem 31).
- **S-22 (G), p. 895.** "`∑_λ ∫_{D(λ)} |g|^p e^{−pφ} dσ ≲ ‖g‖^p` since `Λ` is `ρ`-separated" needs bounded overlap of
  the discs `D(λ)`; with the radius `δ/2` (`δ` the separation constant) they are disjoint.
- **S-23 (T), p. 896 (= B15, B43).** In Corollary 32, `‖f|Λ'‖ ≤ 1/n` → `‖f_n|Λ'‖ ≤ 1/n`; `k` must be the multiplicity
  of `f(z)(z − λ)` at `μ` (equivalently `g_λ = f`), otherwise `g_λ(λ) = 0`.
- **S-24 (G), p. 896, Corollary 32.** "Since `Λ` is sampling `h = ∑ v_λ g_λ/g_λ(λ) ∈ F^p_φ`": the convergence of the
  series is not justified (for `p = ∞` the tails do not tend to `0`). Fix: finite partial sums are bounded by the
  sampling inequality; normal families give a limit; `Λ ∖ {λ}` is contained in the zero set of `f ≢ 0`, hence `Λ` is
  countable and can be exhausted by finite sets (§4.19).
- **S-25 (G), p. 896.** "Λ is not a uniqueness sequence, otherwise Λ would be also sampling": interpolating + uniqueness
  ⇒ sampling needs the interpolation constant (the interpolant of `f|Λ` is `f`) and the Bessel inequality.
- **S-26 (E, minor), p. 896.** Beurling's bound `M(Λ∪{z}) ≤ (1 + 2M(Λ))/σ(z, Λ)` uses `|f(z)|e^{−φ(z)} ≤ ‖f‖`, true
  for `p = ∞` only; for `p < ∞` one gets `M(Λ ∪ {z}) ≤ M(Λ) + (1 + C₀ M(Λ))/σ(z, Λ)` with `C₀` the norm of the point
  evaluation (Lemma 19(a)). Qualitatively the same.
- **S-27 (E, degenerate), p. 896, Lemma 33.** `M(Λ ∪ {z}) ≤ C M(Λ)` is false for `Λ = ∅` (`M(∅) = 0`,
  `M({z}) > 0`). We state `M(Λ ∪ {z}) ≤ C (1 + M(Λ))`.
- **S-28 (T), p. 896 (= B44).** "(see section 22)" should be "(see §3.4 / Lemma 22)".
- **S-29 (G), p. 897, Lemma 33.** "By Proposition 28, `Λ* ∪ {0} ∈ Int F^p_{φ*}`": Proposition 28 gives `Λ* ∈ Int`; the
  point `0` is added by the first part of Lemma 33 *for the limit weight `φ*`* (which uses Theorem 31 for `φ*`), using
  `0 ∉ Λ*` (`|λ| ≥ ε` on `Λ_n` passes to the limit).
- **S-30 (G), p. 909, use of Lemma 33 in Lemma 45 (M18).** The proof of Lemma 45 adds to `Λ` a bounded number of points
  near each `λ_k` (`σ_j` and `c_j`) and needs an interpolation constant **uniform in `k`**; Lemma 33 as printed gives a
  constant depending on the enlarged set. The weak-limit proof of Lemma 33 gives the uniform statement
  (`lemma33_uniform`, by induction on the number of added points, §4.26).
- **S-31 (G), p. 864.** The closed graph theorem needs `F^p_φ` complete (not shown in the paper). We avoid it: Baire's
  theorem in the Banach space `ℓ^p(Λ)`, with normal families and Fatou (§4.2).

## 2. Design decisions

1. **Constants.** `IsSamplingWith φ μ p Λ C` and `IsInterpolatingWith φ μ p Λ M` (provisional, `Interface/WeakLimits.lean`)
   carry explicit constants; the paper's optimal `M(Λ)`, `L(Λ)` are never used (README; task). The interpolation
   constant is a theorem (`IsInterpolating.exists_isInterpolatingWith`).
2. **Which weights.** Statements without weak limits (interpolation constant, Lemma 27, Theorem 31, Corollary 32,
   `σ`, the first part of Lemma 33) are for general doubling weights `IsDoublingWeight φ μ`: Theorem 31 is a main
   statement for general weights and M19 uses Lemma 27 for general weights. Statements with weak limits (Proposition
   28, Lemma 29, Corollary 30, Lemma 33) are for regular weights `IsRegularWeight φ w Cd K`, `μ = densityMeasure w`.
3. **Abstract forms.** Proposition 28 is proved for an arbitrary weakly convergent family with uniform constants
   (`isSampling_of_tendstoWeak`, `isInterpolatingWith_of_tendstoWeak`), and the two transfer directions are separate
   lemmas: limit → approximants (`exists_approx_of_tendstoWeak`, used in 28(a) and Lemma 33) and approximants → limit
   (normal families, used in 28(b), Lemma 29). M14 (Theorem 36(b)) can use the abstract forms for `(1+ε_n)φ`.
4. **`(1+ε)φ`.** For `p = ∞` the measure does not enter `fockNorm` or `MemFock`; we use the measure
   `ENNReal.ofReal (1 + ε) • densityMeasure w` to match `theorem35`/`theorem36`.
5. **Theorem 31 without reduction.** Proved directly for all `p ∈ [1, ∞]` (S-17, S-21); no dependence on M14.
6. **Lemma 33.** `d_φ(Λ, z) ≥ ε` becomes `∀ λ ∈ Λ, ε ρ(z) ≤ |z − λ|` (README §2.5; comparable by Lemma 4(a));
   conclusion with `C (1 + M)` (S-27); a uniform version for clusters for M18 (S-30).

## 3. Notation and constants
`μ = Δφ`, `ρ = massRadius μ`, `σ = sigmaMeasure μ`, `‖f‖ = fockNorm φ μ p f`, `‖f|Λ‖ = seqNorm φ p Λ f`,
`F(z) := |f(z)| e^{−φ(z)}`. `Cd` a doubling constant of `μ` (`IsDoublingWeight.exists_isDoublingMeasure`). Constants
of §7 for `Cd` (and `p`): `C₁₉(r)` (Lemma 19(a) local, radius `r`), `C₁₉c(r,s)` (Lemma 19(c)), `C₂₀(s)` (Lemma 20),
`(C_osc, α)` (oscillation), `C_B(δ)` (Bessel), `(C_T, r_T)` (Theorem 18 strong, `ε = 1`), `C_C` (Theorem C, `σ`).
Elementary facts used throughout (M07 basic `F^p` algebra, §7): `fockNorm` is a seminorm for `p ≥ 1`
(`fockNorm_add_le`, `fockNorm_const_mul`); `seqNorm` is monotone in the set, `seqNorm (A ∪ B) ≤ seqNorm A + seqNorm B`,
`ofReal(F(a)) ≤ seqNorm φ p Λ f` for `a ∈ Λ`, and `seqNorm φ p Λ v = 0 ⇔ v = 0 on Λ`; for `p = ∞` `fockNorm` is the
pointwise sup and equals `eLpNorm (f e^{−φ}) ∞ σ` for continuous `f` (`σ` has a positive continuous density).

## 4. Detailed proofs

### 4.1 Trivialities
- `isSampling_iff_exists_isSamplingWith`: unfold; the two sides are the same formula.
- `IsInterpolatingWith.isInterpolating`: forget the bound.
- `IsSampling.isUniquenessSet`: let `f ∈ F^p`, `f = 0` on `Λ`. Then `‖f|Λ‖ = 0`, so `‖f‖ ≤ C·0 = 0`. For `p = ∞`,
  `⨆_z ofReal(F(z)) = 0` gives `f = 0`. For `p < ∞`, `eLpNorm (f e^{−φ}) p σ = 0` gives `f e^{−φ} = 0` `σ`-a.e.;
  `σ = vol.withDensity(ofReal ρ^{−2})` with `ρ > 0` (`massRadius_pos`, needs `hφ`), so `f = 0` Lebesgue-a.e., and
  `f = 0` by continuity (`Measure.eqOn_open_of_ae_eq` on `univ`). (Without `hφ` the claim is false: for `μ = 0`,
  `ρ ≡ 0`, `σ = 0`, and `∅` is sampling but not a uniqueness set.)
- `isSampling_of_isInterpolating_of_isUniquenessSet`: `Λ` is `δ`-separated (`lemma27a`, `isRhoSeparated_iff`), `M` an
  interpolation constant (§4.2), `C_B` the Bessel constant. For `f ∈ F^p`: `‖f|Λ‖ ≤ C_B‖f‖ < ∞` (for `p = ∞`
  trivially `≤ ‖f‖`); the interpolant `g` of `f|Λ` has `‖g‖ ≤ M‖f|Λ‖`; `f − g ∈ F^p` vanishes on `Λ`, so `f = g`.
  Hence `‖f‖ ≤ M‖f|Λ‖` and `C_B⁻¹‖f|Λ‖ ≤ ‖f‖`; `C := max(M, C_B, 1)`.

### 4.2 `IsInterpolating.exists_isInterpolatingWith` (Baire)
Let `E := lp (fun _ : Λ ↦ ℂ) p` (Banach: `p ≥ 1`, instance `Fact (1 ≤ p)`). For `u ∈ E` let `v_u(a) := u(a) e^{φ(a)}`
for `a ∈ Λ`, `0` off `Λ`. Then `seqNorm φ p Λ v_u = ofReal ‖u‖` (`p < ∞`: `lp.norm_eq_tsum_rpow`,
`ENNReal.ofReal_tsum_of_nonneg`, `ENNReal.ofReal_rpow_of_nonneg`; `p = ∞`: `lp.norm_eq_ciSup`); conversely every `v`
with `seqNorm φ p Λ v < ∞` agrees on `Λ` with `v_u`, `u(a) := v(a)e^{−φ(a)} ∈ E`.

`A_n := {u ∈ E | ∃ f, MemFock φ μ p f ∧ (∀ a ∈ Λ, f a = v_u a) ∧ fockNorm φ μ p f ≤ n}`, `n ∈ ℕ`.
1. `⋃_n A_n = E`: interpolate `v_u`, and `fockNorm f < ∞` is `≤` some `n`.
2. `A_n` is closed: let `u_k ∈ A_n`, `u_k → u` (`isClosed_of_closure_subset`, `mem_closure_iff_seq_limit`), with
   interpolants `f_k`, `‖f_k‖ ≤ n`. By normal families in `F^p_φ` (M07 `exists_subseq_tendsto_fock`) a subsequence
   converges locally uniformly to `f ∈ F^p_φ`, `‖f‖ ≤ liminf ‖f_{k_j}‖ ≤ n`. Coordinates converge:
   `|u_k(a) − u(a)| ≤ ‖u_k − u‖` (`lp.norm_apply_le_norm`), so `f(a) = lim f_{k_j}(a) = lim u_{k_j}(a)e^{φ(a)} = v_u(a)`.
3. Baire (`nonempty_interior_of_iUnion_of_closed`, `E` complete metric): some `A_n ⊇ ball u₀ r`, `r > 0`.
4. `A_n` is symmetric (`f ↦ −f`, `fockNorm_const_mul`) and midpoint-convex (`(f + f')/2`, `fockNorm_add_le`,
   `fockNorm_const_mul`; `v` is linear in `u`). For `‖u‖ < r`: `u₀ + u ∈ A_n`, `−(u₀ − u) ∈ A_n`, so
   `u = ((u₀ + u) + (u − u₀))/2 ∈ A_n`.
5. Given `v` with `s := seqNorm φ p Λ v < ∞`. If `s = 0`, `v = 0` on `Λ` and `f = 0` works. If `s > 0`, let `u` with
   `v = v_u` on `Λ`, `‖u‖ = s.toReal`, and `u' := (r/(2‖u‖)) u ∈ ball 0 r ⊆ A_n` with interpolant `f'`, `‖f'‖ ≤ n`.
   Then `f := (2‖u‖/r) f'` interpolates `v` and `‖f‖ ≤ (2n/r) s`. So `M := 2n/r`. ∎

### 4.3 `lemma27a_uniform`
Let `C₁ := C₁₉c(1/2, 1)` (Lemma 19(c), annulus `D^1(z) ∖ D^{1/2}(z)`, uniform in `Cd`, `p`) and
`δ := 1/(4 max(1, C₁ M))`. Let `Λ` interpolate with constant `M`, `a ≠ b ∈ Λ`. We show `|a − b| ≥ δρ(a)`; by symmetry
also `≥ δρ(b)`, so `δ max(ρ(a), ρ(b)) ≤ |a − b|`.
If `|a − b| ≥ ρ(a)/4 ≥ δρ(a)`, done. Otherwise let `v := e^{φ(a)} 1_{\{a\}}`; `‖v|Λ‖ = 1` (one term
`e^{φ(a)}e^{−φ(a)}`). Let `f` interpolate `v`: `f(a) = e^{φ(a)}`, `f(b) = 0`, `‖f‖ ≤ M`. `g := dslope f b` is entire
(`differentiableOn_dslope`) and `g(z) = f(z)/(z − b)` for `z ≠ b`. On `D^1(a) ∖ D^{1/2}(a)`,
`|z − b| ≥ |z − a| − |a − b| ≥ ρ(a)/2 − ρ(a)/4 = ρ(a)/4`, so `|g| ≤ 4|f|/ρ(a)` there. Lemma 19(c) at `a`:
`1/|a − b| = |g(a)|e^{−φ(a)} ≤ C₁ ‖1_{ann} g e^{−φ}‖_{L^p(σ)} ≤ 4C₁ ‖f‖/ρ(a) ≤ 4C₁M/ρ(a)`.
So `|a − b| ≥ ρ(a)/(4C₁M) ≥ δρ(a)` (if `C₁M = 0` the inequality `1/|a−b| ≤ 0` is impossible, so this case does not
occur). For `p = ∞` the same with `eLpNorm ∞`, which is `≤ fockNorm` (pointwise sup). ∎

`lemma27a`: interpolation constant (§4.2) + `lemma27a_uniform` (with `Cd` from `exists_isDoublingMeasure`) +
`isRhoSeparated_iff`.

### 4.4 Peak functions at `z`
Fix `m ∈ ℕ`, `m ≥ max(m₀(lemma5b_sigma), m₀(corollary7 Cd δ))` (when `δ` is around). Theorem 18 strong (M09) with
`ε = 1`, `m`: `C_T, r_T` and for every `z` an entire `P_z`, `P_z(z) = 1`,
`|P_z(ζ)| ≤ C_T e^{φ(ζ)−φ(z)}/(1 + (|ζ−z|/ρ(z))^m)`, `|P_z(ζ)| ≥ C_T⁻¹ e^{φ(ζ)−φ(z)}` on `D^{r_T}(z)`.
Let `f_z := e^{φ(z)} P_z`. Then (using `(1+t)^m ≤ 2^{m−1}(1 + t^m)`):
- `F_z(ζ) := |f_z(ζ)|e^{−φ(ζ)} ≤ C_T 2^{m−1} (1 + qdist μ z ζ)^{−m}`, and `F_z ≥ C_T⁻¹` on `D^{r_T}(z)`, `F_z(z) = 1`;
- `‖f_z‖ ≤ B := C_T 2^{m−1} C₅^{1/p}` for `p < ∞` (`lemma5b_sigma` with exponent `mp ≥ m`), `≤ C_T 2^{m−1}` for `p = ∞`;
- `‖f_z‖ ≥ 1/C₁₉(1)` (Lemma 19(a) at `z`, local norm `≤` global).
`f_z ∈ F^p_φ` (entire, finite norm).

### 4.5 `lemma27c_count`
`p < ∞`, `Λ` sampling with constant `C_s`. With §4.4: `C_T^{−p} #(Λ ∩ D^{r_T}(z)) ≤ ∑_{a ∈ Λ ∩ D^{r_T}(z)} F_z(a)^p
≤ ‖f_z|Λ‖^p ≤ (C_s ‖f_z‖)^p ≤ (C_s B)^p` (left sampling inequality). So `#(Λ ∩ D^{r_T}(z)) ≤ N := ⌊(C_T C_s B)^p⌋`
for all `z`; `r := r_T`. (In `ℕ∞`: the inequality shows finiteness first.) ∎

### 4.6 `lemma27c` (graph colouring)
Let `r, N` from §4.5 and `δ' := r/(1 + r) ∈ (0, 1)`.
*Claim.* If `a ≠ b ∈ Λ` and `|a − b| < δ' max(ρ(a), ρ(b))` then `b ∈ D^r(a)`. If `ρ(b) ≤ ρ(a)`:
`|a − b| < δ'ρ(a) ≤ rρ(a)`. If `ρ(b) > ρ(a)`: `|a − b| < δ'ρ(b) ≤ δ'(ρ(a) + |a − b|)` (1-Lipschitz), so
`|a − b| < δ'ρ(a)/(1 − δ') = rρ(a)`.
Let `G` be the simple graph on `Λ` with `a ~ b ⇔ a ≠ b ∧ |a − b| < δ' max(ρ(a), ρ(b))` (symmetric). By the claim the
neighbours of `a` lie in `Λ ∩ D^r(a) ∖ {a}`, so `deg a ≤ N − 1` (if `Λ ≠ ∅`, `N ≥ 1`). A graph of maximal degree
`< N` is `N`-colourable: for finite graphs by greedy colouring; for `G` by compactness
(`SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom` into the complete graph on `Fin N`), or directly by greedy
colouring along an enumeration (`Λ` is countable: it is locally finite by §4.5). Colour classes `Λ_i`, `i < N`, are
independent sets, i.e. `δ'`-separated, and `Λ = ⋃ Λ_i`: `IsFiniteUnionRhoSeparated μ Λ` (`n = N`; `n = 0` if
`Λ = ∅`). ∎

### 4.7 `lemma27b`
Let `C_s` be a sampling constant, `θ ∈ (0, 1/3]` to be fixed, and `Λ' ⊆ Λ` a maximal `θ`-separated subset
(`zorn_subset_nonempty` on `{S ⊆ Λ | IsRhoSeparatedWith μ θ S}`; chains have separated unions; `∅` is separated).
*Covering property.* For `a ∈ Λ` there is `b(a) ∈ Λ'` (choice; `b(a) = a` if `a ∈ Λ'`) with
`|a − b(a)| < θ max(ρ(a), ρ(b(a)))` or `b(a) = a`: if `a ∉ Λ'`, `Λ' ∪ {a}` is not `θ`-separated by maximality. As in
§4.6, `|a − b(a)| ≤ θρ(a)/(1 − θ) ≤ ρ(a)/2` and `|a − b(a)| ≤ θρ(b)/(1−θ)`.
*Oscillation* (M07): `|F(a) − F(b(a))| ≤ C_osc (|a − b(a)|/ρ(a))^α ‖1_{D^1(a)} f e^{−φ}‖_{L^p(σ)}
≤ C_osc (2θ)^α ‖1_{D^1(a)} f e^{−φ}‖`.
- `p = ∞`: `‖f|Λ‖ ≤ ‖f|Λ'‖ + C_osc(2θ)^α ‖f‖`, so `‖f‖ ≤ C_s‖f|Λ‖ ≤ C_s‖f|Λ'‖ + C_s C_osc(2θ)^α‖f‖`. With
  `C_s C_osc (2θ)^α ≤ 1/2` and `‖f‖ < ∞`: `‖f‖ ≤ 2C_s‖f|Λ'‖`.
- `p < ∞`: by §4.5–4.6, `#(Λ ∩ D^r(z)) ≤ N` and `Λ = ⋃_{i<n} Λ_i`, `Λ_i` `δ_i`-separated. *Fibres:* if `b(a) = b`
  then `a ∈ D^r(b)` once `θ/(1 − θ) ≤ r`, so each fibre has `≤ N` points. *Overlap:* `N'' := ∑_i N_i`,
  `N_i := encard_setOf_mem_rhoBall_le Cd δ_i 1` (a point lies in at most `N_i` discs `D^1(a)`, `a ∈ Λ_i`); hence
  `∑_{a ∈ Λ} ‖1_{D^1(a)} f e^{−φ}‖^p ≤ N''‖f‖^p` (`lintegral_tsum`, pointwise `∑_a 1_{D^1(a)} ≤ N''`). Then
  `‖f|Λ‖^p = ∑_a F(a)^p ≤ 2^{p−1} ∑_a F(b(a))^p + 2^{p−1} ∑_a |F(a) − F(b(a))|^p
  ≤ 2^{p−1} N ‖f|Λ'‖^p + 2^{p−1} C_osc^p (2θ)^{αp} N'' ‖f‖^p`.
  With `C_s^p 2^{p−1} C_osc^p (2θ)^{αp} N'' ≤ 1/2`: `‖f‖^p ≤ C_s^p‖f|Λ‖^p ≤ 2^p C_s^p N ‖f|Λ'‖^p`. `N, N''` do not depend
  on `θ`, so such `θ` exists.
Left inequality: `‖f|Λ'‖ ≤ ‖f|Λ‖ ≤ C_s‖f‖`. So `Λ'` is sampling with `max(C_s, 2 C_s N^{1/p})`, and `θ`-separated. ∎

### 4.8 `lemma27d`
`Λ` `δ`-separated, sampling with `C_s`. §4.4 with `m` as there.
- `p = ∞`: `1 = F_z(z) ≤ ‖f_z‖ ≤ C_s sup_{a∈Λ} F_z(a) ≤ C_s C_T 2^{m−1} sup_{a ∈ Λ}(1 + |a−z|/ρ(z))^{−m}`. Let
  `s ≥ 1` with `C_s C_T 2^{m−1}(1 + s)^{−m} < 1`. Then some `a ∈ Λ` has `|a − z| < sρ(z)`.
- `p < ∞`: `‖f_z|Λ‖ ≥ ‖f_z‖/C_s ≥ 1/(C_s C₁₉(1))`. `corollary7 Cd δ` with exponent `mp` and
  `ε := (C_s C₁₉(1))^{−p}/(2(C_T 2^{m−1})^p)`: `R` with `∑_{a ∈ Λ ∖ D^R(z)} (1+qdist μ z a)^{−mp} ≤ ε`, hence
  `∑_{a ∈ Λ ∖ D^R(z)} F_z(a)^p ≤ (C_s C₁₉(1))^{−p}/2`, and `∑_{a ∈ Λ ∩ D^R(z)} F_z(a)^p ≥ (C_s C₁₉(1))^{−p}/2 > 0`. So
  `Λ ∩ D^s(z) ≠ ∅` with `s := max(R, 1)`.
In both cases: `a ∈ Λ`, `|a − z| < sρ(z)`. By `corollary3 Cd` (`A₃, γ₃`, with `r = s`, `dist z a ≤ sρ(z)`):
`ρ(z) ≤ A₃ s^{γ₃} ρ(a)`, so `z ∈ D^{r}(a)` with `r := A₃ s^{1+γ₃} > 0`. Hence `⋃_{a∈Λ} D^r(a) = ℂ`. ∎

### 4.9 `exists_cutoff`
`X(z) := smoothTransition((R₂ − ‖z‖)/(R₂ − R₁))`. For `‖z‖ ≤ R₁` the argument is `≥ 1`, `X = 1`; for `‖z‖ ≥ R₂` it is
`≤ 0`, `X = 0`; `0 ≤ X ≤ 1`. `X` is smooth: `‖·‖` is smooth on `ℂ ∖ {0}` and `X ≡ 1` on `ball 0 R₁ ∋ 0` (`R₁ > 0`).
`C₀ := sup |smoothTransition'|` (finite: the derivative is continuous and vanishes off `[0,1]`); the chain rule gives
`‖fderiv ℝ X z‖ ≤ C₀/(R₂ − R₁)` and `|∂̄X| ≤ ‖fderiv ℝ X z‖` (`dbar` is `½(∂_x + i ∂_y)`). ∎

### 4.10 `exists_approx_of_tendstoWeak` (limit → approximants; the construction of Proposition 28(a))
Data: `(φ_i, w_i)` regular with `Cd, K`, `(φ', w')` regular with `Cd, K`, `Λ_i` `δ`-separated (wlog `δ ≤ 1`,
`IsRhoSeparatedWith.mono`), `TendstoWeak Λs φs ws l Λ' φ' w'`, `f ∈ F^p_{φ'}`, `F := ‖f‖_{φ'} < ∞`, `η > 0`, `R`.
Notation `μ_i, ρ_i, σ_i, ‖·‖_i` and `μ', ρ', σ', ‖·‖'`.

**Step 0 (uniform facts).** By M12 §4.6, `ρ_i → ρ'` locally uniformly; `ρ' > 0` is continuous. Hence on any compact
`L`, eventually `ρ_i ≤ 2ρ'`, `|φ_i − φ'| ≤ θ`, and `e^{−pφ_i}ρ_i^{−2} ≤ (1 + θ) e^{−pφ'}ρ'^{−2}`,
`e^{−pφ'}ρ'^{−2} ≤ (1+θ) e^{−pφ_i}ρ_i^{−2}` (for any `θ > 0`); for `p = ∞`, `e^{−φ_i} ≤ e^{θ}e^{−φ'}` and conversely.
Growth: eventually `ρ'(0)/2 ≤ ρ_i(0) ≤ 2ρ'(0) =: b` (`ρ_i(0) → ρ'(0) > 0`), so for `|z| ≥ 1`, `ρ_i(z) ≤ b + |z|`, and
by `massRadius_comparison` (first inequality at `(0, z)`: `ρ_i(z) ≤ A_c ρ_i(0)(1 + |z|/ρ_i(0))^{1−δ_c}`, which uses
both bounds on `ρ_i(0)`) `ρ_i(z) ≤ C_g |z|^{1−δ_c}` for `|z| ≥ 1` with `C_g = C_g(Cd, ρ'(0))`; the same for `ρ'`.

**Step 1 (radii).** Choose `η₁, η₂ > 0` small (fixed at the end) and `R₁ > max(4, 4R + 4, …)` so large that:
(i) (`p < ∞`) `‖1_{\{|z| ≥ R₁/4\}} f e^{−φ'}‖_{L^p(σ')} ≤ η₁` (tail of a finite integral; monotone convergence);
(`p = ∞`) some `z₀` with `|z₀| < R₁/2` has `F'(z₀) := |f(z₀)|e^{−φ'(z₀)} ≥ F − η₁` (`exists_lt_of_lt_ciSup`);
(ii) with `R₂ := R₁²`: `C₀ · 2 sup_{|ζ| ≤ R₂} ρ'(ζ) / (R₂ − R₁) ≤ η₂` — possible since `sup_{|ζ|≤R₂} ρ' ≤ C_g R₂^{1−δ_c}`
and `R₁^{2(1−δ_c)}/(R₁² − R₁) → 0`;
(iii) `C_g |a|^{1−δ_c} ≤ |a|/4` for `|a| ≥ R₁/4`, `δ sup_{|z| ≤ 1} 2ρ'/2 + 1 ≤ R₁/4`, and `D^1_i(z) ⊆ ball 0 R₁` for
`|z| ≤ R`, all `i` eventually.
These make the following inclusions true (eventually in `i`) for the three parts of `Λ_i`:
`Λ^{in} := Λ_i ∩ closedBall 0 (R₁/2)`, `Λ^{out} := Λ_i ∖ ball 0 (3R₂)`, `Λ^{ann} := Λ_i ∖ (Λ^{in} ∪ Λ^{out})`:
`D_i^{δ/2}(a) ⊆ U_hol := ball 0 R₁ ∪ (closedBall 0 R₂)ᶜ` for `a ∈ Λ^{in} ∪ Λ^{out}`, and
`D_i^{δ/2}(a) ⊆ U_ann := {R₁/4 < |z| < 6R₂}` for `a ∈ Λ^{ann}` (from `δρ_i(a)/2 ≤ |a|/4` for `|a| ≥ R₁/4`, resp.
`≤ R₁/4` for `|a| ≤ R₁/4`).

**Step 2 (the correction `u`).** `X` from §4.9 with `R₁ < R₂`. `h := f · ∂̄X`: smooth, supported in
`R₁ ≤ |z| ≤ R₂`, `|h| ≤ |f| C₀/(R₂ − R₁)`. Eventually (Step 0 on `closedBall 0 R₂`, `θ ≤ 1`):
`‖h ρ_i e^{−φ_i}‖_{L^p(σ_i)} ≤ (C₀/(R₂−R₁)) · 2 sup_{|ζ|≤R₂}ρ' · 2 ‖1_{\{R₁≤|z|≤R₂\}} f e^{−φ'}‖_{L^p(σ')} ≤ 4η₂ F`.
Theorem C (`σ`-version, M10, uniform in `Cd`): `u_i` with `IsWeakDbarSol univ u_i h` and
`E_i := ‖u_i e^{−φ_i}‖_{L^p(σ_i)} ≤ 4 C_C η₂ F`.

**Step 3 (`G`).** `IsWeakDbarSol univ (f X) h` (product rule, M01: `isWeakDbarSol_mul_smooth`). By
`OC.IsWeakDbarSol.sub` and `.congr`, `IsWeakDbarSol univ (fX − u_i) 0`; `OC.IsWeakDbarSol.exists_holomorphic` gives an
entire `G_i` with `G_i = fX − u_i` a.e. Put `ũ_i := fX − G_i`: smooth, `= u_i` a.e. (so
`‖ũ_i e^{−φ_i}‖_{L^p(σ_i)} = E_i`, `σ_i ≪ vol`), and holomorphic on `U_hol` (there `fX` is `f` or `0`). For `p = ∞`,
`|ũ_i(z)|e^{−φ_i(z)} ≤ E_i` for **every** `z` (continuous function, `σ_i` has positive density).

**Step 4 (estimates; eventually in `i`).**
- (a) *Upper norm.* `‖G_i‖_i ≤ ‖fX‖_i + E_i ≤ (1+θ)^{1/p}‖1_{\{|z|≤R₂\}} f‖' + E_i ≤ (1+θ)F + 4C_Cη₂F`
  (`0 ≤ X ≤ 1`, support of `X` in `closedBall 0 R₂`, Step 0; for `p = ∞`, `e^{θ}`).
- (b) *Lower norm.* `‖G_i‖_i ≥ ‖1_{ball 0 R₁} G_i‖ = ‖1_{ball 0 R₁}(f − ũ_i)‖ ≥ ‖1_{ball 0 R₁} f‖_i − E_i
  ≥ (1+θ)^{−1/p}(F − η₁) − E_i` (`p < ∞`, by (i)); for `p = ∞`, `|G_i(z₀)|e^{−φ_i(z₀)} ≥ e^{−θ}F'(z₀) − E_i
  ≥ e^{−θ}(F − η₁) − E_i`.
- (c) *Values on `Λ_i`.* `‖G_i|Λ_i‖_i ≤ ‖G_i|Λ^{in}‖ + ‖G_i|Λ^{ann}‖ + ‖G_i|Λ^{out}‖`.
  - `Λ^{in}`: `G_i = f − ũ_i` there (`X = 1`). `‖ũ_i|Λ^{in}‖_i ≤ C_B E_i` (Bessel local on `U_hol`, M07). And
    `‖f|Λ_i ∩ closedBall 0 (R₁/2)‖_i^p ≤ ∑_{z ∈ Λ' ∩ closedBall 0 (R₁/2 + 1)} F'(z)^p + η₃` eventually, by
    `TendstoCompactwise.eventually_tsum_le` with `g_i(z) := (|f(z)|e^{−φ_i(z)})^p`, `g'(z) := F'(z)^p` (uniform
    convergence on `closedBall 0 (R₁/2+1)` from Step 0), `s :=` Euclidean separation of `Λ_i` on that ball (from `δ` and
    `ρ_i ≥ ρ'/2 ≥ c > 0` there, eventually), `hfin` from the separation of `Λ'` (M12 `isRhoSeparatedWith_of_tendstoWeak`).
    So `‖f|Λ^{in}‖_i ≤ (‖f|Λ'‖'^p + η₃)^{1/p} ≤ ‖f|Λ'‖' + η₃^{1/p}`. For `p = ∞`: by (W2) and the uniform continuity of
    `F'` on `closedBall 0 (R₂ + 1)`, `F_i(a) ≤ ‖f|Λ'‖' + η₃` for all `a ∈ Λ_i ∩ closedBall 0 R₂` eventually, and
    `|ũ_i(a)|e^{−φ_i(a)} ≤ E_i` for all `a` (Step 3) — so for `p = ∞` the three-part split is not needed:
    `‖G_i|Λ_i‖_i ≤ ‖f|Λ'‖' + η₃ + E_i`.
  - `Λ^{out}` (`p < ∞`): `G_i = −ũ_i` there (`X = 0`), `‖ũ_i|Λ^{out}‖_i ≤ C_B E_i` (Bessel local on `U_hol`).
  - `Λ^{ann}` (`p < ∞`): `G_i` is entire; Bessel local on `U_ann`:
    `‖G_i|Λ^{ann}‖_i ≤ C_B‖1_{U_ann} G_i e^{−φ_i}‖_{L^p(σ_i)} ≤ C_B(‖1_{U_ann} f X e^{−φ_i}‖ + E_i)
    ≤ C_B((1+θ)^{1/p} η₁ + E_i)` (`fX` vanishes for `|z| ≥ R₂`; Step 0 on `closedBall 0 R₂`; (i) with `R₁/4`).
  Total (`p < ∞`): `‖G_i|Λ_i‖_i ≤ ‖f|Λ'‖' + η₃^{1/p} + 3C_B E_i + 2C_B η₁`.
- (d) *Values on `closedBall 0 R`.* For `|z| ≤ R`: `G_i(z) − f(z) = −ũ_i(z)`, `ũ_i` holomorphic on
  `D^1_i(z) ⊆ ball 0 R₁` (Step 1 (iii)), so Lemma 19(a) local: `|ũ_i(z)| ≤ C₁₉(1) e^{φ_i(z)} E_i ≤ C₁₉(1) e^{M_R + 1} E_i`
  with `M_R := sup_{|z|≤R} φ'` (eventually `φ_i ≤ φ' + 1` there).
**Choice of the parameters.** Given `η`: choose `η₂` with `4C_C η₂ F (1 + 3C_B + C₁₉(1)e^{M_R+1}) ≤ η/4` (if `F = 0`
everything is `0`), `η₁` with `2C_B η₁ + η₁ ≤ η/4`, then `R₁` (Step 1), then `θ, η₃` small and `i` eventually. Then
(a) `‖G_i‖_i ≤ F + η`, (b) `F ≤ ‖G_i‖_i + η`, (c) `‖G_i|Λ_i‖_i ≤ ‖f|Λ'‖' + η`, (d) `|G_i − f| ≤ η` on
`closedBall 0 R`. `G_i` is entire with finite norm: `MemFock`. (In `ℝ≥0∞`: all quantities are finite, `F < ∞`.) ∎

### 4.11 `isSampling_of_tendstoWeak` (Proposition 28(a), abstract)
*Upper inequality, constant `C`.* Let `f ∈ F^p_{φ'}`, `η > 0`. §4.10 with `R := 0` holds eventually, hence for some
`i` (`l` nontrivial): `‖f‖' ≤ ‖G‖_i + η ≤ C‖G|Λ_i‖_i + η ≤ C(‖f|Λ'‖' + η) + η`. As `η → 0`
(`ENNReal.le_of_forall_pos_le_add`): `‖f‖' ≤ C‖f|Λ'‖'`.
*Lower inequality (`p < ∞`).* `Λ'` is `δ`-separated for `μ'` (M12 `isRhoSeparatedWith_of_tendstoWeak`), so the Bessel
inequality (M07, `U = univ`) gives `‖f|Λ'‖' ≤ C_B ‖f‖'`.
So `Λ'` is sampling with constant `max(C, C_B, 1) > 0`. ∎

### 4.12 `isInterpolatingWith_of_tendstoWeak` (Proposition 28(b), abstract; approximants → limit)
*Separation.* `lemma27a_uniform Cd p M` gives `δ > 0` with every `Λ_n` `δ`-separated for `μ_n`; hence `Λ'` is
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
`exists_subseq_tendsto_of_fockNorm_le` (bound `2MV < ∞`): `ks`, `g ∈ F^p_{φ'}`, `f_{ks j} → g` locally uniformly,
`‖g‖' ≤ liminf_j ‖f_{ks j}‖ ≤ liminf_j M(1 + 1/(ks j + 1))V = MV`.
*Interpolation.* Let `z ∈ Λ'`. For `j` large, `k := ks j ≥ |z|`, so `z ∈ Z_k` and `f_k(π_{n_k} z) = v(z)`, with
`|π_{n_k} z − z| < 1/(k+1) → 0`. By `TendstoLocallyUniformly.tendsto_comp`, `f_{ks j}(π z) → g(z)`. So `g(z) = v(z)`.
Hence `IsInterpolatingWith φ' μ' p Λ' M`. ∎

### 4.13 `proposition28a`, `proposition28b`
Let `IsWeakLimit φ w Λ Λ' φ' w'` via `x, H`. The translates `(φ∘τ_{x_n} − Re H_n, w_{x_n})` are regular with `Cd, K`
(`IsRegularWeight.transl`); the limit is regular with `Cd, K` (M12 `IsWeakLimit.isRegularWeight`).
- (a) `C` a sampling constant of `Λ` and `δ > 0` its separation constant. By M11 `isSamplingWith_transl_iff` and
  `isRhoSeparatedWith_transl_iff`, every `Λ_{x_n}` is sampling with `C` and `δ`-separated for its weight. Apply
  §4.11 with `l = atTop`.
- (b) `M` an interpolation constant of `Λ` (§4.2); by `isInterpolatingWith_transl_iff` all `Λ_{x_n}` interpolate with
  `M`; §4.12 gives `IsInterpolatingWith φ' μ' p Λ' M`, hence `IsInterpolating`. ∎

### 4.14 `exists_isWeakLimit_not_isUniquenessSet`, `lemma29`, `corollary30`
Core lemma. Put `ψ_n := (1+ε_n)φ`. `hns n` (for `p = ∞` the first conjunct of `IsSamplingWith` is vacuous) gives
`f_n ∈ F^∞_{ψ_n}` with `‖f_n‖ > (n+1)‖f_n|Λ‖`; so `0 < N_n := ‖f_n‖ < ∞` and `‖f_n|Λ‖ < N_n/(n+1)`. Choose `z_n`
with `c_n := |f_n(z_n)| e^{−ψ_n(z_n)} > N_n/2` (`lt_iSup_iff`) and put `F_n := f_n/c_n` (complex scalar). Then
`|F_n(z_n)|e^{−ψ_n(z_n)} = 1`, `‖F_n‖ < 2`, `‖F_n|Λ‖ < 2/(n+1)`.
`lemma24` (M12) for `z`: `ns₁`, `H`, `(φ', w')` regular, `φ_k := φ∘τ_k − Re H_k → φ'` with `τ_k := τ_{z(ns₁ k)}`.
Since `φ_k` is locally bounded uniformly in `k` (convergent, `φ'` continuous) and `ε → 0`,
`ψ'_k := (1 + ε_{ns₁ k}) φ_k → φ'` locally uniformly.
`g_k(ζ) := F_{ns₁ k}(τ_k ζ) · exp(−(1 + ε_{ns₁ k}) H_k(ζ))` is entire and (M12 §3.2)
`|g_k(ζ)| e^{−ψ'_k(ζ)} = |F_{ns₁ k}(τ_k ζ)| e^{−ψ_{ns₁ k}(τ_k ζ)}`; hence `≤ 2` everywhere, `= 1` at `ζ = 0`
(`τ_k 0 = z(ns₁ k)`), and `≤ 2/(ns₁ k + 1)` on `Λ_k := translSet μ (z(ns₁ k)) Λ`.
`exists_subseq_tendstoCompactwise` for `Λ_k`: `ns₂`, `Λ'`. M12 `exists_subseq_tendsto_of_norm_mul_exp_le` for
`g_{ns₂ j}` with weights `ψ'_{ns₂ j} → φ'`: `ns₃`, entire `g`, `|g| e^{−φ'} ≤ 2`, `g_{ns₂ ns₃ j} → g`.
- `IsWeakLimit φ w Λ Λ' φ' w'` with `x j := z(ns₁ ns₂ ns₃ j)`, `H' j := H(ns₂ ns₃ j)` (compositions).
- `g ∈ F^∞_{φ'}` (bounded); `|g(0)|e^{−φ'(0)} = lim 1 = 1`, so `g ≠ 0`.
- `g = 0` on `Λ'`: for `z' ∈ Λ'` take `a_j ∈ Λ_{ns₂ ns₃ j}`, `a_j → z'` (M12 `exists_tendsto`); then
  `|g_j(a_j)| e^{−ψ'_j(a_j)} ≤ 2/(… + 1) → 0`, `g_j(a_j) → g(z')`, `ψ'_j(a_j) → φ'(z')`. So `g(z') = 0`.
Hence `¬ IsUniquenessSet φ' μ' ∞ Λ'`. ∎

`lemma29`: if no `ε > 0` works, take `ε_n := 1/(n+1)`; `¬IsSampling` ⇒ `¬IsSamplingWith … (n+1)`
(`isSampling_iff_exists_isSamplingWith`, `n + 1 > 0`). The core lemma contradicts `h`. ∎

`corollary30`: (⇒) `proposition28a` with `p = ∞` gives `Λ'` sampling for `F^∞_{φ'}`, hence a uniqueness set
(`IsSampling.isUniquenessSet`, with `IsDoublingWeight` from the regularity of the limit). (⇐) If `Λ` is not sampling
for `F^∞_φ`, it is not sampling with constant `n + 1` for any `n`; with `ε_n := 0`
(`(1 + 0)φ = φ`, `ofReal 1 • μ = μ`) the core lemma contradicts the hypothesis. ∎

### 4.15 Interlude: point evaluations
For `IsDoublingWeight φ μ`, `p ≥ 1`: `C_ev := C₁₉(1)` satisfies `ofReal(F(z)) ≤ C_ev ‖f‖` for all `f ∈ F^p`, `z`
(Lemma 19(a) local, the local norm is `≤` the global one; for `p = ∞`, `C_ev = 1` works).

### 4.16 `sum_massRadius_mul_div_sq_le` (the key estimate (15))
`Λ` sampling (constant `C_s`) and interpolating. By `lemma27a`, `Λ` is `δ`-separated, `δ ∈ (0,1]`; `M` an interpolation
constant (§4.2); `C₂₀ := C₂₀(δ/2)` and `C₂₀' := C₂₀(1)` (Lemma 20, M07).
Fix `b ∈ Λ` (the paper's `λ*`) and a finite `E ⊆ Λ ∖ {b}`.
1. *`g`.* Datum `v := 1_{\{b\}}`: `‖v|Λ‖ = e^{−φ(b)}`; interpolant `g ∈ F^p`, `g(b) = 1`, `g = 0` on `Λ ∖ {b}`,
   `‖g‖ ≤ M e^{−φ(b)}` (S-18).
2. *`F_E`.* `F_E(z) := (z − b) ∑_{a ∈ E} c_a · dslope g a z`, `c_a := ρ(a)/\overline{(b − a)}`. Entire
   (`differentiableOn_dslope`). Values: for `a' ∈ Λ ∖ (E ∪ {b})`, `dslope g a a' = (g a' − g a)/(a' − a) = 0`; at `b`
   the factor vanishes; at `a ∈ E`, `dslope g a a = g'(a)` and `dslope g a'' a = 0` for `a'' ∈ E ∖ {a}`. So
   `F_E = 0` on `Λ ∖ E` and `|F_E(a)| = |a − b| ρ(a) |g'(a)| / |b − a| = ρ(a)|g'(a)|` for `a ∈ E`.
3. *`F_E ∈ F^p`.* For `|z| ≥ R_E := 1 + 2 max_{a ∈ E ∪ {b}} |a|`: `|z − b|/|z − a| ≤ 3`, so
   `|F_E(z)| ≤ 3 (∑_a |c_a|) |g(z)|`; `MemFock.of_norm_le` (M07).
4. *Sampling and Lemma 20.* `‖F_E‖ ≤ C_s ‖F_E|Λ‖ = C_s ‖(ρ(a)|g'(a)|e^{−φ(a)})_{a∈E}‖_{ℓ^p}`. Lemma 20 at `a ∈ E`
   (`g(a) = 0`), radius `δ/2`: `ρ(a)|g'(a)|e^{−φ(a)} ≤ C₂₀ ‖1_{D^{δ/2}(a)} g e^{−φ}‖_{L^p(σ)}`. The discs
   `D^{δ/2}(a)` are pairwise disjoint (`IsRhoSeparatedWith.pairwiseDisjoint`), so
   `∑_{a∈E} ‖1_{D^{δ/2}(a)} g e^{−φ}‖^p ≤ ‖g‖^p` (`p < ∞`), resp. `max_a … ≤ ‖g‖` (`p = ∞`). Hence
   `‖F_E‖ ≤ C_s C₂₀ M e^{−φ(b)}` (S-22).
5. *At `b`.* `F_E(b) = 0`; Lemma 20 at `b`, radius `1`: `ρ(b)|F_E'(b)| e^{−φ(b)} ≤ C₂₀' ‖F_E‖ ≤ C₂₀' C_s C₂₀ M e^{−φ(b)}`
   (S-19). And `F_E'(b) = ∑_{a ∈ E} c_a dslope g a b = ∑_a (ρ(a)/\overline{(b−a)}) (g(b) − g(a))/(b − a)
   = ∑_{a∈E} ρ(a)/|b − a|²` (derivative of `(z − b)h(z)` at `b` is `h(b)`; `g(b) = 1`, `g(a) = 0`).
So `∑_{a∈E} ρ(a)ρ(b)/|a − b|² ≤ S := C₂₀' C_s C₂₀ M`, independent of `b` and `E`. ∎ (S-17, S-21: the same for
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
`1 ≤ C_s(‖f_n|Λ₁‖ + F_n(λ₀))`, so `F_n(λ₀) ≥ 1/C_s − 1/(n+1)`. Normal families (M07): `f_{n_k} → f ∈ F^p`
locally uniformly, `‖f‖ ≤ 1`, `F(λ₀) ≥ 1/C_s > 0`, `f = 0` on `Λ₁` (`F_n(a) ≤ ‖f_n|Λ₁‖ → 0`). So `f ≢ 0`, `Λ₁` lies in
the zero set of `f`, hence is discrete, closed, countable; so is `Λ₀`.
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
`‖h‖ ≤ ‖f‖ + |k|‖g‖ ≤ (M + (1 + C₀M)/c) s` (`fockNorm_add_le`, `fockNorm_const_mul`; `p ≥ 1`). ∎ (S-26)

### 4.22 `isInterpolating_insert`
If `z ∈ Λ`, `insert z Λ = Λ`. Otherwise: `M` (§4.2), `C₀ := C_ev` (§4.15), `σ > 0` (§4.20), `c ∈ (0, σ)` real
(`ENNReal.lt_iff_exists_nnreal_btwn`), and §4.21. ∎

### 4.23 `beurlingSigma_transl`
For `f ∈ F^p_φ` vanishing on `Λ` with `‖f‖ ≤ 1`, `Tf := (f ∘ τ_x) e^{−H}` is in `F^p_ψ`
(`ψ := φ ∘ τ_x − Re H`, Laplacian `w_x dm`), vanishes on `Λ_x`, has the same norm (`fockNorm_transl`, M11), and
`|Tf(z)| e^{−ψ(z)} = |f(τ_x z)| e^{−φ(τ_x z)}`. Conversely `f ↦ (f ∘ τ_x⁻¹) e^{H ∘ τ_x⁻¹}` (`τ_x` is an affine
bijection, `ρ(x) > 0`). So the two suprema range over the same values. ∎

### 4.24 `lemma33_beurlingSigma`
Suppose not: for every `n` some `z_n` with `|z_n − a| ≥ ερ(z_n)` (`a ∈ Λ`) and `σ(z_n, Λ) ≤ 1/(n+1)`. `Λ` is
`δ`-separated (`lemma27a`), `M₀` an interpolation constant. `corollary25` (M12) for `z_n`: `ns, H, Λ', φ', w'`,
`TendstoWeak` of `Λ_k := translSet μ (z(ns k)) Λ`, `ψ_k := φ∘τ_k − Re H_k`, `w_k := w_{z(ns k)}`.
1. `Λ_k` interpolate with `M₀` (`isInterpolatingWith_transl_iff`) and are `δ`-separated; so `Λ'` interpolates with
   `M₀` for `F^p_{φ'}` (§4.12).
2. `0 ∉ Λ'`: for `a' ∈ Λ_k`, `|a'| = |τ_k a' − z(ns k)|/ρ(z(ns k)) ≥ ε`; by (W1) every point of `Λ'` has `|·| ≥ ε`.
3. `insert 0 Λ'` is interpolating (§4.22 for the doubling weight `(φ', μ')`, S-29): `f₀ ∈ F^p_{φ'}` with
   `f₀ = 0` on `Λ'`, `f₀(0) = e^{φ'(0)}` (datum `e^{φ'(0)} 1_{\{0\}}`).
4. §4.10 (`R = 0`) with `η_j := 1/(j+1)`: indices `k_j` strictly increasing and `G_j ∈ F^p_{ψ_{k_j}}` with
   `‖G_j‖ ≤ ‖f₀‖' + 1`, `‖G_j|Λ_{k_j}‖ ≤ ‖f₀|Λ'‖' + η_j = η_j`, `|G_j(0) − f₀(0)| ≤ η_j`.
5. `g_j` interpolates `G_j|Λ_{k_j}` with `‖g_j‖ ≤ M₀ η_j`; `h_j := G_j − g_j` vanishes on `Λ_{k_j}`,
   `‖h_j‖ ≤ B := ‖f₀‖' + 1 + M₀`, and `|h_j(0)| e^{−ψ_{k_j}(0)} ≥ (e^{φ'(0)} − η_j) e^{−ψ_{k_j}(0)} − C_ev M₀ η_j → 1`
   (`ψ_{k_j}(0) → φ'(0)`; `C_ev` uniform in `Cd`, §4.15). For `j` large it is `≥ 1/2`, and `h_j/B` is a competitor:
   `σ_{ψ_{k_j}}(0, Λ_{k_j}) ≥ 1/(2B)`.
6. By §4.23, `σ_φ(z(ns k_j), Λ) = σ_{ψ_{k_j}}(0, Λ_{k_j}) ≥ 1/(2B)`, contradicting `≤ 1/(ns k_j + 1)`.
So some `A > 0` (take it in `ℝ≥0`, below the bound obtained) works. ∎

### 4.25 `lemma33`
First part: §4.22. Second part: `A` from §4.24, `C₀ := C_ev`; for `M` and `z` as in the statement, §4.21 with
`c := A` gives the constant `M + (1 + C₀M)/A ≤ (1 + (1 + C₀)/A)(1 + M)`; `C := 1 + (1 + C₀)/A`, and
`IsInterpolatingWith` is monotone in the constant. ∎ (S-27)

### 4.26 `lemma33_uniform` (adding a cluster of at most `N` points; for M18)
By induction on `N`; the constant `C_N` depends on `N, ε, Λ` (and `φ, p`), not on `M`.
*`N = 0`:* `F = ∅`, `Λ ∪ ∅ = Λ`, `C_0 := 1` (monotonicity).
*Step `N − 1 → N`.* Claim: there is `c_N > 0` such that `σ(b, Λ ∪ (F ∖ {b})) > c_N` for every admissible `(z₀, F)`
(`#F ≤ N`, `F ⊆ D̄(z₀, ρ(z₀)/ε)`, separation condition) and every `b ∈ F ∖ Λ`. Given the claim: `Λ ∪ F =
insert b (Λ ∪ (F ∖ {b}))`; `F ∖ {b}` is admissible with `N − 1`, so `Λ ∪ (F ∖ {b})` interpolates with
`M₁ := C_{N−1}(1 + M)`; §4.21 gives `M₁ + (1 + C₀M₁)/c_N ≤ C_N(1 + M)` with
`C_N := C_{N−1}(1 + C₀/c_N) + 1/c_N`. (If `F ⊆ Λ`, `Λ ∪ F = Λ`.)
*Proof of the claim* (as §4.24, with sets `Λ ∪ (F ∖ {b})`). Suppose `(z₀^n, F_n, b_n)` admissible with
`σ(b_n, Λ ∪ (F_n ∖ {b_n})) → 0`.
- *Separation.* `Λ` is `δ`-separated; for `a ∈ Λ ∪ F`, `b' ∈ F`, `a ≠ b'`: `|a − b'| ≥ ερ(b')`, hence
  `max(ρ(a), ρ(b')) ≤ ρ(b') + |a − b'| ≤ (1 + 1/ε)|a − b'|`. So `Λ ∪ F_n` is `δ''`-separated,
  `δ'' := min(δ, ε/(1+ε))`, uniformly in `n`.
- *Boundedness of the translated cluster.* For `b' ∈ F_n`: `|b' − b_n| ≤ 2ρ(z₀^n)/ε` and, by `corollary3` (`r := 1/ε`
  or `1`), `ρ(z₀^n) ≤ A₃ r^{γ₃} ρ(b_n)`; so `F'_n := translSet μ b_n (F_n ∖ {b_n}) ⊆ closedBall 0 R_ε`,
  `R_ε := 2A₃ r^{γ₃}/ε`, and every point of `Λ_n ∪ F'_n` has `|·| ≥ ε` (translates by `b_n`).
- *Limits.* `corollary25` for `Λ` along `b_n`, then `exists_subseq_tendstoCompactwise` for `F'_n` (further
  subsequence): `Λ_n → Λ'`, `F'_n → F*`, weights `ψ_n → φ'`. By `TendstoCompactwise.union`,
  `Λ_n ∪ F'_n → Λ' ∪ F*`; `F* ⊆ closedBall 0 R_ε` is `δ''`-separated (M12 `isRhoSeparatedWith_of_tendstoWeak` for the
  unions), hence finite; `0 ∉ Λ' ∪ F*`.
- `Λ'` interpolates (§4.12); `Λ' ∪ F* ∪ {0}` interpolates for `F^p_{φ'}` (§4.22, finitely many insertions,
  `Finset.induction_on`): `f₀ ∈ F^p_{φ'}`, `f₀ = 0` on `Λ' ∪ F*`, `f₀(0) = e^{φ'(0)}`.
- §4.10 for the sets `Λ_n ∪ F'_n` (uniformly `δ''`-separated): `G_j`, small on `Λ_{k_j} ∪ F'_{k_j}`, `G_j(0) → f₀(0)`.
- Induction hypothesis (with `M₀`) and `isInterpolatingWith_transl_iff`: `Λ_{k_j} ∪ F'_{k_j}` (the translate of
  `Λ ∪ (F_{k_j} ∖ {b_{k_j}})`) interpolates with `C_{N−1}(1 + M₀)`. Correct `G_j` as in §4.24 step 5:
  `σ_ψ(0, Λ_{k_j} ∪ F'_{k_j}) ≥ 1/(2B)`, and by §4.23 `σ(b_{k_j}, Λ ∪ (F_{k_j} ∖ {b_{k_j}})) ≥ 1/(2B)`: contradiction. ∎
(S-30.)

## 5. Lean statements (verbatim copy of `SampInt.lean` and `NoSampInt.lean`, docstrings and proofs omitted)

```lean
-- SampInt.lean
def IsUniquenessSet (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (Λ : Set ℂ) : Prop :=
  ∀ f : ℂ → ℂ, MemFock φ μ p f → (∀ a ∈ Λ, f a = 0) → f = 0

theorem isSampling_iff_exists_isSamplingWith (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞)
    (Λ : Set ℂ) : IsSampling φ μ p Λ ↔ ∃ C : ℝ≥0, 0 < C ∧ IsSamplingWith φ μ p Λ C

theorem IsInterpolatingWith.isInterpolating {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞}
    {Λ : Set ℂ} {M : ℝ≥0} (h : IsInterpolatingWith φ μ p Λ M) : IsInterpolating φ μ p Λ

theorem IsInterpolating.exists_isInterpolatingWith {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞}
    {Λ : Set ℂ} (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsInterpolating φ μ p Λ) :
    ∃ M : ℝ≥0, IsInterpolatingWith φ μ p Λ M

theorem IsSampling.isUniquenessSet {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (h : IsSampling φ μ p Λ) : IsUniquenessSet φ μ p Λ

theorem isSampling_of_isInterpolating_of_isUniquenessSet {φ : ℂ → ℝ} {μ : Measure ℂ}
    {p : ℝ≥0∞} {Λ : Set ℂ} (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p)
    (hI : IsInterpolating φ μ p Λ) (hU : IsUniquenessSet φ μ p Λ) : IsSampling φ μ p Λ

theorem lemma27a_uniform (Cd : ℝ≥0) (p : ℝ≥0∞) (hp : 1 ≤ p) (M : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ Λ : Set ℂ, IsInterpolatingWith φ μ p Λ M → IsRhoSeparatedWith μ δ Λ

theorem lemma27a {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsInterpolating φ μ p Λ) :
    IsRhoSeparated μ Λ

theorem lemma27c_count {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hp' : p ≠ ∞) (h : IsSampling φ μ p Λ) :
    ∃ (r : ℝ) (N : ℕ), 0 < r ∧ ∀ z : ℂ, (Λ ∩ rhoBall μ z r).encard ≤ N

theorem lemma27c {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hp' : p ≠ ∞) (h : IsSampling φ μ p Λ) :
    IsFiniteUnionRhoSeparated μ Λ

theorem lemma27b {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsSampling φ μ p Λ) :
    ∃ Λ' ⊆ Λ, IsRhoSeparated μ Λ' ∧ IsSampling φ μ p Λ'

theorem lemma27d {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsSampling φ μ p Λ)
    (hsep : IsRhoSeparated μ Λ) : ∃ r : ℝ, 0 < r ∧ ⋃ a ∈ Λ, rhoBall μ a r = univ

theorem exists_cutoff : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ R₁ R₂ : ℝ, 0 < R₁ → R₁ < R₂ →
    ∃ X : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) X ∧ (∀ z, 0 ≤ X z ∧ X z ≤ 1) ∧
      (∀ z, ‖z‖ ≤ R₁ → X z = 1) ∧ (∀ z, R₂ ≤ ‖z‖ → X z = 0) ∧
      ∀ z, ‖dbar (fun ζ ↦ (X ζ : ℂ)) z‖ ≤ C₀ / (R₂ - R₁)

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
      ∀ z, ‖z‖ ≤ R → ‖G z - f z‖ ≤ η

theorem isSampling_of_tendstoWeak {ι : Type*} {l : Filter ι} [l.NeBot] {Λs : ι → Set ℂ}
    {φs ws : ι → ℂ → ℝ} {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K δ : ℝ} {p : ℝ≥0∞}
    {C : ℝ≥0} (hp : 1 ≤ p) (hreg : ∀ i, IsRegularWeight (φs i) (ws i) Cd K)
    (hreg' : IsRegularWeight φ' w' Cd K) (hδ : 0 < δ)
    (hsep : ∀ i, IsRhoSeparatedWith (densityMeasure (ws i)) δ (Λs i))
    (hS : ∀ i, IsSamplingWith (φs i) (densityMeasure (ws i)) p (Λs i) C)
    (hlim : TendstoWeak Λs φs ws l Λ' φ' w') :
    IsSampling φ' (densityMeasure w') p Λ'

theorem isInterpolatingWith_of_tendstoWeak {Λs : ℕ → Set ℂ} {φs ws : ℕ → ℂ → ℝ}
    {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {M : ℝ≥0} (hp : 1 ≤ p)
    (hreg : ∀ n, IsRegularWeight (φs n) (ws n) Cd K) (hreg' : IsRegularWeight φ' w' Cd K)
    (hI : ∀ n, IsInterpolatingWith (φs n) (densityMeasure (ws n)) p (Λs n) M)
    (hlim : TendstoWeak Λs φs ws atTop Λ' φ' w') :
    IsInterpolatingWith φ' (densityMeasure w') p Λ' M

theorem proposition28a {φ w φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ}
    (hφ : IsRegularWeight φ w Cd K) (hp : 1 ≤ p) (hsep : IsRhoSeparated (densityMeasure w) Λ)
    (hS : IsSampling φ (densityMeasure w) p Λ) (hL : IsWeakLimit φ w Λ Λ' φ' w') :
    IsSampling φ' (densityMeasure w') p Λ'

theorem proposition28b {φ w φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ}
    (hφ : IsRegularWeight φ w Cd K) (hp : 1 ≤ p) (hI : IsInterpolating φ (densityMeasure w) p Λ)
    (hL : IsWeakLimit φ w Λ Λ' φ' w') : IsInterpolating φ' (densityMeasure w') p Λ'

theorem exists_isWeakLimit_not_isUniquenessSet {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) {Λ : Set ℂ} (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hns : ∀ n : ℕ, ¬ IsSamplingWith (fun z ↦ (1 + ε n) * φ z)
      (ENNReal.ofReal (1 + ε n) • densityMeasure w) ∞ Λ ((n : ℝ≥0) + 1)) :
    ∃ (Λ' : Set ℂ) (φ' w' : ℂ → ℝ), IsWeakLimit φ w Λ Λ' φ' w' ∧
      ¬ IsUniquenessSet φ' (densityMeasure w') ∞ Λ'

theorem lemma29 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K) {Λ : Set ℂ}
    (h : ∀ (Λ' : Set ℂ) (φ' w' : ℂ → ℝ), IsWeakLimit φ w Λ Λ' φ' w' →
      IsUniquenessSet φ' (densityMeasure w') ∞ Λ') :
    ∃ ε : ℝ, 0 < ε ∧
      IsSampling (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • densityMeasure w) ∞ Λ

theorem corollary30 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    {Λ : Set ℂ} (hsep : IsRhoSeparated (densityMeasure w) Λ) :
    IsSampling φ (densityMeasure w) ∞ Λ ↔ ∀ (Λ' : Set ℂ) (φ' w' : ℂ → ℝ),
      IsWeakLimit φ w Λ Λ' φ' w' → IsUniquenessSet φ' (densityMeasure w') ∞ Λ'

-- NoSampInt.lean
theorem sum_massRadius_mul_div_sq_le {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hS : IsSampling φ μ p Λ)
    (hI : IsInterpolating φ μ p Λ) :
    ∃ S : ℝ, ∀ b ∈ Λ, ∀ F : Finset ℂ, (↑F : Set ℂ) ⊆ Λ → b ∉ F →
      ∑ a ∈ F, massRadius μ a * massRadius μ b / ‖a - b‖ ^ 2 ≤ S

theorem exists_sum_massRadius_mul_div_sq_gt {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) {r : ℝ}
    (hcov : ⋃ a ∈ Λ, rhoBall μ a r = univ) (S : ℝ) :
    ∃ b ∈ Λ, ∃ F : Finset ℂ, (↑F : Set ℂ) ⊆ Λ ∧ b ∉ F ∧
      S < ∑ a ∈ F, massRadius μ a * massRadius μ b / ‖a - b‖ ^ 2

theorem theorem31 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (Λ : Set ℂ) :
    ¬ (IsSampling φ μ p Λ ∧ IsInterpolating φ μ p Λ)

theorem corollary32 {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hS : IsSampling φ μ p Λ) {F : Set ℂ}
    (hF : F.Finite) : IsSampling φ μ p (Λ \ F)

def beurlingSigma (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (z : ℂ) (Λ : Set ℂ) : ℝ≥0∞ :=
  ⨆ (f : ℂ → ℂ) (_ : MemFock φ μ p f ∧ fockNorm φ μ p f ≤ 1 ∧ ∀ a ∈ Λ, f a = 0),
    ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))

theorem beurlingSigma_pos {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hI : IsInterpolating φ μ p Λ) {z : ℂ}
    (hz : z ∉ Λ) : 0 < beurlingSigma φ μ p z Λ

theorem beurling_insert {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ} {M C₀ c : ℝ≥0}
    {z : ℂ} (hp : 1 ≤ p) (hM : IsInterpolatingWith φ μ p Λ M)
    (hC₀ : ∀ f : ℂ → ℂ, MemFock φ μ p f →
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ C₀ * fockNorm φ μ p f)
    (hc : 0 < c) (hσ : (c : ℝ≥0∞) < beurlingSigma φ μ p z Λ) :
    IsInterpolatingWith φ μ p (insert z Λ) (M + (1 + C₀ * M) / c)

theorem isInterpolating_insert {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hI : IsInterpolating φ μ p Λ) (z : ℂ) :
    IsInterpolating φ μ p (insert z Λ)

theorem beurlingSigma_transl {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℂ) {H : ℂ → ℂ} (hH : Differentiable ℂ H) (p : ℝ≥0∞) (z : ℂ) (Λ : Set ℂ) :
    beurlingSigma (fun ζ ↦ φ (scaledTransl (densityMeasure w) x ζ) - (H ζ).re)
        (densityMeasure (translDensity w x)) p z (translSet (densityMeasure w) x Λ) =
      beurlingSigma φ (densityMeasure w) p (scaledTransl (densityMeasure w) x z) Λ

theorem lemma33_beurlingSigma {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsRegularWeight φ w Cd K) (hp : 1 ≤ p)
    (hI : IsInterpolating φ (densityMeasure w) p Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ≥0, 0 < A ∧ ∀ z : ℂ, (∀ a ∈ Λ, ε * massRadius (densityMeasure w) z ≤ dist z a) →
      (A : ℝ≥0∞) < beurlingSigma φ (densityMeasure w) p z Λ

theorem lemma33 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsRegularWeight φ w Cd K) (hp : 1 ≤ p)
    (hI : IsInterpolating φ (densityMeasure w) p Λ) :
    (∀ z ∉ Λ, IsInterpolating φ (densityMeasure w) p (insert z Λ)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ≥0, ∀ M : ℝ≥0, IsInterpolatingWith φ (densityMeasure w) p Λ M →
        ∀ z : ℂ, (∀ a ∈ Λ, ε * massRadius (densityMeasure w) z ≤ dist z a) →
          IsInterpolatingWith φ (densityMeasure w) p (insert z Λ) (C * (1 + M))

theorem lemma33_uniform {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsRegularWeight φ w Cd K) (hp : 1 ≤ p)
    (hI : IsInterpolating φ (densityMeasure w) p Λ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ M : ℝ≥0, IsInterpolatingWith φ (densityMeasure w) p Λ M →
      ∀ (z₀ : ℂ) (F : Finset ℂ), F.card ≤ N →
        (∀ b ∈ F, dist b z₀ ≤ massRadius (densityMeasure w) z₀ / ε) →
        (∀ b ∈ F, ∀ a ∈ Λ ∪ ↑F, a ≠ b → ε * massRadius (densityMeasure w) b ≤ dist a b) →
        IsInterpolatingWith φ (densityMeasure w) p (Λ ∪ ↑F) (C * (1 + M))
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

## 7. Interface: needed from other modules

Definitions used to *state* this module are provisional in `Interface/WeakLimits.lean`: `scaledTransl`, `translSet`,
`translDensity` (M11), `IsSamplingWith`, `IsInterpolatingWith` (proposed for `Basic.lean`). The statements below are
used in proofs only; they typecheck against the scaffold (scratch file). Proposed names; the owner may rename.

**M11 (Translations, agent "regular")** — besides those listed in `M12_WeakLimits.md` §7:
```lean
theorem fockNorm_transl {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℂ) (H : ℂ → ℂ) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    fockNorm (fun z ↦ φ (scaledTransl (densityMeasure w) x z) - (H z).re)
        (densityMeasure (translDensity w x)) p
        (fun z ↦ f (scaledTransl (densityMeasure w) x z) * Complex.exp (-H z)) =
      fockNorm φ (densityMeasure w) p f                                   -- Lemma 22(b), any H
theorem seqNorm_transl {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℂ) (H : ℂ → ℂ) (p : ℝ≥0∞) (Λ : Set ℂ) (v : ℂ → ℂ) :
    seqNorm (fun z ↦ φ (scaledTransl (densityMeasure w) x z) - (H z).re) p
        (translSet (densityMeasure w) x Λ)
        (fun z ↦ v (scaledTransl (densityMeasure w) x z) * Complex.exp (-H z)) =
      seqNorm φ p Λ v
theorem isSamplingWith_transl_iff {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x : ℂ) {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (p : ℝ≥0∞) (Λ : Set ℂ) (C : ℝ≥0) :
    IsSamplingWith (fun z ↦ φ (scaledTransl (densityMeasure w) x z) - (H z).re)
        (densityMeasure (translDensity w x)) p (translSet (densityMeasure w) x Λ) C ↔
      IsSamplingWith φ (densityMeasure w) p Λ C                           -- Lemma 23(b)
theorem isInterpolatingWith_transl_iff {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x : ℂ) {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (p : ℝ≥0∞) (Λ : Set ℂ) (M : ℝ≥0) :
    IsInterpolatingWith (fun z ↦ φ (scaledTransl (densityMeasure w) x z) - (H z).re)
        (densityMeasure (translDensity w x)) p (translSet (densityMeasure w) x Λ) M ↔
      IsInterpolatingWith φ (densityMeasure w) p Λ M                      -- Lemma 23(b)
```
**M07 (Local, agent "analytic")** — uniform in `Cd`; `p ∈ [1, ∞]` unless stated (for `p = ∞`, `eLpNorm ∞` w.r.t. `σ`):
```lean
theorem lemma19a_local (Cd : ℝ≥0) (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
          C * eLpNorm ((rhoBall μ z r).indicator fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
            (sigmaMeasure μ)
theorem lemma19c_local (Cd : ℝ≥0) (p : ℝ≥0∞) (hp : 1 ≤ p) (r s : ℝ) (hr : 0 < r)
    (hrs : r < s) :
    ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z s) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
          C * eLpNorm ((rhoBall μ z s \ rhoBall μ z r).indicator
            fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p (sigmaMeasure μ)
theorem lemma20_local (Cd : ℝ≥0) (p : ℝ≥0∞) (hp : 1 ≤ p) (s : ℝ) (hs : 0 < s) :
    ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ (g : ℂ → ℂ) (z : ℂ), Differentiable ℂ g → g z = 0 →
        ENNReal.ofReal (‖deriv g z‖ * massRadius μ z * Real.exp (-φ z)) ≤
          C * eLpNorm ((rhoBall μ z s).indicator fun ζ ↦ g ζ * (Real.exp (-φ ζ) : ℂ)) p
            (sigmaMeasure μ)
theorem oscillation_local (Cd : ℝ≥0) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ (f : ℂ → ℂ), Differentiable ℂ f → ∀ z ζ : ℂ,
        dist z ζ ≤ massRadius μ z / 2 →
          ENNReal.ofReal |‖f z‖ * Real.exp (-φ z) - ‖f ζ‖ * Real.exp (-φ ζ)| ≤
            ENNReal.ofReal (C * (dist z ζ / massRadius μ z) ^ α) *
              eLpNorm ((rhoBall μ z 1).indicator fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
                (sigmaMeasure μ)
theorem bessel_local (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ → ∀ (f : ℂ → ℂ) (U : Set ℂ), IsOpen U →
        DifferentiableOn ℂ f U →
          seqNorm φ p {a ∈ Λ | rhoBall μ a (δ / 2) ⊆ U} f ≤
            C * eLpNorm (U.indicator fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p (sigmaMeasure μ)
theorem exists_subseq_tendsto_fock {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → ℂ → ℂ} (hf : ∀ n, MemFock φ μ p (f n)) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hfC : ∀ n, fockNorm φ μ p (f n) ≤ C) :
    ∃ (ns : ℕ → ℕ) (g : ℂ → ℂ), StrictMono ns ∧ MemFock φ μ p g ∧
      TendstoLocallyUniformly (fun k ↦ f (ns k)) g atTop ∧
      fockNorm φ μ p g ≤ liminf (fun k ↦ fockNorm φ μ p (f (ns k))) atTop
theorem fockNorm_add_le {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : ℂ → ℂ}
    (hf : MemFock φ μ p f) (hg : MemFock φ μ p g) :
    fockNorm φ μ p (f + g) ≤ fockNorm φ μ p f + fockNorm φ μ p g
theorem fockNorm_const_mul {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} (c : ℂ) (f : ℂ → ℂ) :
    fockNorm φ μ p (fun z ↦ c * f z) = ‖c‖₊ * fockNorm φ μ p f
theorem MemFock.of_norm_le {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞}
    (hφ : IsDoublingWeight φ μ) {f g : ℂ → ℂ} (hf : MemFock φ μ p f) (hg : Differentiable ℂ g)
    {R C : ℝ} (hle : ∀ z, R ≤ ‖z‖ → ‖g z‖ ≤ C * ‖f z‖) : MemFock φ μ p g
```
plus the routine `seqNorm` facts of §3 (monotone in the set, subadditive under unions, single term bound, zero iff zero
on `Λ`, `seqNorm_const_mul`) and `fockNorm φ μ ∞ f = eLpNorm (f e^{−φ}) ∞ (sigmaMeasure μ)` for continuous `f`.

**M09 (Peak functions, agent "analytic")** — Theorem 18, uniform, with the lower bound (README §2.9):
```lean
theorem theorem18_strong (Cd : ℝ≥0) (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ η : ℂ, ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P η = 1 ∧
        (∀ z, ‖P z‖ ≤ C * Real.exp (ε * (φ z - φ η)) / (1 + (dist z η / massRadius μ η) ^ m)) ∧
        ∀ z ∈ rhoBall μ η r, C⁻¹ * Real.exp (ε * (φ z - φ η)) ≤ ‖P z‖
```
(only `ε = 1` is used here.)

**M10 (Theorem C, agent "analytic")** — the `σ`-version, uniform (S-6):
```lean
theorem theoremC_sigma_uniform (Cd : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
      (∃ p : ℝ≥0∞, 1 ≤ p ∧ eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p
        (sigmaMeasure μ) < ∞) →
      ∃ u : ℂ → ℂ, IsWeakDbarSol univ u f ∧ ∀ p : ℝ≥0∞, 1 ≤ p →
        eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℝ)) p (sigmaMeasure μ) ≤
          C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p (sigmaMeasure μ)
```
Justification: in the Schur-test proof the kernel bounds `|u(z)e^{−φ(z)}| ≲ ∫ k(z,ζ)|f(ζ)|e^{−φ(ζ)}ρ(ζ) dm(ζ)` hold
with `k(z,ζ) = 1/(ρ(z)|z−ζ|)` near the diagonal and `d_φ^{−M}(z,λ)/ρ(λ)²` far from it; the Schur test with the
measure `σ` (`dm = ρ² dσ`) needs `sup_z ∫ k(z,ζ)ρ(ζ)² dσ(ζ) < ∞` and `sup_ζ ∫ k(z,ζ) ρ(ζ)² dσ(z) < ∞`, both true since
`ρ(z) ≃ ρ(ζ)` on the near part and polynomially comparable on the far part (`M` large). Alternatively apply Theorem C
to the weight of Lemma 16 (§2.3), uniformly in `Cd`.

**M01 (available or to add):** sequential Montel (available); the product rule for a weak solution with a smooth
cut-off (to add, from `OC.dbar_mul`, `OC.dbar_eq_zero_of_differentiableAt` and integration by parts):
```lean
theorem isWeakDbarSol_mul_smooth {f : ℂ → ℂ} (hf : Differentiable ℂ f) {X : ℂ → ℝ}
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) :
    IsWeakDbarSol univ (fun z ↦ f z * X z) (fun z ↦ f z * dbar (fun ζ ↦ (X ζ : ℂ)) z)
```

## 8. Implementation notes
- File split: `SampInt.lean` — §4.1–4.14 (it imports `WeakLimits.lean`); `NoSampInt.lean` — §4.15–4.26. Theorem 31
  (§4.16–4.18) does not use weak limits; if import order matters (M19 for general weights), §4.16–4.18 could move to a
  file importing only M07/M09, but `SampInt.lean` is needed anyway for Lemma 27.
- The order of proofs in `SampInt.lean`: interpolation constant → 27(a) → 27(c) count → 27(c) → 27(b) → 27(d) → cut-off
  → §4.10 → §4.11 → §4.12 → 28 → §4.14.
- §4.10 is the longest proof: introduce the parameters `η₁, η₂, θ, η₃, R₁` as `obtain`s in this order, and collect the
  "eventually" facts with `Filter.Eventually.and` before choosing `G`.
- `dslope` gives the divided differences `f(z)/(z − b)` as entire functions without case analysis; for higher-order
  zeros (§4.19, §4.20) use `AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff` and glue with `Function.update`.
- In §4.17 avoid integrals of `|z − b|^{−2}` if convenient: replace `L(M)` by the area-weighted count
  `∑_k vol(E_{t_k})/t_k²`, comparing each `E_{t_k}` with the discs `D^r(a)` that meet it.
