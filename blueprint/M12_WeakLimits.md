# M12 — Weak limits (§3.5)

**Lean file:** `MarcoMassanedaOrtega/WeakLimits.lean` (imports `Translations` (M11), `Corona` (M04), `Local` (M07),
`Foundations/NormalFamily` (M01)). Translates are M11's objects; `IsSamplingWith`/`IsInterpolatingWith` are in
`Basic.lean`.

**Paper:** §3.5, pp. 888–890: Definition 6, Definition 7, Lemma 24, Corollary 25, the set `W(Λ, φ)`, Lemma 26.

**Statements covered:** `TendstoCompactwise` (Def. 6), `definition6_iff`, `IsWeakLimitSet` (Def. 7), `TendstoWeak`,
`IsWeakLimit` (`W(Λ, φ)`), `exists_subseq_tendsto_of_isRegularWeight` (Lemma 24, general form), `lemma24`,
`corollary25`, `lemma26_upperDensity_le`, `lemma26_lowerDensity_le`, `lemma26a`, `lemma26b`; auxiliary:
`TendstoCompactwise.{comp, union, exists_tendsto, eventually_tsum_le}`, `exists_subseq_tendstoCompactwise`,
`TendstoWeak.comp`, `tendstoLocallyUniformly_massRadius`, `isRegularWeight_of_tendsto`,
`isRhoSeparatedWith_of_tendstoWeak`, `IsWeakLimit.{isRegularWeight, isRhoSeparatedWith, add_re, isWeakLimitSet}`,
`exists_subseq_tendsto_of_norm_mul_exp_le`, `exists_subseq_tendsto_of_fockNorm_le`; consumer-side wrappers of M11
(§4.15): `massRadius_translDensity`, `massRadius_translDensity_zero`, `IsRegularWeight.transl`,
`isRhoSeparatedWith_transl_iff`, `densityQuot_transl`, `fockNorm_transl`, `memFock_transl_iff`, `seqNorm_transl`,
`isSamplingWith_transl_iff`, `isInterpolatingWith_transl_iff`.

**Depends on** (§7 lists the exact uses).
- M00 (`Defs.lean`, `Basic.lean`): `IsRegularWeight` (all its fields), `IsDoublingMeasure` (field
  `measure_ball_lt_top`, §4.6), `densityMeasure`, `massRadius`, `rhoBall`, `densityQuot`, `upperDensity`,
  `lowerDensity`, `criticalDensity`, `MemFock`, `fockNorm`, `seqNorm`, `IsSubharmonicWeight`, `IsSamplingWith`,
  `IsInterpolatingWith`.
- M01 (`Foundations/NormalFamily.lean`): `exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall` (Montel),
  `exists_subseq_tendstoLocallyUniformly_of_lipschitz_closedBall` (Arzelà–Ascoli for maps `ℂ → ℝ`); bridge
  `isSubharmonicWeight_iff_oc` (`Bridge.lean`).
- M02 (`Doubling/Basic.lean`): `IsDoublingWeight.isDoublingMeasure`, `IsDoublingMeasure.{massRadius_pos,
  measure_ball_massRadius, measure_ball_lt_one_iff, strictMonoOn_measure_ball, continuous_measure_ball,
  tendsto_measure_ball_atTop, lipschitzWith_massRadius}`, `massRadius_comparison`.
- M03 (`Integrals.lean`): `IsRhoSeparatedWith`, `isRhoSeparated_iff`.
- M04 (`Corona.lean`): `lemma11` (limit form, with `ε(r) = 1`).
- M07 (`Local.lean`): `exists_subseq_tendsto_fock` (normal families with varying weights, Fatou).
- M11 (`Translations.lean`): `tau`, `pullback`, `pullbackDensity`, `transOp`, `pullback_densityMeasure`,
  `massRadius_pullback`, `massRadius_pullback_self_zero`, `IsRegularWeight.comp_tau`,
  `IsRegularWeight.of_isSubharmonicWeight`, `exists_density_growth`, `potK`, `continuous_potK`,
  `isSubharmonicWeight_potK`, `tendstoLocallyUniformly_potK`, `exists_differentiable_re_eq`, `lemma22b`,
  `lemma22b_memFock`, `seqNorm_transOp`, `lemma23a_with`, `lemma23b_sampling_with`, `lemma23b_interpolating_with`,
  `densityQuot_pullback`.
- OC (vendored): `OC.IsSubharmonicWeight.harmonicOnNhd_sub`, `OC.IsSubharmonicWeight.add_harmonic` (through
  `isSubharmonicWeight_iff_oc`).
- Mathlib (checked with `grep` in `.lake/packages/mathlib/Mathlib`): `Metric.hausdorffDist_le_of_infDist`,
  `Metric.exists_dist_lt_of_hausdorffDist_lt`, `Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded`,
  `frontier_closedBall`, `nonempty_frontier_iff`, `exists_mem_frontier_infDist_compl_eq_dist`,
  `finite_approx_of_totallyBounded`, `StrictMono.tendsto_atTop`,
  `tendstoLocallyUniformlyOn_iff_forall_isCompact` (with `isOpen_univ`),
  `tendstoLocallyUniformly_iff_forall_isCompact`, `tendstoLocallyUniformlyOn_univ`,
  `TendstoLocallyUniformlyOn.tendsto_at`, `EquicontinuousOn.tendsto_uniformOnFun_iff_pi`,
  `IsCompact.exists_bound_of_continuousOn'`, `lintegral_withDensity_eq_lintegral_mul`,
  `ENNReal.limsup_const_mul_of_ne_top`, `ENNReal.liminf_const_mul_of_ne_top`, `Filter.map_add_atTop_eq`,
  `Filter.map_sub_atTop_eq`, `Filter.liminf_le_of_frequently_le'`, `Differentiable.analyticAt`,
  `AnalyticAt.harmonicAt_re`, `HarmonicAt.neg`.

**Used by:** M13 (`SampInt.lean`, `NoSampInt.lean`: Proposition 28, Lemma 29, Corollary 30, Lemma 33; `TendstoWeak`,
`IsWeakLimit`, Lemma 24, Corollary 25, the toolbox of §4.2–4.8 and §4.14, and the translation wrappers), M14
(`IsWeakLimit`, `IsWeakLimit.isRegularWeight`, in Theorem 36(a),(b)), M15 (`IsWeakLimit`, `IsWeakLimit.isRegularWeight`,
`lemma26b`); M18 only through M13's `lemma33_uniform`.

---

## 1. The paper

**Definition 6** (p. 888). *A sequence of closed sets `Q_j` converges strongly to `Q`, denoted `Q_j → Q`, if
`[Q, Q_j] → 0`; here `[Q, R]` denotes the Fréchet distance between `Q` and `R`. We say that `Q_j` converges
compactwise to `Q`, denoted `Q_j ⇀ Q`, if for every compact set `K` we have `(Q_j ∩ K) ∪ ∂K → (Q ∩ K) ∪ ∂K`.*

**Definition 7** (p. 888). *A set `Λ*` is a weak limit of `Λ` if there exists a sequence `{x_n}` in `ℂ` such that
`Λ_{x_n} ⇀ Λ*`.*

**Lemma 24** (p. 888). *Let `{x_n}` be a sequence in `ℂ`. There exist a subharmonic function `φ*` and a subsequence
`{x_{n_k}}` such that `{φ_{x_{n_k}}}` and `{Δφ_{x_{n_k}}}` converge uniformly on compact sets to `φ*` and `Δφ*`,
respectively. Furthermore, `Δφ*` is a doubling measure and `C_{Δφ*} ≤ C_{Δφ}`.*

**Corollary 25** (p. 890). *Given a subharmonic function `φ` with doubling Laplacian, `Λ` a `ρ`-separated
subsequence and `{z_n}` a sequence of complex numbers, there exist a subharmonic function `φ*`, a `ρ_{φ*}`-separated
sequence `Λ*` and a subsequence `{x_n}` of `{z_n}` such that `Λ_{x_n} ⇀ Λ*`, and `φ_{x_n} → φ*` and
`Δφ_{x_n} → Δφ*` uniformly on compact sets.*
*We will write `(Λ_{x_n}, φ_{x_n}) → (Λ*, φ*)`. The set of all such weak limits will be denoted by `W(Λ, φ)`.*

**Lemma 26** (p. 890). *Let `Λ` be a `ρ`-separated sequence, `{x_n} ⊂ ℂ`, and assume that
`(Λ_{x_n}, φ_{x_n}) → (Λ*, φ*)`. Then (a) `D⁺_{Δφ}(Λ) < 1/2π` implies `D⁺_{Δφ*}(Λ*) < 1/2π`;
(b) `D⁻_{Δφ}(Λ) > 1/2π` implies `D⁻_{Δφ*}(Λ*) > 1/2π`.*

### Problems found ([NOTEBOOK])

- **[NOTEBOOK] W-1 (T), p. 888, Def. 6.** "Fréchet distance" should be the *Hausdorff* distance (the Fréchet distance
  is a distance between curves). With the Hausdorff distance, Definition 6 is equivalent to the pointwise form (W1)+(W2)
  used here (`definition6_iff`, proved in §4.1); in particular it does not distinguish `Q` from its closure.
- **[NOTEBOOK] W-2 (T), p. 886 (= SOURCE_DIFFERENCES B7).** The kernel `κ` uses "the Taylor polynomial of degree `q`
  of `log(1 + x)`" in `log|1 − z/ζ| − Re P_q(z/ζ)`. The subtraction cancels only with the Taylor polynomial of
  `log(1 − x)`, `P_q(x) = −∑_{k ≤ q} x^k/k` (already the linear terms give `−2 Re(z/ζ)` as printed). The corrected
  kernel is M11's `kappa` (M11 §1.1).
- **[NOTEBOOK] W-3 (T), p. 889 (= B8).** `|κ(z, ζ)| ≲ (R/|ζ|)^q` and the bound for `I₁` need the exponent `q + 1`
  (Taylor remainder of order `q`); with `q` the integral `I₁` converges only if `q > 2η + 2`, while `q > 2η + 1` is
  assumed. With `q + 1` the assumption is exactly right (M11 `abs_kappa_le`, condition `a + 1 < q`).
- **[NOTEBOOK] W-4 (T/G), p. 889 (= B38).** In `I₂` the integral `∫_{D(0,t)} |log|z−ζ/ζ|| dm(ζ) ≤ C(t)` is garbled:
  it should be `∫_{D(0,1)} |log|(z − ζ)/ζ|| dm(ζ) ≤ C(R)` for `z ∈ D(0, R)`. Moreover the term
  `log|1 − z/ζ|` on `1 ≤ |ζ| ≤ t` is missing from the bound of `I₂` (it is bounded by
  `|log|z − ζ|| + log t`, integrable uniformly in `z ∈ D(0,R)`); harmless. (M11 `tendstoLocallyUniformly_potK`.)
- **[NOTEBOOK] W-5 (G/S), pp. 889–890, end of the proof of Lemma 24.** The last paragraph ("the sequence of distance
  functions `d_{φ_{x_n}}` has a subsequence converging to `d_{φ*}` … by Lemma 4 they are equicontinuous …") is not
  needed and its references are wrong: the locally uniform convergence `ρ_{x_n} → ρ*` already follows from the
  convergence of the densities (the paper says so two paragraphs earlier), with no further extraction; equicontinuity
  of `ρ_{x_n}` is the 1-Lipschitz property (6), not Lemma 4. Here: `tendstoLocallyUniformly_massRadius`.
- **[NOTEBOOK] W-6 (D), p. 888, Lemma 24.** "`Δφ_{x_n} → Δφ*` uniformly on compact sets" is about the *densities*
  of the Laplacians (smooth after Theorem 14). We state it for densities of regular weights (README §2.7), and for an
  arbitrary sequence of regular weights with fixed constants (needed for `(1+ε_n)φ_{z_n}`, Lemma 29 and Theorem
  36(b)), normalised by `ρ_n(0) ∈ [a, b]`. The limit is regular with the **same** constants `Cd, K` (stronger than
  `C_{Δφ*} ≤ C_{Δφ}`).
- **[NOTEBOOK] W-7 (T), p. 890, Cor. 25.** "`Λ` a `ρ`-separated subsequence" should read "sequence".
- **[NOTEBOOK] W-8 (D), p. 890, `W(Λ, φ)`.** The paper's limits are along the canonical translates
  `φ_x = K[Δ(φ∘τ_x)] − K[Δ(φ∘τ_x)](0)`. We allow every translate `φ∘τ_x − Re H` (`H` entire); see §3.2 for why this is
  equivalent.
- **[NOTEBOOK] W-9 (S), p. 890, Lemma 26.** The proof gives the quantitative statements
  `D⁺_{Δφ*}(Λ*) ≤ D⁺_{Δφ}(Λ)` and `D⁻_{Δφ*}(Λ*) ≥ D⁻_{Δφ}(Λ)`, from which (a) and (b) follow at once. A fixed
  `ε(r) = 1` suffices in Lemma 11.

## 2. Overview

A weak limit is a triple `(φ*, w*, Λ*)`: a weight, the density of its Laplacian (`Δφ* = w* dm`), and a set. It is
obtained from the translates of a regular weight `(φ, w)` and a set `Λ` along a sequence `x_n`:
- the sets `Λ_{x_n} = τ_{x_n}⁻¹(Λ)` converge compactwise to `Λ*`;
- the weights `φ ∘ τ_{x_n} − Re H_n` converge locally uniformly to `φ*`;
- the densities `w_{x_n} = ρ(x_n)² w ∘ τ_{x_n}` converge locally uniformly to `w*`.
Lemma 24 is the compactness of the weights, `exists_subseq_tendstoCompactwise` the compactness of the sets, Corollary 25
puts them together. §4 (M13) uses this module through: the regularity and separation of limits, the convergence of
`ρ`, sums over compacts, normal families for varying weights, and the translation wrappers.

## 3. Design decisions

### 3.1 Definition 6 in pointwise form
`TendstoCompactwise Λs l Λ'` (for any index type and filter `l`):
- **(W1)** `∀ z ∈ Λ', ∀ ε > 0, ∀ᶠ i in l, ∃ a ∈ Λs i, dist a z < ε`;
- **(W2)** `∀ R ε, 0 < ε → ∀ᶠ i in l, ∀ a ∈ Λs i, ‖a‖ ≤ R → ∃ z ∈ Λ', dist a z < ε`.

This is Kuratowski convergence on compacts. It is the form every proof uses; `definition6_iff` proves it equivalent to
the printed definition (with the Hausdorff distance `Metric.hausdorffDist`). The limit is not required to be closed (the
printed definition does not see closures either); limits of uniformly separated sets are separated, hence closed.

What §4 needs, and where it is:
- sums `∑_{λ ∈ Λ_n ∩ K} |f_n(λ)|^p e^{-pφ_n(λ)}` against `∑_{λ ∈ Λ* ∩ K'} …`: `TendstoCompactwise.eventually_tsum_le`
  (upper semicontinuity, with an enlarged compact `K'`, which avoids boundary effects); the converse direction is only
  needed for finitely many points and is done with partners (`exists_tendsto`, (W1));
- counting functions: the two counting inequalities in the proof of Lemma 26 (§4.13);
- separation of the limit: `isRhoSeparatedWith_of_tendstoWeak`.

### 3.2 Translates are M11's objects; the set `W(Λ, φ)`
For a regular weight `(φ, w)` with `μ = densityMeasure w` and `ρ = massRadius μ`, M11 provides, for every scale
`s > 0`, `tau x s z = x + s z`, `pullback μ x s` (the Laplacian of `φ ∘ tau x s`), `pullbackDensity w x s z =
s² w(tau x s z)` and `transOp x s H f = (f ∘ tau x s) e^{−H}`. With the **standard scale `s = ρ(x)`** the paper's
objects are:

| paper | Lean (M11 objects) |
|---|---|
| `τ_x(z) = x + ρ(x) z` | `tau x (massRadius (densityMeasure w) x) z` |
| `Λ_x = τ_x⁻¹(Λ)` | `tau x (massRadius (densityMeasure w) x) ⁻¹' Λ` |
| `w_x = ρ(x)² w ∘ τ_x` (density of `Δ(φ∘τ_x)`) | `pullbackDensity w x (massRadius (densityMeasure w) x)` |
| a translate of `φ` by `x` | `fun z ↦ φ (tau x (massRadius (densityMeasure w) x) z) - (H z).re`, `H` entire |
| `T_x f = (f ∘ τ_x) e^{−H}` | `transOp x (massRadius (densityMeasure w) x) H f` |

M11 states Lemmas 22–23 for the measure `pullback μ x s`; the statements of this module
use `densityMeasure (pullbackDensity w x (ρ x))`, which is the same measure by `pullback_densityMeasure` (needs
`0 < ρ(x)`, from regularity). The consumer-side wrappers of §4.15 make this rewrite once.

Its Laplacian is `w_x dm` for every `H`, and `T` is an isometry `F^p_φ → F^p_{φ∘τ_x − Re H}` for every `H`
(M11 `lemma22b`, any `H` with `Re H = φ∘τ − ψ`; the proof does not depend on the choice of `H`, because
`|e^{−H}| e^{Re H} = 1`). The paper's canonical translate `φ_x = K[w_x] − K[w_x](0)` is M11's `stdTranslatedWeight`,
the case `H = H_x`; §4 never needs this normalisation.

**`W(Λ, φ)`.** `IsWeakLimit φ w Λ φ' w' Λ'` (argument order: the given weight, its density, the given set; then the
limit weight, its density, the limit set — the order used by M14, M15) holds iff for some `x : ℕ → ℂ` and entire
`H : ℕ → ℂ → ℂ`, `TendstoWeak (Λ_{x_n}) (φ ∘ τ_{x_n} − Re H_n) (w_{x_n}) atTop Λ' φ' w'`.

*Equivalence with the paper.* If `φ_{x_n} → φ*` (canonical), take `H_n = H_{x_n}`: the paper's `W` is contained in
ours. Conversely, if `φ∘τ_{x_n} − Re H_n → φ'` and `w_{x_n} → w'`, then the densities `w_{x_n}` have the uniform growth
bound of M11 `exists_density_growth` (`ρ_{w_{x_n}}(0) = 1`), so by M11 `tendstoLocallyUniformly_potK` the canonical
`φ_{x_n}` converge locally uniformly along the same sequence, to some `φ₀` with `Δφ₀ = w'`. Then
`φ' − φ₀ = lim Re(H_{x_n} − H_n)` is a locally uniform limit of harmonic functions, hence harmonic, `= Re G` with `G`
entire (this argument is only needed for the faithfulness claim and is not formalised). So our `W` is the paper's `W`
closed under `φ* ↦ φ* + Re G`. Everything stated about `W` is invariant under this change: `f ↦ f e^{G}` is an isometry
`F^p_{φ*} → F^p_{φ* + Re G}` and of the `ℓ^p` spaces, so sampling, interpolation and uniqueness are unchanged, and the
Laplacian (hence the densities) is unchanged (`IsWeakLimit.add_re` records that our `W` is closed under the change). The
theorems are therefore equivalent to the printed ones.

**How translations of `(1+ε)φ` are handled** (Lemma 29, Theorem 36(b), M14). Translate with `τ_x = τ^φ_x` (the scale of
`φ`, *not* of `(1+ε)φ`) and use `T f = (f ∘ τ_x) e^{−(1+ε)H}` (M11 `transOp x (ρ x) ((1+ε)H)`). Then
`|T f(z)| e^{−(1+ε)(φ(τ_x z) − Re H(z))} = |f(τ_x z)| e^{−(1+ε)φ(τ_x z)}`, so `T` is an isometry of `F^∞_{(1+ε)φ}` onto
`F^∞_{(1+ε)(φ∘τ_x − Re H)}` and of `ℓ^∞_{(1+ε)φ}(Λ)` onto `ℓ^∞_{(1+ε)(φ∘τ_x − Re H)}(Λ_x)`. For `p = ∞` the measure
plays no role, so no rescaling is needed; only `p = ∞` occurs in Lemma 29 and Theorem 36(b). If `(φ∘τ_{x_n} − Re H_n,
w_{x_n}) → (φ', w')` and `ε_n → 0`, then `(1+ε_n)(φ∘τ_{x_n} − Re H_n) → φ'` locally uniformly, and the limit
`(φ', w', Λ')` is in `W(Λ, φ)` with the same `x_n, H_n`. (The paper translates by `τ^{(1+ε_n)φ}` and writes
`(ψ_n)_{z_n} = (1+ε_n)φ_{z_n}`, which is false; see M13, [NOTEBOOK] S-15.)

### 3.3 Sequences and subsequences
The paper's statements are sequential, and so are ours: `W` uses `atTop` on `ℕ`, Lemma 24 and Corollary 25 produce a
`StrictMono` reindexing. Further extractions (normal families for functions) compose: `TendstoWeak.comp` with
`StrictMono.tendsto_atTop`. Lemmas whose proofs only take "eventually" statements are stated for an arbitrary filter
(`[l.NeBot]` where a limit point is needed).

### 3.4 Weights in this module are regular
All limits are taken for regular weights (`IsRegularWeight φ w Cd K`, M00 §3.2): the densities `w_n` are locally
equi-Lipschitz (Arzelà–Ascoli), and the class is closed under the limits (`isRegularWeight_of_tendsto`). The
normalisation `ρ_n(0) ∈ [a, b]` (`a > 0`) is needed: if `ρ_n(0) → ∞` the densities tend to `0` (the limit is not a
doubling weight); if `ρ_n(0) → 0` they blow up at `0`. Translates have `ρ_{w_x}(0) = 1`
(`massRadius_translDensity_zero`).

### 3.5 No duplication of upstream machinery
- The potentials of Lemma 24 are M11's `potK q w` (kernel `kappa q`, corrected as in W-2, W-3), with the uniform
  growth bound `exists_density_growth` and the continuity `tendstoLocallyUniformly_potK`.
- Normal families: `exists_subseq_tendsto_of_fockNorm_le` is M07's `exists_subseq_tendsto_fock` specialised to regular
  weights (the convergence of `ρ` it needs is `tendstoLocallyUniformly_massRadius`), and
  `exists_subseq_tendsto_of_norm_mul_exp_le` is M01's Montel theorem
  `exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall` plus a local bound. Both are kept as statements because
  M13 uses them in this form (§4.14).
- Lemma 26 uses M04's `lemma11` (limit form) with `ε(r) = 1`; no quantitative Lemma 11 (M04's `lemma11_quant`) is
  needed.

## 4. Detailed proofs

Notation. For a regular weight `(φ_n, w_n)`: `μ_n = densityMeasure w_n`, `ρ_n = massRadius μ_n`, `σ_n = sigmaMeasure μ_n`;
same with `'` for the limit. Constants from M02 for the doubling constant `Cd`: `(A_c, δ_c, η_c)` of
`massRadius_comparison Cd`:
`ρ(ζ) ≤ A_c ρ(z) (1 + |z−ζ|/ρ(z))^{1−δ_c}` and `ρ(z) ≤ A_c ρ(ζ) (1 + |z−ζ|/ρ(z))^{η_c}`.
For a regular weight, `IsDoublingMeasure μ Cd` is `hφ.doublingWeight.isDoublingMeasure hφ.doublingWith`
(`IsDoublingWeight.isDoublingMeasure`), and `0 < ρ(x)` is `IsDoublingMeasure.massRadius_pos`.

**Uniform lower bound for `ρ` (used repeatedly).** If `μ` is doubling with constant `Cd` and `ρ(0) ≥ a > 0`, then for
all `z`
`ρ(z) ≥ c_a(|z|) := a / (A_c (1 + |z|/a)^{η_c})`.
*Proof.* Second inequality with `(z, ζ) := (0, z)`: `ρ(0) ≤ A_c ρ(z)(1 + |z|/ρ(0))^{η_c}`, so
`ρ(z) ≥ ρ(0)/(A_c(1 + |z|/ρ(0))^{η_c})`; the right side is increasing in `ρ(0)`, so `≥` its value at `a`. ∎
For upper bounds we only need the cruder `ρ(z) ≤ ρ(0) + |z| ≤ b + |z|` (1-Lipschitz, (6), `lipschitzWith_massRadius`).

**Euclidean separation on discs.** If moreover `Λ` is `ρ`-separated with constant `δ > 0`, then for `a ≠ a'` in
`Λ ∩ closedBall 0 R`: `|a − a'| ≥ δ max(ρ(a), ρ(a')) ≥ s_R := δ c_a(R)`. In particular `Λ ∩ closedBall 0 R` is
finite (at most `(2R/s_R + 1)²` points by a packing argument: the discs `D(a, s_R/2)` are disjoint and lie in
`D(0, R + s_R)`).

### 4.1 `definition6_iff`
Write `A_i(K) = (Λs i ∩ K) ∪ frontier K`, `B(K) = (Λ' ∩ K) ∪ frontier K`. For `K = ∅` both are empty and
`hausdorffDist ∅ ∅ = 0`. For `K` compact nonempty, `frontier K ≠ ∅` (`nonempty_frontier_iff`, `K ≠ univ` since `ℂ` is
not compact), and `frontier K ⊆ K` (`K` closed), so `A_i(K)`, `B(K)` are nonempty and bounded and
`hausdorffEDist A_i B ≠ ∞` (`Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded`).

*Segment fact.* If `y ∈ K` and `y' ∉ K` then `infDist y (frontier K) ≤ dist y y'`: by
`exists_mem_frontier_infDist_compl_eq_dist` there is `u ∈ frontier K` with `dist y u = infDist y Kᶜ ≤ dist y y'`.

(⇒) Fix `K` compact nonempty and `ε > 0`. We show `∀ᶠ i, hausdorffDist A_i B ≤ ε`, which gives the limit `0` since
`hausdorffDist ≥ 0`. By `hausdorffDist_le_of_infDist` it suffices that eventually
(i) `∀ y ∈ A_i, infDist y B ≤ ε` and (ii) `∀ y ∈ B, infDist y A_i ≤ ε`.
- (i) Points of `frontier K` are in `B`. Let `R := sup_{K} ‖·‖`. By (W2) with `R, ε`, eventually every `a ∈ Λs i ∩ K`
  has `z ∈ Λ'` with `dist a z < ε`. If `z ∈ K` then `z ∈ B`; otherwise the segment fact gives a point of
  `frontier K ⊆ B` within `dist a z < ε` of `a`.
- (ii) Points of `frontier K` are in `A_i`. The set `Λ' ∩ K` is totally bounded: `finite_approx_of_totallyBounded`
  gives `z_1, …, z_N ∈ Λ' ∩ K` with `Λ' ∩ K ⊆ ⋃ ball z_j (ε/2)`. By (W1), for each `j` eventually there is `a_j ∈ Λs i`
  with `dist a_j z_j < ε/2`; finitely many `j`, so eventually all at once. For `y ∈ Λ' ∩ K` pick `j` with
  `dist y z_j < ε/2`; then `dist y a_j < ε`. If `a_j ∈ K` then `a_j ∈ A_i`; otherwise the segment fact (with
  `y ∈ K`, `a_j ∉ K`) gives a point of `frontier K ⊆ A_i` within `ε` of `y`.

(⇐) (W1): let `z ∈ Λ'`, `ε > 0`, `K := closedBall z (ε/2)`, `frontier K = sphere z (ε/2)` (`frontier_closedBall`).
Eventually `hausdorffDist A_i B < ε/4`. Since `z ∈ B`, `exists_dist_lt_of_hausdorffDist_lt` gives `y ∈ A_i` with
`dist z y < ε/4`; `y ∉ sphere z (ε/2)`, so `y ∈ Λs i` and `dist y z < ε`.
(W2): let `R, ε` (wlog `ε < 1`; if `R < 0` there is nothing to prove). `K := closedBall 0 (R+1)`,
`frontier K = sphere 0 (R+1)`. Eventually `hausdorffDist A_i B < ε`. For `a ∈ Λs i` with `‖a‖ ≤ R`, `a ∈ A_i`, so
there is `y ∈ B` with `dist a y < ε < 1`; `y ∉ sphere 0 (R+1)` (that sphere is at distance `≥ 1` from `a`), so
`y ∈ Λ'`. ∎

### 4.2 `TendstoCompactwise.comp`, `.union`, `TendstoWeak.comp`
Immediate: `Tendsto k l' l` pulls "eventually" statements back (`Tendsto.eventually`); for `TendstoWeak` the two
locally uniform convergences are pulled back the same way (unfold `TendstoLocallyUniformly`: for each entourage and
point, the "eventually in `i`" statement is composed with `hk`; Mathlib's `TendstoLocallyUniformly.comp` composes in
the space variable and is not the right lemma). For the union, (W1) for `z ∈ Λ' ∪ Λ''` from the corresponding part;
(W2) is the conjunction (`Filter.Eventually.and`) of (W2) for both families.

### 4.3 `exists_subseq_tendstoCompactwise` (compactness for sets)
Let `d_n(z) := (min 1 (infEDist z (Λs n))).toReal ∈ [0, 1]` (`= 1` if `Λs n = ∅`). Each `d_n` is 1-Lipschitz
(`infEDist` is 1-Lipschitz in `z`, and `min 1 ·`, `toReal` on `[0,1]` preserve this). By
`exists_subseq_tendstoLocallyUniformly_of_lipschitz_closedBall` (M01; bounds `B = 1`, `L = 1`) there are `ns` strictly
monotone and a continuous `d` with `d_{ns k} → d` locally uniformly. Put `Λ' := d⁻¹' {0}`, closed.
- (W1): `z ∈ Λ'`, `ε ∈ (0, 1)`: `d_{ns k}(z) → d(z) = 0`, so eventually `d_{ns k}(z) < ε`, i.e.
  `infEDist z (Λs (ns k)) < ε`, which gives `a ∈ Λs (ns k)` with `dist a z < ε`.
- (W2): suppose (W2) fails for some `R, ε` (wlog `ε < 1`): frequently in `k` there is `a_k ∈ Λs (ns k)` with
  `‖a_k‖ ≤ R` and `dist a_k z ≥ ε` for all `z ∈ Λ'`. Along a further subsequence (frequently ⇒ a subsequence
  `k_j`), `a_{k_j} → a` (compactness of `closedBall 0 R`, `IsCompact.tendsto_subseq`). Then
  `d_{ns k_j}(a) ≤ d_{ns k_j}(a_{k_j}) + |a − a_{k_j}| = |a − a_{k_j}| → 0`, while `d_{ns k_j}(a) → d(a)`; so `d(a) = 0`,
  `a ∈ Λ'`, and `dist a_{k_j} a < ε` for large `j`: contradiction. ∎

### 4.4 `TendstoCompactwise.exists_tendsto`
For each `n` with `Λs n ≠ ∅` put `δ_n := infDist z (Λs n)` and choose `a n ∈ Λs n` with
`dist (a n) z < δ_n + 1/(n+1)`; otherwise `a n := z`. By (W1), for every `ε > 0` eventually `Λs n` has a point
within `ε` of `z`, so `Λs n ≠ ∅` and `δ_n < ε`; hence eventually `a n ∈ Λs n` and `dist (a n) z < ε + 1/(n+1)`.
Thus `a n → z`. (For a general filter the statement is false: `l = pure i₀`, `Λs i₀` accumulating at `z ∉ Λs i₀`.) ∎

### 4.5 `TendstoCompactwise.eventually_tsum_le`
Let `N := #(Λ' ∩ closedBall 0 (R+1))` (finite by `hfin`). `g'` is uniformly continuous on the compact
`closedBall 0 (R+1)`: choose `θ ∈ (0, min(1, s/2))` with `|g'(y) − g'(y')| ≤ η'` for `y, y'` in the ball,
`dist y y' < θ`, where `η' := η/(2N + 2)`. Eventually (finite intersection):
1. (W2) with `R, θ`: every `a ∈ Λs i ∩ closedBall 0 R` has `π(a) ∈ Λ'` with `dist a π(a) < θ`; then
   `‖π(a)‖ ≤ R + 1`, so `π(a) ∈ Λ' ∩ closedBall 0 (R+1)`;
2. `hsep`;
3. `|g i y − g' y| ≤ η'` on `closedBall 0 (R+1)` (`hg`).

`π` is injective: `π(a) = π(a')` gives `dist a a' < 2θ < s`, both in `closedBall 0 R`, so `a = a'` by `hsep`. Hence
`Λs i ∩ closedBall 0 R` has at most `N` points, and
`ofReal (g i a) ≤ ofReal (g' π(a) + 2η') ≤ ofReal (g' π(a)) + ofReal (2η')` (`ENNReal.ofReal_add_le`, `ofReal` monotone).
Summing over the finite set and using injectivity:
`∑_a ofReal (g i a) ≤ ∑_{z ∈ Λ' ∩ closedBall 0 (R+1)} ofReal (g' z) + N · ofReal (2η') ≤ … + ofReal η`. ∎

### 4.6 `tendstoLocallyUniformly_massRadius`
*Masses of balls.* Fix `z`, `r > 0` and `θ > 0`. By `tendstoLocallyUniformlyOn_iff_forall_isCompact` (on `univ`, via
`tendstoLocallyUniformlyOn_univ`) applied to the compact `closedBall z r`, eventually `|w_i − w'| ≤ θ` there, hence
`ofReal w_i ≤ ofReal w' + ofReal θ` and conversely, and (`withDensity_apply`, `lintegral_mono`, `lintegral_add_right`
with a constant) `μ_i(D(z, r)) ≤ μ'(D(z, r)) + ofReal θ · vol(D(z, r))`,
`μ'(D(z, r)) ≤ μ_i(D(z, r)) + ofReal θ · vol(D(z, r))`. (No measurability of `w_i` is needed for these inequalities.)
Since `μ'(D(z,r)) < ∞` (`IsDoublingMeasure.measure_ball_lt_top`), `μ_i(D(z, r)) → μ'(D(z, r))` along `l`.

*Pointwise.* Let `ε ∈ (0, ρ'(z))`. By `measure_ball_lt_one_iff`, `μ'(D(z, ρ'(z) − ε)) < 1`, and by
`strictMonoOn_measure_ball` and `measure_ball_massRadius`, `μ'(D(z, ρ'(z) + ε)) > 1`. By the previous step, eventually
`μ_i(D(z, ρ'(z) − ε)) < 1 < μ_i(D(z, ρ'(z) + ε))`. The second inequality puts `ρ'(z) + ε` in the set defining
`ρ_i(z)`, so `ρ_i(z) ≤ ρ'(z) + ε`. For the first: the defining set of `ρ_i(z)` is nonempty (`μ_i` doubling, nonzero:
`tendsto_measure_ball_atTop`), and every `r` in it satisfies `μ_i(D(z, r)) ≥ 1`, hence `r > ρ'(z) − ε` by monotonicity;
so `ρ_i(z) ≥ ρ'(z) − ε`. Thus `ρ_i(z) → ρ'(z)`.

*Locally uniform.* All `ρ_i` and `ρ'` are 1-Lipschitz (`lipschitzWith_massRadius`), so the family is equicontinuous
and pointwise convergence implies uniform convergence on compacts (`EquicontinuousOn.tendsto_uniformOnFun_iff_pi`, or
directly: cover a compact by finitely many `θ/3`-balls). ∎

### 4.7 `isRegularWeight_of_tendsto`
Hypotheses: `(φ_i, w_i)` regular with `Cd, K` for all `i`; eventually `ρ_i(0) ≤ b`; `φ_i → φ'`, `w_i → w'` locally
uniformly; `l` nontrivial. Let `μ' = densityMeasure w'`.
1. *Continuity:* `w'` and `φ'` are continuous (locally uniform limits of continuous functions along a nontrivial filter,
   `TendstoLocallyUniformly.continuous`). Hence `w' ≥ 0` (pointwise limit of `w_i > 0`) and `μ'` is finite on compacts.
2. *Nonzero:* `ρ_i(0) > 0`, eventually `≤ b`, so `b > 0` and eventually `w_i(0) ≥ K⁻¹/ρ_i(0)² ≥ K⁻¹/b²`; hence
   `w'(0) ≥ K⁻¹/b² > 0`, and by continuity `μ'(D(0, r)) > 0` for small `r`. So `μ' ≠ 0`.
3. *Doubling with `Cd`:* by §4.6 (masses of balls), `μ'(D(z,2r)) = lim μ_i(D(z,2r)) ≤ Cd · lim μ_i(D(z,r)) = Cd μ'(D(z,r))`
   (limits of real numbers; `l` nontrivial, limits unique). So `IsDoublingMeasure μ' Cd` (finite on balls by 1.).
4. *Laplacian:* for a test function `χ` (smooth, compact support `L`): `∫ φ_i Δχ = ∫ χ w_i` (the field
   `laplacian_eq` of `IsSubharmonicWeight` and `∫ χ d(densityMeasure w_i) = ∫ χ w_i`, `w_i ≥ 0` continuous:
   `integral_withDensity_eq_integral_toReal_smul` or `lintegral_withDensity_eq_lintegral_mul`). Both sides converge,
   by uniform convergence on `L`: `|∫ (φ_i − φ')Δχ| ≤ sup_L|φ_i − φ'| ∫|Δχ|`, same for `χ(w_i − w')`. So
   `∫ φ' Δχ = ∫ χ w' = ∫ χ dμ'`. Hence `IsSubharmonicWeight univ φ' μ'` and, with 2. and 3., `IsDoublingWeight φ' μ'`.
5. *`ρ_i → ρ'`* locally uniformly: §4.6 (hypotheses: `IsDoublingMeasure μ_i Cd` from
   `IsDoublingWeight.isDoublingMeasure`, and 3.).
6. *Bounds:* `K⁻¹/ρ_i(z)² ≤ w_i(z) ≤ K/ρ_i(z)²`; pass to the limit with `ρ_i(z) → ρ'(z) > 0`.
7. *Lipschitz:* let `dist z ζ ≤ ρ'(z)`. If `dist z ζ < ρ'(z)`, eventually `dist z ζ ≤ ρ_i(z)`, so
   `|w_i(z) − w_i(ζ)| ≤ K dist z ζ/ρ_i(z)³`, and the limit gives the claim. If `dist z ζ = ρ'(z)`, apply this to
   `ζ_t = z + t(ζ − z)`, `t < 1`, and let `t → 1` (continuity of `w'`).
8. `1 ≤ K`: from any `i` (`l` nontrivial). ∎

### 4.8 `isRhoSeparatedWith_of_tendstoWeak`
If `δ ≤ 0` there is nothing to prove; let `δ > 0` and `z ≠ z'` in `Λ'`, `θ ∈ (0, dist z z'/2)`, `θ ≤ 1`.
By §4.6 (`hreg` gives `IsDoublingMeasure μ_i Cd`, `hreg'` gives `IsDoublingMeasure μ' Cd`), `ρ_i → ρ'` uniformly on
`L := closedBall z 1 ∪ closedBall z' 1`. Eventually (finite intersection):
(i) by (W1) there are `a, a' ∈ Λs i` with `dist a z < θ`, `dist a' z' < θ`; then `a ≠ a'`;
(ii) `sup_L |ρ_i − ρ'| ≤ θ`.
By separation, `δ max(ρ_i(a), ρ_i(a')) ≤ dist a a' ≤ dist z z' + 2θ`, and
`ρ_i(a) ≥ ρ'(a) − θ ≥ ρ'(z) − 2θ` (`ρ'` is 1-Lipschitz), likewise for `a'`. Since `l` is nontrivial such an `i`
exists, so `δ (max(ρ'(z), ρ'(z')) − 2θ) ≤ dist z z' + 2θ` for every small `θ > 0`; let `θ → 0`. ∎

### 4.9 The potentials of Lemma 24 (M11)
Everything about the kernel is in M11: for `a_g + 1 < q` and continuous `f` with `|f(ζ)| ≤ B(1 + |ζ|)^{a_g}`,
`potK q f` is continuous (`continuous_potK`), satisfies `IsSubharmonicWeight univ (potK q f) (densityMeasure f)` when
`f ≥ 0` (`isSubharmonicWeight_potK`), and `F_i → f` locally uniformly with a common bound implies
`potK q F_i → potK q f` locally uniformly (`tendstoLocallyUniformly_potK`). The growth bound for normalised regular
weights is `exists_density_growth Cd`: there is `a_g = a_g(Cd) ≥ 0` and, for `K` and `C₀ > 0`, `B > 0` with
`w(z) ≤ B(1 + |z|)^{a_g}` whenever `IsRegularWeight φ w Cd K` and `C₀⁻¹ ≤ ρ_w(0)`.

### 4.10 `exists_subseq_tendsto_of_isRegularWeight` (Lemma 24, general form)
Hypotheses: `(φ_n, w_n)` regular with `Cd, K`; `a ≤ ρ_n(0) ≤ b`, `a > 0`.
1. *Uniform bounds.* `exists_density_growth Cd` with `C₀ := a⁻¹` (so `C₀⁻¹ = a ≤ ρ_n(0)`) gives `a_g ≥ 0`, `B > 0` with
   `0 < w_n(z) ≤ B (1 + |z|)^{a_g}` for all `n, z` (positivity from `le_density`: `w_n ≥ K⁻¹/ρ_n² > 0`). Also, by the
   uniform lower bound, `ρ_n(z) ≥ c_a(|z|)` for all `n, z`.
2. *Equi-Lipschitz on discs.* On `closedBall 0 R` put `c := c_a(R)`. For `y, y'` in the ball with
   `dist y y' ≤ c ≤ ρ_n(y)`: `|w_n(y) − w_n(y')| ≤ K dist y y'/c³` (field `lipschitz`). For general `y, y'` in the
   (convex) ball, cut the segment into `m` pieces of length `≤ c`; the triangle inequality gives
   `|w_n(y) − w_n(y')| ≤ (K/c³) dist y y'`. With 1. (`B_R := B(1+R)^{a_g}`),
   `exists_subseq_tendstoLocallyUniformly_of_lipschitz_closedBall` (M01) gives `ns` strictly monotone and a continuous
   `w'` with `w_{ns k} → w'` locally uniformly. Passing to the limit, `0 ≤ w' ≤ B(1 + |z|)^{a_g}`.
3. *Potentials.* Fix `q ∈ ℕ` with `a_g + 1 < q` and put `ψ_k := potK q (w_{ns k})`, `φ' := potK q w'`. By §4.9
   (bounds 1. and 2., `|w| = w`): `IsSubharmonicWeight univ ψ_k μ_{ns k}`, `IsSubharmonicWeight univ φ' μ'` and
   `ψ_k → φ'` locally uniformly.
4. *Harmonic corrections.* `IsSubharmonicWeight univ φ_{ns k} μ_{ns k}` (from `(hreg (ns k)).doublingWeight.weight`) and the
   same for `ψ_k`, so `φ_{ns k} − ψ_k` is harmonic on `ℂ` (`OC.IsSubharmonicWeight.harmonicOnNhd_sub isOpen_univ`,
   through `isSubharmonicWeight_iff_oc`), hence `= Re H_k` for an entire `H_k` (M11 `exists_differentiable_re_eq`).
   Then `φ_{ns k} − Re H_k = ψ_k` pointwise, so `φ_{ns k} − Re H_k → φ'` locally uniformly.
5. *Regularity of the limit.* `ψ_k` is regular with `w_{ns k}, Cd, K` (M11 `IsRegularWeight.of_isSubharmonicWeight`
   applied to `hreg (ns k)` and 3.). `isRegularWeight_of_tendsto` with `φs k := ψ_k`, `ws k := w_{ns k}` and `b` gives
   `IsRegularWeight φ' w' Cd K`.
6. *`ρ`.* `tendstoLocallyUniformly_massRadius` (§4.6). ∎

`lemma24` (translates): apply the general form to `φ_n := φ ∘ τ_{x_n}` (`H = 0` in `IsRegularWeight.transl`, so the
weight is `fun z ↦ φ (τ_{x_n} z) - (0 : ℂ).re`, equal to `φ ∘ τ_{x_n}` after `Complex.zero_re`, `sub_zero`),
`w_n := w_{x_n}`: regular with `Cd, K` and `ρ_n(0) = 1` (`massRadius_translDensity_zero`), so `a = b = 1`. ∎

### 4.11 `corollary25`
Apply `lemma24` to `z`: `ns₁, H, φ', w'`. Apply `exists_subseq_tendstoCompactwise` to
`k ↦ tau (z (ns₁ k)) (ρ (z (ns₁ k))) ⁻¹' Λ`: `ns₂, Λ'`. Put `ns := ns₁ ∘ ns₂`, `H' := H ∘ ns₂`. The convergences of
weights and densities along `ns₂` follow by composition with `StrictMono.tendsto_atTop`, so `TendstoWeak` holds along
`ns`. Separation: the translates are `δ`-separated for their own `ρ` (`isRhoSeparatedWith_transl_iff`) and regular
(`IsRegularWeight.transl`), so `isRhoSeparatedWith_of_tendstoWeak` (with `hreg'` from `lemma24`) gives that `Λ'` is
`δ`-separated for `μ'`. ∎

### 4.12 Properties of `IsWeakLimit`
- `isRegularWeight`: from `h` get `x, H` and `TendstoWeak`. The translates `(φ∘τ_{x_n} − Re H_n, w_{x_n})` are regular
  with `Cd, K` (`IsRegularWeight.transl`) and `ρ_{w_{x_n}}(0) = 1` (`massRadius_translDensity_zero`); apply
  `isRegularWeight_of_tendsto` with `b = 1`.
- `isRhoSeparatedWith`: as in §4.11, with `isRegularWeight` for `hreg'`.
- `add_re`: replace `H_n` by `H_n − G` (entire); `φ∘τ − Re(H_n − G) = (φ∘τ − Re H_n) + Re G → φ' + Re G`.
- `isWeakLimitSet`: forget the weights (the set component of `TendstoWeak`).

### 4.13 Lemma 26 (`lemma26_upperDensity_le`, `lemma26_lowerDensity_le`, `lemma26a`, `lemma26b`)
Setting: `IsWeakLimit φ w Λ φ' w' Λ'` with `x, H`; `Λ_n := tau (x n) (ρ (x n)) ⁻¹' Λ`, `μ_n := densityMeasure w_{x_n}`,
`ρ_n`, and `μ' := densityMeasure w'`, `ρ'`. `Λ` is `δ`-separated, `δ > 0` (`isRhoSeparated_iff`); so are all `Λ_n`
(for `μ_n`, `isRhoSeparatedWith_transl_iff`) and `Λ'` (for `μ'`, §4.12). `(φ', w')` is regular with `Cd, K`; so `μ'`
is doubling with `Cd`. Write `D_n^t(z) := D(z, tρ_n(z))`, `D_*^t(z) := D(z, tρ'(z))`, closed versions with a bar.

*Translation invariance (`densityQuot_transl`):* `densityQuot μ_n Λ_n t z = densityQuot μ Λ t (τ_{x_n} z)`. Hence
with `S(t) := ⨆_ζ densityQuot μ Λ t ζ` and `I(t) := ⨅_ζ densityQuot μ Λ t ζ`:
`I(t) ≤ densityQuot μ_n Λ_n t z ≤ S(t)` for all `n, z, t`.

*Masses with moving radii.* For fixed `z, t > 0`: `μ_n(D_n^t(z)) → μ'(D_*^t(z))`. Indeed `ρ_n(z) → ρ'(z)` (§4.6) and
`|μ_n(D(z, tρ_n(z))) − μ'(D(z, tρ'(z)))| ≤ |μ_n(D(z, tρ_n(z))) − μ'(D(z, tρ_n(z)))| + |μ'(D(z, tρ_n(z))) − μ'(D(z, tρ'(z)))|`;
the first term is `≤ ofReal θ · vol(D(z, 2tρ'(z)))` eventually (uniform convergence of densities on
`closedBall z (2tρ'(z))`), the second tends to `0` (`IsDoublingMeasure.continuous_measure_ball`).

*Lemma 11 (M04).* Apply `lemma11 Cd (fun _ ↦ 1) hε η hη` with `hε : Tendsto (fun r ↦ 1/r) atTop (𝓝 0)`
(`tendsto_const_nhds.div_atTop tendsto_id`) and any `η > 0`: there is `R₀ > 0` such that for every doubling `ν` with
constant `Cd` (here `ν = μ'`), every `z` and every `r ≥ R₀`:
`μ'(D_*^{r+1}(z)) ≤ (1+η) μ'(D_*^r(z))` (first conjunct) and `μ'(D_*^r(z)) ≤ (1+η) μ'(D_*^{r−1}(z))` (second
conjunct). (M04's `lemma11_quant` would give the first conjunct with an explicit `η = A r^{−γ}`; it is not needed.)

**Upper counting inequality.** Fix `r ≥ 1`, `z`. Let `Z := Λ' ∩ D̄_*^r(z)`: finite (separated, bounded), say
`Z = {z_1, …, z_N}`, pairwise at distance `≥ s > 0`. By (W1), eventually each `z_j` has `a_j ∈ Λ_n` with
`dist a_j z_j < θ := min(s/3, ρ'(z)/2)`; the `a_j` are distinct, and `|a_j − z| ≤ rρ'(z) + θ ≤ (r+1)ρ_n(z)` as soon as
`ρ_n(z) ≥ (rρ'(z) + θ)/(r + 1)`, which holds eventually because `(rρ'(z) + θ)/(r+1) < ρ'(z)` (`θ < ρ'(z)`). So eventually
`N ≤ #(Λ_n ∩ D̄_n^{r+1}(z)) = densityQuot μ_n Λ_n (r+1) z · μ_n(D_n^{r+1}(z)) ≤ S(r+1) · μ_n(D_n^{r+1}(z))`
(in `ℝ≥0∞`, `0 < μ_n(D) < ∞`). Letting `n → ∞`: `N ≤ S(r+1) · μ'(D_*^{r+1}(z))` (if `S(r+1) = ∞` trivial; otherwise
multiplication by a finite constant is continuous). Dividing, for `r ≥ max(1, R₀)`,
`densityQuot μ' Λ' r z ≤ S(r+1) · μ'(D_*^{r+1}(z))/μ'(D_*^r(z)) ≤ (1+η) S(r+1)`.
Take `⨆_z`: `T(r) := ⨆_z densityQuot μ' Λ' r z ≤ (1+η) S(r+1)` for all `r ≥ max(1, R₀)`.

*Conclusion for `D⁺`.* If `upperDensity μ Λ = ∞` there is nothing to prove. Otherwise
`upperDensity μ' Λ' = limsup_{r→∞} T(r) ≤ limsup_{r→∞} (1+η) S(r+1)` (eventual inequality, `Filter.limsup_le_limsup`)
`= (1+η) · limsup_{r→∞} S(r+1)` (`ENNReal.limsup_const_mul_of_ne_top`, `1+η < ∞`)
`= (1+η) · upperDensity μ Λ` (`limsup (S ∘ (· + 1)) atTop = limsup S (map (· + 1) atTop)` and
`Filter.map_add_atTop_eq`). As `η > 0` is arbitrary and `upperDensity μ Λ < ∞`, `upperDensity μ' Λ' ≤ upperDensity μ Λ`
(`ENNReal.le_of_forall_pos_le_add`, with `(1+η)D = D + ηD`). ∎ `lemma26_upperDensity_le`.

**Lower counting inequality.** Fix `r ≥ 2`, `z`. Let `R₀' := |z| + rρ'(z) + 1`, `s := ` the eventual Euclidean
separation of `Λ_n` on `closedBall 0 R₀'` (from `δ` and `ρ_n ≥ c_1(R₀')`, uniform bound with `ρ_n(0) = 1`), and
`θ := min(s/3, ρ'(z)/2)`. Eventually: (W2) with `R₀', θ`; `ρ_n(z) ≤ (rρ'(z) − θ)/(r − 1)` (possible since
`(rρ'(z) − θ)/(r−1) > ρ'(z)`); `D̄_n^{r−1}(z) ⊆ closedBall 0 R₀'`. Then each `a ∈ Λ_n ∩ D̄_n^{r−1}(z)` has
`π(a) ∈ Λ'` with `dist a π(a) < θ`, and `|π(a) − z| ≤ (r−1)ρ_n(z) + θ ≤ rρ'(z)`, i.e. `π(a) ∈ D̄_*^r(z)`; `π` is
injective (two preimages would be `< 2θ < s` apart). So
`#(Λ' ∩ D̄_*^r(z)) ≥ #(Λ_n ∩ D̄_n^{r−1}(z)) ≥ I(r−1) μ_n(D_n^{r−1}(z))` eventually, and in the limit
`≥ I(r−1) μ'(D_*^{r−1}(z))`. With Lemma 11 at radius `r ≥ R₀` (second conjunct, `ε(r) = 1`):
`μ'(D_*^r(z)) ≤ (1+η) μ'(D_*^{r−1}(z))`, hence `densityQuot μ' Λ' r z ≥ I(r−1)/(1+η)` for `r ≥ max(2, R₀)`.
Take `⨅_z`: `⨅_z densityQuot μ' Λ' r z ≥ (1+η)⁻¹ I(r−1)` eventually.

*Conclusion for `D⁻`.* `lowerDensity μ' Λ' ≥ liminf_{r→∞} (1+η)⁻¹ I(r−1)` (`Filter.liminf_le_liminf`)
`= (1+η)⁻¹ liminf_{r→∞} I(r−1)` (`ENNReal.liminf_const_mul_of_ne_top`, `(1+η)⁻¹ < ∞`)
`= (1+η)⁻¹ lowerDensity μ Λ` (`Filter.map_sub_atTop_eq`). Let `η → 0`: for every `c < lowerDensity μ Λ` choose `η` with
`(1+η)⁻¹ lowerDensity μ Λ > c` (if `lowerDensity μ Λ = ∞`, `(1+η)⁻¹ · ∞ = ∞`), so `lowerDensity μ' Λ' ≥ c`
(`le_of_forall_lt`). ∎ `lemma26_lowerDensity_le`.

`lemma26a`/`lemma26b`: `D⁺_{μ'}(Λ') ≤ D⁺_μ(Λ) < 1/2π`, resp. `1/2π < D⁻_μ(Λ) ≤ D⁻_{μ'}(Λ')`. ∎

### 4.14 Normal families (corollaries of M01 and M07)
`exists_subseq_tendsto_of_norm_mul_exp_le`. *Local boundedness:* fix `R`. `φ'` is continuous, so bounded on
`closedBall 0 R` by some `M_R`; by locally uniform convergence (`tendstoLocallyUniformly_iff_forall_isCompact`) there is
`N_R` with `φ_n ≤ φ' + 1 ≤ M_R + 1` on the ball for `n ≥ N_R`, so `‖f_n z‖ ≤ max(C, 0) e^{M_R + 1}` there. The finitely
many `f_n`, `n < N_R`, are continuous, hence bounded on the ball (`IsCompact.exists_bound_of_continuousOn'`). So
`∃ B, ∀ n, ∀ z ∈ closedBall 0 R, ‖f_n z‖ ≤ B`. M01's `exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall`
gives `ns` strictly monotone, an entire `g` and `f_{ns k} → g` locally uniformly. *The bound:* for each `z`,
`f_{ns k}(z) → g(z)` and `φ_{ns k}(z) → φ'(z)` (pointwise consequences of locally uniform convergence,
`TendstoLocallyUniformlyOn.tendsto_at` on `univ`, composed with `StrictMono.tendsto_atTop`), so
`‖g z‖ e^{−φ'(z)} = lim_k ‖f_{ns k} z‖ e^{−φ_{ns k}(z)} ≤ C` (`le_of_tendsto'`). ∎

`exists_subseq_tendsto_of_fockNorm_le`. Let `hd n : IsDoublingMeasure μ_n Cd` and `hd' : IsDoublingMeasure μ' Cd` (from
`hreg`, `hreg'`). `tendstoLocallyUniformly_massRadius hd hd' hw` gives `ρ_n → ρ'` locally uniformly, hence pointwise:
this is the hypothesis `hρ` of M07's `exists_subseq_tendsto_fock Cd hp`, whose other hypotheses are
`(hreg n).doublingWeight`, `(hreg n).doublingWith`, `hφ`, `(hf n).1` (entire) and the bound `M := C.toNNReal`
(`fockNorm ≤ C = ↑C.toNNReal`, `ENNReal.coe_toNNReal hC`). It returns `ns` strictly monotone, an entire `g`,
`f_{ns k} → g` locally uniformly and `‖g‖_{F^p_{φ'}} ≤ liminf_n ‖f_n‖_{F^p_{φ_n}}` — exactly the last conjunct. Finally
`liminf_n ‖f_n‖ ≤ C` (`Filter.liminf_le_of_frequently_le'`, every term is `≤ C`) and `C < ∞`, so
`MemFock φ' μ' p g`. ∎

### 4.15 The translation wrappers (derivations from M11)
Fix a regular `(φ, w)` with `μ = densityMeasure w`, `x : ℂ`, `s := ρ(x) = massRadius μ x`. Two facts are used throughout:
`hs : 0 < s` (`(hφ.doublingWeight.isDoublingMeasure hφ.doublingWith).massRadius_pos x`) and
`hpb : pullback μ x s = densityMeasure (pullbackDensity w x s)` (`pullback_densityMeasure w x hs`). For a translate
`ψ := fun z ↦ φ (tau x s z) - (H z).re`, the hypothesis `hH : ∀ z, (H z).re = φ (tau x s z) - ψ z` of M11's
Lemmas 22–23 is `fun z ↦ (sub_sub_cancel _ _).symm`.
- `massRadius_translDensity`: `rw [← hpb]; exact massRadius_pullback μ x hs z`.
- `massRadius_translDensity_zero`: `rw [← hpb]; exact massRadius_pullback_self_zero hμ x` (`hμ` the doubling measure).
- `IsRegularWeight.transl`: `hφ.comp_tau x hs : IsRegularWeight (fun z ↦ φ (tau x s z)) (pullbackDensity w x s) Cd K`;
  `.doublingWeight.weight` gives `IsSubharmonicWeight univ (fun z ↦ φ (tau x s z)) (densityMeasure (pullbackDensity w x s))`;
  `OC.IsSubharmonicWeight.add_harmonic isOpen_univ` (through `isSubharmonicWeight_iff_oc`) with the harmonic function
  `fun z ↦ -(H z).re` (`fun z _ ↦ ((hH.analyticAt z).harmonicAt_re).neg`; `Differentiable.analyticAt`,
  `AnalyticAt.harmonicAt_re`, `HarmonicAt.neg`) gives the same for `ψ` (after `sub_eq_add_neg`); then
  `(hφ.comp_tau x hs).of_isSubharmonicWeight` (M11) concludes.
- `isRhoSeparatedWith_transl_iff`: `rw [← hpb]; exact lemma23a_with μ x hs δ Λ`.
- `densityQuot_transl`: `rw [← hpb]; exact densityQuot_pullback μ x hs Λ r z`.
- `fockNorm_transl`: `rw [← hpb]; exact lemma22b μ x hs hH p f` (any `H`; no differentiability needed).
- `memFock_transl_iff`: `rw [← hpb]; exact lemma22b_memFock μ x hs hHd hH p f`.
- `seqNorm_transl`: `seqNorm_transOp x hs hH p Λ v` (no measure involved).
- `isSamplingWith_transl_iff`: `rw [← hpb]; exact lemma23b_sampling_with μ x hs hHd hH p Λ C`.
- `isInterpolatingWith_transl_iff`: `rw [← hpb]; exact lemma23b_interpolating_with μ x hs hHd hH p Λ M` (`M : ℝ≥0` on
  both sides).

## 5. Lean statements (verbatim copy of `MarcoMassanedaOrtega/WeakLimits.lean`, proofs omitted)

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Translations
import MarcoMassanedaOrtega.Corona
import MarcoMassanedaOrtega.Local
import MarcoMassanedaOrtega.Foundations.NormalFamily

/-!
# M12 — Weak limits (paper, §3.5, pp. 888–890)

Blueprint: `blueprint/M12_WeakLimits.md`.

* Definition 6 (compactwise convergence `Λ_n ⇀ Λ*`), in the pointwise form
  `TendstoCompactwise`, and its equivalence with the printed form (Hausdorff distance of
  `(Q_j ∩ K) ∪ ∂K`), `definition6_iff`.
* Weak convergence of triples `(Λ_n, φ_n, w_n) → (Λ*, φ*, w*)`, `TendstoWeak`: sets converge
  compactwise, weights and Laplacian densities converge locally uniformly.
* Definition 7 (`IsWeakLimitSet`) and the set `W(Λ, φ)` of weak limits (`IsWeakLimit`): limits of
  translates `φ ∘ τ_{x_n} - Re H_n` (`H_n` entire; blueprint §3.2).
* Translates are M11's objects with the standard scale `s = ρ(x)`: `τ_x = tau x (ρ x)`,
  `Λ_x = tau x (ρ x) ⁻¹' Λ`, `w_x = pullbackDensity w x (ρ x)`, `T f = transOp x (ρ x) H f`.  The
  wrappers `IsRegularWeight.transl`, `massRadius_translDensity`, `fockNorm_transl`, … restate
  M11's Lemmas 22–23 for the measure `densityMeasure w_x` (M11 states them for `pullback μ x s`).
* Lemma 24 (compactness of normalised regular weights, for an arbitrary sequence of regular
  weights with fixed constants, and for translates), Corollary 25, Lemma 26 (densities).
* The toolbox used in §4: convergence of `ρ`, regularity and separation of limits, sums over
  compacts, normal families for varying weights.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

variable {ι : Type*}

/-! ## Two facts on locally uniform convergence -/

/-- Reindexing a locally uniform convergence along `k` with `Tendsto k l' l` (Mathlib's
`TendstoLocallyUniformly.comp` composes in the space variable). -/
private theorem TendstoLocallyUniformly.reindex {α β : Type*} [TopologicalSpace α] [UniformSpace β]
    {ι' : Type*} {F : ι → α → β} {f : α → β} {l : Filter ι} (h : TendstoLocallyUniformly F f l)
    {k : ι' → ι} {l' : Filter ι'} (hk : Tendsto k l' l) :
    TendstoLocallyUniformly (F ∘ k) f l' := fun u hu x ↦
  let ⟨t, ht, h'⟩ := h u hu x
  ⟨t, ht, hk.eventually h'⟩

/-- Pointwise convergence from locally uniform convergence. -/
private theorem TendstoLocallyUniformly.tendsto_apply {α β : Type*} [TopologicalSpace α]
    [UniformSpace β] {F : ι → α → β} {f : α → β} {l : Filter ι}
    (h : TendstoLocallyUniformly F f l) (z : α) : Tendsto (fun i ↦ F i z) l (𝓝 (f z)) :=
  (h.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ z)

/-! ## Definition 6: compactwise convergence of sets -/

/-- **Definition 6** (p. 888), pointwise form: `Λs i ⇀ Λ'` along `l`.
(W1) every point of `Λ'` is eventually approximated by points of `Λs i`;
(W2) on every disc `‖a‖ ≤ R`, eventually every point of `Λs i` is close to `Λ'`.
Equivalent to the printed definition (`definition6_iff`). -/
def TendstoCompactwise (Λs : ι → Set ℂ) (l : Filter ι) (Λ' : Set ℂ) : Prop :=
  (∀ z ∈ Λ', ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∃ a ∈ Λs i, dist a z < ε) ∧
    ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ a ∈ Λs i, ‖a‖ ≤ R → ∃ z ∈ Λ', dist a z < ε

/-- **Definition 6 as printed** (p. 888): `Q_j ⇀ Q` iff for every compact `K`,
`(Q_j ∩ K) ∪ ∂K → (Q ∩ K) ∪ ∂K` in the Hausdorff distance (the paper's "Fréchet distance"). -/
theorem definition6_iff (Λs : ι → Set ℂ) (l : Filter ι) (Λ' : Set ℂ) :
    TendstoCompactwise Λs l Λ' ↔ ∀ K : Set ℂ, IsCompact K →
      Tendsto (fun i ↦ hausdorffDist (Λs i ∩ K ∪ frontier K) (Λ' ∩ K ∪ frontier K)) l (𝓝 0) := by
  …

theorem TendstoCompactwise.comp {ι' : Type*} {Λs : ι → Set ℂ} {l : Filter ι} {Λ' : Set ℂ}
    (h : TendstoCompactwise Λs l Λ') {k : ι' → ι} {l' : Filter ι'} (hk : Tendsto k l' l) :
    TendstoCompactwise (Λs ∘ k) l' Λ' :=
  ⟨fun z hz ε hε ↦ hk.eventually (h.1 z hz ε hε), fun R ε hε ↦ hk.eventually (h.2 R ε hε)⟩

theorem TendstoCompactwise.union {Λs Λs' : ι → Set ℂ} {l : Filter ι} {Λ' Λ'' : Set ℂ}
    (h : TendstoCompactwise Λs l Λ') (h' : TendstoCompactwise Λs' l Λ'') :
    TendstoCompactwise (fun i ↦ Λs i ∪ Λs' i) l (Λ' ∪ Λ'') := by
  …

/-- **Compactness for sets** (Blaschke–Fell): every sequence of subsets of `ℂ` has a compactwise
convergent subsequence, with a closed limit. -/
theorem exists_subseq_tendstoCompactwise (Λs : ℕ → Set ℂ) :
    ∃ (ns : ℕ → ℕ) (Λ' : Set ℂ), StrictMono ns ∧ IsClosed Λ' ∧
      TendstoCompactwise (Λs ∘ ns) atTop Λ' := by
  …

/-- Partners: a point of the limit is the limit of points of the sets. -/
theorem TendstoCompactwise.exists_tendsto {Λs : ℕ → Set ℂ} {Λ' : Set ℂ}
    (h : TendstoCompactwise Λs atTop Λ') {z : ℂ} (hz : z ∈ Λ') :
    ∃ a : ℕ → ℂ, Tendsto a atTop (𝓝 z) ∧ ∀ᶠ n in atTop, a n ∈ Λs n := by
  …

/-- **Upper semicontinuity of sums over compacts.**  If the sets are eventually uniformly
separated on `closedBall 0 (R + 1)` and `g i → g'` uniformly there (`g'` continuous), then
eventually `∑_{a ∈ Λs i, ‖a‖ ≤ R} g i a ≤ ∑_{z ∈ Λ', ‖z‖ ≤ R + 1} g' z + η`. -/
theorem TendstoCompactwise.eventually_tsum_le {Λs : ι → Set ℂ} {l : Filter ι} {Λ' : Set ℂ}
    (h : TendstoCompactwise Λs l Λ') {R s : ℝ} (hs : 0 < s)
    (hsep : ∀ᶠ i in l, ∀ a ∈ Λs i, ∀ b ∈ Λs i, a ≠ b → ‖a‖ ≤ R + 1 → ‖b‖ ≤ R + 1 →
      s ≤ dist a b)
    (hfin : (Λ' ∩ closedBall 0 (R + 1)).Finite) {g : ι → ℂ → ℝ} {g' : ℂ → ℝ}
    (hg' : ContinuousOn g' (closedBall 0 (R + 1)))
    (hg : TendstoUniformlyOn g g' l (closedBall 0 (R + 1))) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∑' a : ↥(Λs i ∩ closedBall 0 R), ENNReal.ofReal (g i a) ≤
      ∑' z : ↥(Λ' ∩ closedBall 0 (R + 1)), ENNReal.ofReal (g' z) + ENNReal.ofReal η := by
  …

/-! ## Weak convergence of triples `(Λ, φ, Δφ)` -/

/-- `(Λs i, φs i, ws i) → (Λ', φ', w')` along `l` (paper, p. 890: `(Λ_{x_n}, φ_{x_n}) → (Λ*, φ*)`):
compactwise convergence of the sets and locally uniform convergence of the weights and of the
densities of their Laplacians. -/
structure TendstoWeak (Λs : ι → Set ℂ) (φs ws : ι → ℂ → ℝ) (l : Filter ι) (Λ' : Set ℂ)
    (φ' w' : ℂ → ℝ) : Prop where
  sets : TendstoCompactwise Λs l Λ'
  weight : TendstoLocallyUniformly φs φ' l
  density : TendstoLocallyUniformly ws w' l

theorem TendstoWeak.comp {ι' : Type*} {Λs : ι → Set ℂ} {φs ws : ι → ℂ → ℝ} {l : Filter ι}
    {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} (h : TendstoWeak Λs φs ws l Λ' φ' w') {k : ι' → ι}
    {l' : Filter ι'} (hk : Tendsto k l' l) :
    TendstoWeak (Λs ∘ k) (φs ∘ k) (ws ∘ k) l' Λ' φ' w' :=
  ⟨h.sets.comp hk, TendstoLocallyUniformly.reindex h.weight hk,
    TendstoLocallyUniformly.reindex h.density hk⟩

/-- **Definition 7** (p. 888): `Λ'` is a weak limit of `Λ` if `Λ_{x_n} ⇀ Λ'` for some `x_n`, where
`Λ_x = τ_x⁻¹(Λ)` and `τ_x(z) = x + ρ(x) z`. -/
def IsWeakLimitSet (μ : Measure ℂ) (Λ Λ' : Set ℂ) : Prop :=
  ∃ x : ℕ → ℂ, TendstoCompactwise (fun n ↦ tau (x n) (massRadius μ (x n)) ⁻¹' Λ) atTop Λ'

/-- **The set `W(Λ, φ)`** (p. 890): `(φ', w', Λ') ∈ W(φ, w, Λ)` (with `Δφ' = w' dm`) if for some
sequence `x_n` and entire functions `H_n`, the translates
`(Λ_{x_n}, φ ∘ τ_{x_n} - Re H_n, w_{x_n})` converge weakly to `(Λ', φ', w')`; here
`τ_x = tau x (ρ(x))` and `w_x = pullbackDensity w x (ρ(x))` (M11).
(The paper uses the canonical translates `φ_{x_n}`; allowing every `H_n` adds exactly the weights
`φ' + Re G`, `G` entire, which define isometric spaces: blueprint `M12_WeakLimits.md` §3.2.) -/
def IsWeakLimit (φ w : ℂ → ℝ) (Λ : Set ℂ) (φ' w' : ℂ → ℝ) (Λ' : Set ℂ) : Prop :=
  ∃ (x : ℕ → ℂ) (H : ℕ → ℂ → ℂ), (∀ n, Differentiable ℂ (H n)) ∧
    TendstoWeak (fun n ↦ tau (x n) (massRadius (densityMeasure w) (x n)) ⁻¹' Λ)
      (fun n z ↦ φ (tau (x n) (massRadius (densityMeasure w) (x n)) z) - (H n z).re)
      (fun n ↦ pullbackDensity w (x n) (massRadius (densityMeasure w) (x n))) atTop Λ' φ' w'

/-! ## Translates of a regular weight (consumer-side wrappers of M11, blueprint §7)

For a regular weight `(φ, w)` the standard scale `ρ(x) = massRadius (densityMeasure w) x` is
positive, so `densityMeasure (pullbackDensity w x (ρ x)) = pullback (densityMeasure w) x (ρ x)`
(`pullback_densityMeasure`), and M11's Lemmas 22–23 transfer to the density form used here. -/

/-- Identity (11) (p. 887) for the standard translate: `ρ_{w_x}(z) = ρ(τ_x z)/ρ(x)`. -/
theorem massRadius_translDensity {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x z : ℂ) :
    massRadius (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) z =
      massRadius (densityMeasure w) (tau x (massRadius (densityMeasure w) x) z) /
        massRadius (densityMeasure w) x := by
  …

/-- Lemma 22(a): `ρ_{w_x}(0) = 1`. -/
theorem massRadius_translDensity_zero {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x : ℂ) :
    massRadius (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) 0 = 1 := by
  …

/-- Every translate `φ ∘ τ_x - Re H` (`H` entire) of a regular weight is regular with the same
constants and density `w_x` (M11 `IsRegularWeight.comp_tau`, plus a harmonic correction). -/
theorem IsRegularWeight.transl {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x : ℂ) {H : ℂ → ℂ} (hH : Differentiable ℂ H) :
    IsRegularWeight (fun z ↦ φ (tau x (massRadius (densityMeasure w) x) z) - (H z).re)
      (pullbackDensity w x (massRadius (densityMeasure w) x)) Cd K := by
  …

/-- Lemma 23(a) (p. 888) for the standard translate, with the same constant. -/
theorem isRhoSeparatedWith_transl_iff {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x : ℂ) (δ : ℝ) (Λ : Set ℂ) :
    IsRhoSeparatedWith (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) δ
        (tau x (massRadius (densityMeasure w) x) ⁻¹' Λ) ↔
      IsRhoSeparatedWith (densityMeasure w) δ Λ := by
  …

/-- The identity (13) of the proof of Lemma 23(c) (p. 888) for the standard translate. -/
theorem densityQuot_transl {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℂ) (Λ : Set ℂ) (r : ℝ) (z : ℂ) :
    densityQuot (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x)))
        (tau x (massRadius (densityMeasure w) x) ⁻¹' Λ) r z =
      densityQuot (densityMeasure w) Λ r (tau x (massRadius (densityMeasure w) x) z) := by
  …

/-- Lemma 22(b) (p. 887) for the standard translate and any `H`: `T f = (f ∘ τ_x) e^{-H}` is an
isometry `F^p_φ → F^p_{φ ∘ τ_x - Re H}`. -/
theorem fockNorm_transl {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℂ) {H : ℂ → ℂ} (hHm : Measurable H) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    fockNorm (fun z ↦ φ (tau x (massRadius (densityMeasure w) x) z) - (H z).re)
        (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) p
        (transOp x (massRadius (densityMeasure w) x) H f) =
      fockNorm φ (densityMeasure w) p f := by
  …

/-- Lemma 22(b), membership, for the standard translate and any entire `H`. -/
theorem memFock_transl_iff {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℂ) {H : ℂ → ℂ} (hH : Differentiable ℂ H) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    MemFock (fun z ↦ φ (tau x (massRadius (densityMeasure w) x) z) - (H z).re)
        (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) p
        (transOp x (massRadius (densityMeasure w) x) H f) ↔
      MemFock φ (densityMeasure w) p f := by
  …

/-- `‖v|Λ‖_{ℓ^p_φ(Λ)} = ‖T v|Λ_x‖` (proof of Lemma 23(b)) for the standard translate. -/
theorem seqNorm_transl {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℂ) (H : ℂ → ℂ) (p : ℝ≥0∞) (Λ : Set ℂ) (v : ℂ → ℂ) :
    seqNorm (fun z ↦ φ (tau x (massRadius (densityMeasure w) x) z) - (H z).re) p
        (tau x (massRadius (densityMeasure w) x) ⁻¹' Λ)
        (transOp x (massRadius (densityMeasure w) x) H v) =
      seqNorm φ p Λ v :=
  seqNorm_transOp x ((hφ.doublingWeight.isDoublingMeasure hφ.doublingWith).massRadius_pos x)
    (fun _ ↦ (sub_sub_cancel _ _).symm) p Λ v

/-- Lemma 23(b) (p. 888), sampling, same constant, for the standard translate and any entire
`H`. -/
theorem isSamplingWith_transl_iff {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x : ℂ) {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (p : ℝ≥0∞) (Λ : Set ℂ) (C : ℝ≥0) :
    IsSamplingWith (fun z ↦ φ (tau x (massRadius (densityMeasure w) x) z) - (H z).re)
        (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) p
        (tau x (massRadius (densityMeasure w) x) ⁻¹' Λ) C ↔
      IsSamplingWith φ (densityMeasure w) p Λ C := by
  …

/-- Lemma 23(b) (p. 888), interpolation, same constant, for the standard translate and any entire
`H`. -/
theorem isInterpolatingWith_transl_iff {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x : ℂ) {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (p : ℝ≥0∞) (Λ : Set ℂ) (M : ℝ≥0) :
    IsInterpolatingWith (fun z ↦ φ (tau x (massRadius (densityMeasure w) x) z) - (H z).re)
        (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) p
        (tau x (massRadius (densityMeasure w) x) ⁻¹' Λ) M ↔
      IsInterpolatingWith φ (densityMeasure w) p Λ M := by
  …

/-! ## Limits of regular weights -/

/-- Comparison of the masses of a set for two densities with `w₁ ≤ w₂ + θ` on it (no
measurability of the densities is needed). -/
private theorem densityMeasure_le_add_of_le {w₁ w₂ : ℂ → ℝ} {S : Set ℂ} (hS : MeasurableSet S)
    {θ : ℝ} (h : ∀ z ∈ S, w₁ z ≤ w₂ z + θ) :
    densityMeasure w₁ S ≤ densityMeasure w₂ S + ENNReal.ofReal θ * volume S := by
  …

/-- Masses of a set of finite volume converge when the densities converge uniformly on it. -/
private theorem tendsto_densityMeasure_of_tendstoUniformlyOn {ws : ι → ℂ → ℝ} {w' : ℂ → ℝ}
    {l : Filter ι} {S : Set ℂ} (hS : MeasurableSet S) (hSv : volume S ≠ ∞)
    (hS' : densityMeasure w' S ≠ ∞) (hw : TendstoUniformlyOn ws w' l S) :
    Tendsto (fun i ↦ densityMeasure (ws i) S) l (𝓝 (densityMeasure w' S)) := by
  …

/-- Masses of discs converge when the densities converge locally uniformly. -/
private theorem tendsto_densityMeasure_ball {ws : ι → ℂ → ℝ} {w' : ℂ → ℝ} {l : Filter ι}
    (hw : TendstoLocallyUniformly ws w' l) (z : ℂ) (r : ℝ)
    (h' : densityMeasure w' (ball z r) ≠ ∞) :
    Tendsto (fun i ↦ densityMeasure (ws i) (ball z r)) l (𝓝 (densityMeasure w' (ball z r))) :=
  tendsto_densityMeasure_of_tendstoUniformlyOn measurableSet_ball measure_ball_lt_top.ne h'
    ((tendstoLocallyUniformly_iff_forall_isCompact.1 hw _ (isCompact_closedBall z r)).mono
      ball_subset_closedBall)

/-- Pointwise convergence of the mass radii (paper, proof of Lemma 24). -/
private theorem tendsto_massRadius_of_tendstoLocallyUniformly {ws : ι → ℂ → ℝ} {w' : ℂ → ℝ}
    {l : Filter ι} {Cd Cd' : ℝ≥0} (hd : ∀ i, IsDoublingMeasure (densityMeasure (ws i)) Cd)
    (hd' : IsDoublingMeasure (densityMeasure w') Cd') (hw : TendstoLocallyUniformly ws w' l)
    (z : ℂ) :
    Tendsto (fun i ↦ massRadius (densityMeasure (ws i)) z) l
      (𝓝 (massRadius (densityMeasure w') z)) := by
  …

/-- `∫ χ d(w dm) = ∫ χ w` for a continuous nonnegative density. -/
private theorem integral_densityMeasure_of_continuous {w : ℂ → ℝ} (hw : Continuous w) (hw0 : ∀ z, 0
    ≤ w z)
    (χ : ℂ → ℝ) : ∫ z, χ z ∂(densityMeasure w) = ∫ z, χ z * w z := by
  …

/-- Integrals against a continuous function with compact support converge under locally uniform
convergence (for an arbitrary filter: no dominated convergence). -/
private theorem tendsto_integral_mul_of_tendstoLocallyUniformly {F : ι → ℂ → ℝ} {f : ℂ → ℝ}
    {l : Filter ι} (hF : TendstoLocallyUniformly F f l) (hFc : ∀ i, Continuous (F i))
    (hfc : Continuous f) {g : ℂ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun i ↦ ∫ z, F i z * g z) l (𝓝 (∫ z, f z * g z)) := by
  …

/-- The mass radii converge locally uniformly when the densities do (paper, proof of Lemma 24:
"this implies that `ρ_{φ_{x_n}} → ρ*` uniformly on compacts"). -/
theorem tendstoLocallyUniformly_massRadius {ws : ι → ℂ → ℝ} {w' : ℂ → ℝ} {l : Filter ι}
    {Cd Cd' : ℝ≥0} (hd : ∀ i, IsDoublingMeasure (densityMeasure (ws i)) Cd)
    (hd' : IsDoublingMeasure (densityMeasure w') Cd') (hw : TendstoLocallyUniformly ws w' l) :
    TendstoLocallyUniformly (fun i ↦ massRadius (densityMeasure (ws i)))
      (massRadius (densityMeasure w')) l := by
  …

/-- A locally uniform limit of regular weights with constants `Cd, K`, whose mass radii at `0`
stay bounded, is a regular weight with the same constants (paper, Lemma 24: "`Δφ*` is doubling
and `C_{Δφ*} ≤ C_{Δφ}`"). -/
theorem isRegularWeight_of_tendsto {φs ws : ι → ℂ → ℝ} {φ' w' : ℂ → ℝ} {l : Filter ι}
    [l.NeBot] {Cd : ℝ≥0} {K b : ℝ} (hreg : ∀ i, IsRegularWeight (φs i) (ws i) Cd K)
    (hb : ∀ᶠ i in l, massRadius (densityMeasure (ws i)) 0 ≤ b)
    (hφ : TendstoLocallyUniformly φs φ' l) (hw : TendstoLocallyUniformly ws w' l) :
    IsRegularWeight φ' w' Cd K := by
  …

/-- Separation passes to weak limits, with the same constant (paper, Corollary 25). -/
theorem isRhoSeparatedWith_of_tendstoWeak {Λs : ι → Set ℂ} {φs ws : ι → ℂ → ℝ}
    {l : Filter ι} [l.NeBot] {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K δ : ℝ}
    (hreg : ∀ i, IsRegularWeight (φs i) (ws i) Cd K) (hreg' : IsRegularWeight φ' w' Cd K)
    (hsep : ∀ i, IsRhoSeparatedWith (densityMeasure (ws i)) δ (Λs i))
    (h : TendstoWeak Λs φs ws l Λ' φ' w') :
    IsRhoSeparatedWith (densityMeasure w') δ Λ' := by
  …

/-- **Lemma 24** (p. 888), for an arbitrary sequence of regular weights with fixed constants
`Cd, K`, normalised by `ρ_n(0) ∈ [a, b] ⊂ (0, ∞)`: along a subsequence, the densities converge
locally uniformly, the weights converge locally uniformly after subtracting harmonic functions
`Re H_k`, the limit is a regular weight with the same constants, and `ρ_n → ρ*` locally
uniformly.  (The potentials are M11's `potK`.) -/
theorem exists_subseq_tendsto_of_isRegularWeight (Cd : ℝ≥0) (K a b : ℝ) (ha : 0 < a)
    (φs ws : ℕ → ℂ → ℝ) (hreg : ∀ n, IsRegularWeight (φs n) (ws n) Cd K)
    (hρ : ∀ n, a ≤ massRadius (densityMeasure (ws n)) 0 ∧
      massRadius (densityMeasure (ws n)) 0 ≤ b) :
    ∃ (ns : ℕ → ℕ) (H : ℕ → ℂ → ℂ) (φ' w' : ℂ → ℝ), StrictMono ns ∧
      (∀ k, Differentiable ℂ (H k)) ∧ IsRegularWeight φ' w' Cd K ∧
      TendstoLocallyUniformly (fun k z ↦ φs (ns k) z - (H k z).re) φ' atTop ∧
      TendstoLocallyUniformly (fun k ↦ ws (ns k)) w' atTop ∧
      TendstoLocallyUniformly (fun k ↦ massRadius (densityMeasure (ws (ns k))))
        (massRadius (densityMeasure w')) atTop := by
  …

/-- **Lemma 24** (p. 888) for the translates of one regular weight. -/
theorem lemma24 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℕ → ℂ) :
    ∃ (ns : ℕ → ℕ) (H : ℕ → ℂ → ℂ) (φ' w' : ℂ → ℝ), StrictMono ns ∧
      (∀ k, Differentiable ℂ (H k)) ∧ IsRegularWeight φ' w' Cd K ∧
      TendstoLocallyUniformly
        (fun k z ↦ φ (tau (x (ns k)) (massRadius (densityMeasure w) (x (ns k))) z) - (H k z).re)
        φ' atTop ∧
      TendstoLocallyUniformly
        (fun k ↦ pullbackDensity w (x (ns k)) (massRadius (densityMeasure w) (x (ns k)))) w'
        atTop ∧
      TendstoLocallyUniformly
        (fun k ↦ massRadius (densityMeasure
          (pullbackDensity w (x (ns k)) (massRadius (densityMeasure w) (x (ns k))))))
        (massRadius (densityMeasure w')) atTop := by
  …

/-- **Corollary 25** (p. 890): for a `ρ`-separated `Λ` and any sequence `z_n`, a subsequence of
the translates converges weakly to a triple `(Λ', φ', w')` with `(φ', w')` regular with the same
constants and `Λ'` `ρ'`-separated with the same constant. -/
theorem corollary25 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K δ : ℝ} (hφ : IsRegularWeight φ w Cd K)
    {Λ : Set ℂ} (hΛ : IsRhoSeparatedWith (densityMeasure w) δ Λ) (z : ℕ → ℂ) :
    ∃ (ns : ℕ → ℕ) (H : ℕ → ℂ → ℂ) (φ' w' : ℂ → ℝ) (Λ' : Set ℂ), StrictMono ns ∧
      (∀ k, Differentiable ℂ (H k)) ∧ IsRegularWeight φ' w' Cd K ∧
      IsRhoSeparatedWith (densityMeasure w') δ Λ' ∧
      TendstoWeak (fun k ↦ tau (z (ns k)) (massRadius (densityMeasure w) (z (ns k))) ⁻¹' Λ)
        (fun k ζ ↦ φ (tau (z (ns k)) (massRadius (densityMeasure w) (z (ns k))) ζ) - (H k ζ).re)
        (fun k ↦ pullbackDensity w (z (ns k)) (massRadius (densityMeasure w) (z (ns k)))) atTop
        Λ' φ' w' := by
  …

/-! ## Properties of `W(Λ, φ)` -/

theorem IsWeakLimit.isRegularWeight {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (h : IsWeakLimit φ w Λ φ' w' Λ') :
    IsRegularWeight φ' w' Cd K := by
  …

theorem IsWeakLimit.isRhoSeparatedWith {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0}
    {K δ : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (hΛ : IsRhoSeparatedWith (densityMeasure w) δ Λ) (h : IsWeakLimit φ w Λ φ' w' Λ') :
    IsRhoSeparatedWith (densityMeasure w') δ Λ' := by
  …

/-- Changing the limit weight by `Re G`, `G` entire, stays in `W(Λ, φ)`. -/
theorem IsWeakLimit.add_re {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ}
    (h : IsWeakLimit φ w Λ φ' w' Λ') {G : ℂ → ℂ} (hG : Differentiable ℂ G) :
    IsWeakLimit φ w Λ (fun z ↦ φ' z + (G z).re) w' Λ' := by
  …

theorem IsWeakLimit.isWeakLimitSet {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ}
    (h : IsWeakLimit φ w Λ φ' w' Λ') : IsWeakLimitSet (densityMeasure w) Λ Λ' :=
  let ⟨x, _, _, hw⟩ := h
  ⟨x, hw.sets⟩

/-! ## Lemma 26: densities of weak limits -/

/-- A `ρ`-separated set (constant `δ > 0`, doubling measure) has finitely many points in every
disc `D̄(z, rρ(z))` (M03 `countRho_le`). -/
theorem finite_inter_closedBall_of_isRhoSeparatedWith {μ : Measure ℂ} {Cd : ℝ≥0} {δ : ℝ}
    (hδ : 0 < δ) (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ} (hΛ : IsRhoSeparatedWith μ δ Λ)
    (z : ℂ) (r : ℝ) : (Λ ∩ closedBall z (r * massRadius μ z)).Finite := by
  …

/-- **Upper counting inequality** (proof of Lemma 26(a)): if `Λs i ⇀ Λ'`, the densities converge
and `#(Λs i ∩ D̄_i^{r+1}(z)) / μ_i(D_i^{r+1}(z)) ≤ S` for all `i`, then
`#(Λ' ∩ D̄_*^r(z)) ≤ S μ'(D_*^{r+2}(z))`. -/
private theorem encard_inter_closedBall_le_of_tendsto {Λs : ι → Set ℂ} {ws : ι → ℂ → ℝ}
    {l : Filter ι} [l.NeBot] {Λ' : Set ℂ} {w' : ℂ → ℝ} {Cd : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ i, IsDoublingMeasure (densityMeasure (ws i)) Cd)
    (hd' : IsDoublingMeasure (densityMeasure w') Cd)
    (hsep' : IsRhoSeparatedWith (densityMeasure w') δ Λ')
    (hΛ : TendstoCompactwise Λs l Λ') (hw : TendstoLocallyUniformly ws w' l)
    {r : ℝ} (hr : 0 < r) (z : ℂ) {S : ℝ≥0∞}
    (hS : ∀ i, densityQuot (densityMeasure (ws i)) (Λs i) (r + 1) z ≤ S) :
    ((Λ' ∩ closedBall z (r * massRadius (densityMeasure w') z)).encard : ℝ≥0∞) ≤
      S * densityMeasure w' (ball z ((r + 2) * massRadius (densityMeasure w') z)) := by
  …

/-- **Lower counting inequality** (proof of Lemma 26(b)): if `Λs i ⇀ Λ'` (uniformly
`ρ`-separated), the densities converge and `I ≤ #(Λs i ∩ D̄_i^{r-1}(z)) / μ_i(D_i^{r-1}(z))` for
all `i`, then `I μ'(D_*^{r-2}(z)) ≤ #(Λ' ∩ D̄_*^r(z))`. -/
private theorem le_encard_inter_closedBall_of_tendsto {Λs : ι → Set ℂ} {ws : ι → ℂ → ℝ}
    {l : Filter ι} [l.NeBot] {Λ' : Set ℂ} {w' : ℂ → ℝ} {Cd : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ i, IsDoublingMeasure (densityMeasure (ws i)) Cd)
    (hd' : IsDoublingMeasure (densityMeasure w') Cd)
    (hsep : ∀ i, IsRhoSeparatedWith (densityMeasure (ws i)) δ (Λs i))
    (hΛ : TendstoCompactwise Λs l Λ') (hw : TendstoLocallyUniformly ws w' l)
    {r : ℝ} (hr : 2 < r) (z : ℂ) {I : ℝ≥0∞}
    (hI : ∀ i, I ≤ densityQuot (densityMeasure (ws i)) (Λs i) (r - 1) z) :
    I * densityMeasure w' (ball z ((r - 2) * massRadius (densityMeasure w') z)) ≤
      ((Λ' ∩ closedBall z (r * massRadius (densityMeasure w') z)).encard : ℝ≥0∞) := by
  …

private theorem tendsto_ofReal_one_add :
    Tendsto (fun η : ℝ ↦ ENNReal.ofReal (1 + η)) (𝓝[>] 0) (𝓝 1) := by
  …

/-- **Lemma 26**, quantitative form of (a): `D⁺_{Δφ*}(Λ*) ≤ D⁺_{Δφ}(Λ)`. -/
theorem lemma26_upperDensity_le {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (hΛ : IsRhoSeparated (densityMeasure w) Λ)
    (h : IsWeakLimit φ w Λ φ' w' Λ') :
    upperDensity (densityMeasure w') Λ' ≤ upperDensity (densityMeasure w) Λ := by
  …

/-- **Lemma 26**, quantitative form of (b): `D⁻_{Δφ}(Λ) ≤ D⁻_{Δφ*}(Λ*)`. -/
theorem lemma26_lowerDensity_le {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (hΛ : IsRhoSeparated (densityMeasure w) Λ)
    (h : IsWeakLimit φ w Λ φ' w' Λ') :
    lowerDensity (densityMeasure w) Λ ≤ lowerDensity (densityMeasure w') Λ' := by
  …

/-- **Lemma 26(a)** (p. 890). -/
theorem lemma26a {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (hΛ : IsRhoSeparated (densityMeasure w) Λ)
    (h : IsWeakLimit φ w Λ φ' w' Λ') (hD : upperDensity (densityMeasure w) Λ < criticalDensity) :
    upperDensity (densityMeasure w') Λ' < criticalDensity :=
  (lemma26_upperDensity_le hφ hΛ h).trans_lt hD

/-- **Lemma 26(b)** (p. 890). -/
theorem lemma26b {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (hΛ : IsRhoSeparated (densityMeasure w) Λ)
    (h : IsWeakLimit φ w Λ φ' w' Λ') (hD : criticalDensity < lowerDensity (densityMeasure w) Λ) :
    criticalDensity < lowerDensity (densityMeasure w') Λ' :=
  hD.trans_le (lemma26_lowerDensity_le hφ hΛ h)

/-! ## Normal families for converging weights -/


/-- **Montel for varying weights** (sup form): if `φs n → φ'` locally uniformly (`φ'` continuous)
and `|f_n| e^{-φs n} ≤ C`, a subsequence converges locally uniformly to an entire `g` with
`|g| e^{-φ'} ≤ C`.  (Corollary of M01's
`exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall`.) -/
theorem exists_subseq_tendsto_of_norm_mul_exp_le {φs : ℕ → ℂ → ℝ} {φ' : ℂ → ℝ}
    (hφ' : Continuous φ') (hφ : TendstoLocallyUniformly φs φ' atTop) {f : ℕ → ℂ → ℂ}
    (hf : ∀ n, Differentiable ℂ (f n)) {C : ℝ}
    (hC : ∀ n z, ‖f n z‖ * Real.exp (-φs n z) ≤ C) :
    ∃ (ns : ℕ → ℕ) (g : ℂ → ℂ), StrictMono ns ∧ Differentiable ℂ g ∧
      TendstoLocallyUniformly (fun k ↦ f (ns k)) g atTop ∧
      ∀ z, ‖g z‖ * Real.exp (-φ' z) ≤ C := by
  …

/-- **Normal families in `F^p` for converging regular weights** (Montel + Fatou): a bounded
sequence `f_n ∈ F^p_{φ_n}` has a subsequence converging locally uniformly to `g ∈ F^p_{φ'}` with
`‖g‖ ≤ liminf ‖f_n‖`.  (Corollary of M07's `exists_subseq_tendsto_fock`, with the convergence of
`ρ` from `tendstoLocallyUniformly_massRadius`.) -/
theorem exists_subseq_tendsto_of_fockNorm_le {φs ws : ℕ → ℂ → ℝ} {φ' w' : ℂ → ℝ}
    {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hreg : ∀ n, IsRegularWeight (φs n) (ws n) Cd K) (hreg' : IsRegularWeight φ' w' Cd K)
    (hφ : TendstoLocallyUniformly φs φ' atTop) (hw : TendstoLocallyUniformly ws w' atTop)
    {f : ℕ → ℂ → ℂ} (hf : ∀ n, MemFock (φs n) (densityMeasure (ws n)) p (f n)) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hfC : ∀ n, fockNorm (φs n) (densityMeasure (ws n)) p (f n) ≤ C) :
    ∃ (ns : ℕ → ℕ) (g : ℂ → ℂ), StrictMono ns ∧ MemFock φ' (densityMeasure w') p g ∧
      TendstoLocallyUniformly (fun k ↦ f (ns k)) g atTop ∧
      fockNorm φ' (densityMeasure w') p g ≤
        liminf (fun n ↦ fockNorm (φs n) (densityMeasure (ws n)) p (f n)) atTop := by
  …

end MMO
```

## 6. Degenerate cases checked
- `Λs i = ∅` for many `i`: (W1) forces the limit to avoid such indices eventually; `d_n = 1` in §4.3.
- `l = ⊥`: every `TendstoCompactwise` statement holds, which is why `[l.NeBot]` appears in
  `isRegularWeight_of_tendsto` and `isRhoSeparatedWith_of_tendstoWeak`; `exists_tendsto` is stated for `atTop` only
  (false for `pure i₀`, §4.4).
- `δ ≤ 0` in separation statements: both sides trivial (no hypothesis `0 < δ` is needed in `corollary25`).
- `ρ_n(0) → ∞` (densities tend to `0`) is excluded by `hb`/`hρ`; `a > 0` is needed in Lemma 24 (otherwise
  `w_n(0) → ∞` is possible).
- `w'` in `tendstoLocallyUniformly_massRadius` need not be measurable: `withDensity_apply` on balls only.
- `C < 0` in `exists_subseq_tendsto_of_norm_mul_exp_le`: the hypothesis is then contradictory (left side `≥ 0`), and
  the proof uses `max(C, 0)` for the local bound.
- The wrappers need `hφ` only for `0 < ρ(x)` (and, in `IsRegularWeight.transl`, for the regular class itself); `H` need
  not be differentiable in `fockNorm_transl` and `seqNorm_transl`.

## 7. Interface: what is used from other modules

- **M00** (`Defs.lean`, `Basic.lean`): as listed in the header.
- **M01** (`Foundations/NormalFamily.lean`): `exists_subseq_tendstoLocallyUniformly_of_lipschitz_closedBall` (§4.3 with
  bounds `B = L = 1`; §4.10 step 2), `exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall` (§4.14);
  `isSubharmonicWeight_iff_oc` (`Bridge.lean`; §4.10 step 4, §4.15).
- **M02** (`Doubling/Basic.lean`): `IsDoublingWeight.isDoublingMeasure` (start of §4, §4.7, §4.14),
  `IsDoublingMeasure.massRadius_pos` (start of §4, §4.15), `IsDoublingMeasure.{measure_ball_massRadius,
  measure_ball_lt_one_iff, strictMonoOn_measure_ball, tendsto_measure_ball_atTop}` (§4.6),
  `IsDoublingMeasure.continuous_measure_ball` (§4.13), `IsDoublingMeasure.lipschitzWith_massRadius` (start of §4,
  §4.6, §4.8), `massRadius_comparison` (start of §4: uniform lower bound for `ρ`).
- **M03** (`Integrals.lean`): `IsRhoSeparatedWith` (§4.8, §4.11–4.13), `isRhoSeparated_iff` (§4.13).
- **M04** (`Corona.lean`): `lemma11 Cd (fun _ ↦ 1) hε η hη`, both conjuncts (§4.13).
- **M07** (`Local.lean`): `exists_subseq_tendsto_fock Cd hp` (§4.14).
- **M11** (`Translations.lean`): `tau`, `pullback`, `pullbackDensity`, `transOp` (§3.2 and the statements);
  `pullback_densityMeasure`, `massRadius_pullback`, `massRadius_pullback_self_zero`, `IsRegularWeight.comp_tau`,
  `lemma22b`, `lemma22b_memFock`, `seqNorm_transOp`, `lemma23a_with`, `lemma23b_sampling_with`,
  `lemma23b_interpolating_with`, `densityQuot_pullback` (§4.15); `IsRegularWeight.of_isSubharmonicWeight` (§4.10
  step 5, §4.15); `exists_density_growth`, `potK`, `continuous_potK`, `isSubharmonicWeight_potK`,
  `tendstoLocallyUniformly_potK`, `exists_differentiable_re_eq` (§4.9–4.10). The wrappers of §4.15 are consumer-side
  restatements (M11's objects with `s = ρ(x)` and the measure `densityMeasure (pullbackDensity w x s)`); they do not
  duplicate M11 statements.
- **OC** (vendored): `OC.IsSubharmonicWeight.harmonicOnNhd_sub` (§4.10 step 4), `OC.IsSubharmonicWeight.add_harmonic`
  (§4.15), both with `isOpen_univ`.
- Mathlib: as listed in the header.

**For consumers.** M14 and M15 use `IsWeakLimit φ w Λ φ' w' Λ'` (the given weight, its density, the given set, then the
limit triple) and `IsWeakLimit.isRegularWeight (hφ) (h)`; M15 also `lemma26b (hφ) (hΛ) (h) (hD)`; all as stated in §5.

## 8. Implementation notes
- File order: §4.1–4.5 (sets) need only Mathlib and M01; §4.6–4.10 (weights) need M02 and M11; §4.13 needs M04 and the
  wrappers; §4.14 needs M01 and M07. If the file grows, split as `WeakLimits/Sets.lean`, `WeakLimits/Weights.lean`,
  `WeakLimits.lean`.
- `definition6_iff` is only a faithfulness check (no other module uses it).
- The wrappers (§4.15) are one or two lines each; prove them first, since §4.10–4.13 and M13 use them.
- ENNReal bookkeeping in §4.13: work with `densityQuot = # / μ(D)`, `0 < μ(D) < ∞`; `ENNReal.div_le_iff`,
  `mul_le_mul'`, `ENNReal.limsup_const_mul_of_ne_top`, `ENNReal.liminf_const_mul_of_ne_top`. The shift
  `r ↦ r ± 1` in `limsup`/`liminf` along `atTop` on `ℝ`: `Filter.map_add_atTop_eq`, `Filter.map_sub_atTop_eq`
  (`limsup (S ∘ (·+1)) atTop = limsup S (map (·+1) atTop)`). (`ENNReal.limsup_mul_le` needs a `CountableInterFilter`
  and does not apply to `atTop : Filter ℝ`; it is not used.)
- The Euclidean-separation-on-discs fact (start of §4) is used in §4.5, §4.13 and M13; prove it once as a private
  lemma (uses `massRadius_comparison`).

### 8.1 Implementation notes (formal proof, branch `impl/im-weak`)

All 33 declarations of `WeakLimits.lean` are proved; no frozen statement changed (besides the approved
`fockNorm_transl` change, `Measurable H`, NOTEBOOK I-02). Only `exists_subseq_tendsto_of_fockNorm_le` depends on
`sorryAx`, through M07's `exists_subseq_tendsto_fock` (sorry in the base of this branch, proved in main since).
The file was not split.

**Auxiliary lemmas** (all `private`, in `WeakLimits.lean`):
`TendstoLocallyUniformly.reindex` (reindex a locally uniform convergence along `Tendsto k l' l`),
`TendstoLocallyUniformly.tendsto_apply` (pointwise consequence), `densityMeasure_le_add_of_le`,
`tendsto_densityMeasure_of_tendstoUniformlyOn`, `tendsto_densityMeasure_ball` (masses of discs converge; no
measurability of the densities), `tendsto_massRadius_of_tendstoLocallyUniformly` (pointwise `ρ_i → ρ'`),
`integral_densityMeasure_of_continuous`, `tendsto_integral_mul_of_tendstoLocallyUniformly` (ε-estimate, valid for an arbitrary
filter: dominated convergence would need a countably generated filter), `finite_inter_closedBall_of_isRhoSeparatedWith`
(via M03 `countRho_le`), `encard_inter_closedBall_le_of_tendsto` and `le_encard_inter_closedBall_of_tendsto` (the two
counting inequalities of Lemma 26, for an arbitrary nontrivial filter), `tendsto_ofReal_one_add`.

**Upstream names actually used, in addition to §7.** M01: `exists_subseq_tendstoLocallyUniformly_of_lipschitz`
(local form, §4.10) and `tendstoLocallyUniformlyOn_of_tendsto_of_lipschitz` (§4.6), besides the `_closedBall` forms
(§4.3, §4.14). M02: `IsDoublingMeasure.{measure_ball_pos, measure_ball_lt_top, continuous_massRadius,
one_le_measure_ball_iff}`, `massRadius_nonneg`. M03: `countRho_le` (finiteness, §4.13). Mathlib: `Filter.limsup_comp`,
`Filter.liminf_comp`, `ENNReal.tsum_comp_le_tsum_of_injective`, `ENNReal.tsum_set_const`,
`Set.encard_le_encard_of_injOn`, `Filter.eventually_all_finite`, `IsCompact.exists_isMinOn`, `frontier_closedBall'`,
`hausdorffEDist_ne_top_of_nonempty_of_bounded`, `exists_dist_lt_of_hausdorffDist_lt'`,
`extraction_of_frequently_atTop`, `IsCompact.tendsto_subseq`, `ENNReal.le_div_iff_mul_le`, `ENNReal.div_le_iff`.
Not used: `EquicontinuousOn.tendsto_uniformOnFun_iff_pi`, `lintegral_withDensity_eq_lintegral_mul`,
`massRadius_pullback_self_zero` is used only through `massRadius_translDensity_zero`.

**Deviations from §4.**
- §4.1 (`definition6_iff`, ⇒): no case distinction on `K = ∅` is needed: `hausdorffDist_le_of_infDist` holds for
  empty sets (`infDist x ∅ = 0`). ⇐: `frontier_closedBall'` (any radius) and
  `hausdorffEDist_ne_top_of_nonempty_of_bounded`; for (W2) the disc `closedBall 0 (max R 0 + 1)` and `min ε 1`.
- §4.3: `d_n(z) = if Λs n ≠ ∅ then min 1 (infDist z (Λs n)) else 1` (`Metric.infDist`, not `infEDist`).
- §4.6: the locally uniform convergence of `ρ_i` is M01's `tendstoLocallyUniformlyOn_of_tendsto_of_lipschitz`
  (pointwise convergence + 1-Lipschitz); pointwise convergence via `measure_ball_lt_one_iff` and
  `one_le_measure_ball_iff` applied to `μ_i`. The case `l = ⊥` is treated separately (no `[l.NeBot]` in the statement).
- §4.7: `μ' ≠ 0` is obtained from `μ'(D(0, b)) = lim μ_i(D(0, b)) ≥ 1` (since `ρ_i(0) ≤ b`), not from the lower
  bound of `w_i(0)`. The Lipschitz condition in the boundary case `|z − ζ| = ρ'(z)` is obtained by a closure
  argument (the set where the inequality holds is closed and contains `D(z, ρ'(z))`; `closure_ball`) instead of the
  limit `t → 1`.
- §4.10 step 2: M01's *local* Arzelà–Ascoli `exists_subseq_tendstoLocallyUniformly_of_lipschitz`, on discs
  `D(x, min(c/2, 1))` with `c = a/(A(1 + (|x|+1)/a)^η) ≤ ρ_n` there (from `massRadius_comparison`); no cutting of
  segments. The limit weight is `potK q w'` itself.
- §4.13: fixed discs instead of moving radii. Upper count: `#(Λ' ∩ D̄_*^r(z)) ≤ S(r+1) · μ'(D_*^{r+2}(z))` (the
  partners lie in `D̄_n^{r+1}(z)` and `D_n^{r+1}(z) ⊆ D_*^{r+2}(z)` eventually); lower count:
  `I(r−1) · μ'(D_*^{r−2}(z)) ≤ #(Λ' ∩ D̄_*^r(z))` (`D_*^{r−2}(z) ⊆ D_n^{r−1}(z)` eventually). Hence Lemma 11 (M04) is
  applied with `ε(r) = 2` (first conjunct for (a), second for (b)), for `r ≥ max(R₀, 1)`, resp. `max(R₀, 3)`.
  Only the convergence of the masses of fixed discs (`tendsto_densityMeasure_ball`) is needed. The Euclidean
  separation used for the injectivity of the partner maps comes from the minimum of `ρ'` on a compact disc (for
  `Λ'`) and from the uniform convergence `ρ_n → ρ'` on a compact disc (for `Λ_n`); `massRadius_comparison` is not
  used there. Finiteness of `Λ' ∩ D̄_*^r(z)`: M03 `countRho_le`. The final limit `η → 0` is taken along `𝓝[>] 0`
  (`ENNReal.Tendsto.mul_const`), and the shifts `r ↦ r ± 1` by `Filter.limsup_comp`/`liminf_comp` with
  `Filter.map_add_atTop_eq`/`map_sub_atTop_eq`.
- §4.14: the bound of the finitely many `f_n`, `n < N_R`, is `∑_{n < N_R} |B_n|`.

**[NOTEBOOK] candidates.** None beyond W-1–W-9. (The proof of Lemma 26 works with fixed discs and
`ε(r) = 2` in Lemma 11; this is a simplification of the bookkeeping, not a correction.)

**Unused hypotheses of frozen statements.** None (the build has no linter warnings).
