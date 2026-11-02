# M12 — Weak limits (§3.5)

**Lean files:** `MarcoMassanedaOrtega/WeakLimits.lean` (this module),
`MarcoMassanedaOrtega/Interface/WeakLimits.lean` (PROVISIONAL definitions owned by M11 / `Basic.lean`,
see §7).

**Paper:** §3.5, pp. 888–890: Definition 6, Definition 7, Lemma 24, Corollary 25, the set `W(Λ, φ)`, Lemma 26.
Also the kernel `κ` of §3.4, p. 886 (used in the proof of Lemma 24).

**Statements covered:** `TendstoCompactwise` (Def. 6), `definition6_iff`, `IsWeakLimitSet` (Def. 7), `TendstoWeak`,
`IsWeakLimit` (`W(Λ, φ)`), `exists_subseq_tendsto_of_isRegularWeight` (Lemma 24, general form), `lemma24`,
`corollary25`, `lemma26_upperDensity_le`, `lemma26_lowerDensity_le`, `lemma26a`, `lemma26b`; auxiliary:
`TendstoCompactwise.{comp, union, exists_tendsto, eventually_tsum_le}`, `exists_subseq_tendstoCompactwise`,
`TendstoWeak.comp`, `tendstoLocallyUniformly_massRadius`, `isRegularWeight_of_tendsto`,
`isRhoSeparatedWith_of_tendstoWeak`, `exists_potential_tendstoLocallyUniformly`,
`IsWeakLimit.{isRegularWeight, isRhoSeparatedWith, add_re, isWeakLimitSet}`,
`exists_subseq_tendsto_of_norm_mul_exp_le`, `exists_subseq_tendsto_of_fockNorm_le`.

**Depends on.**
- M00: `IsRegularWeight`, `densityMeasure`, `massRadius`, `rhoBall`, `densityQuot`, `upperDensity`, `lowerDensity`,
  `criticalDensity`, `MemFock`, `fockNorm`, `IsSubharmonicWeight`.
- M01 (`Foundations/NormalFamily.lean`, proved): `exists_subseq_tendstoLocallyUniformly_of_differentiable` (Montel,
  sequential), `exists_subseq_tendstoLocallyUniformly_of_lipschitz_closedBall` (Arzelà–Ascoli for maps `ℂ → ℝ`).
  Vendored: `OC.IsSubharmonicWeight.harmonicOnNhd_sub` (same Laplacian ⇒ difference harmonic),
  `OC.integral_log_norm_sub_mul_laplacian` (`∫ log|z−ζ| Δχ(z) dm(z) = 2π χ(ζ)`), `OC.IsSubharmonicWeight.integrable_mul`.
- M02 (`Doubling/Basic.lean`): `IsDoublingMeasure.{massRadius_pos, measure_ball_massRadius, measure_ball_lt_one_iff,
  strictMonoOn_measure_ball, continuous_measure_ball, lipschitzWith_massRadius, measure_ball_lt_top}`,
  `IsDoublingWeight.isDoublingMeasure`, `massRadius_comparison`, `corollary3`.
- M03 (`Integrals.lean`): `IsRhoSeparatedWith`, `isRhoSeparated_iff`, `IsRhoSeparatedWith.mono`.
- M04 (agent "geom"): Lemma 11, quantitative form (`lemma11_quant`, §7).
- M07 (agent "analytic"): Lemma 19(a), local and uniform (`lemma19a_local`, §7).
- M11 (agent "regular"): `scaledTransl`, `translSet`, `translDensity`, `IsRegularWeight.transl`,
  `massRadius_translDensity_zero`, `isRhoSeparatedWith_transl_iff`, `densityQuot_transl` (§7).
- Mathlib (checked with `grep` in `.lake/packages/mathlib/Mathlib`): `Metric.hausdorffDist_le_of_infDist`,
  `Metric.exists_dist_lt_of_hausdorffDist_lt`, `Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded`,
  `frontier_closedBall`, `nonempty_frontier_iff`, `exists_mem_frontier_infDist_compl_eq_dist`,
  `finite_approx_of_totallyBounded`, `StrictMono.tendsto_atTop`, `TendstoLocallyUniformly.comp`,
  `TendstoLocallyUniformly.tendsto_comp`, `tendstoLocallyUniformlyOn_iff_forall_isCompact` (with `isOpen_univ`),
  `tendstoLocallyUniformlyOn_univ`,
  `tendstoLocallyUniformly_iff_forall_tendsto`, `EquicontinuousOn.tendsto_uniformOnFun_iff_pi`,
  `ContinuousMap.tendsto_iff_tendstoLocallyUniformly`, `InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_univ_re_eq`,
  `lintegral_liminf_le`, `lintegral_withDensity_eq_lintegral_mul`, `ENNReal.limsup_mul_le`, `Filter.map_add_atTop_eq`,
  `Finset.exists_max_image`, `differentiableOn_dslope`.

**Used by:** M13 (`SampInt.lean`, `NoSampInt.lean`: Proposition 28, Lemma 29, Corollary 30, Lemma 33), M14
(Theorem 36(b): weak limits of `(1+ε_n)φ`, Lemma 38: weak limits of nets), M15 (§5: Lemma 26(b), Corollary 30),
M18 (via Lemma 33).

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
  `log(1 − x)`, `P_q(x) = −∑_{k ≤ q} x^k/k` (already the linear terms give `−2 Re(z/ζ)` as printed).
- **[NOTEBOOK] W-3 (T), p. 889 (= B8).** `|κ(z, ζ)| ≲ (R/|ζ|)^q` and the bound for `I₁` need the exponent `q + 1`
  (Taylor remainder of order `q`); with `q` the integral `I₁` converges only if `q > 2η + 2`, while `q > 2η + 1` is
  assumed. With `q + 1` the assumption is exactly right.
- **[NOTEBOOK] W-4 (T/G), p. 889 (= B38).** In `I₂` the integral `∫_{D(0,t)} |log|z−ζ/ζ|| dm(ζ) ≤ C(t)` is garbled:
  it should be `∫_{D(0,1)} |log|(z − ζ)/ζ|| dm(ζ) ≤ C(R)` for `z ∈ D(0, R)`. Moreover the term
  `log|1 − z/ζ|` on `1 ≤ |ζ| ≤ t` is missing from the bound of `I₂` (it is bounded by
  `|log|z − ζ|| + log t`, integrable uniformly in `z ∈ D(0,R)`); harmless.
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
  `ε(r) = 1` suffices (Lemma 11 with `ε(r) = 1`).

## 2. Overview

A weak limit is a triple `(Λ*, φ*, w*)`: a set, a weight, and the density of its Laplacian (`Δφ* = w* dm`). It is
obtained from the translates of a regular weight `(φ, w)` and a set `Λ` along a sequence `x_n`:
- the sets `Λ_{x_n} = τ_{x_n}⁻¹(Λ)` converge compactwise to `Λ*`;
- the weights `φ ∘ τ_{x_n} − Re H_n` converge locally uniformly to `φ*`;
- the densities `w_{x_n} = ρ(x_n)² w ∘ τ_{x_n}` converge locally uniformly to `w*`.
Lemma 24 is the compactness of the weights, `exists_subseq_tendstoCompactwise` the compactness of the sets, Corollary 25
puts them together. §4 (M13) uses this module through: the regularity and separation of limits, the convergence of
`ρ`, sums over compacts, and normal families for varying weights.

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
- counting functions: the two counting inequalities in the proof of Lemma 26 (§4.10);
- separation of the limit: `isRhoSeparatedWith_of_tendstoWeak`.

### 3.2 Translates, the set `W(Λ, φ)`, and the coordination with M11
**Proposal for M11 (Translations).** For a regular weight `(φ, w)` with `μ = w dm`:
- `scaledTransl μ x z = x + ρ_μ(x) z` (`τ_x`), `translSet μ x Λ = τ_x⁻¹' Λ` (`Λ_x`),
  `translDensity w x z = ρ(x)² w(τ_x z)` (`w_x`, the density of `Δ(φ∘τ_x)`);
- a **translate of `φ` by `x`** is any `φ ∘ τ_x − Re H` with `H` entire; its Laplacian is `w_x dm`, and
  `T^H_x f = (f ∘ τ_x) e^{−H}` is an isometry `F^p_φ → F^p_{φ∘τ_x − Re H}` (Lemma 22(b) with `H` in place of `H_x`;
  the proof does not depend on the choice of `H`, because `|e^{−H}| e^{Re H} = 1`);
- the paper's canonical translate `φ_x = K[w_x] − K[w_x](0)` is the case `H = H_x`. M11 may still define it, but
  §4 never needs the normalisation.

Exact Lean statements requested from M11 are in §7 (`IsRegularWeight.transl`, `fockNorm_transl`, `seqNorm_transl`,
`isSamplingWith_transl_iff`, `isInterpolatingWith_transl_iff`, `isRhoSeparatedWith_transl_iff`, `densityQuot_transl`,
`massRadius_translDensity`, `massRadius_translDensity_zero`).

**`W(Λ, φ)`.** `IsWeakLimit φ w Λ Λ' φ' w'` holds iff for some `x : ℕ → ℂ` and entire `H : ℕ → ℂ → ℂ`,
`TendstoWeak (Λ_{x_n}) (φ ∘ τ_{x_n} − Re H_n) (w_{x_n}) atTop Λ' φ' w'`.

*Equivalence with the paper.* If `φ_{x_n} → φ*` (canonical), take `H_n = H_{x_n}`: the paper's `W` is contained in
ours. Conversely, if `φ∘τ_{x_n} − Re H_n → φ'` and `w_{x_n} → w'`, then by the proof of Lemma 24 the canonical
`φ_{x_n}` converge to some `φ₀` with `Δφ₀ = w'`, and `φ' − φ₀ = lim Re(H_{x_n} − H_n)` is harmonic, `= Re G` with `G`
entire. So our `W` is the paper's `W` closed under `φ* ↦ φ* + Re G`. Everything stated about `W` is invariant under
this change: `f ↦ f e^{G}` is an isometry `F^p_{φ*} → F^p_{φ* + Re G}` and of the `ℓ^p` spaces, so sampling,
interpolation and uniqueness are unchanged, and the Laplacian (hence the densities) is unchanged
(`IsWeakLimit.add_re` records that our `W` is closed under the change). The theorems are therefore equivalent to the
printed ones.

**How translations of `(1+ε)φ` are handled** (Lemma 29, Theorem 36(b), M14). Translate with `τ_x = τ^φ_x` (the scale of
`φ`, *not* of `(1+ε)φ`) and use `T f = (f ∘ τ_x) e^{−(1+ε)H}`. Then
`|T f(z)| e^{−(1+ε)(φ(τ_x z) − Re H(z))} = |f(τ_x z)| e^{−(1+ε)φ(τ_x z)}`, so `T` is an isometry of `F^∞_{(1+ε)φ}` onto
`F^∞_{(1+ε)(φ∘τ_x − Re H)}` and of `ℓ^∞_{(1+ε)φ}(Λ)` onto `ℓ^∞_{(1+ε)(φ∘τ_x − Re H)}(Λ_x)`. For `p = ∞` the measure
plays no role, so no rescaling is needed; only `p = ∞` occurs in Lemma 29 and Theorem 36(b). If `(φ∘τ_{x_n} − Re H_n,
w_{x_n}) → (φ', w')` and `ε_n → 0`, then `(1+ε_n)(φ∘τ_{x_n} − Re H_n) → φ'` locally uniformly, and the limit
`(Λ', φ', w')` is in `W(Λ, φ)` with the same `x_n, H_n`. (The paper translates by `τ^{(1+ε_n)φ}` and writes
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
doubling weight); if `ρ_n(0) → 0` they blow up at `0`. Translates have `ρ_{w_x}(0) = 1`.

### 3.5 Normal families for varying weights
The paper uses "Montel" for functions in `F^p_{φ_n}` with `φ_n` varying (Lemma 29, Theorem 36(b), Proposition 28(b)
after our simplification). We provide it once: `exists_subseq_tendsto_of_norm_mul_exp_le` (sup bound, any continuous
limit weight), and `exists_subseq_tendsto_of_fockNorm_le` (bounded in `F^p_{φ_n}`; limit in `F^p_{φ'}` with norm
`≤ liminf`, Fatou).

## 4. Detailed proofs

Notation. For a regular weight `(φ_n, w_n)`: `μ_n = densityMeasure w_n`, `ρ_n = massRadius μ_n`, `σ_n = sigmaMeasure μ_n`;
same with `'` for the limit. Constants from M02 for the doubling constant `Cd`: `(A_c, δ_c, η_c)` of
`massRadius_comparison Cd`:
`ρ(ζ) ≤ A_c ρ(z) (1 + |z−ζ|/ρ(z))^{1−δ_c}` and `ρ(z) ≤ A_c ρ(ζ) (1 + |z−ζ|/ρ(z))^{η_c}`.

**Uniform lower bound for `ρ` (used repeatedly).** If `μ` is doubling with constant `Cd` and `ρ(0) ≥ a > 0`, then for
all `z`
`ρ(z) ≥ c_a(|z|) := a / (A_c (1 + |z|/a)^{η_c})`.
*Proof.* Second inequality with `(z, ζ) := (0, z)`: `ρ(0) ≤ A_c ρ(z)(1 + |z|/ρ(0))^{η_c}`, so
`ρ(z) ≥ ρ(0)/(A_c(1 + |z|/ρ(0))^{η_c})`; the right side is increasing in `ρ(0)`, so `≥` its value at `a`. ∎
Similarly `ρ(z) ≤ A_c b (1 + |z|/b)^{1−δ_c}·(1 + |z|/a)^{…}` — we only need the cruder `ρ(z) ≤ ρ(0) + |z| ≤ b + |z|`
(1-Lipschitz, (6)).

**Euclidean separation on discs.** If moreover `Λ` is `ρ`-separated with constant `δ > 0`, then for `a ≠ a'` in
`Λ ∩ closedBall 0 R`: `|a − a'| ≥ δ max(ρ(a), ρ(a')) ≥ s_R := δ c_a(R)`. In particular `Λ ∩ closedBall 0 R` is
finite (at most `(2R/s_R + 1)²` points; or `IsRhoSeparatedWith.countable` plus a packing argument).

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
Immediate: `Tendsto k l' l` pulls "eventually" statements back (`Tendsto.eventually`); for `TendstoWeak` also
`TendstoLocallyUniformly.comp`. For the union, (W1) for `z ∈ Λ' ∪ Λ''` from the corresponding part; (W2) is the
conjunction (`Filter.Eventually.and`) of (W2) for both families.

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
*Masses of balls.* Fix `z`, `r > 0` and `θ > 0`. By `tendstoLocallyUniformlyOn_iff_forall_isCompact` (on `univ`, via `tendstoLocallyUniformlyOn_univ`) applied to the compact
`closedBall z r`, eventually `|w_i − w'| ≤ θ` there, hence `ofReal w_i ≤ ofReal w' + ofReal θ` and conversely, and
(`withDensity_apply`, `lintegral_mono`, `lintegral_add_right` with a constant)
`μ_i(D(z, r)) ≤ μ'(D(z, r)) + ofReal θ · vol(D(z, r))`, `μ'(D(z, r)) ≤ μ_i(D(z, r)) + ofReal θ · vol(D(z, r))`.
(No measurability of `w_i` is needed for these inequalities.) Since `μ'(D(z,r)) < ∞`
(`IsDoublingMeasure.measure_ball_lt_top`), `μ_i(D(z, r)) → μ'(D(z, r))` along `l`.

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

### 4.9 `exists_potential_tendstoLocallyUniformly` (the kernel `K_q`, corrected)
Hypotheses: `w_n` continuous, `0 ≤ w_n(z) ≤ A(1+|z|)^s`, `w_n → w'` locally uniformly. Then `0 ≤ w' ≤ A(1+|z|)^s`.
Fix an integer `q ≥ 0` with `q > s + 1`.

*Kernel.* For `ζ ≠ 0`:
`κ(z, ζ) := (1/2π) [log|1 − z/ζ| + 1_{|ζ| ≥ 1} Re ∑_{k=1}^{q} (z/ζ)^k / k]` (`κ(z, 0) := (1/2π) log|z|`, a null set).
(This is the corrected kernel of p. 886, W-2.) Since `log|1 − x| = −Re ∑_{k ≥ 1} x^k/k` for `|x| < 1`:
for `|ζ| ≥ max(1, 2R)` and `|z| ≤ R`, `|κ(z,ζ)| ≤ (1/2π) ∑_{k > q} |z/ζ|^k/k ≤ (1/π)(R/|ζ|)^{q+1}` (W-3).
For `|ζ| < max(1, 2R) =: t₀` and `|z| ≤ R`:
`|κ(z,ζ)| ≤ (1/2π)(|log|z−ζ|| + |log|ζ|| + ∑_{k ≤ q} R^k/k)` (the last term only for `|ζ| ≥ 1`).
Hence, with `k_R(ζ) := sup_{|z| ≤ R} |κ(z, ζ)|`: `k_R ∈ L¹_loc` uniformly — `sup_{|z|≤R} ∫_{D(0,t)} |κ(z,ζ)| dm(ζ) ≤ C(R,t)`
(`∫_{D(0,t)} |log|z − ζ|| dm(ζ) ≤ C(R, t)` uniformly in `|z| ≤ R`: `OC.integrableOn_log_norm_sub_uniform`; this is the
corrected W-4) — and `∫_{|ζ| ≥ t} (R/|ζ|)^{q+1} A(1+|ζ|)^s dm(ζ) ≤ C' R^{q+1} t^{s+1−q} → 0` as `t → ∞`
(polar coordinates; `q + 1 − s > 2`).

*Potentials.* `ψ_n(z) := ∫ κ(z,ζ) w_n(ζ) dm(ζ)`, `ψ'(z) := ∫ κ(z,ζ) w'(ζ) dm(ζ)` (absolutely convergent by the bounds).
- *Locally uniform convergence.* For `|z| ≤ R` and `t ≥ t₀`:
  `|ψ_n(z) − ψ'(z)| ≤ C(R,t) sup_{D̄(0,t)} |w_n − w'| + 2(1/π) ∫_{|ζ| ≥ t} (R/|ζ|)^{q+1} A(1+|ζ|)^s dm(ζ)`.
  Given `θ > 0` choose `t` with the second term `< θ/2`, then `n` large with the first `< θ/2`.
- *Continuity* of `ψ_n`, `ψ'`: dominated convergence in `z` on `|z| ≤ R` (domination by `k_R(ζ)|w(ζ)|`, integrable),
  continuity of `z ↦ κ(z,ζ)` for `ζ ≠ z`, and `{ζ = z}` null.
- *Laplacian.* For a test function `χ` with support in `D(0,R)`: by Fubini (the double integral
  `∫∫ |κ(z,ζ)| |w(ζ)| |Δχ(z)|` is finite by the bounds),
  `∫ ψ Δχ dm = ∫ w(ζ) [∫ κ(z,ζ) Δχ(z) dm(z)] dm(ζ)`, and for `ζ ≠ 0`
  `∫ κ(z,ζ) Δχ(z) dm(z) = (1/2π)∫ log|z−ζ| Δχ(z) dm(z) − (1/2π) log|ζ| ∫ Δχ + (1/2π) 1_{|ζ|≥1} Re ∑_k ζ^{-k}k^{-1} ∫ z^k Δχ(z) dm(z) = χ(ζ)`,
  by `OC.integral_log_norm_sub_mul_laplacian` (`∫ log|z−ζ| Δχ = 2πχ(ζ)`), `∫ Δχ = 0` and
  `∫ z^k Δχ = ∫ Δ(z^k) χ = 0` (Green; `z^k` is harmonic). So `∫ ψ Δχ = ∫ χ w = ∫ χ d(densityMeasure w)` (`w ≥ 0`).
  With continuity and local finiteness, `IsSubharmonicWeight univ ψ (densityMeasure w)`. ∎

### 4.10 `exists_subseq_tendsto_of_isRegularWeight` (Lemma 24, general form)
Hypotheses: `(φ_n, w_n)` regular with `Cd, K`; `a ≤ ρ_n(0) ≤ b`, `a > 0`.
1. *Uniform bounds.* By the uniform lower bound, `ρ_n(z) ≥ c_a(|z|)` for all `n, z`. Hence
   `0 < w_n(z) ≤ K/c_a(|z|)² ≤ A_w (1 + |z|)^{2η_c}` with `A_w := K A_c² a⁻² max(1, a⁻¹)^{2η_c}`.
2. *Equi-Lipschitz on discs.* On `closedBall 0 R` put `c := c_a(R)`. For `y, y'` in the ball with
   `dist y y' ≤ c ≤ ρ_n(y)`: `|w_n(y) − w_n(y')| ≤ K dist y y'/c³`. For general `y, y'` in the (convex) ball, cut the
   segment into `m` pieces of length `≤ c`; the triangle inequality gives `|w_n(y) − w_n(y')| ≤ (K/c³) dist y y'`.
   With 1. (`B_R := A_w (1+R)^{2η_c}`), `exists_subseq_tendstoLocallyUniformly_of_lipschitz_closedBall` (M01) gives
   `ns` strictly monotone and a continuous `w'` with `w_{ns k} → w'` locally uniformly.
3. *Potentials.* §4.9 applied to `w_{ns k}` (continuous, `≥ 0`, bound 1. with `s = 2η_c`) gives
   `ψ_k → ψ'` locally uniformly with `IsSubharmonicWeight univ ψ_k μ_{ns k}` and `IsSubharmonicWeight univ ψ' μ'`.
4. *Harmonic corrections.* `IsSubharmonicWeight univ φ_{ns k} μ_{ns k}` (from regularity) and the same for `ψ_k`, so
   `φ_{ns k} − ψ_k` is harmonic on `ℂ` (`OC.IsSubharmonicWeight.harmonicOnNhd_sub`), hence `= Re H_k` for an entire `H_k`
   (`InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_univ_re_eq`; analytic ⇒ differentiable). Then
   `φ_{ns k} − Re H_k = ψ_k → ψ' =: φ'`.
5. *Regularity of the limit.* `isRegularWeight_of_tendsto` with `φs k := φ_{ns k} − Re H_k` — these are regular with the
   same `w_{ns k}`, `Cd`, `K` (subtracting a harmonic function does not change the Laplacian:
   `OC.IsSubharmonicWeight.add_harmonic`, with `−Re H_k`) — and `b`. So `(φ', w')` is regular with `Cd, K`.
6. *`ρ`.* `tendstoLocallyUniformly_massRadius` (§4.6). ∎

`lemma24` (translates): apply the general form to `φ_n := φ ∘ τ_{x_n}`, `w_n := w_{x_n}`: regular with `Cd, K`
(`IsRegularWeight.transl` with `H = 0`, M11) and `ρ_n(0) = 1` (`massRadius_translDensity_zero`, M11), so `a = b = 1`. ∎

### 4.11 `corollary25`
Apply `lemma24` to `z`: `ns₁, H, φ', w'`. Apply `exists_subseq_tendstoCompactwise` to `k ↦ translSet μ (z (ns₁ k)) Λ`:
`ns₂, Λ'`. Put `ns := ns₁ ∘ ns₂`, `H' := H ∘ ns₂`. The convergences of weights and densities along `ns₂` follow by
composition with `StrictMono.tendsto_atTop`, so `TendstoWeak` holds along `ns`. Separation: the translates are
`δ`-separated for their own `ρ` (`isRhoSeparatedWith_transl_iff`, M11) and regular (`IsRegularWeight.transl`), so
`isRhoSeparatedWith_of_tendstoWeak` (with `hreg'` from `lemma24`) gives that `Λ'` is `δ`-separated for `μ'`. ∎

### 4.12 Properties of `IsWeakLimit`
- `isRegularWeight`: from `h` get `x, H` and `TendstoWeak`. The translates `(φ∘τ_{x_n} − Re H_n, w_{x_n})` are regular
  with `Cd, K` (`IsRegularWeight.transl`) and `ρ_{w_{x_n}}(0) = 1`; apply `isRegularWeight_of_tendsto` with `b = 1`.
- `isRhoSeparatedWith`: as in §4.11, with `isRegularWeight` for `hreg'`.
- `add_re`: replace `H_n` by `H_n − G` (entire); `φ∘τ − Re(H_n − G) = (φ∘τ − Re H_n) + Re G → φ' + Re G`.
- `isWeakLimitSet`: forget the weights.

### 4.13 Lemma 26 (`lemma26_upperDensity_le`, `lemma26_lowerDensity_le`, `lemma26a`, `lemma26b`)
Setting: `IsWeakLimit φ w Λ Λ' φ' w'` with `x, H`; `Λ_n := translSet μ (x n) Λ`, `μ_n := densityMeasure (w_{x_n})`,
`ρ_n`, and `μ' := densityMeasure w'`, `ρ'`. `Λ` is `δ`-separated, `δ > 0` (`isRhoSeparated_iff`); so are all `Λ_n`
(for `μ_n`) and `Λ'` (for `μ'`, §4.12). `(φ', w')` is regular with `Cd, K`; so `μ'` is doubling with `Cd`.
Write `D_n^t(z) := D(z, tρ_n(z))`, `D_*^t(z) := D(z, tρ'(z))`, closed versions with a bar.

*Translation invariance (M11, `densityQuot_transl`):* `densityQuot μ_n Λ_n t z = densityQuot μ Λ t (τ_{x_n} z)`. Hence
with `S(t) := ⨆_ζ densityQuot μ Λ t ζ` and `I(t) := ⨅_ζ densityQuot μ Λ t ζ`:
`I(t) ≤ densityQuot μ_n Λ_n t z ≤ S(t)` for all `n, z, t`.

*Masses with moving radii.* For fixed `z, t > 0`: `μ_n(D_n^t(z)) → μ'(D_*^t(z))`. Indeed `ρ_n(z) → ρ'(z)` (§4.6) and
`|μ_n(D(z, tρ_n(z))) − μ'(D(z, tρ'(z)))| ≤ |μ_n(D(z, tρ_n(z))) − μ'(D(z, tρ_n(z)))| + |μ'(D(z, tρ_n(z))) − μ'(D(z, tρ'(z)))|`;
the first term is `≤ ofReal θ · vol(D(z, 2tρ'(z)))` eventually (uniform convergence of densities on
`closedBall z (2tρ'(z))`), the second tends to `0` (`IsDoublingMeasure.continuous_measure_ball` /
`continuousOn_measure_ball`).

*Lemma 11 (M04).* `lemma11_quant Cd`: `μ'(D_*^{r+t}(z)) ≤ (1 + A₁₁ (t/r)^{γ₁₁}) μ'(D_*^r(z))` for `0 ≤ t ≤ r`.

**Upper counting inequality.** Fix `r ≥ 1`, `z`. Let `Z := Λ' ∩ D̄_*^r(z)`: finite (separated, bounded), say
`Z = {z_1, …, z_N}`, pairwise at distance `≥ s > 0`. By (W1), eventually each `z_j` has `a_j ∈ Λ_n` with
`dist a_j z_j < θ := min(s/3, ρ'(z)/2)`; the `a_j` are distinct, and `|a_j − z| ≤ rρ'(z) + θ ≤ (r+1)ρ_n(z)` as soon as
`ρ_n(z) ≥ ρ'(z) − θ/(r+1)`... precisely: eventually `ρ_n(z) ≥ (rρ'(z) + θ)/(r + 1)` because
`(rρ'(z) + θ)/(r+1) < ρ'(z)` (`θ < ρ'(z)`). So eventually
`N ≤ #(Λ_n ∩ D̄_n^{r+1}(z)) = densityQuot μ_n Λ_n (r+1) z · μ_n(D_n^{r+1}(z)) ≤ S(r+1) · μ_n(D_n^{r+1}(z))`
(in `ℝ≥0∞`, `0 < μ_n(D) < ∞`). Letting `n → ∞`: `N ≤ S(r+1) · μ'(D_*^{r+1}(z))` (if `S(r+1) = ∞` trivial; otherwise
multiplication by a finite constant is continuous). Dividing,
`densityQuot μ' Λ' r z ≤ S(r+1) · μ'(D_*^{r+1}(z))/μ'(D_*^r(z)) ≤ S(r+1)(1 + A₁₁ r^{−γ₁₁})` (Lemma 11 with `t = 1 ≤ r`).
Take `⨆_z`: `T(r) := ⨆_z densityQuot μ' Λ' r z ≤ S(r+1)(1 + A₁₁ r^{−γ₁₁})` for `r ≥ 1`.

*Conclusion for `D⁺`.* `upperDensity μ' Λ' = limsup_{r→∞} T(r) ≤ limsup (S(r+1) · (1 + A₁₁r^{−γ₁₁}))
≤ limsup S(r+1) · limsup (1 + A₁₁ r^{−γ₁₁})` (`ENNReal.limsup_mul_le`) `= limsup S(r+1) · 1 = upperDensity μ Λ`
(`map (· + 1) atTop = atTop`, `Filter.map_add_atTop_eq`). ∎ `lemma26_upperDensity_le`.

**Lower counting inequality.** Fix `r ≥ 2`, `z`. Let `R₀ := |z| + rρ'(z) + 1`, `s := ` the eventual Euclidean separation
of `Λ_n` on `closedBall 0 R₀` (from `δ` and `ρ_n ≥ c_1(R₀)`, uniform bound with `ρ_n(0) = 1`), and
`θ := min(s/3, ρ'(z)/2)`. Eventually: (W2) with `R₀, θ`; `ρ_n(z) ≤ (rρ'(z) − θ)/(r − 1)` (possible since
`(rρ'(z) − θ)/(r−1) > ρ'(z)`); `D̄_n^{r−1}(z) ⊆ closedBall 0 R₀`. Then each `a ∈ Λ_n ∩ D̄_n^{r−1}(z)` has
`π(a) ∈ Λ'` with `dist a π(a) < θ`, and `|π(a) − z| ≤ (r−1)ρ_n(z) + θ ≤ rρ'(z)`, i.e. `π(a) ∈ D̄_*^r(z)`; `π` is
injective (two preimages would be `< 2θ < s` apart). So
`#(Λ' ∩ D̄_*^r(z)) ≥ #(Λ_n ∩ D̄_n^{r−1}(z)) ≥ I(r−1) μ_n(D_n^{r−1}(z))` eventually, and in the limit
`≥ I(r−1) μ'(D_*^{r−1}(z))`. Dividing and using Lemma 11 at radius `r − 1` with `t = 1`:
`densityQuot μ' Λ' r z ≥ I(r−1) / (1 + A₁₁ (r−1)^{−γ₁₁})`. Take `⨅_z` and `liminf_{r→∞}`:
`lowerDensity μ' Λ' ≥ liminf I(r−1) · lim (1 + A₁₁(r−1)^{−γ₁₁})⁻¹ = lowerDensity μ Λ` (for every `c < liminf I` and
`θ' > 0`, eventually the right side is `≥ c(1 − θ')`). ∎ `lemma26_lowerDensity_le`.

`lemma26a`/`lemma26b`: `D⁺_{μ'}(Λ') ≤ D⁺_μ(Λ) < 1/2π`, resp. `1/2π < D⁻_μ(Λ) ≤ D⁻_{μ'}(Λ')`. ∎

### 4.14 Normal families
`exists_subseq_tendsto_of_norm_mul_exp_le`. *Local boundedness:* for a compact `L`, `φ'` is bounded on `L` (continuous)
and eventually `φ_n ≤ φ' + 1` on `L` (locally uniform convergence), so for `n ≥ N_L`,
`‖f_n‖ ≤ C e^{sup_L φ' + 1}` on `L`; the finitely many `f_n`, `n < N_L`, are continuous, hence bounded on `L`. So
`B(R) := sup_n sup_{closedBall 0 R} ‖f_n‖ < ∞` for every `R`. A continuous majorant: `M(z) := m(‖z‖)` with `m` the
piecewise linear function through `(k, B(k+1))`, `k ∈ ℕ` (made nondecreasing by taking running maxima). Montel
(`exists_subseq_tendstoLocallyUniformly_of_differentiable`, M01) gives `ns`, entire `g`, `f_{ns k} → g` locally uniformly.
The bound: `‖g z‖ e^{−φ'(z)} = lim ‖f_{ns k} z‖ e^{−φ_{ns k}(z)} ≤ C`. ∎

`exists_subseq_tendsto_of_fockNorm_le`. *Pointwise bound:* by `lemma19a_local` (M07, radius `1`, constant
`C₁₉ = C₁₉(Cd, p)`), `‖f_n z‖ e^{−φ_n(z)} ≤ C₁₉ ‖1_{D^1_n(z)} f_n e^{−φ_n}‖_{L^p(σ_n)} ≤ C₁₉ C` (the local norm is
`≤ fockNorm`; `C` finite). Apply the previous lemma (with `φ'` continuous from `hreg'`): `ns`, `g` entire,
`f_{ns k} → g` locally uniformly. *Fatou:* `ρ_{ns k} → ρ'` pointwise (§4.6). For `p < ∞`,
`fockNorm φ' μ' p g ^ p = ∫⁻ ‖g e^{−φ'}‖ₑ^p ofReal(ρ'^{−2}) dm` (`lintegral_withDensity_eq_lintegral_mul`, `ρ'^{−2}`
continuous) and the integrands for `f_{ns k}` converge pointwise to the one for `g`; `lintegral_liminf_le` gives
`∫ … ≤ liminf ∫ …`, and `x ↦ x^{1/p}` is an order isomorphism of `ℝ≥0∞` commuting with `liminf`. For `p = ∞`,
`‖g z‖e^{−φ'(z)} = lim_k ‖f_{ns k} z‖ e^{−φ_{ns k}(z)} ≤ liminf_k fockNorm(f_{ns k})`; take `⨆_z`. Finally the liminf is
`≤ C < ∞`, so `MemFock φ' μ' p g`. ∎

## 5. Lean statements (verbatim copy of `WeakLimits.lean`, docstrings and proofs omitted)

```lean
-- WeakLimits.lean
variable {ι : Type*}

def TendstoCompactwise (Λs : ι → Set ℂ) (l : Filter ι) (Λ' : Set ℂ) : Prop :=
  (∀ z ∈ Λ', ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∃ a ∈ Λs i, dist a z < ε) ∧
    ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ a ∈ Λs i, ‖a‖ ≤ R → ∃ z ∈ Λ', dist a z < ε

theorem definition6_iff (Λs : ι → Set ℂ) (l : Filter ι) (Λ' : Set ℂ) :
    TendstoCompactwise Λs l Λ' ↔ ∀ K : Set ℂ, IsCompact K →
      Tendsto (fun i ↦ hausdorffDist (Λs i ∩ K ∪ frontier K) (Λ' ∩ K ∪ frontier K)) l (𝓝 0)

theorem TendstoCompactwise.comp {ι' : Type*} {Λs : ι → Set ℂ} {l : Filter ι} {Λ' : Set ℂ}
    (h : TendstoCompactwise Λs l Λ') {k : ι' → ι} {l' : Filter ι'} (hk : Tendsto k l' l) :
    TendstoCompactwise (Λs ∘ k) l' Λ'

theorem TendstoCompactwise.union {Λs Λs' : ι → Set ℂ} {l : Filter ι} {Λ' Λ'' : Set ℂ}
    (h : TendstoCompactwise Λs l Λ') (h' : TendstoCompactwise Λs' l Λ'') :
    TendstoCompactwise (fun i ↦ Λs i ∪ Λs' i) l (Λ' ∪ Λ'')

theorem exists_subseq_tendstoCompactwise (Λs : ℕ → Set ℂ) :
    ∃ (ns : ℕ → ℕ) (Λ' : Set ℂ), StrictMono ns ∧ IsClosed Λ' ∧
      TendstoCompactwise (Λs ∘ ns) atTop Λ'

theorem TendstoCompactwise.exists_tendsto {Λs : ℕ → Set ℂ} {Λ' : Set ℂ}
    (h : TendstoCompactwise Λs atTop Λ') {z : ℂ} (hz : z ∈ Λ') :
    ∃ a : ℕ → ℂ, Tendsto a atTop (𝓝 z) ∧ ∀ᶠ n in atTop, a n ∈ Λs n

theorem TendstoCompactwise.eventually_tsum_le {Λs : ι → Set ℂ} {l : Filter ι} {Λ' : Set ℂ}
    (h : TendstoCompactwise Λs l Λ') {R s : ℝ} (hs : 0 < s)
    (hsep : ∀ᶠ i in l, ∀ a ∈ Λs i, ∀ b ∈ Λs i, a ≠ b → ‖a‖ ≤ R + 1 → ‖b‖ ≤ R + 1 →
      s ≤ dist a b)
    (hfin : (Λ' ∩ closedBall 0 (R + 1)).Finite) {g : ι → ℂ → ℝ} {g' : ℂ → ℝ}
    (hg' : ContinuousOn g' (closedBall 0 (R + 1)))
    (hg : TendstoUniformlyOn g g' l (closedBall 0 (R + 1))) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∑' a : ↥(Λs i ∩ closedBall 0 R), ENNReal.ofReal (g i a) ≤
      ∑' z : ↥(Λ' ∩ closedBall 0 (R + 1)), ENNReal.ofReal (g' z) + ENNReal.ofReal η

structure TendstoWeak (Λs : ι → Set ℂ) (φs ws : ι → ℂ → ℝ) (l : Filter ι) (Λ' : Set ℂ)
    (φ' w' : ℂ → ℝ) : Prop where
  sets : TendstoCompactwise Λs l Λ'
  weight : TendstoLocallyUniformly φs φ' l
  density : TendstoLocallyUniformly ws w' l

theorem TendstoWeak.comp {ι' : Type*} {Λs : ι → Set ℂ} {φs ws : ι → ℂ → ℝ} {l : Filter ι}
    {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} (h : TendstoWeak Λs φs ws l Λ' φ' w') {k : ι' → ι}
    {l' : Filter ι'} (hk : Tendsto k l' l) :
    TendstoWeak (Λs ∘ k) (φs ∘ k) (ws ∘ k) l' Λ' φ' w'

def IsWeakLimitSet (μ : Measure ℂ) (Λ Λ' : Set ℂ) : Prop :=
  ∃ x : ℕ → ℂ, TendstoCompactwise (fun n ↦ translSet μ (x n) Λ) atTop Λ'

def IsWeakLimit (φ w : ℂ → ℝ) (Λ Λ' : Set ℂ) (φ' w' : ℂ → ℝ) : Prop :=
  ∃ (x : ℕ → ℂ) (H : ℕ → ℂ → ℂ), (∀ n, Differentiable ℂ (H n)) ∧
    TendstoWeak (fun n ↦ translSet (densityMeasure w) (x n) Λ)
      (fun n z ↦ φ (scaledTransl (densityMeasure w) (x n) z) - (H n z).re)
      (fun n ↦ translDensity w (x n)) atTop Λ' φ' w'

theorem tendstoLocallyUniformly_massRadius {ws : ι → ℂ → ℝ} {w' : ℂ → ℝ} {l : Filter ι}
    {Cd Cd' : ℝ≥0} (hd : ∀ i, IsDoublingMeasure (densityMeasure (ws i)) Cd)
    (hd' : IsDoublingMeasure (densityMeasure w') Cd') (hw : TendstoLocallyUniformly ws w' l) :
    TendstoLocallyUniformly (fun i ↦ massRadius (densityMeasure (ws i)))
      (massRadius (densityMeasure w')) l

theorem isRegularWeight_of_tendsto {φs ws : ι → ℂ → ℝ} {φ' w' : ℂ → ℝ} {l : Filter ι}
    [l.NeBot] {Cd : ℝ≥0} {K b : ℝ} (hreg : ∀ i, IsRegularWeight (φs i) (ws i) Cd K)
    (hb : ∀ᶠ i in l, massRadius (densityMeasure (ws i)) 0 ≤ b)
    (hφ : TendstoLocallyUniformly φs φ' l) (hw : TendstoLocallyUniformly ws w' l) :
    IsRegularWeight φ' w' Cd K

theorem isRhoSeparatedWith_of_tendstoWeak {Λs : ι → Set ℂ} {φs ws : ι → ℂ → ℝ}
    {l : Filter ι} [l.NeBot] {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K δ : ℝ}
    (hreg : ∀ i, IsRegularWeight (φs i) (ws i) Cd K) (hreg' : IsRegularWeight φ' w' Cd K)
    (hsep : ∀ i, IsRhoSeparatedWith (densityMeasure (ws i)) δ (Λs i))
    (h : TendstoWeak Λs φs ws l Λ' φ' w') :
    IsRhoSeparatedWith (densityMeasure w') δ Λ'

theorem exists_potential_tendstoLocallyUniformly {ws : ℕ → ℂ → ℝ} {w' : ℂ → ℝ}
    (hw : ∀ n, Continuous (ws n)) (hw0 : ∀ n z, 0 ≤ ws n z)
    (hlim : TendstoLocallyUniformly ws w' atTop) {A s : ℝ}
    (hA : ∀ n z, ws n z ≤ A * (1 + ‖z‖) ^ s) :
    ∃ (ψs : ℕ → ℂ → ℝ) (ψ' : ℂ → ℝ),
      (∀ n, IsSubharmonicWeight univ (ψs n) (densityMeasure (ws n))) ∧
      IsSubharmonicWeight univ ψ' (densityMeasure w') ∧ TendstoLocallyUniformly ψs ψ' atTop

theorem exists_subseq_tendsto_of_isRegularWeight (Cd : ℝ≥0) (K a b : ℝ) (ha : 0 < a)
    (φs ws : ℕ → ℂ → ℝ) (hreg : ∀ n, IsRegularWeight (φs n) (ws n) Cd K)
    (hρ : ∀ n, a ≤ massRadius (densityMeasure (ws n)) 0 ∧
      massRadius (densityMeasure (ws n)) 0 ≤ b) :
    ∃ (ns : ℕ → ℕ) (H : ℕ → ℂ → ℂ) (φ' w' : ℂ → ℝ), StrictMono ns ∧
      (∀ k, Differentiable ℂ (H k)) ∧ IsRegularWeight φ' w' Cd K ∧
      TendstoLocallyUniformly (fun k z ↦ φs (ns k) z - (H k z).re) φ' atTop ∧
      TendstoLocallyUniformly (fun k ↦ ws (ns k)) w' atTop ∧
      TendstoLocallyUniformly (fun k ↦ massRadius (densityMeasure (ws (ns k))))
        (massRadius (densityMeasure w')) atTop

theorem lemma24 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℕ → ℂ) :
    ∃ (ns : ℕ → ℕ) (H : ℕ → ℂ → ℂ) (φ' w' : ℂ → ℝ), StrictMono ns ∧
      (∀ k, Differentiable ℂ (H k)) ∧ IsRegularWeight φ' w' Cd K ∧
      TendstoLocallyUniformly
        (fun k z ↦ φ (scaledTransl (densityMeasure w) (x (ns k)) z) - (H k z).re) φ' atTop ∧
      TendstoLocallyUniformly (fun k ↦ translDensity w (x (ns k))) w' atTop ∧
      TendstoLocallyUniformly
        (fun k ↦ massRadius (densityMeasure (translDensity w (x (ns k)))))
        (massRadius (densityMeasure w')) atTop

theorem corollary25 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K δ : ℝ} (hφ : IsRegularWeight φ w Cd K)
    {Λ : Set ℂ} (hΛ : IsRhoSeparatedWith (densityMeasure w) δ Λ) (z : ℕ → ℂ) :
    ∃ (ns : ℕ → ℕ) (H : ℕ → ℂ → ℂ) (Λ' : Set ℂ) (φ' w' : ℂ → ℝ), StrictMono ns ∧
      (∀ k, Differentiable ℂ (H k)) ∧ IsRegularWeight φ' w' Cd K ∧
      IsRhoSeparatedWith (densityMeasure w') δ Λ' ∧
      TendstoWeak (fun k ↦ translSet (densityMeasure w) (z (ns k)) Λ)
        (fun k ζ ↦ φ (scaledTransl (densityMeasure w) (z (ns k)) ζ) - (H k ζ).re)
        (fun k ↦ translDensity w (z (ns k))) atTop Λ' φ' w'

theorem IsWeakLimit.isRegularWeight {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (h : IsWeakLimit φ w Λ Λ' φ' w') :
    IsRegularWeight φ' w' Cd K

theorem IsWeakLimit.isRhoSeparatedWith {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0}
    {K δ : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (hΛ : IsRhoSeparatedWith (densityMeasure w) δ Λ) (h : IsWeakLimit φ w Λ Λ' φ' w') :
    IsRhoSeparatedWith (densityMeasure w') δ Λ'

theorem IsWeakLimit.add_re {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ}
    (h : IsWeakLimit φ w Λ Λ' φ' w') {G : ℂ → ℂ} (hG : Differentiable ℂ G) :
    IsWeakLimit φ w Λ Λ' (fun z ↦ φ' z + (G z).re) w'

theorem IsWeakLimit.isWeakLimitSet {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ}
    (h : IsWeakLimit φ w Λ Λ' φ' w') : IsWeakLimitSet (densityMeasure w) Λ Λ'

theorem lemma26_upperDensity_le {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (hΛ : IsRhoSeparated (densityMeasure w) Λ)
    (h : IsWeakLimit φ w Λ Λ' φ' w') :
    upperDensity (densityMeasure w') Λ' ≤ upperDensity (densityMeasure w) Λ

theorem lemma26_lowerDensity_le {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (hΛ : IsRhoSeparated (densityMeasure w) Λ)
    (h : IsWeakLimit φ w Λ Λ' φ' w') :
    lowerDensity (densityMeasure w) Λ ≤ lowerDensity (densityMeasure w') Λ'

theorem lemma26a {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (hΛ : IsRhoSeparated (densityMeasure w) Λ)
    (h : IsWeakLimit φ w Λ Λ' φ' w') (hD : upperDensity (densityMeasure w) Λ < criticalDensity) :
    upperDensity (densityMeasure w') Λ' < criticalDensity

theorem lemma26b {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (hΛ : IsRhoSeparated (densityMeasure w) Λ)
    (h : IsWeakLimit φ w Λ Λ' φ' w') (hD : criticalDensity < lowerDensity (densityMeasure w) Λ) :
    criticalDensity < lowerDensity (densityMeasure w') Λ'

theorem exists_subseq_tendsto_of_norm_mul_exp_le {φs : ℕ → ℂ → ℝ} {φ' : ℂ → ℝ}
    (hφ' : Continuous φ') (hφ : TendstoLocallyUniformly φs φ' atTop) {f : ℕ → ℂ → ℂ}
    (hf : ∀ n, Differentiable ℂ (f n)) {C : ℝ}
    (hC : ∀ n z, ‖f n z‖ * Real.exp (-φs n z) ≤ C) :
    ∃ (ns : ℕ → ℕ) (g : ℂ → ℂ), StrictMono ns ∧ Differentiable ℂ g ∧
      TendstoLocallyUniformly (fun k ↦ f (ns k)) g atTop ∧
      ∀ z, ‖g z‖ * Real.exp (-φ' z) ≤ C

theorem exists_subseq_tendsto_of_fockNorm_le {φs ws : ℕ → ℂ → ℝ} {φ' w' : ℂ → ℝ}
    {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hreg : ∀ n, IsRegularWeight (φs n) (ws n) Cd K) (hreg' : IsRegularWeight φ' w' Cd K)
    (hφ : TendstoLocallyUniformly φs φ' atTop) (hw : TendstoLocallyUniformly ws w' atTop)
    {f : ℕ → ℂ → ℂ} (hf : ∀ n, MemFock (φs n) (densityMeasure (ws n)) p (f n)) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hfC : ∀ n, fockNorm (φs n) (densityMeasure (ws n)) p (f n) ≤ C) :
    ∃ (ns : ℕ → ℕ) (g : ℂ → ℂ), StrictMono ns ∧ MemFock φ' (densityMeasure w') p g ∧
      TendstoLocallyUniformly (fun k ↦ f (ns k)) g atTop ∧
      fockNorm φ' (densityMeasure w') p g ≤
        liminf (fun k ↦ fockNorm (φs (ns k)) (densityMeasure (ws (ns k))) p (f (ns k))) atTop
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

## 7. Interface: needed from other modules

The definitions used to *state* this module are provisional copies in `MarcoMassanedaOrtega/Interface/WeakLimits.lean`
(marked `-- PROVISIONAL`): `scaledTransl`, `translSet`, `translDensity` (M11), `IsSamplingWith`, `IsInterpolatingWith`
(should move to `Basic.lean`; also needed by M11 Lemma 23(b), M14, M18). The statements below are used in proofs; they
typecheck against the current scaffold (checked in a scratch file).

**M11 (Translations)** — design §3.2:
```lean
theorem massRadius_translDensity {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x z : ℂ) :
    massRadius (densityMeasure (translDensity w x)) z =
      massRadius (densityMeasure w) (scaledTransl (densityMeasure w) x z) /
        massRadius (densityMeasure w) x                                         -- (11), p. 887
theorem massRadius_translDensity_zero {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x : ℂ) :
    massRadius (densityMeasure (translDensity w x)) 0 = 1                       -- Lemma 22(a)
theorem IsRegularWeight.transl {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x : ℂ) {H : ℂ → ℂ} (hH : Differentiable ℂ H) :
    IsRegularWeight (fun z ↦ φ (scaledTransl (densityMeasure w) x z) - (H z).re)
      (translDensity w x) Cd K
theorem isRhoSeparatedWith_transl_iff {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x : ℂ) (δ : ℝ) (Λ : Set ℂ) :
    IsRhoSeparatedWith (densityMeasure (translDensity w x)) δ
        (translSet (densityMeasure w) x Λ) ↔ IsRhoSeparatedWith (densityMeasure w) δ Λ   -- Lemma 23(a)
theorem densityQuot_transl {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℂ) (Λ : Set ℂ) (r : ℝ) (z : ℂ) :
    densityQuot (densityMeasure (translDensity w x)) (translSet (densityMeasure w) x Λ) r z =
      densityQuot (densityMeasure w) Λ r (scaledTransl (densityMeasure w) x z)  -- (13), Lemma 23(c)
```
(and `fockNorm_transl`, `seqNorm_transl`, `isSamplingWith_transl_iff`, `isInterpolatingWith_transl_iff`, used by M13;
listed in `M13_SampInt.md` §7.) The proofs: `ρ_{w_x}(z) = ρ(τ_x z)/ρ(x)` is the change of variables
`μ_x(D(z,r)) = μ(D(τ_x z, ρ(x) r))`; the rest follows from it.

**M04 (Corona, agent "geom")** — Lemma 11, quantitative (what its proof gives, uniform in `Cd`):
```lean
theorem lemma11_quant (Cd : ℝ≥0) :
    ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (r t : ℝ),
      0 < r → 0 ≤ t → t ≤ r →
        μ (rhoBall μ z (r + t)) ≤ ENNReal.ofReal (1 + A * (t / r) ^ γ) * μ (rhoBall μ z r)
```
**M07 (Local, agent "analytic")** — Lemma 19(a), local and uniform (all `p ∈ [1, ∞]`):
```lean
theorem lemma19a_local (Cd : ℝ≥0) (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
          C * eLpNorm ((rhoBall μ z r).indicator fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
            (sigmaMeasure μ)
```
**M01** (available in main): `exists_subseq_tendstoLocallyUniformly_of_differentiable`,
`exists_subseq_tendstoLocallyUniformly_of_lipschitz_closedBall`, `OC.IsSubharmonicWeight.harmonicOnNhd_sub`,
`OC.IsSubharmonicWeight.add_harmonic`, `OC.integral_log_norm_sub_mul_laplacian`, `OC.integrableOn_log_norm_sub_uniform`.
**M11 (optional)**: if M11 defines the kernel `K_q` (with the corrected Taylor polynomial, W-2) and proves
`Δ K_q[w] = w`, §4.9 should reuse it.

## 8. Implementation notes
- File order: §4.1–4.5 (sets) need only Mathlib and M01; §4.6–4.10 (weights) need M02 and §4.9; §4.13 needs M04 and M11.
  If the file grows, split as `WeakLimits/Sets.lean`, `WeakLimits/Weights.lean`, `WeakLimits.lean`.
- `definition6_iff` is only a faithfulness check (no other module uses it).
- §4.9 is the longest proof (Fubini with the kernel). If M11 provides `K_q`, only the convergence estimate remains.
- ENNReal bookkeeping in §4.13: work with `densityQuot = # / μ(D)`, `0 < μ(D) < ∞`; `ENNReal.div_le_iff`,
  `ENNReal.mul_le_mul`, `ENNReal.limsup_mul_le`. The shift `r ↦ r + 1` in `limsup` along `atTop` on `ℝ`:
  `Filter.map_add_atTop_eq` (`limsup (S ∘ (·+1)) atTop = limsup S (map (·+1) atTop)`).
- The Euclidean-separation-on-discs fact (start of §4) is used in §4.5, §4.13 and M13; prove it once as a private
  lemma (uses `massRadius_comparison`).
