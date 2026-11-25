# M07 — Local estimates in `F^p_φ`: Lemma 13, Lemma 19 (a)(c), oscillation, Lemma 20, inclusions, Bessel, completeness, normal families

**Lean file:** `MarcoMassanedaOrtega/Local.lean` (namespace `MMO`).

**Paper:** p. 875 (Lemma 13), pp. 883–884 (Lemma 19, Lemma 20). The inclusions, the Bessel inequality, completeness
and normal families are not numbered in the paper. They are used implicitly throughout §4: Lemma 27, Proposition 28,
Lemma 29, Theorem 31, Corollary 32, Lemma 33, Theorems 35, 36, Lemma 38.

**Statements covered** (all in `Local.lean`):

| Lean | Paper | Kind |
|---|---|---|
| `fockNorm_const_mul`, `fockNorm_add_le`, `fockNorm_top_eq_eLpNorm` | — | basic API of `fockNorm` |
| `seqNorm_mono`, `seqNorm_iUnion_le`, `seqNorm_union_le`, `ofReal_le_seqNorm`, `seqNorm_eq_zero_iff`, `seqNorm_const_mul` | — | basic API of `seqNorm` |
| `localPotential` (def), `abs_localPotential_sub_le`, `abs_localPotential_sub_le_rpow`, `continuous_localPotential`, `integral_localPotential_mul_laplacian` | proof of Lemma 13 | local log-potential |
| `lemma13_decomposition`, `lemma13`, `lemma13_holomorphic` | Lemma 13 | uniform |
| `norm_mul_exp_le_of_sphere` | Lemma 13 + maximum principle | uniform (used in §8) |
| `lemma19a`, `lemma19a_pow`, `lemma19c` | Lemma 19 (a), (c) | uniform, root form uniform in `p` |
| `oscillation`, `oscillation_small` | replaces Lemma 19 (b) | uniform, general doubling weights |
| `lemma20`, `lemma20_radius` | Lemma 20 (radius `1`, resp. any radius `s > 0`) | uniform |
| `norm_le_fockNorm`, `fockNorm_top_le`, `fockNorm_le_of_le`, `MemFock.of_le` | `F^p ⊆ F^q`, `p ≤ q` | uniform in `p, q` |
| `MemFock.of_norm_le` | domination outside a disc | per weight |
| `bessel`, `bessel_local` | Bessel inequality (global; local on a set `U`) | uniform in `Cd, δ, p` |
| `bessel_inequality` | Bessel inequality | per weight (form used by M14, M16, M19) |
| `memFock_complete` | completeness | per weight |
| `fockNorm_le_liminf`, `exists_subseq_tendstoLocallyUniformly_of_bounded`, `exists_subseq_tendsto_fock` | Fatou, Montel, normal families | uniform |

**Depends on** (resolved list in §6).
- M00: `IsDoublingWeight` (fields `weight`, `doubling`), `IsSubharmonicWeight` (fields `continuousOn`, `laplacian_eq`),
  `IsDoublingWith`, `IsDoublingMeasure` (fields `doublingWith`, `measure_ball_lt_top`), `massRadius`, `sigmaMeasure`,
  `fockNorm`, `MemFock`, `seqNorm`, `rhoBall`, `IsRhoSeparated`.
- M01 (`Foundations/NormalFamily.lean`): `exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall`.
- M02 (`Doubling/Basic.lean`): `IsDoublingWeight.isDoublingMeasure`, `IsDoublingMeasure.massRadius_pos`,
  `.lipschitzWith_massRadius`, `.continuous_massRadius`, `.measure_singleton`, `measure_rhoBall_bounds`, `corollary3`,
  `massRadius_nonneg`, `massRadius_le_add_dist`, `continuous_massRadius_any`.
- M03 (`Integrals.lean`): `lemma5a`, `lemma5a_offCenter`, `IsDoublingMeasure.locallyIntegrable_log_norm_sub`,
  `IsDoublingMeasure.sigmaMeasure_ball_lt_top`, `IsRhoSeparatedWith`, `IsRhoSeparatedWith.pairwiseDisjoint`,
  `isRhoSeparated_iff`.
- Vendored OC: `OC.harmonicOnNhd_of_weakHarmonic` (`Potential/Weyl.lean`), `OC.integral_logPotential_mul_laplacian`,
  `OC.continuous_laplacian`, `OC.hasCompactSupport_laplacian` (`Potential/Fundamental.lean`),
  `OC.lintegral_ball_eq_lintegral_circle` (`Foundations/Polar.lean`).
- Mathlib (names checked with `grep` in `.lake/packages/mathlib/Mathlib`):
  - harmonic functions and the mean value property: `InnerProductSpace.HarmonicOnNhd`,
    `InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`, `AnalyticAt.harmonicAt_re`,
    `DiffContOnCl.circleAverage`, `norm_circleAverage_le_circleAverage_norm`;
  - `L^p` seminorms: `eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `eLpNorm_mono_measure`,
    `eLpNorm_smul_measure_of_ne_zero`, `eLpNorm_add_le`, `eLpNorm_add_le'`, `eLpNorm_const_smul`;
  - integration: `lintegral_liminf_le'`, `lintegral_withDensity_eq_lintegral_mul`, `lintegral_biUnion_finset`,
    `ENNReal.tsum_eq_iSup_sum`, `integral_const_mul`, `Measure.eqOn_open_of_ae_eq`;
  - holomorphic functions: `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`,
    `Convex.norm_image_sub_le_of_norm_deriv_le`, `dslope`, `dslope_same`, `dslope_of_ne`, `differentiableOn_dslope`,
    `TendstoLocallyUniformlyOn.differentiableOn`;
  - uniform convergence: `TendstoLocallyUniformly.continuous`, `tendstoLocallyUniformly_iff_forall_isCompact`,
    `UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto`;
  - filters and sequences: `Filter.extraction_forall_of_frequently`, `frequently_lt_of_liminf_lt`,
    `measurable_of_tendsto_metrizable`, `Filter.Tendsto.liminf_le_liminf_comp`, `StrictMono.tendsto_atTop`;
  - maximum principle: `Complex.norm_le_of_forall_mem_frontier_norm_le`, `frontier_ball`, `closure_ball`;
  - `seqNorm` and indicators: `ENNReal.tsum_mono_subtype`, `ENNReal.tsum_union_le`, `ENNReal.tsum_iUnion_le`,
    `ENNReal.le_tsum`, `ENNReal.tsum_eq_zero`, `ENNReal.tsum_mul_left`, `ENNReal.rpow_add_le_add_rpow`,
    `ENNReal.rpow_eq_zero_iff`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.mul_iSup`, `Finset.single_le_sum`,
    `eLpNorm_indicator_eq_eLpNorm_restrict`, `eLpNorm_mono_enorm`, `lintegral_indicator`,
    `MeasureTheory.Measure.dense_of_ae` (`IsOpenPosMeasure`).

**Used by.**
- M09: `norm_le_fockNorm` (`remark6_uniform`).
- M12: `exists_subseq_tendsto_fock` (its normal-families lemma `exists_subseq_tendsto_of_fockNorm_le` for regular
  weights).
- M13: `lemma19a`, `lemma19c`, `oscillation` (Lemma 27, in place of Lemma 19(b)), `lemma20`, `lemma20_radius`
  (Theorem 31, radius `δ/2`), `norm_le_fockNorm`, `bessel`, `bessel_local` (Proposition 28),
  `exists_subseq_tendsto_fock`, `fockNorm_add_le`, `fockNorm_const_mul`, `fockNorm_top_eq_eLpNorm`,
  `MemFock.of_norm_le`, and the `seqNorm` API of §4.1′.
- M14, M16: `bessel` / `bessel_inequality` (the Bessel halves of the sampling inequalities; Lemma 40).
- M18: Lemma 45 uses `F^p ⊆ F^∞` (`fockNorm_top_le`) and the weighted maximum principle `norm_mul_exp_le_of_sphere`
  (this is where Lemma 13 is used outside M07, besides Lemma 19).
- M19: `bessel`, `bessel_inequality`, `seqNorm_mono`, `seqNorm_iUnion_le`.

`oscillation_small`, `fockNorm_le_liminf`, `fockNorm_le_of_le`, `MemFock.of_le`, `memFock_complete`, `lemma13`,
`lemma19a_pow` have no consumer outside this module at present (`fockNorm_le_liminf` and `fockNorm_le_of_le` are used
in §4.7, §4.9).

---

## 1. The paper

**Lemma 13** (p. 875). "For every `K > 0` there exists `A = A(K) > 0` such that for all `z ∈ ℂ`
`sup_{w ∈ D^K(z)} |φ(w) − φ(z) − h_z(w)| ≤ A`, where `h_z` is a harmonic function in `D^K(z)` with `h_z(z) = 0`."

*Proof (paper).* As in [OS, Lemma 1]. On each `D^K(z)` decompose (7):
`φ(w) = φ(z) + h_z(w) + ∫_{D^K(z)} (G(w,η) − G(z,η)) Δφ(η)`, with `G` the Green function of `D^K(z)`. By Lemma 5(a),
`sup_z ∫_{D^K(z)} log(Kρ(z)/|z − η|) Δφ(η) < ∞`, "and the result holds".

**Lemma 19** (p. 883). "Let `1 ≤ p < ∞`. For any `r > 0` there exists `C = C(r) > 0` such that for any `f ∈ H(ℂ)` and `z ∈ ℂ`:
(a) `|f(z)|^p e^{−pφ(z)} ≤ C ∫_{D^r(z)} |f|^p e^{−pφ} dσ`;
(b) `|∇(|f|e^{−φ})(z)| ≤ C (∫_{D^r(z)} |f|^p e^{−pφ} dσ)^{1/p}`;
(c) If `s > r` then `|f(z)|^p e^{−pφ(z)} ≤ C_s ∫_{D^s(z)∖D^r(z)} |f|^p e^{−pφ} dσ`."

*Proof (paper).*
- (a): with `Re H_z = h_z`, `|f(z)|^p e^{−pφ(z)} = |f(z)e^{−H_z(z)}|^p e^{−pφ(z)} ≤ (C/ρ²(z)) ∫_{D^r(z)} |f|^p e^{−p(h_z + φ(z))} ≃ ∫_{D^r(z)} |f|^p e^{−pφ} dσ`.
- (b): estimates `∂φ − ∂h_z` through the Green function, uses `Δφ ≃ 1/ρ²`, and applies the Cauchy formula on the circle
  `|z − ζ| = ρ(z)`.
- (c): "As (a), using the subharmonicity of `|f e^{−H_z}|^p`."

**Lemma 20** (p. 884). "Let `1 ≤ p < ∞`. For any entire function `g` with `g(λ) = 0` we have
`|g'(λ)| e^{−φ(λ)} ≲ (1/ρ(λ)) (∫_{D(λ)} |g|^p e^{−pφ} dσ)^{1/p}`."
*Proof (paper).* Lemma 19(c) with `r = 1/2`, `s = 1` applied to `g(z)/(z − λ)`.

### Issues found

- **[NOTEBOOK] Lemma 13, p. 875, gap (G).**
  - The displayed bound controls only the term `∫ G(z,η) Δφ(η)`.
  - The term `∫ G(w,η)Δφ(η)` needs Lemma 5(a) centred at the variable point `w ∈ D^K(z)`, with a disc of comparable radius
    (`D(w, 2Kρ(z)) ⊇ D^K(z)`), not at `z`.
  - (Formalisation remark, D, not a gap of the paper: the paper's `φ` is subharmonic and (7) is the standard Riesz
    decomposition; for a weight given only by its distributional Laplacian we need another route.)
  - We replace the Green function by the logarithmic potential `p` of `μ|D^K(z)`. Then `φ − p` is weakly harmonic and
    continuous, hence harmonic by Weyl's lemma, and both terms of `p(w) − p(z)` are bounded by Lemma 5(a) at `z` and
    at `w` (§4.2).
- **[NOTEBOOK] Lemma 19, p. 883, the constant depends on `p` (S).**
  - In the printed form (powers `p`), `C` depends on `p` as well as on `r`; for (a) it is `e^{pA(r)} (1+r)²/(πr²)`.
  - In the root form `|f(z)|e^{−φ(z)} ≤ C ‖f e^{−φ}‖_{L^p(σ|D^r(z))}` the constant can be chosen independent of
    `p ∈ [1, ∞]`, because `a^{1/p} ≤ max(1, a)`.
  - We state the root form (`lemma19a`, `lemma19c`); `lemma19a_pow` is the printed form.
- **Lemma 19(a), proof, p. 883 (no NOTEBOOK entry).** The printed chain
  `(C/ρ²(z))∫_{D^r(z)}|f|^p e^{−p(h_z+φ(z))} dm ≃ ∫_{D^r(z)} |f|^p e^{−pφ} dσ` is correct and two-sided: Lemma 13 gives
  `|h_z + φ(z) − φ| ≤ A` in both directions, and `ρ(ζ) ≃_r ρ(z)` on `D^r(z)` in both directions (Lipschitz bound and
  Corollary 3). Only `≲` is used below. (An earlier draft claimed that only `≲` holds; refuted by review rv6, F7.)
- **[NOTEBOOK] Lemma 19(c), proof (T, minor).** The circle averages are taken on circles of radius `< sρ(z)`, so
  `H_z` must be holomorphic on `D^s(z)`, i.e. Lemma 13 is needed with `K = s`. The proof of (a) only provides
  `K = r`.
- **[NOTEBOOK] Lemma 19(b), p. 883 (E, B4 of `fixed/SOURCE_DIFFERENCES.md`).**
  - The statement is missing a factor `1/ρ(z)`. The correct bound is
    `|∇(|f|e^{−φ})(z)| ≤ (C/ρ(z)) (∫_{D^r(z)} |f|^p e^{−pφ} dσ)^{1/p}`, and the proof ends with that factor.
  - Without the factor the statement fails by scaling.
- **[NOTEBOOK] Lemma 19(b), proof (G, B5).** Three steps fail as written:
  - The kernel bound `2rρ(z)/|ζ − η|` is dimensionally wrong: `|∂_ζ G(ζ,η)| ≲ 1/|ζ − η|`, hence
    `|∂φ − ∂h_z| ≲ 1/ρ(z)`.
  - (10) holds only up to an additive term `C|f(z)|/ρ(z)`.
  - The circle `|z − ζ| = ρ(z)` lies in `D^r(z)` only if `r > 1`.
- **[NOTEBOOK] Lemma 19(b) needs regularity (D).** The proof uses `Δφ ≃ 1/ρ²` and differentiability of `φ`, i.e.
  the standing assumption after Remark 5 (regularised weights). Within the paper this is legitimate: §3 comes after
  Remark 5, whose standing assumption covers 19(b). The only issue is that Theorem C (pp. 867, 884) is *stated* for
  general doubling `φ`; it is easily repaired by regularising first (Theorem 14 changes `φ` and `ρ` by bounded factors),
  which the paper does not say. Lemma 19(b) is used for:
  - Lemma 27(a), (b), where we use `oscillation` / `oscillation_small` instead;
  - Theorem C, p. 884, for the lower bound `|P_η| ≳ e^{φ − φ(η)}` on `D^r(η)`; we get it from the multiplier
    (`theorem18_strong`, M09).

  Our oscillation estimate holds for every doubling weight, with a Hölder modulus `(|w − z|/ρ(z))^κ`, `κ = γ/2`,
  instead of the Lipschitz modulus `|w − z|/ρ(z)` that 19(b) would give. All uses only need a modulus tending to 0.
- **[NOTEBOOK] Lemma 20 (S).** Holomorphy of `g` on `D(λ)` suffices; `g` need not be entire. Same for Lemma 19. The
  radius `1` of `D(λ)` can be any `s > 0` (constant `C(s)`; `lemma20_radius`); Theorem 31 needs `s = δ/2` to have
  disjoint discs.
- **[NOTEBOOK] p. 876, Hölder continuity of `φ` (S).** The paper quotes [Chr91, Lemma 2.8] for Hölder continuity of
  `φ` on bounded sets. Our §4.2 (P2) gives it locally at scale `ρ`, with constants depending only on `C_μ`:
  - `φ = φ(z) + Re H + (p − p(z))` with `H` holomorphic;
  - `|p(w) − p(x)| ≤ C(1 + μ(D^K(z)))(|w − x|/ρ(x))^{γ/2}`.

---

## 2. Design decisions

1. **Uniform constants** (README §2.6). Every quantitative statement has the form
   `∀ Cd (parameters), ∃ C, ∀ φ μ, IsDoublingWeight φ μ → IsDoublingWith μ Cd → …`.
2. **Root form, all `p ∈ [1, ∞]` at once.**
   - Local norms are `eLpNorm (f e^{−φ}) p ((sigmaMeasure μ).restrict D)`, and the constants are independent of `p`.
   - For `p = ∞` this is the essential supremum over `D`. It is `≥ |f(z)|e^{−φ(z)}` by continuity, since `σ` has a
     positive density.
   - The printed power form is `lemma19a_pow`.
3. **Holomorphy only on the disc.** Lemma 19, 20 and the oscillation estimate assume `DifferentiableOn ℂ f (D^r(z))`,
   with `z` quantified before `f`'s hypothesis. This is more general than "entire", and costs nothing.
4. **Lemma 13 via the local potential.**
   - `localPotential μ z R w = (2π)⁻¹ ∫_{D(z,R)} log|w − η| dμ(η)`, with `R` Euclidean.
   - `lemma13_decomposition` is the exact identity `φ = φ(z) + Re H + (p − p(z))` on `D^K(z)`, per weight, with no
     constant.
   - The quantitative content is in `abs_localPotential_sub_le` (boundedness) and `abs_localPotential_sub_le_rpow`
     (Hölder modulus, at any base point `x`).
   - `lemma13` and `lemma13_holomorphic` hold for **every** `K : ℝ`. For `K ≤ 0` the disc is empty and they are trivial,
     so there is no hypothesis `0 < K` (it would be unused).
5. **Oscillation replaces Lemma 19(b)** (README §2.9):
   - `oscillation`: for `|w − z| ≤ (r/2)ρ(z)`,
     `||f(w)|e^{−φ(w)} − |f(z)|e^{−φ(z)}| ≤ C (|w−z|/ρ(z))^κ ‖f e^{−φ}‖_{L^p(σ|D^r(z))}`;
   - `oscillation_small`: the `ε`–`δ` corollary used for Lemma 27(a).
   - **Why `|w − z| ≤ (r/2)ρ(z)` is required.** For `|w − z| ≫ rρ(z)` the statement is false: `f_n(ζ) = ((ζ − z)/(rρ(z)))^n`
     is bounded by `1` on `D^r(z)`, but `|f_n(w)| = (|w−z|/(rρ(z)))^n → ∞`.
6. **Inclusions.** `F^p ⊆ F^q` for `1 ≤ p ≤ q ≤ ∞` *is true*, with `‖f‖_q ≤ max(1,C) ‖f‖_p`, by interpolating the
   pointwise bound `‖f‖_∞ ≤ C‖f‖_p`. The constant is independent of `p, q`.
7. **Completeness** is stated sequentially, since there is no normed-space structure on `F^p_φ`. Cauchy in `fockNorm`
   implies convergence in `fockNorm` and locally uniformly.
8. **Normal families.**
   - The hypotheses are what §4 has: `(φ_n, μ_n)` doubling weights with a common `Cd`, `φ_n → φ'` locally uniformly,
     `ρ_{μ_n} → ρ_{μ'}` pointwise, `‖f_n‖ ≤ M`.
   - The conclusion is a subsequence converging locally uniformly to an entire `g` with
     `‖g‖_{F^p_{φ'}} ≤ liminf_n ‖f_n‖_{F^p_{φ_n}}`. The `liminf` is that of the **whole** sequence: we first pass to a
     subsequence realising it.
   - No hypothesis on `(φ', μ')` is needed: `fockNorm φ' μ' p g` makes sense for any pair. If `ρ_{μ'}(z) = 0`, the Lean
     density `ofReal((0²)⁻¹) = 0` only helps.
   - The Fatou step (`fockNorm_le_liminf`) needs no doubling at all. Measurability of `σ_n`'s density holds because
     `massRadius ν` is 1-Lipschitz for every measure `ν` (`continuous_massRadius_any`, M02).
9. **Hypotheses kept minimal** (unused-variable linter): `0 < r` only where the statement is false for `r ≤ 0`;
   `0 < s ∧ r < s` in 19(c) (for `r < 0`, `D^r = ∅` and 19(c) reduces to 19(a)). `bessel_local` has no hypothesis on
   `U` (neither open nor measurable). `MemFock.of_norm_le` has none on `R, C` (for `C < 0` the hypothesis forces
   `g = 0` outside the disc). In `norm_mul_exp_le_of_sphere` (M18's form) the hypothesis `0 < r` is mathematically
   redundant (for `r < 0` the disc is empty; for `r = 0` the claim is the hypothesis, as `C ≥ 1`), but the natural proof
   uses it (`frontier_ball`, `closure_ball` need `rρ ≠ 0`), so the linter accepts it; the same holds for `oscillation`
   (rv6, note 11).
10. **Local and per-weight forms for §4.** The uniform statements are the primary ones. Consumers' variants are either
    provided under their names when they are new facts (`bessel_local`, `lemma20_radius`, `MemFock.of_norm_le`,
    `norm_mul_exp_le_of_sphere`, `fockNorm_top_eq_eLpNorm`, the `seqNorm` API, the per-weight Bessel inequality
    `bessel_inequality`), or derived by the consumer in one line from the uniform statement: indicator forms of
    `lemma19a`, `lemma19c`, `oscillation` by `eLpNorm_indicator_eq_eLpNorm_restrict` (the disc or annulus is
    measurable), and `C : ℝ≥0` forms by `ENNReal.ofReal C = ↑C.toNNReal`.
11. **`seqNorm` API.** `seqNorm` is `(∑' a : Λ, …^p)^{1/p}` (resp. `⨆ a ∈ Λ`) in `ℝ≥0∞`. Monotonicity in `Λ` holds for
    every `p`; the union bound needs `1 ≤ p` (for `p < 1` only a quasi-triangle inequality holds); the single-term bound,
    `seqNorm = 0 ↔ v = 0 on Λ` and homogeneity need `p ≠ 0` (for `p = 0` the Lean value is the junk `(∑' 1)^0 = 1`).

---

## 3. Notation and constants

- `ρ = massRadius μ`, `D^r(z) = rhoBall μ z r = D(z, rρ(z))`, `σ = sigmaMeasure μ = ρ⁻² dm`, `F := f e^{−φ}`.
- From `measure_rhoBall_bounds Cd`: `γ ∈ (0,1]`, `A_γ` with
  `A_γ⁻¹ min(r^γ, r^{1/γ}) ≤ μ(D^r(z)) ≤ A_γ max(r^γ, r^{1/γ})` for `r > 0`. Write `m(r) := A_γ max(r^γ, r^{1/γ})`.
- `C₅ = C₅(Cd)` is the constant of `lemma5a`: `∫_{D(x,s)} log(2s/|x − η|) dμ(η) ≤ C₅ μ(D(x,s))` for every `x` and `s > 0`.
- 1-Lipschitz: `|ρ(z) − ρ(w)| ≤ |z − w|`, from `lipschitzWith_massRadius`. Hence `ρ(ζ) ≤ (1+r)ρ(z)` and, for `r < 1`,
  `ρ(ζ) ≥ (1−r)ρ(z)` on `D^r(z)`.
- From `corollary3 Cd`: `A₃, γ₃` with `A₃⁻¹s^{−γ₃} ≤ ρ(z)/ρ(ζ) ≤ A₃ s^{γ₃}` whenever `s ≥ 1` and `|z − ζ| ≤ sρ(z)`.

---

## 4. Detailed proofs

### 4.1 Basic API

**`fockNorm_const_mul`.**
- `p = ∞`: `ofReal(‖c f(z)‖e^{−φ(z)}) = ‖c‖ₑ · ofReal(‖f(z)‖e^{−φ(z)})`, by `ENNReal.ofReal_mul` (norms are `≥ 0`) and
  `ofReal_norm`. Then `⨆_z ‖c‖ₑ · a_z = ‖c‖ₑ · ⨆_z a_z` by `ENNReal.mul_iSup`.
- `p < ∞`: `(c f(z)) e^{−φ(z)} = c • (f(z) e^{−φ(z)})`, so `eLpNorm_const_smul` applies.

The case `p = 0` is included: both sides are `0`.

**`fockNorm_add_le`.**
- `p = ∞`: `ofReal(‖f + g‖e^{−φ}) ≤ ofReal(‖f‖e^{−φ}) + ofReal(‖g‖e^{−φ}) ≤ ‖f‖_∞ + ‖g‖_∞`, by the triangle
  inequality, `ENNReal.ofReal_add` and `le_iSup`; then take `iSup_le`.
- `p < ∞`: `eLpNorm_add_le` with `1 ≤ p`.
  - The integrands are continuous (`hf`, `hg`, `hφ`), hence `AEStronglyMeasurable` for every measure.
  - `(f + g)e^{−φ} = fe^{−φ} + ge^{−φ}` pointwise.

**`fockNorm_top_eq_eLpNorm`.** Let `F(z) := f(z)e^{−φ(z)}`, continuous (`hf`, continuity of `φ`), and
`S := ⨆_z ‖F(z)‖ₑ = fockNorm φ μ ∞ f` (`ofReal(‖f z‖e^{−φ z}) = ‖F z‖ₑ`, `ofReal_norm`, `norm_mul`, `Complex.norm_real`).
`eLpNorm F ∞ σ = essSup ‖F‖ₑ σ` (`eLpNorm_exponent_top`, which needs `AEStronglyMeasurable F σ`: `F` is continuous;
in this Mathlib `eLpNorm` is `∞` on non-AEStronglyMeasurable functions).
- `essSup ≤ S`: `essSup_le_of_ae_le` with the everywhere bound `‖F z‖ₑ ≤ S` (`le_iSup`).
- `S ≤ essSup`: let `E := essSup ‖F‖ₑ σ`. `∀ᵐ z ∂σ, ‖F z‖ₑ ≤ E` (`ae_le_essSup`). The set `{z | ‖F z‖ₑ ≤ E}` is closed
  (`F` continuous, `isClosed_le`) and, by `MeasureTheory.Measure.dense_of_ae`, dense; hence it is `univ`, and
  `S ≤ E` (`iSup_le`). This needs `IsOpenPosMeasure σ`: for `U` open nonempty, `σ(U) = ∫_U ofReal(ρ^{−2}) dm > 0`,
  since `ρ` is finite and positive (`hφ.isDoublingMeasure`, `massRadius_pos`), so the density is positive on `U`, and
  `volume(U) > 0` (`withDensity_apply`, `setLIntegral_pos_iff`).

### 4.1′ `seqNorm` API

Write `x_a := ofReal(‖v a‖e^{−φ(a)})` and `t := p.toReal`. `seqNorm φ p Λ v = ⨆_{a∈Λ} x_a` if `p = ∞`, and
`(∑'_{a:Λ} x_a^t)^{1/t}` otherwise.

**`seqNorm_mono`** (every `p`). `p = ∞`: `biSup_mono`. `p < ∞`: `∑'_{a:Λ} x_a^t ≤ ∑'_{a:Λ'} x_a^t`
(`ENNReal.tsum_mono_subtype`) and `y ↦ y^{1/t}` is monotone (`ENNReal.rpow_le_rpow`, `1/t ≥ 0`; for `p = 0`, `t = 0`
and both sides are `1`).

**`seqNorm_iUnion_le`** (`1 ≤ p`, `Λs : Fin n → Set ℂ`).
- `p = ∞`: every `a ∈ ⋃_i Λs i` lies in some `Λs i`, so `x_a ≤ ⨆_{b∈Λs i} x_b ≤ ∑_j ⨆_{b∈Λs j} x_b`
  (`le_iSup₂`, `Finset.single_le_sum`); then `iSup₂_le`.
- `1 ≤ p < ∞`: `t ≥ 1` (`ENNReal.toReal_mono`). `∑'_{a:⋃_i Λs i} x_a^t ≤ ∑_i S_i` with `S_i := ∑'_{a:Λs i} x_a^t`
  (`ENNReal.tsum_iUnion_le`, index type `Fin n`), `y ↦ y^{1/t}` is monotone, and
  `(∑_i S_i)^{1/t} ≤ ∑_i S_i^{1/t}` by induction on `n` (`Fin.sum_univ_succ`) from `ENNReal.rpow_add_le_add_rpow`
  (`0 ≤ 1/t ≤ 1`). For `n = 0` both sides are `0`.

**`seqNorm_union_le`** (`1 ≤ p`). `p = ∞`: `⨆_{Λ∪Λ'} = max(⨆_Λ, ⨆_Λ') ≤ ⨆_Λ + ⨆_Λ'` (`iSup_union`, `sup_le` of
`le_add_right`, `le_add_left`). `1 ≤ p < ∞`, `t ≥ 1`: `∑'_{Λ∪Λ'} ≤ ∑'_Λ + ∑'_Λ'` (`ENNReal.tsum_union_le`), then
`(a + b)^{1/t} ≤ a^{1/t} + b^{1/t}` (`ENNReal.rpow_add_le_add_rpow`, `0 ≤ 1/t ≤ 1`). (Alternatively, the case `n = 2`
of `seqNorm_iUnion_le`, with `Λ ∪ Λ' = ⋃_{i : Fin 2} ![Λ, Λ'] i`.)

**`ofReal_le_seqNorm`** (`p ≠ 0`, `a ∈ Λ`). `p = ∞`: `le_iSup₂ a ha`. `0 < p < ∞`, `t > 0`:
`x_a^t ≤ ∑' x^t` (`ENNReal.le_tsum ⟨a, ha⟩`), so `x_a = (x_a^t)^{1/t} ≤ (∑' x^t)^{1/t}` (`ENNReal.rpow_rpow_inv` with
`1/t = t⁻¹`: `(y^t)^{t⁻¹} = y`; `ENNReal.rpow_le_rpow`).

**`seqNorm_eq_zero_iff`** (`p ≠ 0`). `x_a = 0 ↔ v a = 0` (`ENNReal.ofReal_eq_zero`, `‖v a‖e^{−φ(a)} ≤ 0 ↔ v a = 0` since
`e^{−φ(a)} > 0`). `p = ∞`: `⨆_{a∈Λ} x_a = 0 ↔ ∀ a ∈ Λ, x_a = 0` (`iSup₂_eq_bot`). `0 < p < ∞`:
`(∑' x^t)^{1/t} = 0 ↔ ∑' x^t = 0` (`ENNReal.rpow_eq_zero_iff`, `1/t > 0`), `↔ ∀ a, x_a^t = 0` (`ENNReal.tsum_eq_zero`)
`↔ ∀ a, x_a = 0` (`t > 0`).

**`seqNorm_const_mul`** (`p ≠ 0`). `ofReal(‖c v a‖e^{−φ(a)}) = ‖c‖ₑ x_a` (`norm_mul`, `ENNReal.ofReal_mul`,
`ofReal_norm`). `p = ∞`: `⨆_{a∈Λ} ‖c‖ₑ x_a = ‖c‖ₑ ⨆_{a∈Λ} x_a` (`ENNReal.mul_iSup` twice; `Λ = ∅` gives `0 = 0`).
`0 < p < ∞`: `(‖c‖ₑx)^t = ‖c‖ₑ^t x^t` (`ENNReal.mul_rpow_of_nonneg`), `∑' ‖c‖ₑ^t x^t = ‖c‖ₑ^t ∑' x^t`
(`ENNReal.tsum_mul_left`), and `(‖c‖ₑ^t S)^{1/t} = ‖c‖ₑ S^{1/t}`.

### 4.2 The local potential (`localPotential`)

`p(w) := p_{z,R}(w) = (2π)⁻¹ ∫_{D(z,R)} log|w − η| dμ(η)`. Throughout, `μ` is `IsDoublingMeasure μ Cd`.

**Integrability.** For each `w`, `η ↦ log|w − η|` is integrable on `D(z,R)`. Indeed:
- it is locally integrable (`IsDoublingMeasure.locallyIntegrable_log_norm_sub`, M03);
- `D(z,R)` has compact closure, so `LocallyIntegrable.integrableOn_isCompact` applies on `closedBall z R`, followed by
  `IntegrableOn.mono_set`.

Hence the Bochner integral is not the junk value `0`. The singularity `η = w` is a single point, and `μ{w} = 0` by
`measure_singleton`. If `R ≤ 0` the disc is empty and `p ≡ 0`.

**(P1) `abs_localPotential_sub_le`.** Claim: `|p(w) − p(z)| ≤ C μ(D(z,R))` for `w ∈ D(z,R)`, with
`C = (2π)⁻¹(2 log 2 + C₅ + C₅')`, where `C₅'` is the constant of `lemma5a_offCenter`.
- For `η ∈ D(z,R)`: `|z − η| < R` and `|w − η| < 2R`. Hence `a(η) := log(4R/|z − η|) ≥ log 4 > 0` and
  `b(η) := log(4R/|w − η|) > log 2 > 0` (for `η ≠ z, w`).
- `log|w − η| − log|z − η| = a(η) − b(η)`. So `2π(p(w) − p(z)) = ∫_{D(z,R)} (a − b) dμ`, and
  `2π|p(w) − p(z)| ≤ ∫ a dμ + ∫ b dμ` (both nonnegative, hence finite by the next two estimates).
- `∫_{D(z,R)} a dμ = ∫ (log(2R/|z−η|) + log 2) dμ ≤ (C₅ + log 2) μ(D(z,R))`, by `lemma5a` with `s = R`.
- `∫_{D(z,R)} b dμ = ∫ (log(2R/|w − η|) + log 2) dμ ≤ (C₅' + log 2) μ(D(z,R))`, by `lemma5a_offCenter` at
  `(z, w, R)` (it has no hypothesis on `w`). The integrand `log(2R/|w−η|) ≥ 0` since `|w − η| < 2R`.
- Lean: pass between `∫` and `∫⁻` with `ofReal_integral_eq_lintegral_ofReal` for the nonnegative integrands `a, b`.
  Then `(μ(D(z,R))).toReal`, finite by `measure_ball_lt_top`.

**(P2) `abs_localPotential_sub_le_rpow`.** Fix `x, w` with `t := |w − x| ≤ ρ(x)/4`. If `t = 0` both sides vanish
(`0^κ = 0` for `κ > 0`). Otherwise set `s := t/ρ(x) ∈ (0, 1/4]` and `M := s^{−1/2} ≥ 2`.
Split `D(z,R) = N ∪ F` with `N := D(z,R) ∩ D(x, Mt)` and `F := D(z,R) ∖ D(x,Mt)`.
- *Far part.*
  - For `η ∈ F`: `|x − η| ≥ Mt`, so `u := t/|x−η| ≤ 1/M ≤ 1/2` and `|w − η|/|x − η| ∈ [1 − u, 1 + u]`.
  - For `u ≤ 1/2`, `|log(1 ± u)| ≤ 2u`: `log(1+u) ≤ u` and `−log(1−u) ≤ u/(1−u) ≤ 2u`.
  - Hence `|log|w−η| − log|x−η|| ≤ 2u ≤ 2/M = 2s^{1/2}`, and `∫_F |…| dμ ≤ 2 s^{1/2} μ(D(z,R))`.
- *Near part.*
  - Let `S := (M+1)t`. Then `S ≤ 2Mt = 2 s^{1/2} ρ(x) ≤ ρ(x)`, because `s^{1/2} ≤ 1/2`.
  - For `η ∈ N`: `|x − η| < S` and `|w − η| < S`. So `log(2S/|x−η|)` and `log(2S/|w−η|)` are both `≥ log 2`, and
    `|log|w−η| − log|x−η|| ≤ log(2S/|x−η|) + log(2S/|w−η|)`.
  - `∫_N log(2S/|x−η|) ≤ ∫_{D(x,S)} log(2S/|x−η|) ≤ C₅ μ(D(x,S))`, by `lemma5a`.
  - `N ⊆ D(w,S)`, since `|w − η| ≤ t + Mt`. So `∫_N log(2S/|w−η|) ≤ C₅ μ(D(w,S))`. Also
    `D(w,S) ⊆ D(x, 2S)`, hence `μ(D(w,S)) ≤ Cd μ(D(x,S))`.
  - `μ(D(x,S)) = μ(D^{S/ρ(x)}(x)) ≤ A_γ (S/ρ(x))^γ ≤ A_γ (2 s^{1/2})^γ ≤ 2A_γ s^{γ/2}`. This uses `S/ρ(x) ≤ 1`, hence
    `max(r^γ, r^{1/γ}) = r^γ` for `r ≤ 1`, `γ ≤ 1`.
- *Total.* `2π |p(w) − p(x)| ≤ 2 s^{1/2} μ(D(z,R)) + 2A_γC₅(1 + Cd) s^{γ/2}`. Since `s ≤ 1` and `γ ≤ 1`,
  `s^{1/2} ≤ s^{γ/2}`. With `κ := γ/2 ∈ (0, 1/2]` and `C := (2π)⁻¹ max(2, 2A_γC₅(1 + Cd))`:
  `|p(w) − p(x)| ≤ C (1 + μ(D(z,R)).toReal) s^κ`.

Note that `R` is arbitrary: if `Mt > R`, the near part is all of `D(z,R)` and the estimate is the same.

**(P3) `continuous_localPotential`.**
- Fix `x`. Then `ρ(x) > 0` (`massRadius_pos`).
- By (P2), `|p(w) − p(x)| ≤ C'(|w − x|/ρ(x))^κ → 0` as `w → x`. Hence `p` is continuous at `x`
  (`Metric.continuousAt_iff`, or `tendsto_of_tendsto_of_dist`).

**(P4) `integral_localPotential_mul_laplacian`.**
- Let `ν := μ.restrict (ball z R)`. It is a finite measure (`measure_ball_lt_top`; give the instance by hand:
  `⟨by simpa using …⟩`), and `ν (closedBall z R)ᶜ = 0` (`Measure.restrict_apply`, `ball ⊆ closedBall`).
- `OC.integral_logPotential_mul_laplacian ν (isCompact_closedBall z R) hν χ hχ hc` gives
  `∫ (∫ log|w − ζ| dν(ζ)) Δχ(w) dw = 2π ∫ χ dν`.
- Multiply by `(2π)⁻¹` (`mul_assoc`, `integral_const_mul`), and use `∫ χ dν = ∫_{ball z R} χ dμ`.

### 4.3 Lemma 13

**`lemma13_decomposition`.** Fix `(φ, μ)`, `K`, `z`; let `R := Kρ(z)` and `p := p_{z,R}`.
- If `R ≤ 0` (i.e. `K ≤ 0`), `D^K(z) = ∅`. Take `H := 0`: `H z = 0`, `DifferentiableOn` on `∅` holds, and the identity is
  vacuous.
- Assume `R > 0`. Obtain `Cd` with `IsDoublingWith μ Cd` from `hφ.doubling`, and `hμ := hφ.isDoublingMeasure hd`.
  Let `u := φ − p`, continuous by `hφ.weight.continuousOn` and (P3).
- **`u` is weakly harmonic in `D(z,R)`.** Let `χ` be a test function with `tsupport χ ⊆ D(z,R)`.
  - `∫ φ Δχ = ∫ χ dμ` (`hφ.weight.laplacian_eq`);
  - `∫ p Δχ = ∫_{ball z R} χ dμ` (P4);
  - `∫ χ dμ = ∫_{ball z R} χ dμ`, since `χ = 0` off its support (`setIntegral_eq_integral_of_forall_compl_eq_zero`);
  - so `∫ uΔχ = 0`. Splitting the integral (`integral_sub`) needs integrability of `φΔχ` and `pΔχ`: both are continuous
    with compact support (`OC.continuous_laplacian`, `OC.hasCompactSupport_laplacian`).
- `OC.harmonicOnNhd_of_weakHarmonic isOpen_ball hu.continuousOn h` gives
  `InnerProductSpace.HarmonicOnNhd u (ball z R)`.
- `InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq` gives `F` analytic on the ball with `Re F = u` there.
- Put `H := F − F(z)`. Then:
  - `H` is analytic, hence `DifferentiableOn`;
  - `H(z) = 0`;
  - `Re H(w) = u(w) − u(z)` for `w` in the ball, using `z ∈ ball z R` as `R > 0`.
- Therefore `φ(w) = u(w) + p(w) = u(z) + Re H(w) + p(w) = φ(z) + Re H(w) + (p(w) − p(z))`.

**`lemma13_holomorphic`.** Let `A := C_{P1} · m(K) + 1` for `K > 0`, and `A := 1` otherwise.
- For `K > 0` and `w ∈ D^K(z)`, `lemma13_decomposition` gives `|φ(w) − φ(z) − Re H(w)| = |p(w) − p(z)|`.
- By (P1), `|p(w) − p(z)| ≤ C_{P1} μ(D^K(z)).toReal`, and `μ(D^K(z)) ≤ m(K)` (`measure_rhoBall_bounds`).
- `A` depends only on `(Cd, K)`.

**`lemma13`.** Take `h := Re ∘ H`.
- `h z = 0`.
- `h` is harmonic on the open disc, by `AnalyticAt.harmonicAt_re` at each point. Analyticity follows from
  `DifferentiableOn.analyticAt` on an open set.

**`norm_mul_exp_le_of_sphere`** (weighted local maximum principle, used by M18; `K = 2`).
Let `A := A(Cd, 2)` from `lemma13_holomorphic Cd 2` and `C := e^{2A}` (`≥ 1`).
- Fix `(φ, μ)`, entire `f`, `z₀`, `0 < r ≤ 1`, `B`, and write `ρ₀ := ρ(z₀) > 0` (`massRadius_pos`), `R := rρ₀ > 0`,
  `U := ball z₀ R`. `lemma13_holomorphic` at `z₀` gives `H` holomorphic on `D^2(z₀) = ball z₀ (2ρ₀)` with
  `|φ(w) − φ(z₀) − Re H(w)| ≤ A` there. Since `R ≤ ρ₀ < 2ρ₀`, `closure U = closedBall z₀ R ⊆ D^2(z₀)`
  (`closure_ball`, `R ≠ 0`). (With `K = 1` this would fail for `r = 1`: the closed disc is not inside the open
  `D^1(z₀)`.)
- `G := f·exp(−H)` is holomorphic on a neighbourhood of `closure U`, so `DiffContOnCl ℂ G U`; `U` is bounded.
  `|G(w)| = |f(w)|e^{−Re H(w)}`.
- On `frontier U = sphere z₀ R` (`frontier_ball`, `R ≠ 0`): `−Re H(w) ≤ −φ(w) + φ(z₀) + A`, so
  `|G(w)| ≤ |f(w)|e^{−φ(w)}·e^{φ(z₀)+A} ≤ B e^{φ(z₀)+A}`.
- `Complex.norm_le_of_forall_mem_frontier_norm_le` gives `|G(z)| ≤ B e^{φ(z₀)+A}` for `z ∈ closure U`.
- For `z ∈ closedBall z₀ R`: `|f(z)|e^{−φ(z)} = |G(z)|e^{Re H(z) − φ(z)} ≤ |G(z)|e^{−φ(z₀)+A} ≤ e^{2A}B = C·B`.
- (`B ≥ 0` is automatic: the sphere is nonempty since `R > 0`, and the hypothesis bounds a nonnegative quantity by `B`.)

### 4.4 Lemma 19 (a), (c)

**Step 0 (mean value inequality, root form).** Let `G` be holomorphic on `D(c,s)`, `s > 0`, `p ∈ [1,∞]`. Then
`ofReal|G(c)| · vol(D(c,s))^{1/p.toReal} ≤ ‖G‖_{L^p(dm|D(c,s))}`. (For `p = ∞`, `1/p.toReal = 0` and the factor is `1`.)
- For `0 < τ < s`: `G(c) = circleAverage G c τ` by `DiffContOnCl.circleAverage`, using `closedBall c τ ⊆ D(c,s)`.
  So `|G(c)| ≤ circleAverage |G| c τ` by `norm_circleAverage_le_circleAverage_norm`.
- Multiply by `2πτ` and integrate over `τ ∈ (0,s)`. With polar coordinates (`OC.lintegral_ball_eq_lintegral_circle`,
  as in `OC.norm_sq_le_lintegral_ball` with `‖g‖²` replaced by `‖g‖`):
  `ofReal(|G(c)|) · πs² ≤ ∫⁻_{D(c,s)} ‖G‖ₑ dm = ‖G‖_{L¹(dm|D)}`.
- Hölder on the finite measure `dm|D` (`eLpNorm_le_eLpNorm_mul_rpow_measure_univ` with exponents `1 ≤ p`):
  `‖G‖_{L¹(D)} ≤ ‖G‖_{L^p(D)} · (πs²)^{1 − 1/p}`.
- Divide by `(πs²)^{1−1/p}`, which lies in `(0,∞)`.

**Step 0' (annulus).** For `0 ≤ r' < s`, let `Ann := D(c,s) ∖ D(c,r')`. Then
`ofReal|G(c)| · vol(Ann)^{1/p} ≤ ‖G‖_{L^p(dm|Ann)}`, with `vol(Ann) = π(s² − r'²)`.
- Same proof, integrating the circle inequality only over `τ ∈ (r', s)`.
- Use the indicator of `Ann` inside `OC.lintegral_ball_eq_lintegral_circle`: the circle of radius `τ` lies in `Ann`
  iff `τ ≥ r'`.

**`lemma19a`.** Fix `r > 0`. Let `A₁ := A(Cd, r)` from `lemma13_holomorphic`, and
`C := e^{A₁} max(1, (1+r)²/(πr²))`.
- **Holomorphic factor.** Given `z` and `f` holomorphic on `D := D^r(z)`, take `H` from `lemma13_holomorphic` with
  `K = r`. `G := f · exp(−H)` is holomorphic on `D`, `|G(ζ)| = |f(ζ)|e^{−Re H(ζ)}`, and `|G(z)| = |f(z)|` since
  `H(z) = 0`.
- **Comparison with `F`.** For `ζ ∈ D`, `Re H(ζ) ≥ φ(ζ) − φ(z) − A₁`, so `|G(ζ)|e^{−φ(z)} ≤ e^{A₁}|F(ζ)|`.
- **Step 0** with `s = rρ(z)`:
  `|f(z)|e^{−φ(z)} = |G(z)|e^{−φ(z)} ≤ (πr²ρ(z)²)^{−1/p} e^{A₁} ‖F‖_{L^p(dm|D)}`, by `eLpNorm_mono` and pointwise
  comparison.
- **From `dm` to `dσ` on `D`.** `ρ(ζ) ≤ (1+r)ρ(z)` gives `volume.restrict D ≤ ((1+r)ρ(z))² • σ.restrict D`, since
  `dm = ρ² dσ`. Lean: `σ = volume.withDensity (ofReal ρ⁻²)`, then `withDensity_apply` and `setLIntegral_mono`.
  - So `‖F‖_{L^p(dm|D)} ≤ ((1+r)ρ(z))^{2/p} ‖F‖_{L^p(σ|D)}`, by `eLpNorm_mono_measure` and
    `eLpNorm_smul_measure_of_ne_zero`.
  - For `p = ∞` the exponent is `0`: `dm|D` and `σ|D` have the same null sets.
- **Combine.** `|f(z)|e^{−φ(z)} ≤ e^{A₁}((1+r)²/(πr²))^{1/p} ‖F‖_{L^p(σ|D)} ≤ C ‖F‖_{L^p(σ|D)}`. The factor `ρ(z)`
  cancels, and `a^{1/p} ≤ max(1,a)` for `1/p ∈ [0,1]`.
- `C` depends only on `(Cd, r)`, not on `p`.

**`lemma19a_pow`.** Apply `lemma19a` with `ENNReal.ofReal p` and raise to the power `p`:
- `eLpNorm F p (σ|D)^p = ∫⁻_D ‖F‖ₑ^p dσ`, by `eLpNorm_eq_lintegral_rpow_enorm_toReal` for `p ≠ 0, ∞`;
- `‖F(w)‖ₑ = ofReal(‖f w‖e^{−φ w})`;
- the constant is `C^p`.

**`lemma19c`.** Fix `0 < s`, `r < s`, and let `r' := max(r, 0)ρ(z) < sρ(z)`. Let `A₁ := A(Cd, s)`
(`lemma13_holomorphic` with `K = s`), and `C := e^{A₁} max(1, (1+s)²/(π(s² − max(r,0)²)))`.
- Take `G := f exp(−H)` on `D^s(z)`.
- Step 0' with the annulus `D^s(z) ∖ D^{max(r,0)}(z)`. For `r < 0`, `D^r(z) = ∅`, so the set in the statement is
  `D^s(z)` and Step 0 applies.
- The `dm` to `dσ` comparison is the same as in 19(a), with `(1 + s)`.

### 4.5 The oscillation estimate

Fix `r > 0`. Constants (all depending only on `(Cd, r)`):
- `m_r := m(r)`, with `μ(D^r(z)) ≤ m_r`.
- `V := C_{P1} m_r`, so `|v| ≤ V` on `D^r(z)`.
- `κ := γ/2` and `C_{P2}` from (P2).
- `s' := r/(2(1+r))`, `s'' := r/(4(1+r))`, `C_a := C_{19a}(s')`, `C_b := max(C_{19a}(s''), C_a)`.

Let `N := ‖F‖_{L^p(σ|D^r(z))}`, `ρ := ρ(z)`, `t := |w − z| ≤ (r/2)ρ`.

1. **Decomposition.** By `lemma13_decomposition` with `K = r`, `φ = φ(z) + Re H + v` on `D^r(z)`, with
   `v := p − p(z)`, `p = p_{z, rρ}`, and `H` holomorphic with `H(z) = 0`.
   - `|v| ≤ V` on `D^r(z)` (P1).
   - `|v(ζ)| ≤ C_{P2}(1 + m_r)(|ζ − z|/ρ)^κ` for `|ζ − z| ≤ ρ/4` (P2 with base point `x = z`).
2. **Local sup bounds.**
   - For `|ξ − z| ≤ (r/4)ρ`: `D^{s'}(ξ) ⊆ D^r(z)`. Indeed `ρ(ξ) ≤ (1 + r/4)ρ`, so for `|ζ − ξ| < s'ρ(ξ)`,
     `|ζ − z| < s'(1 + r/4)ρ + (r/4)ρ ≤ (r/2 + r/4)ρ < rρ`.
   - So `lemma19a` (radius `s'`) and `eLpNorm_mono_measure` give `|F(ξ)| ≤ C_a N`.
   - For `|ξ − z| ≤ (r/2)ρ`: similarly `D^{s''}(ξ) ⊆ D^r(z)`, so `|F(ξ)| ≤ C_b N`.
3. **The holomorphic part.** `G := f e^{−H}` on `D^r(z)`, so `|G(ξ)| e^{−φ(z)} = |F(ξ)|e^{v(ξ)}`. For
   `|ξ − z| ≤ (r/4)ρ`: `|G(ξ)| e^{−φ(z)} ≤ e^V C_a N`.
4. **Case `t ≤ τ₀ ρ`, with `τ₀ := min(r/8, 1/4)`.** Let `ρ₁ := (r/8)ρ`.
   - For `ζ` on the segment `[z,w] ⊆ D̄(z, ρ₁)`: `D̄(ζ, ρ₁) ⊆ D̄(z, (r/4)ρ)`. The Cauchy estimate
     (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) gives `|G'(ζ)| ≤ e^{V}C_a N e^{φ(z)}/ρ₁`.
   - By the mean value theorem (`Convex.norm_image_sub_le_of_norm_deriv_le`, segment convex):
     `|G(w) − G(z)| ≤ t e^V C_a N e^{φ(z)}/ρ₁`.
   - Now `|f(w)|e^{−φ(w)} = |G(w)| e^{−φ(z) − v(w)}` and `|f(z)|e^{−φ(z)} = |G(z)|e^{−φ(z)}`. So
     `Δ := |f(w)|e^{−φ(w)} − |f(z)|e^{−φ(z)} = e^{−φ(z)}[(|G(w)| − |G(z)|)e^{−v(w)} + |G(z)|(e^{−v(w)} − 1)]`.
   - Hence `|Δ| ≤ e^{V} e^{−φ(z)}|G(w) − G(z)| + |F(z)| e^{V}|v(w)|`, using `|e^{−x} − 1| ≤ e^{|x|}|x|`. So
     `|Δ| ≤ [8e^{2V}C_a/r] N (t/ρ) + C_a N e^{V} C_{P2}(1 + m_r)(t/ρ)^κ`.
   - Since `t/ρ ≤ 1`, `t/ρ ≤ (t/ρ)^κ`. So `|Δ| ≤ C' N (t/ρ)^κ` with `C' := 8e^{2V}C_a/r + C_a e^V C_{P2}(1 + m_r)`.
5. **Case `τ₀ρ < t ≤ (r/2)ρ`.** `|Δ| ≤ |F(w)| + |F(z)| ≤ 2C_b N ≤ 2C_b τ₀^{−κ} N (t/ρ)^κ`.
6. **Conclusion.** `C := max(C', 2C_bτ₀^{−κ})` and `κ = γ/2 ∈ (0, 1]`. The estimate is uniform in `p` because `C_a, C_b`
   are.

In ENNReal form: `ofReal|Δ| ≤ ofReal(C (t/ρ)^κ) · N`, since all quantities are finite reals and `N` is the `eLpNorm`.
If `N = ∞` there is nothing to prove.

**`oscillation_small`.** Take `C, κ` from `oscillation` and `δ := min(r/2, (ε/C)^{1/κ})`. If `|w − z| ≤ δρ(z)` then
`|w − z| ≤ (r/2)ρ(z)` and `C(|w−z|/ρ)^κ ≤ Cδ^κ ≤ ε`.

### 4.6 Lemma 20

**`lemma20_radius`** (radius `s > 0`). Fix the constant `C_c := C_{19c}(Cd, s/2, s)` of `lemma19c` with `r = s/2`
(`0 < s`, `s/2 < s`), and let `C := 2C_c/s`.
- Given `g` holomorphic on `D^s(a)` with `g(a) = 0`, let `G := dslope g a`. It is holomorphic on `D^s(a)`
  (`differentiableOn_dslope`; `D^s(a) = ball a (sρ(a))` is a neighbourhood of `a`, as `sρ(a) > 0`), and
  `G(a) = g'(a)` (`dslope_same`).
- For `w ∈ Ann := D^s(a) ∖ D^{s/2}(a)`: `|w − a| ≥ (s/2)ρ(a) > 0` and `G(w) = g(w)/(w − a)` (`dslope_of_ne`, `slope`,
  `g(a) = 0`), so `|G(w)| ≤ (2/(sρ(a)))|g(w)|`.
- 19(c): `|g'(a)|e^{−φ(a)} ≤ C_c ‖G e^{−φ}‖_{L^p(σ|Ann)} ≤ (2C_c/(sρ(a))) ‖g e^{−φ}‖_{L^p(σ|Ann)}`.
  For the second inequality: the pointwise bound `‖G e^{−φ}‖ ≤ ‖(2/(sρ(a))) • (g e^{−φ})‖` on `Ann`
  (`eLpNorm_mono_ae` for `σ|Ann`, `ae_restrict_mem`), then `eLpNorm_const_smul` (write `c·h` as `c • h`).
  Moreover `‖g e^{−φ}‖_{L^p(σ|Ann)} ≤ ‖g e^{−φ}‖_{L^p(σ|D^s(a))}` (`eLpNorm_mono_measure`, `Measure.restrict_mono`).
- Multiply by `ρ(a) > 0`: `|g'(a)|e^{−φ(a)}ρ(a) ≤ (2C_c/s)‖g e^{−φ}‖_{L^p(σ|D^s(a))}`.
- `C` depends only on `(Cd, s)` and not on `p`.

**`lemma20`** is `lemma20_radius Cd 1 one_pos` (the statements coincide for `s = 1`). Its paper proof is the case
`r = 1/2`, `s = 1` above.

### 4.7 Inclusions

**`norm_le_fockNorm`.** Let `C := max(C_{19a}(Cd,1), 1)`.
- `p < ∞`: 19(a) with `r = 1`, then `eLpNorm_mono_measure` (`Measure.restrict_le_self`) and `fockNorm = eLpNorm F p σ`.
- `p = ∞`: `ofReal(|f(z)|e^{−φ(z)}) ≤ ⨆ = fockNorm φ μ ∞ f ≤ C·fockNorm`, since `C ≥ 1` (`le_iSup`).

**`fockNorm_top_le`.** `iSup_le` applied to `norm_le_fockNorm`.

**`fockNorm_le_of_le`.** Let `C₀ := max(1, C_{norm_le_fockNorm})`. Write `X := ‖f‖_p`.
- If `X = ∞`, the bound is trivial: `ofReal C₀ · ∞ = ∞`, as `C₀ > 0`.
- If `q = ∞`: `fockNorm_top_le`.
- If `p ≤ q < ∞` (so `p < ∞`), let `B := C₀X ≥ |F(z)|` for all `z`. Then
  `∫⁻ ‖F‖ₑ^q dσ = ∫⁻ ‖F‖ₑ^{q−p}‖F‖ₑ^p dσ ≤ B^{q−p} X^p`, by `ENNReal.rpow_add` and `lintegral_mono`.
  Hence `‖f‖_q ≤ (B^{q−p}X^p)^{1/q} = C₀^{1−p/q} X ≤ C₀X`.
- The case `p = q` is included (`C₀ ≥ 1`).

**`MemFock.of_le`.** Take `Cd` from `hφ.doubling` and apply `fockNorm_le_of_le`. Then `ofReal C · (finite) < ∞`.

**`MemFock.of_norm_le`** (every `p`; used by M13). Let `F := f e^{−φ}`, `G := g e^{−φ}`, both continuous
(`hf.1`, `hg`, continuity of `φ` from `hφ`). Let `D := closedBall 0 R`, compact (if `R ≤ 0` it is empty or a point;
nothing changes), and `M_D := sup_D ‖G‖ < ∞` (`IsCompact.exists_bound_of_continuousOn`; `0` if `D = ∅`).
Pointwise, for every `z`: `‖G z‖ ≤ M_D·1_D(z) + |C|·‖F z‖` (on `D` the first term; off `D`, `‖z‖ > R`, so
`‖g z‖ ≤ C‖f z‖ ≤ |C|‖f z‖` by `hle`).
- `p = ∞`: `fockNorm φ μ ∞ g = ⨆_z ofReal(‖G z‖) ≤ ofReal M_D + ofReal|C|·fockNorm φ μ ∞ f < ∞`.
- `p = 0`: `eLpNorm _ 0 _ = 0 < ∞`.
- `0 < p < ∞`: `σ(D) < ∞` (`D ⊆ ball 0 (|R| + 1)`, `IsDoublingMeasure.sigmaMeasure_ball_lt_top` with
  `hφ.isDoublingMeasure`), so `eLpNorm (M_D·1_D) p σ = M_D σ(D)^{1/p} < ∞` (`eLpNorm_indicator_const`).
  `eLpNorm F p σ = fockNorm φ μ p f < ∞`. By `eLpNorm_mono` and the quasi-triangle inequality
  `eLpNorm (u + v) p ≤ LpAddConst p · (eLpNorm u p + eLpNorm v p)` (`eLpNorm_add_le'`, valid for every `p > 0`;
  `u, v` AEStronglyMeasurable: continuous / indicator of a closed set), `eLpNorm G p σ < ∞`.
- With `hg : Differentiable ℂ g` this is `MemFock φ μ p g`.

### 4.8 Bessel inequality

Let `C := max(1, C_{19a}(Cd, δ/2))`.
- The discs `D^{δ/2}(a)`, `a ∈ Λ`, are pairwise disjoint (`IsRhoSeparatedWith.pairwiseDisjoint`, M03). If `ζ` lies in
  two of them, `|a − b| < (δ/2)(ρ(a) + ρ(b)) ≤ δ max(ρ(a),ρ(b))`, a contradiction.
- `p = ∞`: `⨆_{a∈Λ} ofReal(|f(a)|e^{−φ(a)}) ≤ ⨆_z … = fockNorm ∞ f ≤ C fockNorm ∞ f`.
- `p < ∞`, `p' := p.toReal ≥ 1`. By 19(a) at each `a`,
  `ofReal(|f(a)|e^{−φ(a)})^{p'} ≤ C^{p'} ∫⁻_{D^{δ/2}(a)} ‖F‖ₑ^{p'} dσ`.
  - For every finite `S ⊆ Λ`: `∑_{a∈S} ∫⁻_{D_a} ≤ ∫⁻_{⋃_S D_a} ≤ ∫⁻_ℂ`, by `lintegral_biUnion_finset` (disjoint) and
    `lintegral_mono_set`.
  - Hence `∑'_{a:Λ} ≤ C^{p'} X^{p'}` (`ENNReal.tsum_eq_iSup_sum`, `iSup_le`). No countability of `Λ` is needed.
  - Then `seqNorm ≤ (C^{p'}X^{p'})^{1/p'} = CX` (`ENNReal.rpow_le_rpow`, `ENNReal.mul_rpow_of_nonneg`).

**`bessel_local`** (used by M13 for Proposition 28). Same constant `C := max(1, C_{19a}(Cd, δ/2))`. Fix `Λ`
(`δ`-separated), `p ≥ 1`, a set `U` and `f` holomorphic on `U`; write `D_a := D^{δ/2}(a)`,
`Λ_U := {a ∈ Λ | D_a ⊆ U}`, `F := f e^{−φ}` and `X := ‖F‖_{L^p(σ|U)}`. If `F` is not AEStronglyMeasurable for `σ|U`,
then `X = ∞` (in this Mathlib `eLpNorm g p ν := if AEStronglyMeasurable g ν then … else ∞`) and there is nothing to
prove; so assume it is. (For measurable `U` it always is: `F` is continuous on `U`, `ContinuousOn.aestronglyMeasurable`.)
- For `a ∈ Λ_U`, `f` is holomorphic on `D_a ⊆ U` (`DifferentiableOn.mono`), so 19(a) with `r = δ/2` gives
  `ofReal(|f(a)|e^{−φ(a)}) ≤ C ‖F‖_{L^p(σ|D_a)}`.
- `p = ∞`: `σ|D_a ≤ σ|U` (`Measure.restrict_mono`, `D_a ⊆ U`; no measurability of `U` needed), so
  `‖F‖_{L^∞(σ|D_a)} ≤ X` (`eLpNorm_mono_measure`). Take `⨆_{a∈Λ_U}`.
- `p < ∞`, `p' := p.toReal ≥ 1`: for a finite `S ⊆ Λ_U`, the `D_a` (`a ∈ S`) are pairwise disjoint
  (`IsRhoSeparatedWith.pairwiseDisjoint`) and measurable, so
  `∑_{a∈S} ∫⁻_{D_a} ‖F‖ₑ^{p'} dσ = ∫⁻_{⋃_S D_a} ‖F‖ₑ^{p'} dσ` (`lintegral_biUnion_finset`)
  `≤ ∫⁻_U ‖F‖ₑ^{p'} dσ = X^{p'}` (`lintegral_mono_set`, `⋃_S D_a ⊆ U`; `eLpNorm_eq_lintegral_rpow_enorm_toReal`).
  Conclude as for `bessel`.
- No hypothesis on `U` is used (neither openness nor measurability), hence none is stated.

**`bessel_inequality`** (M14, M16, M19). `hsep` unfolds to `δ > 0` with `IsRhoSeparatedWith μ δ Λ`
(`isRhoSeparated_iff`). `obtain ⟨Cd, hd⟩ := hφ.doubling`; `bessel Cd δ hδ` gives `C > 0`; apply it with
`hf.1 : Differentiable ℂ f`, and take `B := C.toNNReal` (`ENNReal.ofReal C = ↑C.toNNReal` by definition of
`ENNReal.ofReal`).

### 4.9 Completeness, Fatou, normal families

`ρ_ν := massRadius ν` is `≥ 0` and 1-Lipschitz for **every** measure `ν` (`massRadius_nonneg`,
`massRadius_le_add_dist`, `continuous_massRadius_any`; M02, proofs in `M02_Doubling.md`). So `sigmaMeasure ν` has a
measurable density; this is used for measurability in Fatou's lemma below.

**`fockNorm_le_liminf`.**
- `p = 0`: both sides are `0`.
- `p = ∞`: for each `z`, `ofReal(|g(z)|e^{−φ'(z)}) = lim_n ofReal(|f_n(z)|e^{−φ_n(z)}) ≤ liminf_n ‖f_n‖_∞`.
  This uses continuity of `ofReal` and `exp`, `le_liminf_of_le`, and `le_iSup`. Then `iSup_le`.
- `0 < p < ∞`, `p' := p.toReal`.
  - Write `d_n(z) := ofReal((ρ_n(z)²)⁻¹)` and `d'` similarly.
  - `∫⁻ ‖F‖ₑ^{p'} dσ_n = ∫⁻ ‖F‖ₑ^{p'} d_n dm`, by `lintegral_withDensity_eq_lintegral_mul`; `d_n` is measurable by the
    Lipschitz remark above.
  - **Pointwise.** `‖G(z)‖ₑ^{p'} d'(z) ≤ liminf_n ‖F_n(z)‖ₑ^{p'} d_n(z)`:
    - if `ρ'(z) > 0` the right side converges to the left side (continuity of `x ↦ ofReal((x²)⁻¹)` at `x > 0`, and of
      `ENNReal.rpow`);
    - if `ρ'(z) = 0`, then `d'(z) = ofReal(0⁻¹) = 0` in Lean;
    - `ρ'(z) < 0` is impossible, since `massRadius ≥ 0` always.
  - **Fatou.** `lintegral_liminf_le'`. The integrands are `AEMeasurable`: `f_n`, `φ_n` are continuous and `d_n`
    measurable.
  - Finally `x ↦ x^{1/p'}` is monotone and continuous on `ℝ≥0∞`, so it commutes with `liminf`
    (`Monotone.map_liminf_of_continuousAt` or a direct `le_liminf_of_le`).

**`memFock_complete`.**
1. Let `C₀` be the constant of `norm_le_fockNorm`. For every `z`,
   `|f_m(z) − f_n(z)| ≤ C₀ e^{φ(z)} fockNorm(f_m − f_n)`.
   - On a compact `K`, `e^{φ} ≤ E_K` (`IsCompact.exists_bound_of_continuousOn`).
   - Hence `(f_n)` is uniformly Cauchy on `K`: given `ε'`, take `ε := ofReal(ε'/(C₀E_K))` in `hc`.
2. `g(z) := lim f_n(z)` exists, since `ℂ` is complete (`cauchySeq_tendsto_of_complete`).
   - `UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto` on each compact, then
     `tendstoLocallyUniformly_iff_forall_isCompact`.
   - `g` is entire: `TendstoLocallyUniformlyOn.differentiableOn` on `univ`.
3. For `n ≥ N(ε)`: `f_m − f_n → g − f_n` pointwise as `m → ∞`. `fockNorm_le_liminf` (constant weights, continuous
   functions) gives `fockNorm(g − f_n) ≤ liminf_m fockNorm(f_m − f_n) ≤ ε`.
   - By `fockNorm_const_mul` with `c = −1`, `fockNorm(f_n − g) = fockNorm(g − f_n)`.
   - Hence `fockNorm(f_n − g) → 0` (`ENNReal.tendsto_atTop_zero`).
4. `fockNorm g ≤ fockNorm(g − f_N) + fockNorm f_N < ∞` (`fockNorm_add_le`), so `MemFock φ μ p g`.

**`exists_subseq_tendstoLocallyUniformly_of_bounded`** (Montel, locally bounded form). This is M01's
`exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall hF hb` (`Foundations/NormalFamily.lean`, proved there),
whose hypotheses and conclusion coincide with ours.

**`exists_subseq_tendsto_fock`.**
1. **Realise the `liminf`.**
   - `a_n := fockNorm_n(f_n) ≤ M`, so `L := liminf a_n ≤ M < ∞`.
   - For every `k`, `∃ᶠ n, a_n < L + 1/(k+1)` (`frequently_lt_of_liminf_lt`).
   - `Filter.extraction_forall_of_frequently` gives `n₁` strictly monotone with `a_{n₁(k)} < L + 1/(k+1)`.
2. **Uniform local bounds.**
   - With `C₀` from `norm_le_fockNorm Cd` (uniform in `n`, by `hd`): `|f_n(z)| ≤ C₀ M e^{φ_n(z)}` for all `n, z`.
   - `φ'` is continuous (`TendstoLocallyUniformly.continuous`, each `φ_n` continuous by `(hφs n).weight.continuousOn`).
   - On `D̄(0,R)` (compact) there is `N_R` with `|φ_n − φ'| ≤ 1` for `n ≥ N_R`
     (`tendstoLocallyUniformly_iff_forall_isCompact`).
   - The finitely many `φ_n` with `n < N_R` are bounded on the compact set.
   - So `B(R) := C₀M exp(max(sup_{D̄(0,R)} φ' + 1, max_{n<N_R} sup_{D̄(0,R)} φ_n))` bounds all `|f_n|` there.
3. **Montel.** `exists_subseq_tendstoLocallyUniformly_of_bounded` applied to `k ↦ f_{n₁(k)}` gives `n₂` and `g`.
   Set `ns := n₁ ∘ n₂`, strictly monotone.
4. **Fatou.** `fockNorm_le_liminf` along `k ↦ ns k`. The hypotheses hold:
   - `φ_{ns k} → φ'` and `ρ_{ns k} → ρ'` pointwise (subsequences);
   - `f_{ns k} → g`;
   - all `φ_n`, `f_n` are continuous.

   It gives `fockNorm' g ≤ liminf_k a_{ns k} ≤ L`, because `a_{ns k} < L + 1/(n₂(k)+1) → L`.

---

## 5. Lean statements (verbatim copies of the scaffold files)

### 5.1 `MarcoMassanedaOrtega/LocalPotential.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Integrals
import MarcoMassanedaOrtega.Foundations.NormalFamily
import MarcoMassanedaOrtega.Local.MeanValue
import MarcoMassanedaOrtega.Local.LogEstimates

/-!
# M07, part 1 — Norm API and the local potential (Lemma 13)

Split off from `MarcoMassanedaOrtega/Local.lean` to keep files short; see the docstring there.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Basic API of the norm `‖·‖_{F^p_φ}` -/

/-- For `p < ∞`, `fockNorm` is the `L^p(σ)` norm of `f e^{-φ}`. -/
theorem fockNorm_of_ne_top {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {f : ℂ → ℂ} (hp : p ≠ ∞) :
    fockNorm φ μ p f = eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p (sigmaMeasure μ) := by
  …

/-- For `p = ∞`, `fockNorm` is the pointwise supremum of `|f| e^{-φ}`. -/
theorem fockNorm_top (φ : ℂ → ℝ) (μ : Measure ℂ) (f : ℂ → ℂ) :
    fockNorm φ μ ∞ f = ⨆ z : ℂ, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) := by
  …

/-- Homogeneity of `fockNorm`. -/
theorem fockNorm_const_mul (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (c : ℂ) (f : ℂ → ℂ) :
    fockNorm φ μ p (fun z ↦ c * f z) = ‖c‖ₑ * fockNorm φ μ p f := by
  …

/-- Triangle inequality for `fockNorm` (`1 ≤ p`; no measurability needed, since `eLpNorm` of a
non-measurable function is `∞`). -/
theorem fockNorm_add_le {φ : ℂ → ℝ} (μ : Measure ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p) (f g : ℂ → ℂ) :
    fockNorm φ μ p (fun z ↦ f z + g z) ≤ fockNorm φ μ p f + fockNorm φ μ p g := by
  …

/-- For `p = ∞` the pointwise supremum in `fockNorm` is the essential supremum with respect to
`σ` (continuous `f`; `σ` has a positive continuous density). -/
theorem fockNorm_top_eq_eLpNorm {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {f : ℂ → ℂ} (hf : Continuous f) :
    fockNorm φ μ ∞ f = eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) ∞ (sigmaMeasure μ) := by
  …

/-! ## Basic API of the norm `‖·‖_{ℓ^p_φ(Λ)}` -/

/-- `‖v|Λ‖_{ℓ^p_φ}` is monotone in the set. -/
theorem seqNorm_mono {φ : ℂ → ℝ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ} (h : Λ ⊆ Λ') (v : ℂ → ℂ) :
    seqNorm φ p Λ v ≤ seqNorm φ p Λ' v := by
  …

/-- `(∑ i, a i)^e ≤ ∑ i, (a i)^e` for `0 < e ≤ 1`. -/
theorem rpow_sum_fin_le_sum_rpow {n : ℕ} (a : Fin n → ℝ≥0∞) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) :
    (∑ i, a i) ^ e ≤ ∑ i, a i ^ e := by
  …

/-- `‖v|Λ‖_{ℓ^p_φ}` is subadditive over finite unions (`p ≥ 1`). -/
theorem seqNorm_iUnion_le {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {n : ℕ} (Λs : Fin n → Set ℂ)
    (v : ℂ → ℂ) : seqNorm φ p (⋃ i, Λs i) v ≤ ∑ i, seqNorm φ p (Λs i) v := by
  …

/-- `‖v|Λ ∪ Λ'‖_{ℓ^p_φ} ≤ ‖v|Λ‖_{ℓ^p_φ} + ‖v|Λ'‖_{ℓ^p_φ}` (`1 ≤ p`). -/
theorem seqNorm_union_le {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (Λ Λ' : Set ℂ) (v : ℂ → ℂ) :
    seqNorm φ p (Λ ∪ Λ') v ≤ seqNorm φ p Λ v + seqNorm φ p Λ' v := by
  …

/-- One term is bounded by the `ℓ^p_φ` norm (`p ≠ 0`). -/
theorem ofReal_le_seqNorm {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0) {Λ : Set ℂ} {a : ℂ} (ha : a ∈ Λ)
    (v : ℂ → ℂ) : ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ≤ seqNorm φ p Λ v := by
  …

theorem seqNorm_eq_zero_iff {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0) {Λ : Set ℂ} {v : ℂ → ℂ} :
    seqNorm φ p Λ v = 0 ↔ ∀ a ∈ Λ, v a = 0 := by
  …

/-- `seqNorm` only depends on the values on `Λ`. -/
theorem seqNorm_congr {φ : ℂ → ℝ} {p : ℝ≥0∞} {Λ : Set ℂ} {v w : ℂ → ℂ}
    (h : ∀ a ∈ Λ, v a = w a) : seqNorm φ p Λ v = seqNorm φ p Λ w := by
  …

/-- Homogeneity of `seqNorm` (`p ≠ 0`). -/
theorem seqNorm_const_mul {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0) (Λ : Set ℂ) (c : ℂ) (v : ℂ → ℂ) :
    seqNorm φ p Λ (fun z ↦ c * v z) = ‖c‖ₑ * seqNorm φ p Λ v := by
  …

/-! ## The local logarithmic potential and Lemma 13 -/

/-- The logarithmic potential of `μ|D(z,R)`:
`p_{z,R}(w) = (2π)⁻¹ ∫_{D(z,R)} log|w - η| dμ(η)`.  (`Δ p_{z,R} = μ|D(z,R)`.) -/
def localPotential (μ : Measure ℂ) (z : ℂ) (R : ℝ) (w : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ η in ball z R, Real.log ‖w - η‖ ∂μ

/-- `|p(w) - p(x)| ≤ (2π)⁻¹ ∫_{D(z,R)} |log|w - η| - log|x - η|| dμ(η)`. -/
theorem abs_localPotential_sub_le_lintegral {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) (z : ℂ) (R : ℝ) (x w : ℂ) :
    |localPotential μ z R w - localPotential μ z R x| ≤ (2 * Real.pi)⁻¹ *
      (∫⁻ η in ball z R, ENNReal.ofReal |Real.log ‖w - η‖ - Real.log ‖x - η‖| ∂μ).toReal := by
  …

/-- Boundedness of the local potential on its disc (the estimate in the proof of Lemma 13):
`|p_{z,R}(w) - p_{z,R}(z)| ≤ C μ(D(z,R))` for `w ∈ D(z,R)`. -/
theorem abs_localPotential_sub_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z w : ℂ) (R : ℝ),
      w ∈ ball z R →
        |localPotential μ z R w - localPotential μ z R z| ≤ C * (μ (ball z R)).toReal := by
  …

/-- The far part of the estimate for `localPotential`: `|log|w - η| - log|x - η|| ≤ 2u` for
`η` outside `D(x, L)`, where `|w - x| = t = u L`. -/
private theorem lintegral_abs_log_far_le {μ : Measure ℂ} {B : Set ℂ} {x w : ℂ} {t L u : ℝ}
    (hL0 : 0 < L) (h2tL : 2 * t ≤ L) (htL : t = u * L) (hdist : dist w x = t) (hu0 : 0 < u) :
    ∫⁻ η in B \ ball x L, ENNReal.ofReal |Real.log ‖w - η‖ - Real.log ‖x - η‖| ∂μ ≤
      ENNReal.ofReal (2 * u) * μ B := by
  …

/-- The final arithmetic of the Hölder estimate for `localPotential`. -/
private theorem localPotential_total {μ : Measure ℂ} {B : Set ℂ} {A C₀ γ s u : ℝ}
    (hC₀ : 0 < C₀) (hA : 0 < A) (hγ1 : γ ≤ 1) (hs0 : 0 < s) (hs4 : s ≤ 1 / 4)
    (hu : u = Real.sqrt s) (hBfin : μ B ≠ ∞) :
    ENNReal.ofReal C₀ * ENNReal.ofReal (2 * A * u ^ γ) + ENNReal.ofReal (2 * u) * μ B ≤
      ENNReal.ofReal (max 2 (2 * A * C₀) * (1 + (μ B).toReal) * s ^ (γ / 2)) := by
  …

/-- **Hölder modulus of continuity of the local potential at scale `ρ`**: for `|w - x| ≤ ρ(x)/4`,
`|p_{z,R}(w) - p_{z,R}(x)| ≤ C (1 + μ(D(z,R))) (|w - x|/ρ(x))^κ`, with `C, κ` depending only on
`Cd`. -/
theorem abs_localPotential_sub_le_rpow (Cd : ℝ≥0) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ ≤ 1 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z : ℂ) (R : ℝ) (x w : ℂ), dist w x ≤ massRadius μ x / 4 →
        |localPotential μ z R w - localPotential μ z R x| ≤
          C * (1 + (μ (ball z R)).toReal) * (dist w x / massRadius μ x) ^ κ := by
  …

theorem continuous_localPotential {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    (z : ℂ) (R : ℝ) : Continuous (localPotential μ z R) := by
  …

/-- `Δ p_{z,R} = μ|D(z,R)` in the sense of distributions. -/
theorem integral_localPotential_mul_laplacian {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) (z : ℂ) (R : ℝ) (χ : ℂ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hc : HasCompactSupport χ) :
    ∫ w, localPotential μ z R w * Laplacian.laplacian χ w = ∫ w in ball z R, χ w ∂μ := by
  …

/-- **Lemma 13, exact local decomposition** (per weight): on `D^K(z)`,
`φ(w) = φ(z) + Re H(w) + (p(w) - p(z))`, where `H` is holomorphic on `D^K(z)`, `H(z) = 0`,
and `p = localPotential μ z (Kρ(z))`. -/
theorem lemma13_decomposition {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) (K : ℝ)
    (z : ℂ) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (rhoBall μ z K) ∧ H z = 0 ∧
      ∀ w ∈ rhoBall μ z K, φ w = φ z + (H w).re +
        (localPotential μ z (K * massRadius μ z) w - localPotential μ z (K * massRadius μ z) z) :=
            by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  set R := K * massRadius μ z
  have hball : rhoBall μ z K = ball z R := rfl
  rw [hball]
  rcases le_or_gt R 0 with hR | hR
  · refine ⟨0, ?_, rfl, ?_⟩
    · rw [ball_eq_empty.2 hR]; exact differentiableOn_empty
    · intro w hw; rw [ball_eq_empty.2 hR] at hw; exact absurd hw (notMem_empty w)
  set p := localPotential μ z R
  have hpc : Continuous p := continuous_localPotential hμ z R
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hweak : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ ball z R → ∫ w, (φ w - p w) * Laplacian.laplacian χ w = 0 := by
  …

/-- **Lemma 13, holomorphic form** (used in the proof of Lemma 19): `h_z = Re H_z` with `H_z`
holomorphic on `D^K(z)` and `H_z(z) = 0`. -/
theorem lemma13_holomorphic (Cd : ℝ≥0) (K : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ z : ℂ, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (rhoBall μ z K) ∧ H z = 0 ∧
        ∀ w ∈ rhoBall μ z K, |φ w - φ z - (H w).re| ≤ A := by
  …

/-- **Lemma 13** (paper, p. 875), uniform: for every `K` there is `A = A(Cd, K)` such that for every
`z` there is `h_z` harmonic in `D^K(z)` with `h_z(z) = 0` and `|φ - φ(z) - h_z| ≤ A` on `D^K(z)`. -/
theorem lemma13 (Cd : ℝ≥0) (K : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ z : ℂ, ∃ h : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd h (rhoBall μ z K) ∧ h z = 0 ∧
        ∀ w ∈ rhoBall μ z K, |φ w - φ z - h w| ≤ A := by
  …

/-- **Weighted local maximum principle** (Lemma 13 with `K = 2` and the maximum modulus principle
for `f e^{-H}`): if `|f| e^{-φ} ≤ B` on the circle `|w - z₀| = r ρ(z₀)`, `0 < r ≤ 1`, then
`|f| e^{-φ} ≤ C B` on the closed disc, with `C = C(Cd)`. -/
theorem norm_mul_exp_le_of_sphere (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ (z₀ : ℂ) (r B : ℝ), 0 < r →
        r ≤ 1 → (∀ w ∈ sphere z₀ (r * massRadius μ z₀), ‖f w‖ * Real.exp (-φ w) ≤ B) →
        ∀ z ∈ closedBall z₀ (r * massRadius μ z₀), ‖f z‖ * Real.exp (-φ z) ≤ C * B := by
  …

end MMO
```

### 5.2 `MarcoMassanedaOrtega/Local.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Integrals
import MarcoMassanedaOrtega.Foundations.NormalFamily
import MarcoMassanedaOrtega.Local.MeanValue
import MarcoMassanedaOrtega.Local.LogEstimates
import MarcoMassanedaOrtega.LocalPotential

/-!
# M07 — Local estimates for functions in `F^p_φ` (paper, §2.2 and §3.1, pp. 875, 883–884)

Blueprint: `blueprint/M07_Local.md`.

* **Lemma 13** (`lemma13`, `lemma13_holomorphic`, `lemma13_decomposition`): on `D^K(z)`,
  `φ = φ(z) + Re H_z + (p_z - p_z(z))` with `H_z` holomorphic, `H_z(z) = 0`, and `p_z` the
  logarithmic potential of `μ|D^K(z)` (`localPotential`), which is bounded and Hölder
  continuous at scale `ρ` with constants depending only on `Cd` (and `K`).
* **Lemma 19 (a), (c)** (`lemma19a`, `lemma19a_pow`, `lemma19c`), in root form, uniform in
  `p ∈ [1, ∞]` and in `Cd`.
* **Oscillation** (`oscillation`, `oscillation_small`): replaces the gradient estimate of
  Lemma 19(b); valid for every doubling weight.
* **Lemma 20** (`lemma20`, and `lemma20_radius` at any radius `s`).
* The weighted local maximum principle (`norm_mul_exp_le_of_sphere`).
* `F^p_φ ⊆ F^q_φ` for `p ≤ q` (`norm_le_fockNorm`, `fockNorm_top_le`, `fockNorm_le_of_le`,
  `MemFock.of_le`), domination (`MemFock.of_norm_le`), the Bessel inequality for `ρ`-separated
  sets (`bessel`, local form `bessel_local`, per-weight form `bessel_inequality`), completeness
  (`memFock_complete`), Fatou and normal families (`fockNorm_le_liminf`,
  `exists_subseq_tendsto_fock`).
* Basic API of `fockNorm` (`fockNorm_const_mul`, `fockNorm_add_le`, `fockNorm_top_eq_eLpNorm`) and
  of `seqNorm` (`seqNorm_mono`, `seqNorm_iUnion_le`, `seqNorm_union_le`, `ofReal_le_seqNorm`,
  `seqNorm_eq_zero_iff`, `seqNorm_const_mul`).

Every quantitative statement is uniform: the constants depend only on the doubling constant
`Cd` and the explicit parameters (README §2.6), so that §4 can apply them to the translated
weights `φ_x` and to `(1 + ε)φ`.

Auxiliary files: `Local/MeanValue.lean` (the mean value inequality on discs and annuli, Step 0 of
Lemma 19) and `Local/LogEstimates.lean` (logarithmic estimates for the local potential and the
measure `σ`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Lemma 19 (a), (c): pointwise estimates -/

/-- **Lemma 19(c)** (paper, p. 883), root form: for `r < s` (and `0 < s`),
`|f(z)| e^{-φ(z)} ≤ C ‖f e^{-φ}‖_{L^p(σ|D^s(z) \ D^r(z))}`. -/
theorem lemma19c (Cd : ℝ≥0) (r s : ℝ) (hs : 0 < s) (hrs : r < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z s) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
          ENNReal.ofReal C * eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ z s \ rhoBall μ z r)) := by
  …

/-- **Lemma 19(a)** (paper, p. 883), root form, uniform in `p ∈ [1, ∞]` and `Cd`:
`|f(z)| e^{-φ(z)} ≤ C ‖f e^{-φ}‖_{L^p(σ|D^r(z))}` for `f` holomorphic on `D^r(z)`. -/
theorem lemma19a (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
          ENNReal.ofReal C * eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ z r)) := by
  …

/-- **Lemma 19(a)** in the printed form, `1 ≤ p < ∞`:
`|f(z)|^p e^{-pφ(z)} ≤ C ∫_{D^r(z)} |f|^p e^{-pφ} dσ`. -/
theorem lemma19a_pow (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ^ p ≤
          ENNReal.ofReal C * ∫⁻ w in rhoBall μ z r,
            ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ^ p ∂(sigmaMeasure μ) := by
  …

/-! ## The oscillation estimate (replaces Lemma 19(b)) -/

/-- `|e^x - 1| ≤ e^{|x|} |x|`. -/
theorem abs_exp_sub_one_le_exp_abs_mul (x : ℝ) : |Real.exp x - 1| ≤ Real.exp |x| * |x| := by
  …

/-- Cauchy estimate and mean value theorem for a function holomorphic on `D(z, rρ)` and bounded
by `M` on `D̄(z, (r/2)ρ)`: `‖G w - G z‖ ≤ M / ((r/4)ρ) · |w - z|` when `|w - z| ≤ τ₀ ρ`,
`τ₀ ≤ r/4`. -/
private theorem oscillation_mvt {G : ℂ → ℂ} {z w : ℂ} {r ρ τ₀ M : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hτ₀0 : 0 < τ₀) (hτ1 : τ₀ ≤ r / 4) (hGd : DifferentiableOn ℂ G (ball z (r * ρ)))
    (hGbd : ∀ ζ, dist ζ z ≤ r / 2 * ρ → ‖G ζ‖ ≤ M) (hτ : dist w z ≤ τ₀ * ρ) :
    ‖G w - G z‖ ≤ M / (r / 4 * ρ) * dist w z := by
  …

/-- Near case of the oscillation estimate: the real-variable computation. -/
private theorem oscillation_near {G : ℂ → ℂ} {z w : ℂ} {r ρ τ₀ V Cb n C₂ mr t φz κ vw : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hτ₀0 : 0 < τ₀) (hτ1 : τ₀ ≤ r / 4) (hτ2 : τ₀ ≤ 1 / 4)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hCb : 0 < Cb)
    (hGd : DifferentiableOn ℂ G (ball z (r * ρ)))
    (hGbd : ∀ ζ, dist ζ z ≤ r / 2 * ρ → ‖G ζ‖ ≤ Real.exp φz * (Real.exp V * (Cb * n)))
    (hb : ‖G z‖ * Real.exp (-φz) ≤ Cb * n) (hb0 : 0 ≤ ‖G z‖ * Real.exp (-φz))
    (ht : dist w z = t) (hτ : t ≤ τ₀ * ρ)
    (hvw : |vw| ≤ C₂ * (1 + mr) * (t / ρ) ^ κ) (hvwV : |vw| ≤ V) (hn : 0 ≤ n) :
    |‖G w‖ * Real.exp (-φz) * Real.exp (-vw) - ‖G z‖ * Real.exp (-φz)| ≤
      (4 * Real.exp (2 * V) * Cb / r + Cb * Real.exp V * (C₂ * (1 + mr))) * (t / ρ) ^ κ * n := by
  …

/-- The norm of `G = f e^{-H}` in terms of that of `f e^{-φ}` and the potential `v`. -/
private theorem oscillation_Gnorm {f H : ℂ → ℂ} {φ v : ℂ → ℝ} {z : ℂ} {D : Set ℂ}
    (hdec : ∀ ζ ∈ D, φ ζ = φ z + (H ζ).re + v ζ) {ζ : ℂ} (hζ : ζ ∈ D) :
    ‖f ζ * Complex.exp (-H ζ)‖ * Real.exp (-φ z) =
      ‖f ζ‖ * Real.exp (-φ ζ) * Real.exp (v ζ) := by
  …

/-- The sup bound for `G = f e^{-H}` near the centre. -/
private theorem oscillation_Gbd {G f : ℂ → ℂ} {φ v : ℂ → ℝ} {z : ℂ} {D : Set ℂ}
    {V Cb n ρ r : ℝ}
    (hGnorm : ∀ ζ ∈ D, ‖G ζ‖ * Real.exp (-φ z) = ‖f ζ‖ * Real.exp (-φ ζ) * Real.exp (v ζ))
    (hvV : ∀ ζ ∈ D, |v ζ| ≤ V)
    (hsup : ∀ ξ, dist ξ z ≤ r / 2 * ρ → ‖f ξ‖ * Real.exp (-φ ξ) ≤ Cb * n)
    (hD : ∀ ζ, dist ζ z ≤ r / 2 * ρ → ζ ∈ D) :
    ∀ ζ, dist ζ z ≤ r / 2 * ρ → ‖G ζ‖ ≤ Real.exp (φ z) * (Real.exp V * (Cb * n)) := by
  …

/-- Geometry for the oscillation estimate: `D^{r/(2+r)}(ξ) ⊆ D^r(z)` when
`|ξ - z| ≤ (r/2) ρ(z)`. -/
private theorem oscillation_rhoBall_sub (μ : Measure ℂ) {r : ℝ} (hr : 0 < r) (z ξ : ℂ)
    (hρ : 0 < massRadius μ z)
    (hξ : dist ξ z ≤ r / 2 * massRadius μ z) : rhoBall μ ξ (r / (2 + r)) ⊆ rhoBall μ z r := by
  …

/-- Far case of the oscillation estimate: both terms are bounded by `Cb n`. -/
private theorem oscillation_far {a b τ₀ κ C t ρ n Cb : ℝ} (hτ₀0 : 0 < τ₀) (hρ : 0 < ρ)
    (hκ : 0 < κ) (hCb : 0 ≤ Cb) (hn : 0 ≤ n) (ha : 0 ≤ a) (haM : a ≤ Cb * n) (hb : 0 ≤ b)
    (hbM : b ≤ Cb * n) (hτ : τ₀ * ρ < t) (hC : 2 * Cb * (τ₀ ^ κ)⁻¹ ≤ C) :
    |a - b| ≤ C * (t / ρ) ^ κ * n := by
  …

/-- The case of an infinite norm in the oscillation estimate. -/
private theorem oscillation_top {a b C κ t ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ) (ht0 : 0 ≤ t)
    (h0 : t = 0 → a = b) :
    ENNReal.ofReal |a - b| ≤ ENNReal.ofReal (C * (t / ρ) ^ κ) * ∞ := by
  …

/-- The local sup bound in the oscillation estimate (from Lemma 19(a) at the smaller radius). -/
private theorem oscillation_hsup {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {f : ℂ → ℂ} {z : ℂ}
    {r Cb : ℝ} (hr : 0 < r) (hρ : 0 < massRadius μ z) (hCb : 0 < Cb)
    (hNt : eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
      ((sigmaMeasure μ).restrict (rhoBall μ z r)) ≠ ∞)
    (h19 : ∀ ξ : ℂ, DifferentiableOn ℂ f (rhoBall μ ξ (r / (2 + r))) →
      ENNReal.ofReal (‖f ξ‖ * Real.exp (-φ ξ)) ≤ ENNReal.ofReal Cb *
        eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
          ((sigmaMeasure μ).restrict (rhoBall μ ξ (r / (2 + r)))))
    (hf : DifferentiableOn ℂ f (rhoBall μ z r)) :
    ∀ ξ, dist ξ z ≤ r / 2 * massRadius μ z → ‖f ξ‖ * Real.exp (-φ ξ) ≤
      Cb * (eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
        ((sigmaMeasure μ).restrict (rhoBall μ z r))).toReal := by
  …

/-- **Oscillation estimate** (replaces Lemma 19(b), README §2.9): for `|w - z| ≤ (r/2) ρ(z)`,
`||f(w)| e^{-φ(w)} - |f(z)| e^{-φ(z)}| ≤ C (|w - z|/ρ(z))^κ ‖f e^{-φ}‖_{L^p(σ|D^r(z))}`,
with `C, κ` depending only on `Cd` and `r`. -/
theorem oscillation (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ ≤ 1 ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ),
        DifferentiableOn ℂ f (rhoBall μ z r) → ∀ w : ℂ, dist w z ≤ r / 2 * massRadius μ z →
          ENNReal.ofReal |‖f w‖ * Real.exp (-φ w) - ‖f z‖ * Real.exp (-φ z)| ≤
            ENNReal.ofReal (C * (dist w z / massRadius μ z) ^ κ) *
              eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
                ((sigmaMeasure μ).restrict (rhoBall μ z r)) := by
  …

/-- **Oscillation estimate, `ε`–`δ` form** (used for Lemma 27(a)). -/
theorem oscillation_small (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ∀ w : ℂ, dist w z ≤ δ * massRadius μ z →
          ENNReal.ofReal |‖f w‖ * Real.exp (-φ w) - ‖f z‖ * Real.exp (-φ z)| ≤
            ENNReal.ofReal ε * eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
              ((sigmaMeasure μ).restrict (rhoBall μ z r)) := by
  …

/-! ## Lemma 20 -/

/-- **Lemma 20 at radius `s`** (`lemma20` is the case `s = 1`; Theorem 31 uses `s = δ/2`):
if `g(a) = 0` then `|g'(a)| e^{-φ(a)} ρ(a) ≤ C ‖g e^{-φ}‖_{L^p(σ|D^s(a))}`, `C = C(Cd, s)`. -/
theorem lemma20_radius (Cd : ℝ≥0) (s : ℝ) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (g : ℂ → ℂ) (a : ℂ), DifferentiableOn ℂ g (rhoBall μ a s) →
        g a = 0 →
        ENNReal.ofReal (‖deriv g a‖ * Real.exp (-φ a) * massRadius μ a) ≤
          ENNReal.ofReal C * eLpNorm (fun w ↦ g w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ a s)) := by
  …

/-- **Lemma 20** (paper, p. 884), root form, uniform:
if `g(a) = 0` then `|g'(a)| e^{-φ(a)} ρ(a) ≤ C ‖g e^{-φ}‖_{L^p(σ|D(a))}`. -/
theorem lemma20 (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (g : ℂ → ℂ) (a : ℂ), DifferentiableOn ℂ g (rhoBall μ a 1) →
        g a = 0 →
        ENNReal.ofReal (‖deriv g a‖ * Real.exp (-φ a) * massRadius μ a) ≤
          ENNReal.ofReal C * eLpNorm (fun w ↦ g w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ a 1)) :=
  lemma20_radius Cd 1 one_pos

/-! ## Inclusions `F^p_φ ⊆ F^q_φ` -/

/-- Pointwise bound in `F^p_φ`: `|f(z)| e^{-φ(z)} ≤ C ‖f‖_{F^p_φ}` (from Lemma 19(a), `r = 1`). -/
theorem norm_le_fockNorm (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ z : ℂ,
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C * fockNorm φ μ p f := by
  …

/-- `F^p_φ ⊆ F^∞_φ` with `‖f‖_∞ ≤ C ‖f‖_p`. -/
theorem fockNorm_top_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : ℂ → ℂ, Differentiable ℂ f →
        fockNorm φ μ ∞ f ≤ ENNReal.ofReal C * fockNorm φ μ p f := by
  …

/-- `F^p_φ ⊆ F^q_φ` for `1 ≤ p ≤ q ≤ ∞`, with `‖f‖_q ≤ C ‖f‖_p` (`C` independent of `p, q`). -/
theorem fockNorm_le_of_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p q : ℝ≥0∞, 1 ≤ p → p ≤ q → ∀ f : ℂ → ℂ, Differentiable ℂ f →
        fockNorm φ μ q f ≤ ENNReal.ofReal C * fockNorm φ μ p f := by
  …

theorem MemFock.of_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p ≤ q) {f : ℂ → ℂ} (hf : MemFock φ μ p f) : MemFock φ μ q f := by
  …

/-- An entire function dominated by a function of `F^p_φ` outside a disc is in `F^p_φ`
(every `p`). -/
theorem MemFock.of_norm_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞}
    {f g : ℂ → ℂ} (hf : MemFock φ μ p f) (hg : Differentiable ℂ g) {R C : ℝ}
    (hle : ∀ z, R ≤ ‖z‖ → ‖g z‖ ≤ C * ‖f z‖) : MemFock φ μ p g := by
  …

/-! ## Bessel inequality for separated sequences -/

/-- **Local Bessel inequality** (Proposition 28): for `Λ` `ρ`-separated with constant `δ` and `f`
holomorphic on a set `U`, the points `a ∈ Λ` with `D^{δ/2}(a) ⊆ U` satisfy
`‖f|_{Λ_U}‖_{ℓ^p_φ} ≤ C ‖f e^{-φ}‖_{L^p(σ|U)}`, `C = C(Cd, δ)` (`bessel` is `U = ℂ`).
`U` need not be open or measurable. -/
theorem bessel_local (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ U : Set ℂ,
        ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U →
          seqNorm φ p {a ∈ Λ | rhoBall μ a (δ / 2) ⊆ U} f ≤
            ENNReal.ofReal C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p
              ((sigmaMeasure μ).restrict U) := by
  …

/-- **Bessel inequality**: for `Λ` `ρ`-separated with constant `δ`,
`‖f|Λ‖_{ℓ^p_φ(Λ)} ≤ C ‖f‖_{F^p_φ}`, `C = C(Cd, δ)`, for every `p ∈ [1, ∞]`. -/
theorem bessel (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ → ∀ p : ℝ≥0∞, 1 ≤ p →
        ∀ f : ℂ → ℂ, Differentiable ℂ f → seqNorm φ p Λ f ≤ ENNReal.ofReal C * fockNorm φ μ p f :=
            by
  obtain ⟨C, hC, h⟩ := bessel_local Cd δ hδ
  refine ⟨C, hC, fun φ μ hφ hd Λ hΛ p hp f hf ↦ ?_⟩
  have h1 := h φ μ hφ hd Λ hΛ p hp univ f hf.differentiableOn
  have hset : {a ∈ Λ | rhoBall μ a (δ / 2) ⊆ univ} = Λ := by simp
  rw [hset, Measure.restrict_univ] at h1
  refine h1.trans ?_
  rcases eq_or_ne p ∞ with rfl | hpt
  · rw [fockNorm_top_eq_eLpNorm hφ hf.continuous]
  · rw [fockNorm_of_ne_top hpt]

/-- **Bessel (Carleson) inequality, per weight** (form used by M14, M16, M19). -/
theorem bessel_inequality {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) :
    ∃ B : ℝ≥0, ∀ f : ℂ → ℂ, MemFock φ μ p f → seqNorm φ p Λ f ≤ B * fockNorm φ μ p f := by
  …

/-! ## Completeness, Fatou, normal families -/

/-- For `0 < p < ∞`: `‖h‖_{F^p_ψ(ν)} = (∫ (|h| e^{-ψ})^p ρ_ν⁻² dm)^{1/p}` (measurable data;
no hypothesis on `ν`). -/
theorem fockNorm_eq_lintegral {ψ : ℂ → ℝ} {ν : Measure ℂ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞)
    {h : ℂ → ℂ} (hm : Measurable fun z ↦ h z * (Real.exp (-ψ z) : ℂ)) :
    fockNorm ψ ν p h = (∫⁻ z, ENNReal.ofReal ((‖h z‖ * Real.exp (-ψ z)) ^ p.toReal *
      (massRadius ν z ^ 2)⁻¹)) ^ (1 / p.toReal) := by
  …

/-- `‖f - g‖ = ‖g - f‖` in `F^p_φ`. -/
theorem fockNorm_sub_comm (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (f g : ℂ → ℂ) :
    fockNorm φ μ p (fun z ↦ f z - g z) = fockNorm φ μ p (fun z ↦ g z - f z) := by
  …

/-- **Fatou's lemma for `fockNorm` with varying weights**: if `f_n → g`, `φ_n → φ'` and
`ρ_{μ_n} → ρ_{μ'}` pointwise, then `‖g‖_{F^p_{φ'}} ≤ liminf ‖f_n‖_{F^p_{φ_n}}`. -/
theorem fockNorm_le_liminf {p : ℝ≥0∞} {φs : ℕ → ℂ → ℝ} {μs : ℕ → Measure ℂ}
    {fs : ℕ → ℂ → ℂ} {φ' : ℂ → ℝ} {μ' : Measure ℂ} {g : ℂ → ℂ}
    (hφc : ∀ n, Continuous (φs n)) (hfc : ∀ n, Continuous (fs n))
    (hφ : ∀ z, Tendsto (fun n ↦ φs n z) atTop (𝓝 (φ' z)))
    (hρ : ∀ z, Tendsto (fun n ↦ massRadius (μs n) z) atTop (𝓝 (massRadius μ' z)))
    (hg : ∀ z, Tendsto (fun n ↦ fs n z) atTop (𝓝 (g z))) :
    fockNorm φ' μ' p g ≤ liminf (fun n ↦ fockNorm (φs n) (μs n) p (fs n)) atTop := by
  …

/-- **Completeness of `F^p_φ`**: a Cauchy sequence converges, in norm and locally uniformly. -/
theorem memFock_complete {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : ℕ → ℂ → ℂ} (hf : ∀ n, MemFock φ μ p (f n))
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m, N ≤ m → ∀ n, N ≤ n →
      fockNorm φ μ p (fun z ↦ f m z - f n z) < ε) :
    ∃ g : ℂ → ℂ, MemFock φ μ p g ∧ TendstoLocallyUniformly f g atTop ∧
      Tendsto (fun n ↦ fockNorm φ μ p (fun z ↦ f n z - g z)) atTop (𝓝 0) := by
  …

/-- **Montel, locally bounded form**: a sequence of entire functions that is uniformly bounded on
every disc `D̄(0, R)` has a locally uniformly convergent subsequence (limit entire). -/
theorem exists_subseq_tendstoLocallyUniformly_of_bounded {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n))
    (hb : ∀ R : ℝ, ∃ B : ℝ, ∀ n, ∀ z ∈ closedBall (0 : ℂ) R, ‖F n z‖ ≤ B) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      TendstoLocallyUniformly (fun k ↦ F (ns k)) g atTop :=
  exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall hF hb

/-- **Normal families in `F^p` with varying weights** (used by Proposition 28, Lemma 29,
Theorem 36, Lemma 38): if `(φ_n, μ_n)` are doubling weights with a common constant `Cd`,
`φ_n → φ'` locally uniformly, `ρ_{μ_n} → ρ_{μ'}` pointwise, and `‖f_n‖_{F^p_{φ_n}} ≤ M`, then a
subsequence converges locally uniformly to an entire `g` with
`‖g‖_{F^p_{φ'}} ≤ liminf ‖f_n‖_{F^p_{φ_n}}`. -/
theorem exists_subseq_tendsto_fock (Cd : ℝ≥0) {p : ℝ≥0∞} (hp : 1 ≤ p) {φs : ℕ → ℂ → ℝ}
    {μs : ℕ → Measure ℂ} (hφs : ∀ n, IsDoublingWeight (φs n) (μs n))
    (hd : ∀ n, IsDoublingWith (μs n) Cd) {φ' : ℂ → ℝ} {μ' : Measure ℂ}
    (hφ' : TendstoLocallyUniformly φs φ' atTop)
    (hρ : ∀ z, Tendsto (fun n ↦ massRadius (μs n) z) atTop (𝓝 (massRadius μ' z)))
    {fs : ℕ → ℂ → ℂ} (hf : ∀ n, Differentiable ℂ (fs n)) {M : ℝ≥0}
    (hM : ∀ n, fockNorm (φs n) (μs n) p (fs n) ≤ M) :
    ∃ (ns : ℕ → ℕ) (g : ℂ → ℂ), StrictMono ns ∧ Differentiable ℂ g ∧
      TendstoLocallyUniformly (fun k ↦ fs (ns k)) g atTop ∧
      fockNorm φ' μ' p g ≤ liminf (fun n ↦ fockNorm (φs n) (μs n) p (fs n)) atTop := by
  …

end MMO
```

---

## 6. Interface: needed from other modules

- **M00** (`Defs.lean`, `Basic.lean`): uses `IsDoublingWeight` (fields `weight`, `doubling`), the fields
  `continuousOn`, `laplacian_eq` of `IsSubharmonicWeight` (§4.3, §4.9), the fields `doublingWith`, `measure_ball_lt_top`
  of `IsDoublingMeasure` (§4.2), `sigmaMeasure`, `fockNorm`, `MemFock`, `seqNorm`, `rhoBall`, `IsRhoSeparated`.
- **M01** (`Foundations/NormalFamily.lean`): uses `exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall` (§4.9).
- **M02** (`Doubling/Basic.lean`): uses `IsDoublingWeight.isDoublingMeasure` (§4.1, §4.3, §4.7),
  `IsDoublingMeasure.massRadius_pos` (§4.1, §4.2 P3, §4.3), `.lipschitzWith_massRadius` (§3, §4.4, §4.5),
  `.continuous_massRadius`, `.measure_singleton` (§4.2), `measure_rhoBall_bounds` (§3, §4.2 P2, §4.3), `corollary3`
  (§3), `massRadius_nonneg`, `massRadius_le_add_dist`, `continuous_massRadius_any` (§4.9: `ρ_ν` for an arbitrary
  measure `ν`).
- **M03** (`Integrals.lean`): uses `lemma5a` (§4.2 P1, P2), `lemma5a_offCenter` (§4.2 P1),
  `IsDoublingMeasure.locallyIntegrable_log_norm_sub` (§4.2), `IsDoublingMeasure.sigmaMeasure_ball_lt_top` (§4.7),
  `IsRhoSeparatedWith`, `IsRhoSeparatedWith.pairwiseDisjoint`, `isRhoSeparated_iff` (§4.8).
- **OC** (vendored): uses `OC.integral_logPotential_mul_laplacian` (§4.2 P4), `OC.continuous_laplacian` (it takes
  `ContDiff ℝ 2 χ`: `ContDiff.of_le` from `⊤`), `OC.hasCompactSupport_laplacian`, `OC.harmonicOnNhd_of_weakHarmonic`
  (§4.3), `OC.lintegral_ball_eq_lintegral_circle` (§4.4 Step 0, modelled on `OC.norm_sq_le_lintegral_ball`).
- Mathlib: the names listed under "Depends on".

M07 owns the `seqNorm` API, including `seqNorm_mono` and `seqNorm_iUnion_le` (used by M19).

---

## 7. Implementation notes

- **Imports.** `Local.lean` imports `MarcoMassanedaOrtega.Integrals` (M03; through `Doubling/Basic` also
  `MarcoMassanedaOrtega.Bridge`, i.e. the vendored `OC` lemmas) and `MarcoMassanedaOrtega.Foundations.NormalFamily`
  (M01, for §4.9).
- **Suggested split** if the file grows beyond 1500 lines:
  - `Local/Potential.lean` (§4.2–4.3);
  - `Local/Pointwise.lean` (§4.4–4.7);
  - `Local/Normal.lean` (§4.8–4.9).
- **The mean value step (§4.4 Step 0)** is the only genuinely new analytic lemma. Prove it once for a general
  measurable set of the form `D(c,s) ∖ D(c,r')` (`0 ≤ r' < s`), and get both 19(a) (`r' = 0`) and 19(c) from it.
- **ENNReal bookkeeping.**
  - State intermediate inequalities in `ℝ≥0∞` throughout.
  - `ENNReal.ofReal (‖f z‖ * exp (-φ z)) = ‖f z * exp(-φ z)‖ₑ` (`ofReal_norm`, `norm_mul`,
    `Complex.norm_real`), which makes `eLpNorm_mono` and `le_iSup` directly applicable.
- **`p = ∞` in `lemma19a`.** `eLpNorm F ∞ (σ|D) = essSup`. Step 0 gives `|G(c)| ≤ ‖G‖_{L^∞(dm|D)}`, and
  `dm|D ≪ σ|D ≪ dm|D` (positive finite density on `D`), so the essential suprema agree. Alternatively, treat `p = ∞`
  directly by continuity: `|F(z)| ≤ essSup` on an open set of positive measure.
- **Oscillation, Lean shape.** Prove a real-valued inequality with `N := (eLpNorm …).toReal` under `eLpNorm … ≠ ∞`,
  then convert (the case `= ∞` is trivial).
- **`eLpNorm` of non-measurable functions.** In this Mathlib, `eLpNorm g p ν = ∞` when `g` is not
  AEStronglyMeasurable for `ν` (`LpSeminorm/Defs.lean`), and `eLpNorm_mono_enorm`, `eLpNorm_mono_ae` require the
  measurability of the smaller function. All functions in this module are continuous on the relevant set (holomorphic
  `f`, continuous `φ`), so this only costs a `ContinuousOn.aestronglyMeasurable` per use; in `bessel_local` the
  non-measurable case (`F` not AEStronglyMeasurable for `σ|U`) is trivial (right side `∞`).

### 7.1 Formal proof (implementation, branch `impl/im-local`)

All 36 declarations of `Local.lean` are proved; the only `sorryAx` they depend on comes from the upstream
M02/M03 statements (`IsDoublingWeight.isDoublingMeasure`, `.exists_isDoublingMeasure`,
`IsDoublingMeasure.massRadius_pos`, `.measure_singleton`, `.locallyIntegrable_log_norm_sub`,
`.sigmaMeasure_ball_lt_top`, `massRadius_nonneg`, `massRadius_le_add_dist`, `continuous_massRadius_any`,
`measure_rhoBall_bounds`, `lemma5a`, `lemma5a_offCenter`, `isRhoSeparated_iff`,
`IsRhoSeparatedWith.pairwiseDisjoint`). `lipschitzWith_massRadius`, `continuous_massRadius` and `corollary3`
(listed in §6) are not needed: `massRadius_le_add_dist` gives `ρ(ζ) ≤ (1 + t)ρ(z)` on `D^t(z)`.

**Files.**
- `Local/MeanValue.lean` (Mathlib + vendored `OC` polar coordinates only): `ofReal_two_pi_mul_norm_le_lintegral_circle`,
  `enorm_mul_volume_le_lintegral_annulus` (`‖G(c)‖·|A| ≤ ∫_A ‖G‖`), `volume_annulus`,
  `enorm_mul_volume_rpow_le_eLpNorm_annulus` (`‖G(c)‖|A|^{1/p} ≤ ‖G‖_{L^p(A)}`), and the form used by Lemma 19,
  `enorm_le_eLpNorm_annulus_of_le`: if `ν ≥ κ dm` on `A = D(c,s) ∖ D(c,r')`, then
  `‖G(c)‖ ≤ max(1, 1/(κ|A|)) ‖G‖_{L^p(ν|A)}`.
- `Local/LogEstimates.lean`: `abs_log_sub_log_le_log_add_log`, `abs_log_sub_log_le_of_two_mul_le`,
  `measurable_ofReal_log_div_dist`, `lintegral_abs_log_sub_le_near` (the near-part estimate, see below),
  `integrableOn_log_norm_sub_ball`, `measurable_sigmaDensity`, `IsDoublingMeasure.isOpenPosMeasure_sigma`,
  `ofReal_mul_volume_le_sigmaMeasure` (`σ ≥ ((1+t)ρ(z))⁻² dm` on `D^t(z)`).
- Auxiliary lemmas in `Local.lean`: `fockNorm_of_ne_top`, `fockNorm_top`, `rpow_sum_fin_le_sum_rpow`,
  `abs_localPotential_sub_le_lintegral`, `abs_exp_sub_one_le_exp_abs_mul`, `fockNorm_eq_lintegral`,
  `fockNorm_sub_comm`. Declarations were reordered where a proof uses a later one (`lemma13` after
  `lemma13_holomorphic`, `lemma19a`/`lemma19a_pow` after `lemma19c`, `lemma20` after `lemma20_radius`, `bessel`
  after `bessel_local`, `memFock_complete` after `fockNorm_le_liminf`).

**Deviations from §4.**
- *`fockNorm_add_le` (§4.1).* In this Mathlib `eLpNorm_add_le` has no measurability hypotheses (a
  non-AEStronglyMeasurable summand has `eLpNorm = ∞`), and the `p = ∞` case is pointwise. So the frozen hypotheses
  `hφ`, `hf`, `hg` are **unused** (linter warning; reported for central handling, not renamed).
- *`fockNorm_top_eq_eLpNorm` (§4.1)* as planned, with `IsOpenPosMeasure σ` proved from `withDensity_apply_eq_zero`.
- *Near part (§4.2).* One lemma covers P1 and P2: if `N ⊆ D(x,S) ∩ D(w,S)` is measurable then
  `∫_N |log|w−η| − log|x−η|| dμ ≤ C μ(D(x,S))`, from `lemma5a` at `(x,S)` and `lemma5a_offCenter` at `(x,w,S)` (both
  centred at `x`, so the doubling step `D(w,S) ⊆ D(x,2S)` of §4.2 is not needed). P1 applies it with `x = z`, `S = 2R`
  and one doubling step, `C_{P1} = (2π)⁻¹ C max(Cd,1)`. P2 uses the radius `L = √(tρ(x))` (`= Mt`) for the split and
  `S = L + t`. The Bochner integral is bounded through `norm_integral_le_lintegral_norm`; all splitting is done in
  `∫⁻` (`lintegral_inter_add_sdiff`), with the singular points `η = x, w` removed by `measure_singleton`.
- *Lemma 19 (§4.4).* `lemma19c` is proved first (with `r₊ = max(r,0)` and `G = e^{−φ(z)} f e^{−H}`), and `lemma19a`
  is its case `r = 0` (`D^0(z) = ∅`). The `dm → dσ` comparison is the hypothesis `ν ≥ κ dm` of
  `enorm_le_eLpNorm_annulus_of_le` with `κ = ((1+s)ρ(z))⁻²`; the resulting constant
  `max(1, (1+s)²/(π(s² − r₊²)))` is the blueprint's. `p = ∞` needs no separate treatment (Hölder with `q = ∞`).
- *Oscillation (§4.5).* Single local sup constant `C_b = C_{19a}(r/(2+r))`, valid on `|ξ − z| ≤ (r/2)ρ`
  (`D^{r/(2+r)}(ξ) ⊆ D^r(z)` since `ρ(ξ) ≤ (1 + r/2)ρ`); Cauchy estimates on circles of radius `(r/4)ρ` around the
  points of `D̄(z, τ₀ρ)`, `τ₀ = min(r/4, 1/4)`; constant `C' = 4e^{2V}C_b/r + C_b e^V C_{P2}(1 + m_r)`. Note that
  `t/ρ ≤ 1` (used to replace `t/ρ` by `(t/ρ)^κ`) holds only in the near case; for `r > 2` the far case has
  `t/ρ ≤ r/2`, where only `(t/ρ)^κ ≥ τ₀^κ` is used.
- *Bessel (§4.8).* `bessel` is `bessel_local` with `U = ℂ` plus `fockNorm_top_eq_eLpNorm` for `p = ∞`.
- *`MemFock.of_norm_le` (§4.7).* The majorant is real-valued, `M'·1_D + |C|·‖F‖` with `M' = max(M,0)`
  (`MemLp.mono'`): a complex-valued sum would not have norm equal to the sum.
- *Fatou (§4.9).* Through the explicit formula `fockNorm_eq_lintegral`
  (`‖h‖ = (∫ ofReal((|h|e^{−ψ})^p ρ_ν^{−2}) dm)^{1/p}`, valid for every measure `ν`), so that Fatou's lemma is
  applied to `dm` with the density inside the integrand. `g` and `φ'` are measurable as pointwise limits
  (`measurable_of_tendsto_metrizable`); this is also needed for `p = 0`, where `eLpNorm _ 0 _ = 0` requires
  AEStronglyMeasurable in this Mathlib. The last step is `Monotone.map_liminf_of_continuousAt` for `x ↦ x^{1/p}`.
- *Normal families (§4.9).* The local bound on `D̄(0,R)` uses `e^{max(sup|φ'|+1, ∑_{n<N} sup|φ_n|)}`.

**[NOTEBOOK] candidates.** None new: the formal proofs confirm the M07 entries of §1 (Lemma 13 (G), Lemma 19 (S),
19(c) (T), 19(b) (E, G, D), Lemma 20 (S)). A minor (S) remark: Lemma 19(a) is the degenerate case (inner radius `0`)
of 19(c), so one mean value argument on annuli proves both.
