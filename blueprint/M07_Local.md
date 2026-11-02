# M07 — Local estimates in `F^p_φ`: Lemma 13, Lemma 19 (a)(c), oscillation, Lemma 20, inclusions, Bessel, completeness, normal families

**Lean file:** `MarcoMassanedaOrtega/Local.lean` (namespace `MMO`).

**Paper:** p. 875 (Lemma 13), pp. 883–884 (Lemma 19, Lemma 20). The inclusions, the Bessel inequality, completeness
and normal families are not numbered in the paper. They are used implicitly throughout §4: Lemma 27, Proposition 28,
Lemma 29, Theorem 31, Corollary 32, Lemma 33, Theorems 35, 36, Lemma 38.

**Statements covered** (all in `Local.lean`):

| Lean | Paper | Kind |
|---|---|---|
| `fockNorm_const_mul`, `fockNorm_add_le` | — | basic API |
| `massRadius_nonneg`, `massRadius_le_add_dist`, `continuous_massRadius_any` | — | `ρ` for an arbitrary measure (1-Lipschitz) |
| `localPotential` (def), `abs_localPotential_sub_le`, `abs_localPotential_sub_le_rpow`, `continuous_localPotential`, `integral_localPotential_mul_laplacian` | proof of Lemma 13 | local log-potential |
| `lemma13_decomposition`, `lemma13`, `lemma13_holomorphic` | Lemma 13 | uniform |
| `lemma19a`, `lemma19a_pow`, `lemma19c` | Lemma 19 (a), (c) | uniform, root form uniform in `p` |
| `oscillation`, `oscillation_small` | replaces Lemma 19 (b) | uniform, general doubling weights |
| `lemma20` | Lemma 20 | uniform |
| `norm_le_fockNorm`, `fockNorm_top_le`, `fockNorm_le_of_le`, `MemFock.of_le` | `F^p ⊆ F^q`, `p ≤ q` | uniform in `p, q` |
| `bessel` | Bessel inequality | uniform in `Cd, δ, p` |
| `memFock_complete` | completeness | per weight |
| `fockNorm_le_liminf`, `exists_subseq_tendstoLocallyUniformly_of_bounded`, `exists_subseq_tendsto_fock` | Fatou, Montel, normal families | uniform |

**Depends on.**
- M00: `IsDoublingWeight`, `IsDoublingWith`, `massRadius`, `sigmaMeasure`, `fockNorm`, `MemFock`, `seqNorm`,
  `rhoBall`, `IsDoublingMeasure`.
- M02 (`Doubling/Basic.lean`):
  - `IsDoublingWeight.isDoublingMeasure`;
  - `IsDoublingMeasure.massRadius_pos`, `.lipschitzWith_massRadius`, `.continuous_massRadius`,
    `.measure_ball_lt_top`, `.doublingWith`, `.measure_singleton`;
  - `measure_rhoBall_bounds` (constants `γ ∈ (0,1]`, `A_γ`);
  - `corollary3`.
- M03 (`Integrals.lean`):
  - `lemma5a` (constant `C₅`);
  - `lemma5a_offCenter` and `IsDoublingMeasure.locallyIntegrable_log_norm_sub` (on `main`);
  - `IsRhoSeparatedWith`, `IsRhoSeparatedWith.pairwiseDisjoint` (on `main`).
- M01 / vendored OC:
  - `OC.harmonicOnNhd_of_weakHarmonic` (Weyl's lemma for `Δ`, continuous form, `Potential/Weyl.lean`);
  - `OC.integral_logPotential_mul_laplacian` (`Potential/Fundamental.lean`);
  - `OC.lintegral_ball_eq_lintegral_circle` (`Foundations/Polar.lean`);
  - `MMO.exists_tendstoLocallyUniformlyOn_of_ultrafilter` and
    `MMO.exists_subseq_tendstoLocallyUniformly_of_differentiable` (M01, `Foundations/NormalFamily.lean`, on `main`).
- Mathlib (names checked with `grep` in `.lake/packages/mathlib/Mathlib`):
  - harmonic functions and the mean value property: `InnerProductSpace.HarmonicOnNhd`,
    `InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`, `AnalyticAt.harmonicAt_re`,
    `DiffContOnCl.circleAverage`, `norm_circleAverage_le_circleAverage_norm`;
  - `L^p` seminorms: `eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `eLpNorm_mono_measure`,
    `eLpNorm_smul_measure_of_ne_zero`, `eLpNorm_add_le`, `eLpNorm_const_smul`, `eLpNorm_lim_le_liminf_eLpNorm`;
  - integration: `lintegral_liminf_le'`, `lintegral_withDensity_eq_lintegral_mul`, `lintegral_biUnion_finset`,
    `ENNReal.tsum_eq_iSup_sum`, `Measure.eqOn_open_of_ae_eq`;
  - holomorphic functions: `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, `norm_image_sub_le_of_norm_deriv_le`,
    `dslope`, `dslope_same`, `dslope_of_ne`, `differentiableOn_dslope`, `TendstoLocallyUniformlyOn.differentiableOn`;
  - uniform convergence: `TendstoLocallyUniformly.continuous`, `tendstoLocallyUniformly_iff_forall_isCompact`,
    `tendstoLocallyUniformlyOn_iUnion`, `UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto`;
  - filters and sequences: `ContinuousMap.tendsto_iff_tendstoLocallyUniformly`, `Ultrafilter.exists_le`,
    `MapClusterPt.tendsto_subseq`, `Filter.extraction_forall_of_frequently`, `frequently_lt_of_liminf_lt`,
    `measurable_of_tendsto_metrizable`.

**Used by.**
- M09:
  - `remark6_uniform` uses `norm_le_fockNorm`;
  - `IsMultiplierWith.norm_deriv_bounds` uses nothing from here, but its users combine it with `lemma20`.
- M11/M12: `lemma13` (the translated weights `φ_x`, Lemma 24), `exists_subseq_tendsto_fock`.
- M13:
  - Lemma 27(a) uses `oscillation_small` (in place of Lemma 19(b));
  - Lemma 27(b) uses `oscillation`;
  - Lemma 27(c), (d) use `bessel`, `norm_le_fockNorm`;
  - Proposition 28, Lemma 29, Corollary 32 and Lemma 33 use `exists_subseq_tendsto_fock` and `fockNorm_le_liminf`;
  - Theorem 31 uses `lemma20` and `bessel`;
  - the closed-graph argument for `M(Λ)` uses `memFock_complete`.
- M14: Theorems 35, 36 use `fockNorm_le_of_le`, `MemFock.of_le`, `exists_subseq_tendsto_fock`; Lemma 38 uses
  `exists_subseq_tendsto_fock`.
- M16, M18: Lemma 45 uses `F^p ⊆ F^∞` (`fockNorm_top_le`), and `bessel`.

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
  - The decomposition (7) itself, i.e. the Riesz decomposition, is not justified for a function given only with a
    distributional Laplacian.
  - We replace the Green function by the logarithmic potential `p` of `μ|D^K(z)`. Then `φ − p` is weakly harmonic and
    continuous, hence harmonic by Weyl's lemma, and both terms of `p(w) − p(z)` are bounded by Lemma 5(a) at `z` and
    at `w` (§4.2).
- **[NOTEBOOK] Lemma 19, p. 883, the constant depends on `p` (S).**
  - In the printed form (powers `p`), `C` depends on `p` as well as on `r`; for (a) it is `e^{pA(r)} (1+r)²/(πr²)`.
  - In the root form `|f(z)|e^{−φ(z)} ≤ C ‖f e^{−φ}‖_{L^p(σ|D^r(z))}` the constant can be chosen independent of
    `p ∈ [1, ∞]`, because `a^{1/p} ≤ max(1, a)`.
  - We state the root form (`lemma19a`, `lemma19c`); `lemma19a_pow` is the printed form.
- **[NOTEBOOK] Lemma 19(a), proof, p. 883 (T, minor).** The printed "`≃ ∫_{D^r(z)} |f|^p e^{−pφ} dσ`" holds only as `≲`.
  It uses the lower bound `h_z + φ(z) ≥ φ − A` and `ρ(ζ) ≤ (1 + r)ρ(z)` on `D^r(z)`.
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
  the standing assumption after Remark 5 (regularised weights). It is used for:
  - Lemma 27(a), (b), where we use `oscillation` / `oscillation_small` instead;
  - Theorem C, p. 884, for the lower bound `|P_η| ≳ e^{φ − φ(η)}` on `D^r(η)`; we get it from the multiplier
    (`theorem18_strong`, M09).

  Our oscillation estimate holds for every doubling weight, with a Hölder modulus `(|w − z|/ρ(z))^κ`, `κ = γ/2`,
  instead of the Lipschitz modulus `|w − z|/ρ(z)` that 19(b) would give. All uses only need a modulus tending to 0.
- **[NOTEBOOK] Lemma 20 (S).** Holomorphy of `g` on `D(λ)` suffices; `g` need not be entire. Same for Lemma 19.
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
     `massRadius ν` is 1-Lipschitz for every measure `ν` (§4.9).
9. **Hypotheses kept minimal** (unused-variable linter): `0 < r` only where the statement is false for `r ≤ 0`;
   `0 < s ∧ r < s` in 19(c) (for `r < 0`, `D^r = ∅` and 19(c) reduces to 19(a)).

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
- `∫_{D(z,R)} b dμ = ∫ (log(2R/|w − η|) + log 2) dμ ≤ (C₅' + log 2) μ(D(z,R))`, by `lemma5a_offCenter` with
  `w ∈ closedBall z R`. The integrand `log(2R/|w−η|) ≥ 0` since `|w − η| < 2R`.

  Without `lemma5a_offCenter`: `D(z,R) ⊆ D(w,2R)`, so `∫ b ≤ ∫_{D(w,2R)} log(2·2R/|w−η|) ≤ C₅ μ(D(w,2R))`, and
  `μ(D(w,2R)) ≤ μ(D(z,4R)) ≤ Cd² μ(D(z,R))`.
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
- Multiply by `(2π)⁻¹` (`integral_mul_left`), and use `∫ χ dν = ∫_{ball z R} χ dμ`.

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
- `eLpNorm F p (σ|D)^p = ∫⁻_D ‖F‖ₑ^p dσ`, by `eLpNorm_eq_lintegral_rpow_enorm` for `p ≠ 0, ∞`;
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
   - By the mean value theorem (`norm_image_sub_le_of_norm_deriv_le`, segment convex):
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

Fix the constant `C_c := C_{19c}(Cd, 1/2, 1)` of `lemma19c` with `r = 1/2`, `s = 1`, and let `C := 2C_c`.
- Given `g` holomorphic on `D^1(a)` with `g(a) = 0`, let `G := dslope g a`. It is holomorphic on `D^1(a)`
  (`differentiableOn_dslope`, the ball being a neighbourhood of `a`), and `G(a) = g'(a)` (`dslope_same`).
- For `w ∈ D^1(a) ∖ D^{1/2}(a)`: `G(w) = g(w)/(w − a)` (`dslope_of_ne`, `slope`, `g(a) = 0`), so
  `|G(w)| ≤ 2|g(w)|/ρ(a)`.
- 19(c): `|g'(a)|e^{−φ(a)} ≤ C_c ‖G e^{−φ}‖_{L^p(σ|Ann)} ≤ (2C_c/ρ(a)) ‖g e^{−φ}‖_{L^p(σ|Ann)}`, by `eLpNorm_mono` and
  `eLpNorm_const_mul`. Moreover `‖g e^{−φ}‖_{L^p(σ|Ann)} ≤ ‖g e^{−φ}‖_{L^p(σ|D^1(a))}` (`Measure.restrict_mono`).
- Multiply by `ρ(a) > 0`.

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

### 4.9 Completeness, Fatou, normal families

**Lipschitz `massRadius` for every measure** (`massRadius_nonneg`, `massRadius_le_add_dist`,
`continuous_massRadius_any`; used for measurability). For every measure `ν`,
`massRadius ν z ≤ massRadius ν w + |z − w|`.
- Let `S_x := {r > 0 : 1 ≤ ν(D(x,r))}`.
- If `r ∈ S_w`, then `r + |z−w| ∈ S_z`, because `D(w,r) ⊆ D(z, r + |z−w|)`. Hence
  `ρ_ν(z) ≤ ρ_ν(w) + |z−w|` (`csInf_le`, `le_csInf`).
- If `S_w = ∅`, then `S_z = ∅` by the same inclusion with the roles exchanged, and both radii are `0`.

So `massRadius ν` is continuous, hence measurable, and `sigmaMeasure ν` has a measurable density.
`massRadius_nonneg`: `sInf` of a set of positive reals, or `sInf ∅ = 0`, so `≥ 0` (`Real.sInf_nonneg`).
`continuous_massRadius_any`: `LipschitzWith 1` from the two inequalities (`LipschitzWith.of_le_add`).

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

**`exists_subseq_tendstoLocallyUniformly_of_bounded`** (Montel, locally bounded form).
- Let `𝒰 ≥ atTop` be an ultrafilter (`Ultrafilter.exists_le`).
- For `k ∈ ℕ`, apply `MMO.exists_tendstoLocallyUniformlyOn_of_ultrafilter` (M01) on `U_k := D(0, k+1)` with the
  constant bound `B(k+1)`. This gives `H_k` with `F → H_k` locally uniformly on `U_k` along `𝒰`.
- Limits along `𝒰` are unique (`ℂ` Hausdorff, `tendsto_nhds_unique`), so `H_k = H_j` on `U_{min(k,j)}`.
- Define `g(z) := H_{⌈‖z‖⌉₊}(z)`. Then `g = H_k` on `U_k` for every `k`. Hence `F → g` locally uniformly on every
  `U_k` (`TendstoLocallyUniformlyOn.congr`), so on `⋃ U_k = ℂ` (`tendstoLocallyUniformlyOn_iUnion`, `U_k` open), and
  `g` is entire.
- Extract a subsequence exactly as in M01's `exists_subseq_tendstoLocallyUniformly_of_differentiable`:
  - pass to `C(ℂ,ℂ)` with the compact-open topology, which is first countable;
  - use `ContinuousMap.tendsto_iff_tendstoLocallyUniformly`;
  - a limit along `𝒰` is a cluster point along `atTop` (`ClusterPt.of_le_nhds`, `MapClusterPt` via `map_mono`);
  - conclude with `MapClusterPt.tendsto_subseq`.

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

## 5. Lean statements (verbatim from `MarcoMassanedaOrtega/Local.lean`)

```lean
theorem massRadius_nonneg (μ : Measure ℂ) (z : ℂ) : 0 ≤ massRadius μ z := sorry

theorem massRadius_le_add_dist (μ : Measure ℂ) (z w : ℂ) :
    massRadius μ z ≤ massRadius μ w + dist z w := sorry

theorem continuous_massRadius_any (μ : Measure ℂ) : Continuous (massRadius μ) := sorry

theorem fockNorm_const_mul (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (c : ℂ) (f : ℂ → ℂ) :
    fockNorm φ μ p (fun z ↦ c * f z) = ‖c‖ₑ * fockNorm φ μ p f := sorry

theorem fockNorm_add_le {φ : ℂ → ℝ} (μ : Measure ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hφ : Continuous φ)
    {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    fockNorm φ μ p (fun z ↦ f z + g z) ≤ fockNorm φ μ p f + fockNorm φ μ p g := sorry

def localPotential (μ : Measure ℂ) (z : ℂ) (R : ℝ) (w : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ η in ball z R, Real.log ‖w - η‖ ∂μ

theorem abs_localPotential_sub_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z w : ℂ) (R : ℝ),
      w ∈ ball z R →
        |localPotential μ z R w - localPotential μ z R z| ≤ C * (μ (ball z R)).toReal := sorry

theorem abs_localPotential_sub_le_rpow (Cd : ℝ≥0) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ ≤ 1 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z : ℂ) (R : ℝ) (x w : ℂ), dist w x ≤ massRadius μ x / 4 →
        |localPotential μ z R w - localPotential μ z R x| ≤
          C * (1 + (μ (ball z R)).toReal) * (dist w x / massRadius μ x) ^ κ := sorry

theorem continuous_localPotential {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    (z : ℂ) (R : ℝ) : Continuous (localPotential μ z R) := sorry

theorem integral_localPotential_mul_laplacian {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) (z : ℂ) (R : ℝ) (χ : ℂ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hc : HasCompactSupport χ) :
    ∫ w, localPotential μ z R w * Laplacian.laplacian χ w = ∫ w in ball z R, χ w ∂μ := sorry

theorem lemma13_decomposition {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) (K : ℝ)
    (z : ℂ) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (rhoBall μ z K) ∧ H z = 0 ∧
      ∀ w ∈ rhoBall μ z K, φ w = φ z + (H w).re +
        (localPotential μ z (K * massRadius μ z) w - localPotential μ z (K * massRadius μ z) z) :=
  sorry

theorem lemma13 (Cd : ℝ≥0) (K : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ z : ℂ, ∃ h : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd h (rhoBall μ z K) ∧ h z = 0 ∧
        ∀ w ∈ rhoBall μ z K, |φ w - φ z - h w| ≤ A := sorry

theorem lemma13_holomorphic (Cd : ℝ≥0) (K : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ z : ℂ, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (rhoBall μ z K) ∧ H z = 0 ∧
        ∀ w ∈ rhoBall μ z K, |φ w - φ z - (H w).re| ≤ A := sorry

theorem lemma19a (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
          ENNReal.ofReal C * eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ z r)) := sorry

theorem lemma19a_pow (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ^ p ≤
          ENNReal.ofReal C * ∫⁻ w in rhoBall μ z r,
            ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ^ p ∂(sigmaMeasure μ) := sorry

theorem lemma19c (Cd : ℝ≥0) (r s : ℝ) (hs : 0 < s) (hrs : r < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z s) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
          ENNReal.ofReal C * eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ z s \ rhoBall μ z r)) := sorry

theorem oscillation (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ ≤ 1 ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ),
        DifferentiableOn ℂ f (rhoBall μ z r) → ∀ w : ℂ, dist w z ≤ r / 2 * massRadius μ z →
          ENNReal.ofReal |‖f w‖ * Real.exp (-φ w) - ‖f z‖ * Real.exp (-φ z)| ≤
            ENNReal.ofReal (C * (dist w z / massRadius μ z) ^ κ) *
              eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
                ((sigmaMeasure μ).restrict (rhoBall μ z r)) := sorry

theorem oscillation_small (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ∀ w : ℂ, dist w z ≤ δ * massRadius μ z →
          ENNReal.ofReal |‖f w‖ * Real.exp (-φ w) - ‖f z‖ * Real.exp (-φ z)| ≤
            ENNReal.ofReal ε * eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
              ((sigmaMeasure μ).restrict (rhoBall μ z r)) := sorry

theorem lemma20 (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (g : ℂ → ℂ) (a : ℂ), DifferentiableOn ℂ g (rhoBall μ a 1) →
        g a = 0 →
        ENNReal.ofReal (‖deriv g a‖ * Real.exp (-φ a) * massRadius μ a) ≤
          ENNReal.ofReal C * eLpNorm (fun w ↦ g w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ a 1)) := sorry

theorem norm_le_fockNorm (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ z : ℂ,
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C * fockNorm φ μ p f := sorry

theorem fockNorm_top_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : ℂ → ℂ, Differentiable ℂ f →
        fockNorm φ μ ∞ f ≤ ENNReal.ofReal C * fockNorm φ μ p f := sorry

theorem fockNorm_le_of_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p q : ℝ≥0∞, 1 ≤ p → p ≤ q → ∀ f : ℂ → ℂ, Differentiable ℂ f →
        fockNorm φ μ q f ≤ ENNReal.ofReal C * fockNorm φ μ p f := sorry

theorem MemFock.of_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p ≤ q) {f : ℂ → ℂ} (hf : MemFock φ μ p f) : MemFock φ μ q f := sorry

theorem bessel (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ → ∀ p : ℝ≥0∞, 1 ≤ p →
        ∀ f : ℂ → ℂ, Differentiable ℂ f → seqNorm φ p Λ f ≤ ENNReal.ofReal C * fockNorm φ μ p f :=
  sorry

theorem memFock_complete {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : ℕ → ℂ → ℂ} (hf : ∀ n, MemFock φ μ p (f n))
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m, N ≤ m → ∀ n, N ≤ n →
      fockNorm φ μ p (fun z ↦ f m z - f n z) < ε) :
    ∃ g : ℂ → ℂ, MemFock φ μ p g ∧ TendstoLocallyUniformly f g atTop ∧
      Tendsto (fun n ↦ fockNorm φ μ p (fun z ↦ f n z - g z)) atTop (𝓝 0) := sorry

theorem fockNorm_le_liminf {p : ℝ≥0∞} {φs : ℕ → ℂ → ℝ} {μs : ℕ → Measure ℂ}
    {fs : ℕ → ℂ → ℂ} {φ' : ℂ → ℝ} {μ' : Measure ℂ} {g : ℂ → ℂ}
    (hφc : ∀ n, Continuous (φs n)) (hfc : ∀ n, Continuous (fs n))
    (hφ : ∀ z, Tendsto (fun n ↦ φs n z) atTop (𝓝 (φ' z)))
    (hρ : ∀ z, Tendsto (fun n ↦ massRadius (μs n) z) atTop (𝓝 (massRadius μ' z)))
    (hg : ∀ z, Tendsto (fun n ↦ fs n z) atTop (𝓝 (g z))) :
    fockNorm φ' μ' p g ≤ liminf (fun n ↦ fockNorm (φs n) (μs n) p (fs n)) atTop := sorry

theorem exists_subseq_tendstoLocallyUniformly_of_bounded {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n))
    (hb : ∀ R : ℝ, ∃ B : ℝ, ∀ n, ∀ z ∈ closedBall (0 : ℂ) R, ‖F n z‖ ≤ B) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      TendstoLocallyUniformly (fun k ↦ F (ns k)) g atTop := sorry

theorem exists_subseq_tendsto_fock (Cd : ℝ≥0) {p : ℝ≥0∞} (hp : 1 ≤ p) {φs : ℕ → ℂ → ℝ}
    {μs : ℕ → Measure ℂ} (hφs : ∀ n, IsDoublingWeight (φs n) (μs n))
    (hd : ∀ n, IsDoublingWith (μs n) Cd) {φ' : ℂ → ℝ} {μ' : Measure ℂ}
    (hφ' : TendstoLocallyUniformly φs φ' atTop)
    (hρ : ∀ z, Tendsto (fun n ↦ massRadius (μs n) z) atTop (𝓝 (massRadius μ' z)))
    {fs : ℕ → ℂ → ℂ} (hf : ∀ n, Differentiable ℂ (fs n)) {M : ℝ≥0}
    (hM : ∀ n, fockNorm (φs n) (μs n) p (fs n) ≤ M) :
    ∃ (ns : ℕ → ℕ) (g : ℂ → ℂ), StrictMono ns ∧ Differentiable ℂ g ∧
      TendstoLocallyUniformly (fun k ↦ fs (ns k)) g atTop ∧
      fockNorm φ' μ' p g ≤ liminf (fun n ↦ fockNorm (φs n) (μs n) p (fs n)) atTop := sorry
```

---

## 6. Interface: needed from other modules

Everything below is either in the pre-agreed core API, or already present in another worktree and listed with its
source, or proposed. No provisional file is needed: no statement of M07 mentions an interface item.

| Lean name | Module | Status | Used in |
|---|---|---|---|
| `IsDoublingMeasure.locallyIntegrable_log_norm_sub` | M03 | on `main` | §4.2 |
| `lemma5a_offCenter` | M03 | on `main` (§4.2 can avoid it, see P1) | §4.2 (P1) |
| `IsRhoSeparatedWith.pairwiseDisjoint` | M03 | on `main` | §4.8 |
| `MMO.exists_tendstoLocallyUniformlyOn_of_ultrafilter` | M01 | on `main` (`Foundations/NormalFamily.lean`) | §4.9 |

`massRadius_le_add_dist` (ρ 1-Lipschitz for every measure) is not in M02, so it is stated and proved here (§4.9). It is
also used by M09 and M10. The coordinator may move it to M02.

---

## 7. Implementation notes

- **Imports.**
  - `Local.lean` must import `MarcoMassanedaOrtega.Bridge` (for the vendored `OC` lemmas) and
    `MarcoMassanedaOrtega.Foundations.NormalFamily`.
  - The scaffold imports only `Integrals`, which suffices for the statements.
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
