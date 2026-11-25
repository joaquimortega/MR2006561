# M14 — Inclusions between spaces of interpolating and sampling sequences; nets

**Lean files:** `MarcoMassanedaOrtega/Inclusions.lean` (§4.3–4.4), `MarcoMassanedaOrtega/Nets.lean` (§4.5).

**Paper:** §4.3 "Inclusions between various spaces of interpolating sequences", §4.4 "… of sampling sequences",
§4.5 "Nets", journal pp. 897–902 (PDF pp. 36–41). (The task list calls them §4.4–4.6; the printed numbering is 4.3–4.5.)

**Statements covered:** Lemma 34 (`lemma34`), Theorem 35 (`theorem35`, main), Theorem 36 (`theorem36`, main;
steps `theorem36a`, `theorem36b`, `theorem36c`, `theorem36_regular`), Lemma 37 (`lemma37`), Lemma 38 (`lemma38`),
the definition of nets (`IsNet`), the packaged forms `lemma38_int` (used by M17) and `exists_net` (regular weights), and
the auxiliary statements listed in §5.

**Depends on** (resolved list, grouped by provider; details in §7):
- **M00** (`Defs.lean`, `Basic.lean`): `IsDoublingWeight`, `IsRegularWeight` (fields `doublingWeight`, `doublingWith`),
  `IsDoublingMeasure` (field `measure_ball_lt_top`), `MemFock`, `fockNorm`, `seqNorm`,
  `IsInterpolating`, `IsSampling`, `IsInterpolatingWith`, `IsRhoSeparated`, `densityQuot`, `upperDensity`,
  `lowerDensity`, `criticalDensity`, `massRadius`, `rhoBall`, `countRho`, `qdist`, `densityMeasure`, `sigmaMeasure`.
- **M02** (`Doubling/Basic.lean`): `IsDoublingWeight.exists_isDoublingMeasure`, `IsDoublingWeight.isDoublingMeasure`,
  `IsDoublingWeight.const_mul`, `isDoublingWith_smul`, `IsDoublingMeasure.smul`, `massRadius_smul_comparison` (§3,
  §4.3, §4.6, §4.7.3), `IsDoublingMeasure.{massRadius_pos, continuous_massRadius}` (§4.2),
  `IsDoublingMeasure.lipschitzWith_massRadius` (§4.7.2, §4.7.3), `IsDoublingMeasure.measure_ball_pos` (§4.7.1).
- **M03** (`Integrals.lean`): `IsRhoSeparatedWith`, `isRhoSeparated_iff` (§4.2, §4.7), `lemma6`, `lemma5b_sigma` (§3,
  §4.2, §4.4, §4.5, §4.7.3), `IsDoublingMeasure.sigmaMeasure_ball_lt_top` (§4.5).
- **M04** (`Corona.lean`): `lemma11_ratio` (§4.7.1).
- **M07** (`Local.lean`): `bessel_inequality` (§3; used in §4.4, §4.5).
- **M08** (`Regularization.lean`, `Transfer.lean`): `exists_isRegularWeight_comparable`,
  `isRhoSeparated_iff_of_comparable`, `isSampling_iff_of_comparable` (§4.6).
- **M09** (`Multiplier.lean`, `Peak.lean`): `IsMultiplierWith` (in the statements of `Nets.lean`; fields
  `differentiable`, `separated`, `dense`, `le_norm`, `norm_le`), `IsMultiplierWith.isRhoSeparated`,
  `IsMultiplierWith.norm_deriv_bounds` (§4.7.2), `exists_isMultiplierWith_iff` (§2.7), `theorem17_counting` (§4.7.1),
  `theorem18` (§4.3, §4.6, §4.7.3), `remark6` (§3, §4.4, §4.5).
- **M12** (`WeakLimits.lean`): `IsWeakLimit`, `IsWeakLimit.isRegularWeight` (§4.6).
- **M13** (`SampInt.lean`, `NoSampInt.lean`): `IsUniquenessSet` (in the statement of `IsSampling.isUniquenessSet_top`),
  `lemma27a`, `IsInterpolating.exists_isInterpolatingWith` (§4.4), `IsSampling.isUniquenessSet`, `corollary32` (§4.5),
  `proposition28a`, `lemma29` (§4.6).
- **Mathlib** (checked by `grep`/`#check`):
  `Complex.differentiableOn_dslope` (`Analysis/Complex/RemovableSingularity.lean`), `dslope_same`, `dslope_of_ne`,
  `sub_smul_dslope` (`Analysis/Calculus/DSlope.lean`), `differentiableOn_tsum_of_summable_norm`
  (`Analysis/Complex/LocallyUniformLimit.lean`), `tendsto_tsum_of_dominated_convergence`
  (`Analysis/Normed/Group/Tannery.lean`), `Differentiable.apply_eq_apply_of_bounded` (Liouville,
  `Analysis/Complex/Liouville.lean`), `Complex.norm_le_of_forall_mem_frontier_norm_le` (`Analysis/Complex/AbsMax.lean`),
  `Metric.isBounded_closedBall`, `NNReal.inner_le_Lp_mul_Lq_tsum` (`Analysis/MeanInequalities.lean`),
  `ENNReal.rpow_add_le_mul_rpow_add_rpow` (`Analysis/MeanInequalitiesPow.lean`), `MeasureTheory.lintegral_tsum`,
  `ENNReal.le_tsum`, `ENNReal.tsum_mul_left`, `tsum_eq_single`, `Filter.limsup_le_of_le`, `Filter.le_liminf_of_le`,
  `Filter.liminf_le_limsup`, `ENNReal.le_of_forall_pos_le_add`, `smul_smul`, `ENNReal.ofReal_mul`,
  `Metric.infDist_le_dist_of_mem`, `Metric.le_infDist`, `Metric.infDist_lt_iff`, `Differentiable.diffContOnCl`,
  `frontier_ball`, `ENNReal.div_le_of_le_mul`, `eLpNorm_eq_lintegral_rpow_enorm_toReal`.

**Used by:** M15 (`theorem36c`), M16 (`lemma34`, `IsNet`, `exists_isNet`, `lemma37`, `lemma38`), M17 (`lemma38_int`),
M18 (`theorem35`, `IsNet.exists_multiplier`, `exists_isNet`, `lemma37`, `lemma38`), M19 (`theorem36`), comparator
(`theorem35`, `theorem36`). `exists_net` has no consumer at present (§4.7.4).

---

## 1. The paper

All statements were read from the printed PDF (pp. 897–902) and compared with `ph46.tex` (l. 2741–3187).

**Lemma 34** (p. 897). "Let `Λ ∈ Int F^p_φ`, `1 ≤ p ≤ ∞`. Given `ε > 0` and `m ∈ ℕ`, there exist `C > 0` and functions
`g_λ ∈ F^p_{(1+ε)φ}` such that
(a) `g_λ(λ') = δ_λ^{λ'}` for all `λ, λ' ∈ Λ`.
(b) `‖g_λ‖_{F^p_{(1+ε)φ}} ≃ e^{-(1+ε)φ(λ)}`.
(c) `|g_λ(z)| ≲ e^{(1+ε)(φ(z)-φ(λ))} 1/(1 + d^m_φ(z,λ))`.
(d) For all `v ∈ ℓ^p_{(1+ε)φ}(Λ)`, `‖v‖_{ℓ^p_{(1+ε)φ}(Λ)} ≲ ‖Σ_λ v_λ g_λ‖_{F^p_{(1+ε)φ,}} ≲ ‖v‖_{ℓ^p_{(1+ε)φ}(Λ)}`.
(e) `lim_{r→∞} sup_{λ∈Λ} e^{p(1+ε)φ(λ)} ∫_{ℂ∖D^r(λ)} |g_λ(z)|^p e^{-p(1+ε)φ(z)} dσ(z) = 0`."

*Proof (printed, summary).* `f_λ ∈ F^p_φ` with `f_λ(μ) = δ`, `‖f_λ‖ ≤ M(Λ) e^{-φ(λ)}`; `P_λ` from Theorem 18 for `ε`;
`g_λ = f_λ P_λ`. (b) via Lemma 19(a) and Lemma 5(b) with `Δφ(z)/d^{pm}_φ(z,λ)`; (d) via Lemma 6 and "Jensen's
inequality for convex functions (which is legitimate thanks to Lemma 6)"; (e) via (c) and Remark 2.

**Theorem 35** (p. 898). "For all `ε > 0` and `1 ≤ p, p' ≤ ∞`, the following inclusions hold
`Int F^p_φ ⊂ Int F^{p'}_{(1+ε)φ}`."
*Proof (printed).* "It will be enough to prove … (a) `Int F^p_φ ⊂ Int F^∞_{(1+ε)φ}`  (b) `Int F^∞_φ ⊂ F^p_{(1+ε)φ}`."

**Theorem 36** (p. 899). "Let `Λ ∈ Samp F^p_φ` be `ρ`-separated. There exists `ε > 0` such that for all `p' ∈ [1,∞]` the
sequence `Λ ∈ Samp F^{p'}_{(1+ε)φ}`."
*Proof (printed):* "(a) If `Λ ∈ Samp F^p_φ`, then `Λ ∈ Samp F^∞_φ`. … by Lemma 30 it will be enough …"; "(b) If
`Λ ∈ Samp F^∞_φ` there exists `ε > 0` such that `Λ ∈ Samp F^∞_{(1+ε)φ}`"; "(c) If `Λ ∈ Samp F^∞_{(1+ε)φ}` for some
`ε > 0`, then `Λ ∈ Samp F^{p'}_φ`, for all `1 ≤ p' ≤ ∞`" — via the spaces `F^{∞,0}`, `ℓ^{∞,0}` and a duality argument
from [Beu, pp. 348–358].

**Lemma 37** (p. 901). "Let `f` be the multiplier associated to `φ`, as constructed in the proof of Theorem 17, and let
`Λ = Z(f)`. Then `D⁺_{Δφ}(Λ) = D⁻_{Δφ}(Λ) = 1/2π`. We say that `Λ` is a *net associated to* `φ`."
*Proof (printed):* `(1/2π) μ(D^{t-ε(t)}(z)) ≤ n(z, tρ(z)) ≤ (1/2π) μ(D^{t+ε(t)}(z))` via Corollary 10, then Lemma 11.

**Lemma 38** (p. 901). "Let `Λ` be a net associated to `φ`. Then `Λ ∈ Int F^p_{(1+ε)φ}` and `Λ ∈ Samp F^p_{(1-ε)φ}` for
all `ε > 0` and `1 ≤ p ≤ ∞`."
*Proof (printed):* `g_λ = f/((z-λ) f'(λ))`, `|f'(λ)| ≃ e^{φ(λ)}/ρ(λ)`, "This and Lemma 4 show that for some `γ > 0`,
`|g_λ(z)| e^{-φ(z)} ≲ e^{-φ(λ)} d_φ(z,Λ) ρ(λ)/|z-λ|`" … "As seen in the proof of Theorem 35, the existence of such
`g_λ` is enough …". Sampling: weak limits `(Λ*, (1-ε)φ*)`, multipliers `f_{z_n} → f*` (Montel), "`|f*(z)| ≃
e^{φ*(z)} d_{φ*}(z,Λ*)`, i.e. `f*` is a multiplier for `φ*`"; `g` a multiplier for `εφ*`; `F = hg/f*` entire, bounded far
from `Λ*`, "By the maximum principle `F` is bounded globally", Liouville; "Since `g` vanishes in some points outside
`Λ*` we have `c = 0`".

### 1.1 [NOTEBOOK] items for M14

1. **[NOTEBOOK] p. 897, Lemma 34(b),(d) (simplification).** The printed proofs integrate `Δφ(z)/(1 + d^m_φ(z,λ))`,
   i.e. they use `ρ⁻² ≃ Δφ`, which holds only for regularised weights. With the `σ`-form of Lemma 5(b)
   (`lemma5b_sigma`, valid for every doubling weight) no regularity is needed: Lemma 34 and Theorem 35 hold for
   every doubling weight.
2. **[NOTEBOOK] p. 897, Lemma 34(c) (gap).** "By construction we have (a) and (c)": (c) also needs the pointwise bound
   `|f_λ(z)| ≲ e^{φ(z)} ‖f_λ‖_{F^p_φ}` (Lemma 19(a) / Remark 6).
3. **[NOTEBOOK] p. 897, Lemma 34(e) (imprecision).** (e) is meaningless for `p = ∞`; it is stated for `p < ∞`.
   Remark 2 is stated for the `d_φ`-balls `B(z,r)`, not for `D^r(z)` (equivalent by Lemma 4(a) at bounded scale; we use
   `lemma5b_sigma` directly). (The printed exponent `d^m_φ` in the displayed estimate is correct as a weaker bound:
   `d_φ(z,λ) ≥ 1` off `D^r(λ)` for `r` large, so `d^{-pm}_φ ≤ d^{-m}_φ`; review rv2 §3.)
4. **[NOTEBOOK] p. 898, Lemma 34(d) (check).** The "Jensen's inequality" step is correct: with
   `b_λ = 1/(1+d^m(z,λ))` and `B = Σ b_λ ≤ C` (Lemma 6), `(Σ a_λ b_λ)^p = B^p (Σ a_λ b_λ/B)^p ≤ B^{p-1} Σ a_λ^p b_λ`.
   It needs `B < ∞`, which is exactly Lemma 6 (and `Λ` separated, which follows from Lemma 27(a)).
5. **[NOTEBOOK] p. 898, proof of Theorem 35 (typo, = SOURCE_DIFFERENCES B45).** "(b) `Int F^∞_φ ⊂ F^p_{(1+ε)φ}`" should be
   "`Int F^∞_φ ⊂ Int F^p_{(1+ε)φ}`".
6. **[NOTEBOOK] p. 898, Theorem 35 (simplification).** The two-step proof (a) then (b) (with `ε` split as
   `(1+ε₁)(1+ε₂) = 1+ε`) is unnecessary: the functions `g_λ` of Lemma 34, built from `Λ ∈ Int F^p_φ`, satisfy the decay (c)
   whatever `p` is, and the synthesis estimate of Lemma 34(d) uses only (c). So `v ↦ Σ v_λ g_λ` interpolates
   `ℓ^{p'}_{(1+ε)φ}` boundedly for every `p'` at once (`isInterpolating_of_dualFamily`).
7. **[NOTEBOOK] pp. 899–900, Theorem 36(a),(b) (typo, = B46).** "by Lemma 30", "a contradiction to Lemma 30": it is
   Corollary 30.
8. **[NOTEBOOK] p. 899, Theorem 36(a) (simplification).** The `p`-integrability of `g = f/Π(z-λ_j*)` on `∪ D(λ_j*)` is
   just continuity on a compact set (Lemma 20 is not needed); outside, `σ`-Lemma 5(b) replaces "Lemma 19 + `Δφ*`".
   Also, to have `m` points available one needs `Λ*` infinite; if `Λ*` is finite, Corollary 32 with all points deleted
   gives `∅ ∈ Samp`, impossible.
9. **[NOTEBOOK] pp. 899–900, Theorem 36(b) (gap, = B14).** The functions need the normalisation
   `‖f_n‖_{F^∞_{(1+ε_n)φ}} ≤ 2` and `|f_n(z_n)| e^{-(1+ε_n)φ(z_n)} = 1` (as in Lemma 29); the limit is that of `f̃_n`;
   and `T^φ_{z_n}` should be the translation operator of the weight `(1+ε_n)φ` (with `T^φ`,
   `|T^φ f_n| e^{-(1+ε_n)φ_{z_n}} = |f_n∘τ| e^{-(1+ε_n)φ∘τ} e^{ε_n h_{z_n}}` with `h_{z_n}` harmonic and unbounded).
   In fact (b) *is* Corollary 30 (⇒) followed by Lemma 29; we prove it that way.
10. **[NOTEBOOK] p. 900, Theorem 36(c) (simplification).** The duality argument (`F^{∞,0}`, `ℓ^{∞,0}`, the kernel
    `g(z,λ)` with `Σ|g(z,λ)| ≤ K`) is unnecessary. Apply the `F^∞_{(1+ε)φ}` sampling inequality directly to
    `f P_z` (`P_z` the peak function of Theorem 18 for `ε`): `|f(z)| e^{-φ(z)} ≤ L C sup_λ |f(λ)| e^{-φ(λ)} /
    (1 + (|λ-z|/ρ(z))^m)`, then bound the sup by the sum, raise to the power `p`, and integrate (`σ`-Lemma 5(b)). The
    lower inequality is the Bessel inequality. In (c) `Λ` must be separated (Lemma 6 and Bessel); this is part of the
    hypotheses of Theorem 36.
11. **[NOTEBOOK] p. 901, Lemma 37 (gap).** The first inclusion `D^{t-ε(t)}(z) ⊂ ∪_{p: CR_p ⊂ D^t(z)} R_p` is
    Corollary 10 for the *dilated* rectangles `CR_p` (Corollary 10 is stated for the `R_p`); the same proof works, since
    `diam(CR_p) ≃ ρ`. The "`2πmN`" should be `2πmk` (= B35, M09). The confusion originates on p. 880, where the proof
    of Theorem 17 renames `CR_p` to `R_p` ("For the sake of clarity we write `R_p` instead of `CR_p`").
12. **[NOTEBOOK] p. 901, Lemma 38 (imprecision).** "for all `ε > 0`": the sampling half needs `0 < ε < 1`, otherwise
    `(1-ε)φ` is not a weight. (In Lean, for `ε = 1` and `p < ∞` the statement would be false, since
    `ofReal 0 • μ = 0` and `σ = 0`; for `p = ∞` it would be true.)
13. **[NOTEBOOK] p. 902, Lemma 38 (gap, = B16).** The dual functions `g_λ = f/((z-λ)f'(λ))` satisfy only
    `|g_λ(z)| e^{-φ(z)} ≲ e^{-φ(λ)} ρ(λ)/|z-λ|` away from `λ`, i.e. only first-order decay `(|z-λ|/ρ(λ))^{-1}`, which is
    not summable over a separated `Λ` (Lemma 6 needs a large exponent); "as seen in the proof of Theorem 35" one must first multiply by the
    peak functions `P_λ` of Theorem 18 (as in Lemma 34). "for some `γ > 0`" is a stray phrase (`γ` is not used).
    Lemma 4 is not needed: with `dist(z,Λ)/ρ(z)` in place of `d_φ(z,Λ)` the two cases `|z-λ| < ρ(λ)/2` / `|z-λ| ≥ ρ(λ)/2`
    are direct (§4.7.2).
14. **[NOTEBOOK] p. 902, Lemma 38, sampling (checks and simplification).**
    - The claim "`|f*(z)| ≃ e^{φ*(z)} d_{φ*}(z,Λ*)`" for the Montel limit is true but needs an argument: the multiplier
      bounds pass to translates with the same constant; `dist(z, Λ_{z_n}) → dist(z, Λ*)` requires compactwise
      convergence *and* the uniform density of the `Λ_{z_n}` (the nearest points stay in a compact set); the lower bound
      then shows `Z(f*) = Λ*` with simple zeros.
    - "By the maximum principle `F` is bounded globally" is correct: if `Λ*` is `δ`-separated, every point at distance
      `< c₀ρ(z)` (`c₀ = δ/(2+δ)`) from `Λ*` lies in a disc `D(λ, δρ(λ)/2)` whose boundary circle stays at distance
      `≥ c₀ρ` from `Λ*`.
    - "Since `g` vanishes in some points outside `Λ*`" requires choosing the multiplier `g` for `εφ*` with a prescribed
      zero `z₀ ∉ Λ*` (Theorem 17 allows this).
    - The weak limits of `(Λ, (1-ε)φ)` are taken with the translations of `(1-ε)φ`, whose scale `ρ_{(1-ε)φ}(x)` differs
      from `ρ_φ(x)`; writing them as `(Λ*, (1-ε)φ*)` with `φ*` a weak limit of `φ` is imprecise.
    - **Simplification used here:** no weak limits are needed. For `h ∈ F^∞_{(1-ε)φ}` and `z ∈ ℂ` the Lagrange-type
      representation `h(z) = Σ_λ h(λ) P_z(λ) g_λ(z)` (`P_z` the peak function of Theorem 18 for `ε`, `g_λ` the dual
      functions) holds by the same maximum-principle-plus-Liouville argument applied to
      `(hP_z - Σ_λ h(λ)P_z(λ)g_λ)/f`, and it gives the sampling inequality directly, with an explicit constant, for
      *every doubling weight* (§4.7.3). The `p < ∞` case then follows from the pointwise domination as in 36(c).
15. **[NOTEBOOK] p. 905 (cross-reference for M16).** In the proof of Theorem 39 Lemmas 37 and 38 are cited with roles
    swapped and "`D⁺ = D⁺`" should be "`D⁻ = D⁺`" (= B9); see M16.

---

## 2. Design decisions

1. **General doubling weights wherever possible.** Lemma 34, Theorem 35, Theorem 36(c), Lemmas 37, 38 and all auxiliary
   statements are proved for every `IsDoublingWeight φ μ`. Only Theorem 36(a),(b) use weak limits (M12–M13), which are
   developed for regular weights (`IsRegularWeight`); the main `theorem36` for doubling weights is deduced by the transfer
   of M08 (§4.6).
2. **Per-weight constants.** The statements of this module are applied to fixed weights (`φ`, `(1±ε)φ`), never to the
   translated families of §4, so their constants depend on the weight and on `Λ` (separation, interpolation constant).
   No uniform version is needed.
3. **`d_φ` replaced** by `|z-λ|/ρ(λ)` in Lemma 34(c) (as in `theorem18`), and by `|λ-z|/ρ(z)` (ρ at the variable point)
   in the pointwise domination used for sampling (README §2.5). The exponent `m` is a natural number and the decay is
   written `1/(1 + x^m)` exactly as in `theorem18`; inside proofs we pass to `(1+x)^{-m}` (real `rpow`, the form of
   `lemma6`, `lemma5b_sigma`) by (E') of §3.
4. **Weights `(1±ε)φ`** are written `fun z ↦ (1 ± ε) * φ z` with Laplacian `ENNReal.ofReal (1 ± ε) • μ`, exactly as in
   the main statements; so `fockNorm` of the new weight uses `σ_{(1±ε)μ} = ρ_{(1±ε)μ}⁻² dm`.
5. **Sums over `Λ`** are `∑' a : Λ`. In the synthesis statements the sum is in `ℂ` with an explicit summability clause;
   in the domination hypothesis of `isSampling_of_forall_le_tsum` it is in `ℝ≥0∞` (so that for small `m`, where the
   series may diverge, the hypothesis is `≤ ∞`, true, rather than the junk `≤ C·0`).
6. **Lemma 34(e)** is stated with `p ≠ ∞ →`, the disc `D^R(λ)` of `ρ_μ` (`rhoBall μ a R`) and the measure
   `σ_{(1+ε)μ}` of the space `F^p_{(1+ε)φ}`.
7. **Nets and multipliers.** Multipliers are M09's `IsMultiplierWith φ μ C R δ g` (entire; zero set
   `IsRhoSeparatedWith μ δ`; `ρ`-dense with constant `R`; `C⁻¹e^φ d(·,Z)/ρ ≤ |g| ≤ Ce^φ d(·,Z)/ρ`), always used with
   `0 < C` and `0 < δ`; M09's `exists_isMultiplierWith_iff` identifies `∃ C R δ, 0 < C ∧ 0 < δ ∧ IsMultiplierWith …`
   with the unpacked conditions (entire, `ρ`-separated, `ρ`-dense, two-sided bound), i.e. with the conclusion of
   `theorem17`. `0 < C` and `0 < δ` are not fields of `IsMultiplierWith`, so the multiplier statements carry them as
   hypotheses `hC`, `hδ` (both are used: `hC` to invert the lower bound of `|g'|`, `hδ` for the separation estimates).
   `IsNet φ μ Λ` = `Λ` is the zero set of such a multiplier **and** the counting bound
   `(1/2π) μ(D^{(1-θ)t}(z)) ≤ #(Λ ∩ D̄^t(z)) ≤ (1/2π) μ(D^{(1+θ)t}(z))` for `t ≥ t₀(θ)`, uniformly in `z`.
   This is the printed counting bound with `ε(t) = o(t)` written as "for every `θ > 0`, eventually `ε(t) ≤ θt`". The
   construction of Theorem 17 provides it (M09's `theorem17_counting`, whose conclusion is exactly the two fields of
   `IsNet`); Lemma 37 deduces the densities with Lemma 11. Lemma 38 needs only the multiplier part; it is also stated
   for zero sets of multipliers (`IsMultiplierWith.isInterpolating`, `IsMultiplierWith.isSampling`), and, for M17
   (Theorem 41), with the conclusion of `theorem17` unpacked (`lemma38_int`). `exists_net` packages Theorem 17 +
   Lemmas 37, 38 for regular weights (only `hφ.doublingWeight` is used).
8. **Lemma 38 for `ε < 1` only** in the sampling half (NOTEBOOK 12); the interpolation half holds for all `ε > 0`.
9. **Theorem 36 split** into `theorem36a`, `theorem36b` (regular weights, weak limits), `theorem36c` (doubling weights,
   no duality), `theorem36_regular` and `theorem36` (exact copy of `comparator/statements.lean`).

---

## 3. Notation and elementary facts used throughout

- `ρ = ρ_μ = massRadius μ`, `ρ' = ρ_{cμ}` for the scaled measure `cμ = ENNReal.ofReal c • μ`. By
  `massRadius_smul_comparison Cd c`: `A_c⁻¹ ρ ≤ ρ' ≤ A_c ρ` with `A_c ≥ 1` depending on `Cd, c`.
  Consequences: (i) `σ_{cμ} ≤ A_c² σ_μ` and `σ_μ ≤ A_c² σ_{cμ}`; (ii) `Λ` is `ρ_μ`-separated with constant `δ` ⇒ it is
  `ρ_{cμ}`-separated with constant `δ/A_c`; (iii) for `x = |z-a|`:
  `1/(1 + (x/ρ(a))^m) ≤ A_c^m/(1 + (x/ρ'(a))^m)` (since `x/ρ(a) ≥ x/(A_c ρ'(a))` and `A_c ≥ 1`).
- `IsDoublingWeight.const_mul` (M02, `Doubling/Basic.lean`): `(cφ, cμ)` is a doubling weight for `c > 0`, with the same
  doubling constant (`isDoublingWith_smul`, `IsDoublingMeasure.smul`).
- **(E')** for `x ≥ 0`, `m ∈ ℕ`: `1/(1 + x^m) ≤ 2^m (1+x)^{-m}`. Proof: `(1+x)^m ≤ (2 max(1,x))^m = 2^m max(1,x^m) ≤
  2^m (1 + x^m)`.
- **(E'')** for `m ≤ m'`: `1/(1 + x^{m'}) ≤ 2/(1 + x^m)` (if `x ≤ 1` the left side is `≤ 1 ≤` the right side; if `x ≥ 1`,
  `x^{m'} ≥ x^m`).
- **(E''')** for `x ≥ R ≥ 0`, `m ≥ m₀`: `(1+x)^{-m} ≤ (1+R)^{-(m-m₀)} (1+x)^{-m₀}`.
- `lemma6 Cd δ` gives `m₆` and, for `m ≥ m₆`, `C₆(m)` with
  `Σ_{a∈Λ} (1 + |z-a|/ρ(z))^{-m} ≤ C₆` (first conjunct, `qdist μ z a`) and
  `Σ_{a∈Λ} (1 + |a-z|/ρ(a))^{-m} ≤ C₆` (second conjunct, `qdist μ a z`), for `IsRhoSeparatedWith μ δ Λ`, all `z`.
- `lemma5b_sigma Cd` gives `m₅` and, for `m ≥ m₅`, `C₅(m)` with `∫ (1 + |z-ζ|/ρ(z))^{-m} dσ(ζ) ≤ C₅` (center `z`,
  first conjunct) and `∫ (1 + |ζ-z|/ρ(ζ))^{-m} dσ(ζ) ≤ C₅` (second conjunct).
- **Hölder for weighted sums** (`NNReal.inner_le_Lp_mul_Lq_tsum` with exponents `p, q`, `1/p + 1/q = 1`, applied to
  `A_a b_a^{1/p}` and `b_a^{1/q}`): `(Σ A_a b_a)^p ≤ (Σ b_a)^{p-1} Σ A_a^p b_a` for `A, b ≥ 0`, `p ≥ 1`.
- **Values on `Λ` bound by the norm:** for `v` with `S = seqNorm φ p Λ v < ∞`, `|v_a| e^{-φ(a)} ≤ S` for every `a ∈ Λ`
  (`p = ∞`: `le_iSup₂`; `p < ∞`: one term of the sum is `≤` the sum, then the `1/p`-th power).
- **Pointwise bound** (`remark6 φ μ hφ p hp`, first part): `|f(z)| e^{-φ(z)} ≤ C_{R6} ‖f‖_{F^p_φ}` for `f ∈ F^p_φ`;
  in particular `MemFock φ μ p f → MemFock φ μ ∞ f`.
- **Bessel** (M07): for `Λ` `ρ`-separated and `1 ≤ p ≤ ∞`, `bessel_inequality hφ hp hsep` gives `B : ℝ≥0` with
  `‖f|Λ‖_{ℓ^p_φ} ≤ B ‖f‖_{F^p_φ}` for `f ∈ F^p_φ` (`MemFock φ μ p f`). `B` may be `0`; we use `C_B := max(B, 1) > 0`.

---

## 4. Detailed proofs

### 4.1 Division by simple zeros (`exists_differentiable_eq_mul_of_simple_zeros`)

*Statement.* `F, g` entire, every zero of `g` simple (`g a = 0 → deriv g a ≠ 0`), `F = 0` on `Z(g)` ⇒ `F = Q g` with `Q`
entire. (If `g ≡ 0` the hypothesis `hsimple` fails, so the statement is vacuous.)

*Proof.* Define `Q z := if g z = 0 then deriv F z / deriv g z else F z / g z`.
1. At `z₀` with `g z₀ ≠ 0`: `g ≠ 0` on a neighbourhood `U` (continuity), and `Q = F/g` on `U`, differentiable.
2. At `a` with `g a = 0`: let `G = dslope g a`, `Φ = dslope F a`; both entire (`Complex.differentiableOn_dslope` with
   `s = univ`), `G a = deriv g a ≠ 0` (`dslope_same`), so `G ≠ 0` on a ball `B` around `a`. By `sub_smul_dslope`,
   `g z = (z-a) G z` and `F z = (z-a) Φ z` (as `g a = F a = 0`). For `z ∈ B ∖ {a}`, `g z ≠ 0` and `Q z = F z/g z =
   Φ z/G z`; at `a`, `Q a = deriv F a / deriv g a = Φ a/G a`. So `Q = Φ/G` on `B`, differentiable at `a`.
3. `F z = Q z * g z`: if `g z ≠ 0` it is `F z = (F z/g z) g z`; if `g z = 0` both sides are `0` (`F z = 0`). ∎

### 4.2 Synthesis (`synthesis`)

*Statement.* `(φ, μ)` doubling weight, `Λ` `ρ`-separated. `∃ m₀ ∈ ℕ, ∀ m ≥ m₀, ∀ C g`, if `g a` is entire and
`|g_a(z)| ≤ C e^{φ(z)-φ(a)}/(1 + (|z-a|/ρ(a))^m)` for `a ∈ Λ`, then `∀ p ∈ [1,∞], ∃ C' > 0, ∀ v` with
`S := ‖v‖_{ℓ^p_φ(Λ)} < ∞`: (i) `Σ_a v_a g_a(z)` is summable for each `z`; (ii) `F := Σ' v_a g_a ∈ F^p_φ`;
(iii) `‖F‖_{F^p_φ} ≤ C' S`.

*Proof.* Get `Cd` with `IsDoublingMeasure μ Cd` (`IsDoublingWeight.exists_isDoublingMeasure`) and `δ > 0` with
`IsRhoSeparatedWith μ δ Λ` (`isRhoSeparated_iff`). Let `m₆, m₅` be as in §3 and `m₀ := ⌈max(m₆, m₅)⌉₊`. Fix `m ≥ m₀`,
`C`, `g`, `p`; put `b_a(z) := (1 + |z-a|/ρ(a))^{-m}`, `A_a := |v_a| e^{-φ(a)} ≤ S`.
1. *Termwise bound.* By (E'), `|v_a g_a(z)| ≤ A_a e^{φ(a)} C e^{φ(z)-φ(a)} 2^m b_a(z) = 2^m C A_a e^{φ(z)} b_a(z)`.
   (If `C < 0` the hypothesis forces `Λ = ∅`, and everything is trivial; below `C ≥ 0`.)
2. *Summability.* `Σ_a b_a(z) ≤ C₆` (second conjunct of `lemma6`, `qdist μ a z = |a-z|/ρ(a)`), so
   `Σ_a |v_a g_a(z)| ≤ 2^m C C₆ S e^{φ(z)} < ∞` (pass from the `ℝ≥0∞` bound of `lemma6` to real summability).
3. *Holomorphy.* Fix `z₀`, `U = ball z₀ 1`, `K := sup_{closedBall z₀ 1} φ` (continuous `φ`). For `z ∈ U` and
   `|z₀ - a| ≥ 2`: `|z - a| ≥ |z₀ - a|/2`, so `b_a(z) ≤ 2^m (1 + |z₀-a|/ρ(a))^{-m}`; for `|z₀-a| < 2`, `b_a(z) ≤ 1`, and
   `Λ ∩ ball z₀ 2` is finite (on `closedBall z₀ 2`, `ρ ≥ ρ_min > 0` by continuity and positivity, so `Λ ∩ ball z₀ 2` is
   `δρ_min`-separated in a bounded set). Hence `u_a := 2^m C S e^K (1[|z₀-a|<2] + 2^m (1 + |z₀-a|/ρ(a))^{-m})` is summable
   and `|v_a g_a(z)| ≤ u_a` on `U`. `differentiableOn_tsum_of_summable_norm` gives `F` differentiable on `U`; `z₀` is
   arbitrary, so `F` is entire.
4. *`p = ∞`.* `|F(z)| e^{-φ(z)} ≤ 2^m C C₆ S` for all `z`, so `fockNorm φ μ ∞ F ≤ ofReal(2^m C C₆) · S`.
5. *`p < ∞`.* By step 1 and Hölder (§3), `|F(z)|^p e^{-pφ(z)} ≤ (2^m C)^p (Σ_a A_a b_a(z))^p ≤
   (2^m C)^p C₆^{p-1} Σ_a A_a^p b_a(z)`. Integrate against `σ = σ_μ` and exchange (`lintegral_tsum`):
   `∫ |F|^p e^{-pφ} dσ ≤ (2^m C)^p C₆^{p-1} Σ_a A_a^p ∫ b_a dσ ≤ (2^m C)^p C₆^{p-1} C₅ S^p`, using the first conjunct of
   `lemma5b_sigma` with center `a` (`qdist μ a ζ = |a-ζ|/ρ(a)`, and `|ζ-a| = |a-ζ|`). Hence
   `‖F‖_{F^p_φ} ≤ 2^m C C₆^{(p-1)/p} C₅^{1/p} S`.
6. `C' := 2^m max(C,1) max(C₆,1) max(C₅,1)` works for all `p` (each bound is `≤ C' S`). ∎

### 4.3 Peak family and interpolation from a dual family

**`exists_peakFamily_of_dualFamily`.** *Proof.* `theorem18 φ μ hφ ε hε m` gives `C₁₈` and, for every `η`, an entire `P_η`
with `P_η(η) = 1`, `|P_η(z)| ≤ C₁₈ e^{ε(φ(z)-φ(η))}/(1 + (|z-η|/ρ(η))^m)`. Choose `P_a` for each `a` and set
`g a z := f a z * P_a z`. Then `g_a` is entire; for `a, b ∈ Λ`, `g_a(b) = δ_{ab} P_a(b) = δ_{ab}` (`P_a(a) = 1`); and
`|g_a(z)| ≤ M e^{φ(z)-φ(a)} C₁₈ e^{ε(φ(z)-φ(a))}/(1+…) = M C₁₈ e^{(1+ε)(φ(z)-φ(a))}/(1+…)`. Take
`C := max(M,1) max(C₁₈,1) > 0`. ∎

**`isInterpolating_of_dualFamily`.** *Proof.* Put `ψ = (1+ε)φ`, `ν = (1+ε)μ`; `(ψ,ν)` is a doubling weight
(`const_mul`), `Λ` is `ρ_ν`-separated (§3 (ii)). Let `m₀` be given by `synthesis` for `(ψ, ν, Λ)` and apply
`exists_peakFamily_of_dualFamily` with `m := m₀`: `|g_a(z)| ≤ C e^{ψ(z)-ψ(a)}/(1 + (|z-a|/ρ_μ(a))^{m₀})
≤ C A^{m₀} e^{ψ(z)-ψ(a)}/(1 + (|z-a|/ρ_ν(a))^{m₀})` (§3 (iii), `A = A_{1+ε}`). `synthesis` with constant `C A^{m₀}` and
exponent `p` gives, for `v` with `‖v‖_{ℓ^p_ψ} < ∞`, `F = Σ' v_a g_a ∈ F^p_ψ`; and for `b ∈ Λ`,
`F(b) = Σ'_a v_a δ_{ab} = v_b` (`tsum_eq_single`). This is `IsInterpolating ψ ν p Λ`. ∎

### 4.4 Lemma 34 and Theorem 35

**Step 0 (the dual family of an interpolating sequence).** Let `Λ ∈ Int F^p_φ`, `1 ≤ p ≤ ∞`.
- `Λ` is `ρ`-separated (`lemma27a hφ hp hΛ`, M13, Lemma 27(a)).
- `IsInterpolating.exists_isInterpolatingWith hφ hp hΛ` (M13) gives `M_Λ : ℝ≥0` with
  `IsInterpolatingWith φ μ p Λ M_Λ`: every `v` with `‖v‖_{ℓ^p_φ} < ∞` is `f|Λ` with `f ∈ F^p_φ`,
  `‖f‖_{F^p_φ} ≤ M_Λ ‖v‖` (`M_Λ ≥ 0`; positivity is not needed).
- For `a ∈ Λ` let `v^a := fun b ↦ if b = a then 1 else 0`. Then `‖v^a‖_{ℓ^p_φ(Λ)} = e^{-φ(a)}` (only the term `b = a`
  is nonzero; for `p < ∞`, `(e^{-pφ(a)})^{1/p} = e^{-φ(a)}`). Get `f_a ∈ F^p_φ` with `f_a(b) = δ_{ab}` on `Λ`,
  `‖f_a‖ ≤ M_Λ e^{-φ(a)}`.
- By `remark6 φ μ hφ p hp` (M09, first part), `|f_a(z)| e^{-φ(z)} ≤ C_{R6} M_Λ e^{-φ(a)}`, i.e.
  `|f_a(z)| ≤ M e^{φ(z)-φ(a)}` with `M := C_{R6} M_Λ ≥ 0` (in `ℝ`, since the norms are finite).

**Proof of Lemma 34.** Put `ψ = (1+ε)φ`, `ν = (1+ε)μ`, `A = A_{1+ε}` (§3). Let `m₀` from `synthesis (ψ, ν, Λ)` and from
§3 (`m₅` for `μ`), and set `m' := max(m, m₀, ⌈m₅⌉₊ + 1)`. Apply `exists_peakFamily_of_dualFamily` (Step 0, exponent `m'`):
`g_a = f_a P_a`, `C₁`, with (a) and `|g_a(z)| ≤ C₁ e^{ψ(z)-ψ(a)}/(1 + (|z-a|/ρ_μ(a))^{m'})`.
- **(c)** by (E''): `≤ 2C₁ e^{(1+ε)(φ(z)-φ(a))}/(1 + (|z-a|/ρ_μ(a))^m)`.
- **(d), upper half and summability.** `synthesis (ψ, ν)` with `C₁ A^{m'}` (§3 (iii)) gives `C_d` with summability,
  `F_v := Σ' v_a g_a ∈ F^p_ψ` and `‖F_v‖ ≤ C_d ‖v‖_{ℓ^p_ψ}`.
- **(d), lower half.** `F_v = v` on `Λ` (`tsum_eq_single`), so `‖v‖_{ℓ^p_ψ(Λ)} = ‖F_v|Λ‖_{ℓ^p_ψ(Λ)} ≤ C_B ‖F_v‖_{F^p_ψ}`
  (Bessel (§3) for `(ψ, ν)`, `Λ` `ρ_ν`-separated).
- **Membership and (b), upper half.** `g_a = F_{v^a}` (`tsum_eq_single`), so `g_a ∈ F^p_ψ` and
  `‖g_a‖ ≤ C_d ‖v^a‖_{ℓ^p_ψ} = C_d e^{-ψ(a)}`.
- **(b), lower half.** `remark6 ψ ν _ p hp` (first part) at `z = a`: `e^{-ψ(a)} = |g_a(a)| e^{-ψ(a)} ≤ C'_{R6} ‖g_a‖`.
- **(e)** (`p < ∞`, `q := p.toReal ≥ 1`). For `a ∈ Λ`, by the decay with `m'`, (E') and (E''') with `R`:
  `e^{qψ(a)} ∫_{ℂ∖D^R(a)} |g_a|^q e^{-qψ} dσ_ν ≤ (2^{m'}C₁)^q ∫_{|z-a| ≥ Rρ_μ(a)} (1 + |z-a|/ρ_μ(a))^{-m'q} dσ_ν
  ≤ (2^{m'}C₁)^q A² (1+R)^{-(m'q - m₅)} ∫ (1 + |a-z|/ρ_μ(a))^{-m₅} dσ_μ(z) ≤ (2^{m'}C₁)^q A² C₅(m₅) (1+R)^{-(m'q-m₅)}`
  (`σ_ν ≤ A² σ_μ`, `lemma5b_sigma` first conjunct). Since `m'q ≥ m' > m₅`, the right side is `≤ η` for `R` large,
  uniformly in `a`.
- `C := max(2C₁, C_d, C_B, C'_{R6}, 1)`. ∎

**Proof of Theorem 35.** Step 0 gives `Λ` separated and a dual family with constant `M`; `isInterpolating_of_dualFamily`
with `ε` and `p'` concludes. (NOTEBOOK 6: one step, any `p, p'`.) ∎

### 4.5 Sampling from a pointwise domination; uniqueness

**`isSampling_of_forall_le_tsum`.** Let `Cd, δ` as before, `m₆, m₅` from §3, `m := ⌈max(m₆, m₅)⌉₊`, and `C` from
`hdom m`. Write `A_a := |f(a)| e^{-φ(a)}`, `b'_a(z) := 1/(1 + (|a-z|/ρ(z))^m) ≤ 2^m (1 + qdist μ z a)^{-m}` (E').
- *`p = ∞`.* For `f ∈ F^∞_φ`: `|f(z)| e^{-φ(z)} ≤ C Σ_a A_a b'_a(z) ≤ C (sup_a A_a) 2^m C₆` (first conjunct of `lemma6`),
  so `fockNorm φ μ ∞ f ≤ ofReal(2^m C C₆) seqNorm φ ∞ Λ f`. The sampling constant is `max(2^m C C₆, 1)`; the left
  inequality is not required for `p = ∞`.
- *`p < ∞`.* Let `f ∈ F^p_φ`; then `f ∈ F^∞_φ` (`remark6`), so `hdom` applies. Hölder with `Σ_a b'_a(z) ≤ 2^m C₆` gives
  `|f(z)|^p e^{-pφ(z)} ≤ C^p (2^m C₆)^{p-1} Σ_a A_a^p b'_a(z)`. Integrate (`lintegral_tsum`) and use the second conjunct of
  `lemma5b_sigma` (`∫ (1 + |ζ-a|/ρ(ζ))^{-m} dσ(ζ) ≤ C₅`, the variable is the center of `ρ`):
  `‖f‖^p ≤ C^p (2^m C₆)^{p-1} 2^m C₅ Σ_a A_a^p = C'' ‖f|Λ‖^p`. The lower inequality is Bessel (§3). If the `C` of
  `hdom` is `≤ 0`, replace it by `max(C, 1)` (the hypothesis only gets weaker). ∎

**`IsSampling.isUniquenessSet_top`** (the conclusion `IsUniquenessSet φ μ ∞ Λ` (M13) unfolds to "`f ∈ F^∞_φ`,
`f = 0` on `Λ` ⇒ `f = 0`"; it is the form of the hypothesis of M13's `lemma29`). Let `L` be a sampling constant.
- *`p = ∞`.* This is M13's `IsSampling.isUniquenessSet hφ hΛ` (`‖f‖_∞ ≤ L ‖f|Λ‖_∞ = 0`).
- *`p < ∞`.* Let `f ∈ F^∞_φ` vanish on `Λ`, and `m := ⌈m₅/p⌉₊ + 1` (`m₅` from `lemma5b_sigma`). If `Λ` has fewer than
  `m` points, `Λ` is finite and `corollary32 hφ hp hΛ (F := Λ)` (M13) gives `∅ ∈ Samp F^p_φ`, so `∅` is a uniqueness set
  for `F^p_φ` (`IsSampling.isUniquenessSet`); but `remark6 φ μ hφ p hp` (second part, at `z = 0`) gives `h ∈ F^p_φ` with
  `|h(0)| ≥ C⁻¹e^{φ(0)} > 0`: contradiction. Otherwise choose distinct `λ₁, …, λ_m ∈ Λ`, `π(z) := Π_j (z - λ_j)` (simple
  zeros, `π'(λ_j) = Π_{k≠j}(λ_j - λ_k) ≠ 0`). By §4.1, `f = Q π` with `Q` entire. `Q ∈ F^p_φ`:
  let `R₀ := 2 max_j |λ_j| + 1`; on `closedBall 0 R₀`, `|Q| e^{-φ}` is continuous, hence bounded, and
  `σ(closedBall 0 R₀) < ∞` (`IsDoublingMeasure.sigmaMeasure_ball_lt_top`); for `|z| ≥ R₀`, `|z - λ_j| ≥ |z|/2`, so
  `|Q(z)| e^{-φ(z)} ≤ ‖f‖_∞ 2^m |z|^{-m}` and `|z|^{-mp} ≤ |z|^{-m₅} ≤ C_0 (1 + |z|/ρ(0))^{-m₅}` for `|z| ≥ 1` (with
  `C_0 = (1 + 1/ρ(0))^{m₅}`, since `1 + |z|/ρ(0) ≤ |z|(1 + 1/ρ(0))` for `|z| ≥ 1`), whose `σ`-integral is `≤ C_0 C₅`
  (`lemma5b_sigma`, first conjunct, center `0`). By `corollary32 hφ hp hΛ`, `Λ' := Λ ∖ {λ_j} ∈ Samp F^p_φ`; `Q = 0` on
  `Λ'` (`f = 0` there and `π ≠ 0`), so `Q = 0` by `IsSampling.isUniquenessSet hφ` (M13) for `Λ'`. Hence
  `f = Qπ = 0`. ∎

### 4.6 Theorem 36

**`theorem36c`** (general doubling weights). Put `ψ = (1+ε)φ`, `ν = (1+ε)μ`; `L` a sampling constant of `Λ` for
`F^∞_ψ`. We verify `hdom` of `isSampling_of_forall_le_tsum` for `(φ, μ)`. Fix `m`; `theorem18 φ μ hφ ε hε m` gives `C₁₈`.
Let `f ∈ F^∞_φ`, `H := ‖f‖_{F^∞_φ}`, and `z ∈ ℂ`; let `P = P_z`.
1. `fP` is entire and `|f(ζ)P(ζ)| e^{-ψ(ζ)} ≤ H e^{φ(ζ)} C₁₈ e^{ε(φ(ζ)-φ(z))} e^{-(1+ε)φ(ζ)} = H C₁₈ e^{-εφ(z)}`, so
   `fP ∈ F^∞_ψ` (`MemFock ψ ν ∞`).
2. Sampling: `|f(z)| e^{-(1+ε)φ(z)} = |fP(z)| e^{-ψ(z)} ≤ ‖fP‖_{F^∞_ψ} ≤ L sup_{a∈Λ} |f(a)||P(a)| e^{-(1+ε)φ(a)}`.
3. `|P(a)| e^{-(1+ε)φ(a)} ≤ C₁₈ e^{-φ(a)} e^{-εφ(z)} /(1 + (|a-z|/ρ(z))^m)`.
4. Multiply by `e^{εφ(z)}`: `|f(z)| e^{-φ(z)} ≤ L C₁₈ sup_a A_a /(1 + (|a-z|/ρ(z))^m) ≤ L C₁₈ Σ_a (same)` (`ENNReal.le_tsum`).
So `hdom` holds with `C = L C₁₈`, and `isSampling_of_forall_le_tsum` gives `Λ ∈ Samp F^p_φ` for all `p`. ∎

**`theorem36a`, `theorem36b`, `theorem36_regular`** (regular weights; `μ = densityMeasure w`). For every weak limit
`(Λ*, φ*, w*)` of `(Λ, φ, w)` (`hL : IsWeakLimit φ w Λ φ* w* Λ*`, M12),
`IsWeakLimit.isRegularWeight hφ hL : IsRegularWeight φ* w* Cd K`, so `(φ*, μ*)` is a doubling weight
(`.doublingWeight`), `μ* = densityMeasure w*`.
- *Uniqueness claim (U_p).* If `Λ ∈ Samp F^p_φ` is separated, every weak limit `Λ*` is a uniqueness set for `F^∞_{φ*}`:
  `proposition28a hφ hp hsep hΛ hL` (M13) gives `Λ* ∈ Samp F^p_{φ*}`, and `IsSampling.isUniquenessSet_top` (for
  `(φ*, μ*)`) gives `IsUniquenessSet φ* μ* ∞ Λ*`, which is exactly the hypothesis of M13's `lemma29`.
- `lemma29 hφ (U_p)` gives `ε₀ > 0` with `Λ ∈ Samp F^∞_{(1+ε₀)φ}`. (M13's `lemma29` has no separation hypothesis; `hsep`
  is used by `proposition28a`.) In Lean:
  `lemma29 hφ fun _ _ _ hL ↦ (proposition28a hφ hp hsep hΛ hL).isUniquenessSet_top (hL.isRegularWeight hφ).doublingWeight hp`.
- **`theorem36b`**: the case `p = ∞` of the previous line.
- **`theorem36a`**: `theorem36c` with `ε₀` and `p = ∞`. (Hence Corollary 30 (⇐) is `lemma29` + `theorem36c`, and
  Corollary 30 is not needed separately.)
- **`theorem36_regular`**: put `ε := √(1+ε₀) - 1 > 0` and `ψ := (1+ε)φ`, `ν := (1+ε)μ` (a doubling weight by
  `IsDoublingWeight.const_mul`). Then `(1+ε)ψ = (1+ε₀)φ` (since `(1+ε)² = 1+ε₀`) and
  `ENNReal.ofReal (1+ε) • ν = ENNReal.ofReal (1+ε₀) • μ` (`smul_smul`, `ENNReal.ofReal_mul`), so
  `Λ ∈ Samp F^∞_{(1+ε)ψ}`; `Λ` is `ρ_ν`-separated (§3 (ii)); `theorem36c (ψ, ν, ε)` gives `Λ ∈ Samp F^{p'}_ψ` for every
  `p' ≥ 1`. ∎

**`theorem36`** (doubling weights, via M08).
0. `exists_isRegularWeight_comparable hφ` (M08) gives `ψ, w, Cd', K, C` with `hreg : IsRegularWeight ψ w Cd' K`,
   `hC : 0 < C`, `|ψ - φ| ≤ C` and `hρ : ∀ z, C⁻¹ ρ_μ(z) ≤ ρ_ν(z) ∧ ρ_ν(z) ≤ C ρ_μ(z)` (`ν := densityMeasure w`).
1. `(isSampling_iff_of_comparable hC hφψ hρ p Λ).1 hΛ : Λ ∈ Samp F^p_ψ`, where `hφψ : ∀ z, |φ z - ψ z| ≤ C`
   (`abs_sub_comm`), and `(isRhoSeparated_iff_of_comparable hρ hC Λ).1 hsep`: `Λ` is `ρ_ν`-separated.
2. `theorem36_regular hreg hp` gives `ε > 0` with `Λ ∈ Samp F^{p'}_{(1+ε)ψ}` (Laplacian `ofReal(1+ε) • ν`) for all `p'`.
3. Transfer back with `isSampling_iff_of_comparable` for `φ₁ := (1+ε)φ`, `μ₁ := ofReal(1+ε) • μ`, `φ₂ := (1+ε)ψ`,
   `μ₂ := ofReal(1+ε) • ν` and `C' := max((1+ε)C, A_ν A_μ C) > 0`, where `A_μ` (resp. `A_ν`) is the constant of
   `massRadius_smul_comparison Cd (1+ε)` for `hμ : IsDoublingMeasure μ Cd` (`exists_isDoublingMeasure`) (resp.
   `Cd' (1+ε)` for `hν := hreg.doublingWeight.isDoublingMeasure hreg.doublingWith`): `|(1+ε)φ - (1+ε)ψ| ≤ (1+ε)C ≤ C'`;
   `ρ_{(1+ε)ν} ≤ A_ν ρ_ν ≤ A_ν C ρ_μ ≤ A_ν C A_μ ρ_{(1+ε)μ}`; `ρ_{(1+ε)μ} ≤ A_μ ρ_μ ≤ A_μ C ρ_ν ≤ A_μ C A_ν ρ_{(1+ε)ν}`,
   i.e. `C'⁻¹ ρ_{(1+ε)μ} ≤ ρ_{(1+ε)ν} ≤ C' ρ_{(1+ε)μ}`. Direction `.2` gives `Λ ∈ Samp F^{p'}_{(1+ε)φ}`. ∎

### 4.7 Nets

#### 4.7.1 Lemma 37 (`lemma37`) and `exists_isNet`

**`lemma37`.** Let `Cd` be a doubling constant of `μ` (`exists_isDoublingMeasure`) and `η > 0`. M04's
`lemma11_ratio Cd η hη` gives `θ > 0` with `μ(D^s(z)) ≤ (1+η) μ(D^r(z))` for all `z`, `r > 0` and `s ≤ (1+θ) r`
(no threshold). Put `θ₁ := θ/(1+θ) ∈ (0,1)` and take `t₀ > 0` from `hΛ.counting θ₁`. For `t ≥ t₀` and every `z`:
- `n(z,t) := #(Λ ∩ D̄^t(z)) ≤ (1/2π) μ(D^{(1+θ₁)t}(z)) ≤ (1/2π)(1+η) μ(D^t(z))` (`r = t > 0`, `s = (1+θ₁)t ≤ (1+θ)t`);
- `n(z,t) ≥ (1/2π) μ(D^{(1-θ₁)t}(z)) ≥ (1/2π)(1+η)⁻¹ μ(D^t(z))` (`r = (1-θ₁)t = t/(1+θ) > 0`, `s = t = (1+θ)r`).
Since `0 < μ(D^t(z)) < ∞` (`measure_ball_pos`, `measure_ball_lt_top`), `densityQuot μ Λ t z ∈
[(1/2π)/(1+η), (1/2π)(1+η)]`. Hence `sup_z densityQuot ≤ (1+η)/2π` and `inf_z densityQuot ≥ (1+η)⁻¹/2π` for `t ≥ t₀`,
so `upperDensity μ Λ ≤ (1+η) crit` (`Filter.limsup_le_of_le`) and `lowerDensity μ Λ ≥ (1+η)⁻¹ crit`
(`Filter.le_liminf_of_le`). Let `η → 0` (`ENNReal.le_of_forall_pos_le_add`, or `le_of_tendsto`): `D⁺ ≤ crit ≤ D⁻`.
Finally `D⁻ ≤ D⁺`: pointwise `inf_z ≤ sup_z`, and `liminf ≤ limsup` along `atTop` (`Filter.liminf_le_limsup`;
boundedness is automatic in `ℝ≥0∞`). So `D⁺ = D⁻ = crit`. ∎

**`exists_isNet`.** The multiplier constructed in the proof of Theorem 17 satisfies the counting bound
`(1/2π) μ(D^{t-ε(t)}(z)) ≤ n(z,t) ≤ (1/2π) μ(D^{t+ε(t)}(z))` with `ε(t)/t → 0` (the printed proof of Lemma 37, with
NOTEBOOK 11). M09's `theorem17_counting hφ` gives `g, C, R, δ` with `hC : 0 < C`, `hδ : 0 < δ`,
`hg : IsMultiplierWith φ μ C R δ g` and `hcount`, the `θ`-form of this bound for `Λ := Z(g)`, which is literally the field
`IsNet.counting`. Hence `exists_isNet` is `⟨_, ⟨⟨g, C, R, δ, hC, hδ, hg, rfl⟩, hcount⟩⟩`. ∎

#### 4.7.2 Multipliers: dual family

Fix a multiplier `g` with `hg : IsMultiplierWith φ μ C R δ g`, `hC : 0 < C`, `hδ : 0 < δ`; `Λ := Z(g)`, `R₊ := max(R, 0)`,
`ρ = ρ_μ`.

**`|g'(a)|` (M09).** `hg.norm_deriv_bounds hφ hδ ha` (`IsMultiplierWith.norm_deriv_bounds`, M09) gives
`C⁻¹ e^{φ(a)}/ρ(a) ≤ |g'(a)| ≤ C e^{φ(a)}/ρ(a)` at every zero `a`. With `hC`: `g'(a) ≠ 0` (all zeros are simple) and
`1/|g'(a)| ≤ C ρ(a) e^{-φ(a)}`.

**`IsMultiplierWith.exists_dualFamily`.** `f a z := dslope g a z / deriv g a`. Entire (`Complex.differentiableOn_dslope`).
`f_a(a) = 1` (`dslope_same`), `f_a(b) = (g b - g a)/((b-a) g'(a)) = 0` for `b ∈ Λ ∖ {a}` (`dslope_of_ne`).
Bound with `M := max(1, 2C² max(1, R₊)) > 0`:
- if `z = a`: `|f_a(a)| = 1 ≤ M = M e^{0}`;
- if `z ≠ a`: `|f_a(z)| = |g(z)|/(|z-a||g'(a)|) ≤ C e^{φ(z)} (infDist z Λ/ρ(z)) · C ρ(a) e^{-φ(a)}/|z-a|` (field
  `norm_le` and the bound above), and
  - if `|z-a| < ρ(a)/2`: `infDist z Λ ≤ |z-a|` (`Metric.infDist_le_dist_of_mem`, `a ∈ Λ`) and
    `ρ(a) ≤ ρ(z) + |z-a| < ρ(z) + ρ(a)/2` (`lipschitzWith_massRadius`), so `ρ(a) < 2ρ(z)` and
    `|f_a(z)| ≤ C² e^{φ(z)-φ(a)} ρ(a)/ρ(z) ≤ 2C² e^{φ(z)-φ(a)}`;
  - if `|z-a| ≥ ρ(a)/2`: the field `dense` gives `w ∈ Λ` with `|z-w| ≤ Rρ(z)`, so `infDist z Λ ≤ R₊ρ(z)` and
    `|f_a(z)| ≤ C² R₊ e^{φ(z)-φ(a)} ρ(a)/|z-a| ≤ 2C²R₊ e^{φ(z)-φ(a)}`. ∎
(No separation is used in the bound; `hδ` enters only through `norm_deriv_bounds`.)

**`IsMultiplierWith.isInterpolating`.** `isInterpolating_of_dualFamily hφ hsep` with the dual family
(`a ∈ Λ ↔ g a = 0`) and `hsep := hg.isRhoSeparated hδ` (M09's `IsMultiplierWith.isRhoSeparated`). ∎

#### 4.7.3 The representation and the sampling half (`IsMultiplierWith.norm_le_tsum`, `IsMultiplierWith.isSampling`)

Fix `ε > 0`, `m ∈ ℕ`. Let `B := M` (dual family, §4.7.2), `C_g := C`, `R_g := R₊`, `Cd` a doubling constant,
`m₆, C₆ = C₆(m')` from `lemma6 Cd δ` with `m' := max(m, ⌈m₆⌉₊)`, `C₁₈` from `theorem18 φ μ hφ ε hε m'`,
`c₀ := δ/(2+δ) ∈ (0,1)`. Write `ψ := (1-ε)φ`, `b_λ(z) := 1/(1 + (|λ-z|/ρ(z))^{m'})`; by (E') and `lemma6` (first
conjunct, `hg.separated`) `Σ_λ b_λ(z) ≤ 2^{m'} C₆ =: C₆'`. `Λ ≠ ∅` (field `dense` at any point); this is needed for
`Metric.infDist_lt_iff` in step 6 (review rv2 F7(b)).

Let `h ∈ F^∞_ψ` (only `sup |h| e^{-ψ} =: H < ∞` matters; the measure in `MemFock … ∞` is irrelevant). Fix `z`;
`P := P_z` (`P(z) = 1`, `|P(ζ)| ≤ C₁₈ e^{ε(φ(ζ)-φ(z))} b'(ζ)`, `b'(ζ) := 1/(1 + (|ζ-z|/ρ(z))^{m'})`).
1. **Coefficients.** `u_λ := h(λ)P(λ)`, `|u_λ| ≤ H e^{(1-ε)φ(λ)} C₁₈ e^{ε(φ(λ)-φ(z))} b_λ(z) = H C₁₈ e^{φ(λ)-εφ(z)} b_λ(z)`.
2. **The series** `L(ζ) := Σ'_λ u_λ f_λ(ζ)`: `|u_λ f_λ(ζ)| ≤ H C₁₈ B e^{φ(ζ)-εφ(z)} b_λ(z)`. On a compact `K`,
   `e^{φ(ζ)} ≤ e^{max_K φ}` and the majorant `H C₁₈ B e^{max_K φ - εφ(z)} b_λ(z)` does not depend on `ζ`; it is
   summable. So `L` is entire (`differentiableOn_tsum_of_summable_norm`) and `|L(ζ)| ≤ H C₁₈ B C₆' e^{φ(ζ)-εφ(z)}`.
3. **`Φ := hP - L`** is entire and vanishes on `Λ`: `L(λ') = u_{λ'}` (`f_λ(λ') = δ`, `tsum_eq_single`).
4. **Division.** All zeros of `g` are simple (§4.7.2), so `Φ = Q g` with `Q` entire (§4.1).
5. **`Q` is bounded on `F := {ζ : infDist ζ Λ ≥ c₀ ρ(ζ)}`.** There `|g(ζ)| ≥ C_g⁻¹ c₀ e^{φ(ζ)}` (field `le_norm`), and
   `|Φ(ζ)| ≤ H e^{(1-ε)φ(ζ)} C₁₈ e^{ε(φ(ζ)-φ(z))} + |L(ζ)| ≤ H C₁₈ (1 + B C₆') e^{φ(ζ) - εφ(z)}`. Hence
   `|Q| ≤ M_Q := C_g H C₁₈ (1 + B C₆') e^{-εφ(z)}/c₀` on `F`.
6. **`Q` is bounded on `ℂ`.** Let `ζ ∉ F`: there is `λ ∈ Λ` with `|ζ - λ| < c₀ ρ(ζ) ≤ c₀(ρ(λ) + |ζ-λ|)`
   (`Metric.infDist_lt_iff`, `Λ ≠ ∅`), so `|ζ - λ| < c₀/(1-c₀) ρ(λ) = δρ(λ)/2`. The circle `S_λ := sphere λ (δρ(λ)/2)`
   lies in `F`: for `ζ' ∈ S_λ`, `|ζ' - λ| = δρ(λ)/2`, `|ζ' - b| ≥ δρ(λ) - δρ(λ)/2` for `b ∈ Λ∖{λ}`, so
   `infDist ζ' Λ ≥ δρ(λ)/2` (`Metric.le_infDist`, `Λ ≠ ∅`), while `ρ(ζ') ≤ (1 + δ/2) ρ(λ)` gives `c₀ ρ(ζ') ≤ δρ(λ)/2`.
   Maximum modulus on `closedBall λ (δρ(λ)/2)` (`Complex.norm_le_of_forall_mem_frontier_norm_le`, bounded set, `Q`
   entire): `|Q(ζ)| ≤ M_Q`.
7. **Liouville** (`Differentiable.apply_eq_apply_of_bounded`): `Q ≡ Q₀`.
8. **`Q₀ = 0`.** `F` is unbounded: for every `ζ` there is `ζ' ∈ F` with `|ζ'| ≥ |ζ|` (if `ζ ∈ F` take `ζ' = ζ`; otherwise
   take `λ` as in 6 and `ζ' := λ + (δρ(λ)/2) λ/|λ|` if `λ ≠ 0`, any point of `S_0` if `λ = 0`; then `ζ' ∈ S_λ ⊆ F` and
   `|ζ'| = |λ| + δρ(λ)/2 > |ζ|`). Take `ζ_k ∈ F`, `|ζ_k| ≥ k`. Then
   `|Q₀| = |Φ(ζ_k)|/|g(ζ_k)| ≤ (C_g/c₀) e^{-φ(ζ_k)} (|h(ζ_k)P(ζ_k)| + Σ_λ |u_λ||f_λ(ζ_k)|)`.
   - First term `≤ H C₁₈ e^{-εφ(z)} b'(ζ_k) → 0` (`|ζ_k - z| → ∞`).
   - For the series: `e^{-φ(ζ_k)}|f_λ(ζ_k)| = e^{-φ(ζ_k)}|g(ζ_k)|/(|ζ_k-λ||g'(λ)|) ≤ C_g² R_g e^{-φ(λ)} ρ(λ)/|ζ_k-λ|`
     (fields `norm_le`, `dense`, and §4.7.2), so the sum is `≤ H C₁₈ C_g² R_g e^{-εφ(z)} Σ_λ b_λ(z) ρ(λ)/|ζ_k - λ|`.
     Each term tends to `0`, and `ρ(λ)/|ζ_k-λ| ≤ (ρ(ζ_k) + |ζ_k-λ|)/|ζ_k-λ| ≤ 1/c₀ + 1` (as
     `|ζ_k - λ| ≥ infDist ζ_k Λ ≥ c₀ρ(ζ_k)`), a summable domination `(1 + 1/c₀) b_λ(z)`.
     `tendsto_tsum_of_dominated_convergence` gives `→ 0`.
   Hence `Q₀ = 0`, `Φ ≡ 0`, and at `ζ = z`: **`h(z) = Σ_λ h(λ) P_z(λ) f_λ(z)`**.
9. **Estimate.** `|h(z)| e^{-ψ(z)} ≤ Σ_λ |h(λ)| e^{-ψ(λ)} · e^{(1-ε)φ(λ)} C₁₈ e^{ε(φ(λ)-φ(z))} b_λ(z) · B e^{φ(z)-φ(λ)} e^{-(1-ε)φ(z)}
   = C₁₈ B Σ_λ |h(λ)| e^{-ψ(λ)} b_λ(z)` (the exponents cancel). By (E''), `b_λ(z) ≤ 2/(1 + (|λ-z|/ρ(z))^m)`, so the claim
   holds with `C' := 2 max(C₁₈, 1) B > 0` (`theorem18` gives no sign for `C₁₈`; review rv2 F3a). ∎ (No use of `ε < 1`.)

**`IsMultiplierWith.isSampling`** (`0 < ε < 1`). `(ψ, ν) = ((1-ε)φ, (1-ε)μ)` is a doubling weight
(`IsDoublingWeight.const_mul`, `1-ε > 0`), `Λ` is `ρ_ν`-separated (§3 (ii), from `hg.separated`). For every `m`,
`norm_le_tsum` gives the domination with `ρ_μ(z)`; by §3 (iii) (`ρ_μ ≤ A ρ_ν`) it holds with `ρ_ν(z)` and constant
`A^m C'`. `isSampling_of_forall_le_tsum (ψ, ν)` concludes, for every `p ∈ [1, ∞]`. ∎

**`lemma38`.** `hΛ.exists_multiplier` gives `g, C, R, δ` with `0 < C`, `0 < δ`, `IsMultiplierWith φ μ C R δ g` and
`Z(g) = Λ`; rewrite and apply `IsMultiplierWith.isInterpolating` and `IsMultiplierWith.isSampling`. ∎

#### 4.7.4 The packaged forms `lemma38_int` and `exists_net`

**`lemma38_int`** (used by M17, Theorem 41; the hypotheses are the conclusion of `theorem17` unpacked).
`(isRhoSeparated_iff μ _).1 hsep` gives `δ > 0` with `IsRhoSeparatedWith μ δ Z(g)`; then
`IsMultiplierWith.isInterpolating ⟨hg, hδsep, hdense, fun z ↦ (hbd z).1, fun z ↦ (hbd z).2⟩ hφ hC hδ hε hp`. All
hypotheses are used (`hC` by `isInterpolating`). ∎

**`exists_net`** (regular weights). `exists_isNet hφ.doublingWeight` gives a net `S`;
`hS.exists_multiplier` gives `g, δ > 0` with `hg : IsMultiplierWith … δ g`, `Z(g) = S`, so `S` is `ρ`-separated
(`hg.isRhoSeparated hδ`); `lemma37 hφ.doublingWeight hS` gives both densities; for `0 < ε < 1` and
`p ≥ 1`, `(lemma38 hφ.doublingWeight hS hε hp).2 hε1` is the sampling property. Only `hφ.doublingWeight` is used: the
statement holds for every doubling weight (with `μ` in place of `densityMeasure w`). No other module uses `exists_net`
at present: M18 (Theorem 44) applies `exists_isNet`, `lemma37`, `lemma38` directly to the weight `(1+2ε)φ`. ∎

---

## 5. Lean statements (verbatim copies of the scaffold files)

### 5.1 `MarcoMassanedaOrtega/Inclusions.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Peak
import MarcoMassanedaOrtega.NoSampInt
import MarcoMassanedaOrtega.Regularization
import MarcoMassanedaOrtega.Inclusions.Estimates

/-!
# M14 — Inclusions between spaces of interpolating and sampling sequences
(paper, §4.3–4.4, pp. 897–901)

Blueprint: `blueprint/M14_Inclusions.md`.

* Division by simple zeros (`exists_differentiable_eq_mul_of_simple_zeros`).
* Synthesis `v ↦ ∑ v_a g_a` for families with fast decay (`synthesis`), peak families built from a
  dual family (`exists_peakFamily_of_dualFamily`), interpolation from a dual family
  (`isInterpolating_of_dualFamily`).
* **Lemma 34** (`lemma34`) and **Theorem 35** (`theorem35`), for general doubling weights.
* Sampling from a pointwise domination (`isSampling_of_forall_le_tsum`); a sampling set for
  `F^p` is a uniqueness set for `F^∞` (`IsSampling.isUniquenessSet_top`).
* **Theorem 36**: steps (a), (b) for regular weights (`theorem36a`, `theorem36b`, via the weak
  limits of M12–M13), step (c) for general doubling weights without duality (`theorem36c`), the
  regular form (`theorem36_regular`) and the main statement (`theorem36`, via the transfer of M08).

Imports: M09 (`theorem18`, `remark6`), M13 (Lemma 27(a), the interpolation constant, Corollary 32,
Proposition 28(a), Lemma 29, `IsUniquenessSet`), M08 (Theorem 14, transfer).  M13 must not import
this file (Theorem 31 and Corollary 32 are proved there without Theorems 35 and 36).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Division by simple zeros -/

/-- If `g` is entire with only simple zeros and `F` is entire and vanishes at the zeros of `g`,
then `F = Q g` with `Q` entire. -/
theorem exists_differentiable_eq_mul_of_simple_zeros {F g : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hg : Differentiable ℂ g) (hsimple : ∀ a, g a = 0 → deriv g a ≠ 0)
    (hFg : ∀ a, g a = 0 → F a = 0) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ ∀ z, F z = Q z * g z := by
  …

/-! ## Synthesis with families of fast decay -/

/-- `∑_a v_a g_a(b) = v_b` at `b ∈ Λ` when `g_a(b) = δ_{ab}` on `Λ`. -/
private theorem tsum_dual_eval {Λ : Set ℂ} {g : ℂ → ℂ → ℂ}
    (hgδ : ∀ a ∈ Λ, ∀ b ∈ Λ, g a b = if a = b then 1 else 0) (v : ℂ → ℂ) {b : ℂ} (hb : b ∈ Λ) :
    ∑' a : Λ, v a * g a b = v b := by
  …

/-- Comparison of the peak bounds for `μ` and `(1 + ε) μ`: the decay of a peak family with
respect to `ρ_μ` transfers to `ρ_{(1+ε)μ}`, at the price of the factor `A^m`. -/
private theorem peakBound_smul {φ : ℂ → ℝ} {μ : Measure ℂ} {ε A C₁ : ℝ} {m : ℕ} {Λ : Set ℂ}
    {g : ℂ → ℂ → ℂ} (hA1 : 1 ≤ A) (hρ : ∀ a, 0 < massRadius μ a) (hC₁ : 0 ≤ C₁)
    (hA : ∀ a, A⁻¹ * massRadius μ a ≤ massRadius (ENNReal.ofReal (1 + ε) • μ) a)
    (hgb : ∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤
      C₁ * Real.exp ((1 + ε) * (φ z - φ a)) / (1 + (dist z a / massRadius μ a) ^ m)) :
    ∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤ (C₁ * A ^ m) *
      Real.exp ((1 + ε) * φ z - (1 + ε) * φ a) /
        (1 + (dist z a / massRadius (ENNReal.ofReal (1 + ε) • μ) a) ^ m) := by
  …

/-- Lemma 34, the individual peak functions: from the synthesis estimate applied to the
indicator of `{a}`. -/
private theorem lemma34_unit {ψ : ℂ → ℝ} {ν : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    {g : ℂ → ℂ → ℂ} {Cs : ℝ} (hp0 : p ≠ 0)
    (hsyn : ∀ v : ℂ → ℂ, seqNorm ψ p Λ v < ∞ →
      (∀ z, Summable fun a : Λ ↦ v a * g a z) ∧
      MemFock ψ ν p (fun z ↦ ∑' a : Λ, v a * g a z) ∧
      fockNorm ψ ν p (fun z ↦ ∑' a : Λ, v a * g a z) ≤ ENNReal.ofReal Cs * seqNorm ψ p Λ v) :
    ∀ a ∈ Λ, MemFock ψ ν p (g a) ∧
      fockNorm ψ ν p (g a) ≤ ENNReal.ofReal Cs * ENNReal.ofReal (Real.exp (-ψ a)) := by
  …

/-- Lemma 34, constants: `X ≤ K N` and `K ≤ C` give `C⁻¹ X ≤ N`. -/
private theorem ofReal_inv_mul_le {X N : ℝ≥0∞} {K C : ℝ} (hC0 : 0 < C) (hK : K ≤ C)
    (h : X ≤ ENNReal.ofReal K * N) : ENNReal.ofReal C⁻¹ * X ≤ N := by
  …

/-- Lemma 34(c): the decay bound with exponent `m ≤ m'`. -/
private theorem lemma34_c {φ : ℂ → ℝ} {μ : Measure ℂ} {ε C₁ C : ℝ} {m m' : ℕ} {Λ : Set ℂ}
    {g : ℂ → ℂ → ℂ} (hmm' : m ≤ m') (hC₁ : 0 ≤ C₁) (hC : 2 * C₁ ≤ C)
    (hgb : ∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤
      C₁ * Real.exp ((1 + ε) * (φ z - φ a)) / (1 + (dist z a / massRadius μ a) ^ m')) :
    ∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤
      C * Real.exp ((1 + ε) * (φ z - φ a)) / (1 + (dist z a / massRadius μ a) ^ m) := by
  …

/-- Synthesis helper: the decay weights `b_a(z) = (1 + |z - a|/ρ(a))^{-m}` are summable in `a`,
with the sum bounded by `C₆`. -/
private theorem synthesis_sums {Λ : Set ℂ} {b : ℂ → ℂ → ℝ} {C₆ : ℝ} (hC₆ : 0 < C₆)
    (hb0 : ∀ a z, 0 ≤ b a z)
    (hsumb : ∀ z, ∑' a : Λ, ENNReal.ofReal (b a z) ≤ ENNReal.ofReal C₆) :
    (∀ z, Summable fun a : Λ ↦ b a z) ∧ ∀ z, ∑' a : Λ, b a z ≤ C₆ := by
  …

/-- Synthesis helper: the termwise bound for `g_a` in terms of `b_a`. -/
private theorem synthesis_gb {φ : ℂ → ℝ} {μ : Measure ℂ} {Λ : Set ℂ} {m : ℕ} {C : ℝ}
    {g : ℂ → ℂ → ℂ} {b : ℂ → ℂ → ℝ} (hρ : ∀ z, 0 < massRadius μ z)
    (hb : ∀ a z, b a z = (1 + dist z a / massRadius μ a) ^ (-(m : ℝ)))
    (hgb : ∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤
      C * Real.exp (φ z - φ a) / (1 + (dist z a / massRadius μ a) ^ m)) :
    ∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤ max C 0 * 2 ^ m * Real.exp (φ z - φ a) * b a z := by
  …

/-- Synthesis helper: termwise bounds for `‖v_a g_a(z)‖` from the bound for `g_a`. -/
private theorem synthesis_terms {φ : ℂ → ℝ} {K β : ℝ} {va gz : ℂ} {a z : ℂ}
    (hgb : ‖gz‖ ≤ K * Real.exp (φ z - φ a) * β) :
    ‖va * gz‖ * Real.exp (-φ z) ≤ K * (‖va‖ * Real.exp (-φ a) * β) ∧
      ‖va * gz‖ ≤ K * Real.exp (φ z) * (‖va‖ * Real.exp (-φ a) * β) := by
  …

/-- Synthesis helper: the sum `∑ v_a g_a` is entire. -/
private theorem synthesis_diff {φ : ℂ → ℝ} {μ : Measure ℂ} {Λ : Set ℂ} {m : ℕ} {K Sr : ℝ}
    {v : ℂ → ℂ} {g : ℂ → ℂ → ℂ} {α : ℂ → ℝ} {b : ℂ → ℂ → ℝ} (hφc : Continuous φ)
    (hρ : ∀ z, 0 < massRadius μ z) (hK : 0 ≤ K) (hSr0 : 0 ≤ Sr) (hb0 : ∀ a z, 0 ≤ b a z)
    (hα0 : ∀ a, 0 ≤ α a) (hb : ∀ a z, b a z = (1 + dist z a / massRadius μ a) ^ (-(m : ℝ)))
    (hgd : ∀ a ∈ Λ, Differentiable ℂ (g a)) (hbsum : ∀ z, Summable fun a : Λ ↦ b a z)
    (hαS : ∀ a ∈ Λ, α a ≤ Sr)
    (hterm' : ∀ (a : Λ) z, ‖v a * g a z‖ ≤ K * Real.exp (φ z) * (α a * b a z)) :
    Differentiable ℂ (fun z ↦ ∑' a : Λ, v a * g a z) := by
  …

/-- Synthesis helper: the `F^∞_φ`-norm of the sum. -/
private theorem synthesis_bound_top {φ : ℂ → ℝ} {μ : Measure ℂ} {Λ : Set ℂ} {K C₆ Cfin : ℝ}
    {S : ℝ≥0∞} {α : ℂ → ℝ} {b : ℂ → ℂ → ℝ} {F : ℂ → ℂ} (hv : S ≠ ∞) (hK : 0 ≤ K)
    (hC₆ : 0 < C₆) (hCfin : K * C₆ ≤ Cfin)
    (hFle : ∀ z, ‖F z‖ * Real.exp (-φ z) ≤ K * ∑' a : Λ, α a * b a z)
    (hαbtsum : ∀ z, ∑' a : Λ, α a * b a z ≤ S.toReal * C₆) :
    fockNorm φ μ ∞ F ≤ ENNReal.ofReal Cfin * S := by
  …

/-- Synthesis helper: the `F^p_φ`-norm of the sum for `p < ∞` (a Schur-type estimate). -/
private theorem synthesis_bound_fin {φ : ℂ → ℝ} {μ : Measure ℂ} {Λ : Set ℂ} [Countable Λ]
    {K C₆ C₅ Cfin : ℝ} {p : ℝ≥0∞} {α : ℂ → ℝ} {b : ℂ → ℂ → ℝ} {F : ℂ → ℂ}
    (hp : 1 ≤ p) (hpt : p ≠ ∞) (hFc : Continuous F) (hφc : Continuous φ) (hK : 0 ≤ K)
    (hCfin : K * max C₆ 1 * max C₅ 1 ≤ Cfin) (hα0 : ∀ a, 0 ≤ α a) (hb0 : ∀ a z, 0 ≤ b a z)
    (hbmeas : ∀ a : Λ, Measurable fun z ↦ ENNReal.ofReal (b a z))
    (hsumb : ∀ z, ∑' a : Λ, ENNReal.ofReal (b a z) ≤ ENNReal.ofReal C₆)
    (hintb : ∀ a : Λ, ∫⁻ z, ENNReal.ofReal (b a z) ∂(sigmaMeasure μ) ≤ ENNReal.ofReal C₅)
    (hFle : ∀ z, ‖F z‖ * Real.exp (-φ z) ≤ K * ∑' a : Λ, α a * b a z)
    (hαbsum : ∀ z, Summable fun a : Λ ↦ α a * b a z) :
    fockNorm φ μ p F ≤ ENNReal.ofReal Cfin *
      (∑' a : Λ, ENNReal.ofReal (α a) ^ p.toReal) ^ (1 / p.toReal) := by
  …

/-- **Synthesis estimate** (proofs of Lemma 34(d) and Theorem 35).  Let `Λ` be `ρ`-separated.
For `m` large, if the entire functions `g a` (`a ∈ Λ`) satisfy
`|g_a(z)| ≤ C e^{φ(z) - φ(a)} / (1 + (|z - a|/ρ(a))^m)`, then for every `p ∈ [1, ∞]` and every
`v ∈ ℓ^p_φ(Λ)` the series `∑ v_a g_a(z)` converges absolutely, its sum is in `F^p_φ`, and
`‖∑ v_a g_a‖_{F^p_φ} ≤ C' ‖v‖_{ℓ^p_φ(Λ)}`. -/
theorem synthesis {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hsep : IsRhoSeparated μ Λ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (C : ℝ) (g : ℂ → ℂ → ℂ),
      (∀ a ∈ Λ, Differentiable ℂ (g a)) →
      (∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤
        C * Real.exp (φ z - φ a) / (1 + (dist z a / massRadius μ a) ^ m)) →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∃ C' : ℝ, 0 < C' ∧ ∀ v : ℂ → ℂ, seqNorm φ p Λ v < ∞ →
        (∀ z, Summable fun a : Λ ↦ v a * g a z) ∧
        MemFock φ μ p (fun z ↦ ∑' a : Λ, v a * g a z) ∧
        fockNorm φ μ p (fun z ↦ ∑' a : Λ, v a * g a z) ≤
          ENNReal.ofReal C' * seqNorm φ p Λ v := by
  …

/-- **Peak family from a dual family** (proof of Lemma 34): if the entire functions `f a`
(`a ∈ Λ`) satisfy `f_a(b) = δ_{ab}` on `Λ` and `|f_a(z)| ≤ M e^{φ(z) - φ(a)}`, then
`g_a = f_a P_a`, with `P_a` the peak function of Theorem 18 for `ε`, satisfy (a) and
`|g_a(z)| ≤ C e^{(1+ε)(φ(z) - φ(a))} / (1 + (|z - a|/ρ(a))^m)`. -/
theorem exists_peakFamily_of_dualFamily {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {Λ : Set ℂ} {M : ℝ} {f : ℂ → ℂ → ℂ} (hf : ∀ a ∈ Λ, Differentiable ℂ (f a))
    (hδ : ∀ a ∈ Λ, ∀ b ∈ Λ, f a b = if a = b then 1 else 0)
    (hM : ∀ a ∈ Λ, ∀ z, ‖f a z‖ ≤ M * Real.exp (φ z - φ a)) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ (C : ℝ) (g : ℂ → ℂ → ℂ), 0 < C ∧ (∀ a ∈ Λ, Differentiable ℂ (g a)) ∧
      (∀ a ∈ Λ, ∀ b ∈ Λ, g a b = if a = b then 1 else 0) ∧
      ∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤
        C * Real.exp ((1 + ε) * (φ z - φ a)) / (1 + (dist z a / massRadius μ a) ^ m) := by
  …

/-- **Interpolation from a dual family** (proofs of Theorem 35 and Lemma 38): if `Λ` is
`ρ`-separated and there are entire `f a` with `f_a(b) = δ_{ab}` on `Λ` and
`|f_a(z)| ≤ M e^{φ(z) - φ(a)}`, then `Λ ∈ Int F^p_{(1+ε)φ}` for every `ε > 0`, `p ∈ [1, ∞]`. -/
theorem isInterpolating_of_dualFamily {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) {M : ℝ} {f : ℂ → ℂ → ℂ}
    (hf : ∀ a ∈ Λ, Differentiable ℂ (f a))
    (hδ : ∀ a ∈ Λ, ∀ b ∈ Λ, f a b = if a = b then 1 else 0)
    (hM : ∀ a ∈ Λ, ∀ z, ‖f a z‖ ≤ M * Real.exp (φ z - φ a)) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsInterpolating (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p Λ := by
  …

/-! ## Lemma 34 and Theorem 35 -/

/-- **Step 0 of Lemma 34**: an interpolating sequence has a dual family
`f_a(b) = δ_{ab}`, `|f_a(z)| ≤ M e^{φ(z) - φ(a)}` (interpolation constant and the pointwise
bound of Lemma 19(a)). -/
private theorem exists_dualFamily_of_isInterpolating {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ}
    (hΛ : IsInterpolating φ μ p Λ) :
    ∃ (M : ℝ) (f : ℂ → ℂ → ℂ), (∀ a ∈ Λ, Differentiable ℂ (f a)) ∧
      (∀ a ∈ Λ, ∀ b ∈ Λ, f a b = if a = b then 1 else 0) ∧
      ∀ a ∈ Λ, ∀ z, ‖f a z‖ ≤ M * Real.exp (φ z - φ a) := by
  …

/-- Lemma 34, tail estimate (numerical core): pointwise bound of the `p`-th power of a peak
function far from its centre. -/
private theorem lemma34_num {u w x R A C₁ q G : ℝ} {m' k : ℕ} (hq : 1 ≤ q) (hA0 : 0 < A)
    (hC₁ : 0 < C₁) (hx0 : 0 ≤ x) (hxR : R / A ≤ x) (hR0 : 0 < R) (hk' : k + 1 ≤ m')
    (hG0 : 0 ≤ G) (hG : G ≤ C₁ * A ^ m' * Real.exp (w - u) / (1 + x ^ m')) :
    ENNReal.ofReal (Real.exp (q * u)) * ENNReal.ofReal (G * Real.exp (-w)) ^ q ≤
      ENNReal.ofReal ((C₁ * A ^ m' * 2 ^ m') ^ q * (1 + R / A)⁻¹) *
        ENNReal.ofReal ((1 + x) ^ (-(k : ℝ))) := by
  …

/-- Lemma 34(e): uniform smallness of the tails of the peak functions. -/
private theorem lemma34_tail {φ : ℂ → ℝ} {μ : Measure ℂ} {ε A C₁ C₅ : ℝ} {k m' : ℕ}
    {Λ : Set ℂ} {g : ℂ → ℂ → ℂ} {p : ℝ≥0∞} {Cd : ℝ≥0}
    (hν : IsDoublingMeasure (ENNReal.ofReal (1 + ε) • μ) Cd) (hA1 : 1 ≤ A)
    (hA : ∀ a, massRadius (ENNReal.ofReal (1 + ε) • μ) a ≤ A * massRadius μ a)
    (hC₁ : 0 < C₁) (hC₅ : 0 < C₅) (hk' : k + 1 ≤ m')
    (hgb' : ∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤ (C₁ * A ^ m') * Real.exp ((1 + ε) * φ z - (1 + ε) * φ a) /
      (1 + (dist z a / massRadius (ENNReal.ofReal (1 + ε) • μ) a) ^ m'))
    (h5m : ∀ a : ℂ, ∫⁻ z, ENNReal.ofReal ((1 + qdist (ENNReal.ofReal (1 + ε) • μ) a z) ^
      (-(k : ℝ))) ∂(sigmaMeasure (ENNReal.ofReal (1 + ε) • μ)) ≤ ENNReal.ofReal C₅)
    (hp : 1 ≤ p) (hpt : p ≠ ∞) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ a ∈ Λ,
      ENNReal.ofReal (Real.exp (p.toReal * ((1 + ε) * φ a))) *
        ∫⁻ z in (rhoBall μ a R)ᶜ,
          ENNReal.ofReal (‖g a z‖ * Real.exp (-((1 + ε) * φ z))) ^ p.toReal
            ∂(sigmaMeasure (ENNReal.ofReal (1 + ε) • μ)) ≤ ENNReal.ofReal η := by
  …

/-- **Lemma 34** (paper, p. 897): peak functions for an interpolating sequence.  Let
`Λ ∈ Int F^p_φ`, `1 ≤ p ≤ ∞`.  Given `ε > 0` and `m ∈ ℕ` there are `C > 0` and
`g_λ ∈ F^p_{(1+ε)φ}` with
(a) `g_λ(λ') = δ_λ^{λ'}`;
(b) `‖g_λ‖_{F^p_{(1+ε)φ}} ≃ e^{-(1+ε)φ(λ)}`;
(c) `|g_λ(z)| ≲ e^{(1+ε)(φ(z) - φ(λ))} / (1 + (|z - λ|/ρ(λ))^m)`;
(d) `‖v‖_{ℓ^p_{(1+ε)φ}} ≲ ‖∑ v_λ g_λ‖_{F^p_{(1+ε)φ}} ≲ ‖v‖_{ℓ^p_{(1+ε)φ}}` for
`v ∈ ℓ^p_{(1+ε)φ}(Λ)`;
(e) for `p < ∞`, `sup_λ e^{p(1+ε)φ(λ)} ∫_{ℂ ∖ D^r(λ)} |g_λ|^p e^{-p(1+ε)φ} dσ → 0` as `r → ∞`.
(The paper's `d_φ(z, λ)^m` is replaced by `(|z - λ|/ρ(λ))^m`; (e) is meaningful only for
`p < ∞`.) -/
theorem lemma34 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (Λ : Set ℂ) (hΛ : IsInterpolating φ μ p Λ) (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃ (C : ℝ) (g : ℂ → ℂ → ℂ), 0 < C ∧
      (∀ a ∈ Λ, MemFock (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p (g a)) ∧
      -- (a)
      (∀ a ∈ Λ, ∀ b ∈ Λ, g a b = if a = b then 1 else 0) ∧
      -- (b)
      (∀ a ∈ Λ, ENNReal.ofReal (C⁻¹ * Real.exp (-((1 + ε) * φ a))) ≤
          fockNorm (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p (g a) ∧
        fockNorm (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p (g a) ≤
          ENNReal.ofReal (C * Real.exp (-((1 + ε) * φ a)))) ∧
      -- (c)
      (∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤
        C * Real.exp ((1 + ε) * (φ z - φ a)) / (1 + (dist z a / massRadius μ a) ^ m)) ∧
      -- (d)
      (∀ v : ℂ → ℂ, seqNorm (fun z ↦ (1 + ε) * φ z) p Λ v < ∞ →
        (∀ z, Summable fun a : Λ ↦ v a * g a z) ∧
        MemFock (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p
          (fun z ↦ ∑' a : Λ, v a * g a z) ∧
        ENNReal.ofReal C⁻¹ * seqNorm (fun z ↦ (1 + ε) * φ z) p Λ v ≤
          fockNorm (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p
            (fun z ↦ ∑' a : Λ, v a * g a z) ∧
        fockNorm (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p
            (fun z ↦ ∑' a : Λ, v a * g a z) ≤
          ENNReal.ofReal C * seqNorm (fun z ↦ (1 + ε) * φ z) p Λ v) ∧
      -- (e)
      (p ≠ ∞ → ∀ η : ℝ, 0 < η → ∃ R : ℝ, 0 < R ∧ ∀ a ∈ Λ,
        ENNReal.ofReal (Real.exp (p.toReal * ((1 + ε) * φ a))) *
          ∫⁻ z in (rhoBall μ a R)ᶜ,
            ENNReal.ofReal (‖g a z‖ * Real.exp (-((1 + ε) * φ z))) ^ p.toReal
              ∂(sigmaMeasure (ENNReal.ofReal (1 + ε) • μ)) ≤ ENNReal.ofReal η) := by
  …

/-- **Theorem 35** (paper, p. 898): `Int F^p_φ ⊆ Int F^{p'}_{(1+ε)φ}` for all `ε > 0` and
`1 ≤ p, p' ≤ ∞`.  The weight `(1+ε)φ` has Laplacian `(1+ε)μ`. -/
theorem theorem35 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (ε : ℝ) (hε : 0 < ε)
    (p p' : ℝ≥0∞) (hp : 1 ≤ p) (hp' : 1 ≤ p') (Λ : Set ℂ) (hΛ : IsInterpolating φ μ p Λ) :
    IsInterpolating (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p' Λ := by
  …

/-! ## Sampling from a pointwise domination; uniqueness -/

/-- Helper for `isSampling_of_forall_le_tsum`: the kernels `β_a(z) = 1/(1 + (|a - z|/ρ(z))^m)`
satisfy the two Schur-type bounds. -/
private theorem isSampling_beta_bounds {μ : Measure ℂ} {Λ : Set ℂ} {m : ℕ} {C₆ C₅ : ℝ}
    {β : ℂ → ℂ → ℝ≥0∞} (hρ : ∀ z, 0 < massRadius μ z)
    (hβ : ∀ a z, β a z = ENNReal.ofReal (1 / (1 + (dist a z / massRadius μ z) ^ m)))
    (h6 : ∀ z, ∑' a : Λ, ENNReal.ofReal ((1 + qdist μ z a) ^ (-(m : ℝ))) ≤ ENNReal.ofReal C₆)
    (h5 : ∀ a : Λ, ∫⁻ z, ENNReal.ofReal ((1 + qdist μ z a) ^ (-(m : ℝ))) ∂(sigmaMeasure μ) ≤
      ENNReal.ofReal C₅) :
    (∀ z, ∑' a : Λ, β a z ≤ ENNReal.ofReal (2 ^ m * C₆)) ∧
      ∀ a : Λ, ∫⁻ z, β a z ∂(sigmaMeasure μ) ≤ ENNReal.ofReal (2 ^ m * C₅) := by
  …

/-- **Sampling from a pointwise domination** (proofs of Theorem 36(c) and Lemma 38).  Let `Λ` be
`ρ`-separated and suppose that for every `m` there is `C` with
`|f(z)| e^{-φ(z)} ≤ C ∑_{a ∈ Λ} |f(a)| e^{-φ(a)} / (1 + (|a - z|/ρ(z))^m)` for all `f ∈ F^∞_φ`
and `z ∈ ℂ`.  Then `Λ ∈ Samp F^p_φ` for every `p ∈ [1, ∞]`.  (The sum is in `ℝ≥0∞`, so the
hypothesis is void for the small `m` for which it diverges.) -/
theorem isSampling_of_forall_le_tsum {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ)
    (hdom : ∀ m : ℕ, ∃ C : ℝ, ∀ f : ℂ → ℂ, MemFock φ μ ∞ f → ∀ z : ℂ,
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C *
        ∑' a : Λ, ENNReal.ofReal
          (‖f a‖ * Real.exp (-φ a) / (1 + (dist (a : ℂ) z / massRadius μ z) ^ m)))
    {p : ℝ≥0∞} (hp : 1 ≤ p) : IsSampling φ μ p Λ := by
  …

/-- Dividing out finitely many zeros one at a time (`dslope`): an entire `f` vanishing on `Λ`
is `∏_{s ∈ t} (z - s) · Q` with `Q` entire vanishing on `Λ ∖ t`, for every finite `t ⊆ Λ`. -/
private theorem exists_eq_prod_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) {Λ : Set ℂ}
    (hf0 : ∀ a ∈ Λ, f a = 0) (t : Finset ℂ) (ht : ↑t ⊆ Λ) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ (∀ z, f z = (∏ s ∈ t, (z - s)) * Q z) ∧
      ∀ b ∈ Λ, b ∉ t → Q b = 0 := by
  …

/-- Helper for `IsSampling.isUniquenessSet_top`: decay of the quotient `Q = f/∏(z - s)`. -/
private theorem uniqueness_hstar {φ : ℂ → ℝ} {f Q : ℂ → ℂ} {t : Finset ℂ} {m : ℕ}
    {H Mp R₀ ρ₀ : ℝ} (htcard : t.card = m) (hfQ : ∀ z, f z = (∏ s ∈ t, (z - s)) * Q z)
    (hfH : ∀ z, ‖f z‖ ≤ H * Real.exp (φ z)) (hH0 : 0 ≤ H) (hMp0 : 0 ≤ Mp)
    (hR₀ : R₀ = 1 + 2 * ∑ s ∈ t, ‖s‖) (hρ₀0 : 0 < ρ₀)
    (hM : ∀ z, ‖z‖ ≤ R₀ → ‖Q z‖ * Real.exp (-φ z) ≤ Mp) (z : ℂ) :
    ‖Q z‖ * Real.exp (-φ z) ≤
      (Mp * (1 + R₀ / ρ₀) ^ (m : ℝ) + H * 2 ^ m * (1 + 1 / ρ₀) ^ (m : ℝ)) *
        (1 + ‖z‖ / ρ₀) ^ (-(m : ℝ)) := by
  …

/-- Helper for `IsSampling.isUniquenessSet_top`: the `F^p_φ` integral of the quotient `Q`. -/
private theorem uniqueness_hint {φ : ℂ → ℝ} {μ : Measure ℂ} {Q : ℂ → ℂ} {p : ℝ≥0∞} {m : ℕ}
    {K C₅ : ℝ} (hq : 1 ≤ p.toReal) (hK0 : 0 ≤ K) (hρ₀ : 0 < massRadius μ 0)
    (hstar : ∀ z, ‖Q z‖ * Real.exp (-φ z) ≤ K * (1 + ‖z‖ / massRadius μ 0) ^ (-(m : ℝ)))
    (h5 : ∫⁻ z, ENNReal.ofReal ((1 + qdist μ 0 z) ^ (-(m : ℝ))) ∂(sigmaMeasure μ) ≤
      ENNReal.ofReal C₅) :
    ∫⁻ z, ENNReal.ofReal (‖Q z‖ * Real.exp (-φ z)) ^ p.toReal ∂(sigmaMeasure μ) ≤
      ENNReal.ofReal (K ^ p.toReal) * ENNReal.ofReal C₅ := by
  …

/-- A sampling set for `F^p_φ` is a uniqueness set for `F^∞_φ` (proof of Theorem 36(a); for
`p < ∞` it uses Corollary 32: `f/((z - λ₁)⋯(z - λ_m)) ∈ F^p_φ` vanishes on the sampling set
`Λ ∖ {λ₁, …, λ_m}`).  This is the form of the hypothesis of M13's `lemma29`. -/
theorem IsSampling.isUniquenessSet_top {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hΛ : IsSampling φ μ p Λ) :
    IsUniquenessSet φ μ ∞ Λ := by
  …

/-! ## Theorem 36 -/

/-- **Theorem 36, step (c)** (paper, pp. 900–901), general doubling weights: if a `ρ`-separated
`Λ` is in `Samp F^∞_{(1+ε)φ}` for some `ε > 0`, then `Λ ∈ Samp F^p_φ` for every `p ∈ [1, ∞]`.
(Proved without duality: apply the `F^∞_{(1+ε)φ}` sampling inequality to `f P_z`.) -/
theorem theorem36c {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {ε : ℝ} (hε : 0 < ε)
    {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ)
    (hΛ : IsSampling (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) ∞ Λ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : IsSampling φ μ p Λ := by
  …

/-- The hypothesis of M13's `lemma29` for a separated sampling sequence of a regular weight:
every weak limit is a uniqueness set for `F^∞` (Proposition 28(a) and
`IsSampling.isUniquenessSet_top`). -/
private theorem exists_isSampling_one_add {Cd : ℝ≥0} {K : ℝ} {φ w : ℂ → ℝ}
    (hφ : IsRegularWeight φ w Cd K) {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ}
    (hsep : IsRhoSeparated (densityMeasure w) Λ) (hΛ : IsSampling φ (densityMeasure w) p Λ) :
    ∃ ε : ℝ, 0 < ε ∧
      IsSampling (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • densityMeasure w) ∞ Λ :=
  lemma29 hφ fun _ _ _ hL ↦
    (proposition28a hφ hp hsep hΛ hL).isUniquenessSet_top (hL.isRegularWeight hφ).doublingWeight
      hp

/-- **Theorem 36, step (a)** (paper, p. 899), regular weights: a `ρ`-separated
`Λ ∈ Samp F^p_φ` is in `Samp F^∞_φ`. -/
theorem theorem36a {Cd : ℝ≥0} {K : ℝ} {φ w : ℂ → ℝ} (hφ : IsRegularWeight φ w Cd K)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ} (hsep : IsRhoSeparated (densityMeasure w) Λ)
    (hΛ : IsSampling φ (densityMeasure w) p Λ) : IsSampling φ (densityMeasure w) ∞ Λ := by
  …

/-- **Theorem 36, step (b)** (paper, pp. 899–900), regular weights: a `ρ`-separated
`Λ ∈ Samp F^∞_φ` is in `Samp F^∞_{(1+ε)φ}` for some `ε > 0`. -/
theorem theorem36b {Cd : ℝ≥0} {K : ℝ} {φ w : ℂ → ℝ} (hφ : IsRegularWeight φ w Cd K)
    {Λ : Set ℂ} (hsep : IsRhoSeparated (densityMeasure w) Λ)
    (hΛ : IsSampling φ (densityMeasure w) ∞ Λ) :
    ∃ ε : ℝ, 0 < ε ∧
      IsSampling (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • densityMeasure w) ∞ Λ :=
  exists_isSampling_one_add hφ le_top hsep hΛ

/-- **Theorem 36 for regular weights**: if `Λ ∈ Samp F^p_φ` is `ρ`-separated, there is `ε > 0`
with `Λ ∈ Samp F^{p'}_{(1+ε)φ}` for all `p' ∈ [1, ∞]`. -/
theorem theorem36_regular {Cd : ℝ≥0} {K : ℝ} {φ w : ℂ → ℝ} (hφ : IsRegularWeight φ w Cd K)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ} (hΛ : IsSampling φ (densityMeasure w) p Λ)
    (hsep : IsRhoSeparated (densityMeasure w) Λ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p' : ℝ≥0∞, 1 ≤ p' →
      IsSampling (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • densityMeasure w) p' Λ := by
  …

/-- **Theorem 36** (paper, p. 899): if `Λ ∈ Samp F^p_φ` is `ρ`-separated, there is `ε > 0` such
that `Λ ∈ Samp F^{p'}_{(1+ε)φ}` for all `p' ∈ [1, ∞]`. -/
theorem theorem36 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (Λ : Set ℂ) (hΛ : IsSampling φ μ p Λ) (hsep : IsRhoSeparated μ Λ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p' : ℝ≥0∞, 1 ≤ p' →
      IsSampling (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p' Λ := by
  …

end MMO
```

### 5.2 `MarcoMassanedaOrtega/Nets.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Inclusions
import MarcoMassanedaOrtega.Corona

/-!
# M14 — Nets (paper, §4.5, pp. 901–902)

Blueprint: `blueprint/M14_Inclusions.md`, §4.7.

* `IsNet φ μ Λ`: `Λ` is the zero set of a multiplier (`IsMultiplierWith`, Theorem 17, M09) and
  its counting function satisfies the bound obtained in the proof of Lemma 37,
  `(1/2π) μ(D^{(1-θ)t}(z)) ≤ #(Λ ∩ D̄^t(z)) ≤ (1/2π) μ(D^{(1+θ)t}(z))` for `t ≥ t₀(θ)`.
* `exists_isNet` (from the counting form of Theorem 17 of M09), **Lemma 37** (`lemma37`).
* Multipliers: the dual family `g/((z - λ) g'(λ))` (`IsMultiplierWith.exists_dualFamily`, with
  `|g'(λ)| ≃ e^{φ(λ)}/ρ(λ)` from M09's `IsMultiplierWith.norm_deriv_bounds`), the representation
  `h(z) = ∑_λ h(λ) P_z(λ) g_λ(z)` for `h ∈ F^∞_{(1-ε)φ}` and the resulting pointwise domination
  (`IsMultiplierWith.norm_le_tsum`).
* **Lemma 38** (`lemma38`), and its multiplier form (`IsMultiplierWith.isInterpolating`,
  `IsMultiplierWith.isSampling`), for general doubling weights.  The sampling half is proved
  without weak limits (Lagrange-type representation, maximum principle and Liouville).
* Packaged forms: `lemma38_int` (used by M17: the conclusion of `theorem17` unpacked) and
  `exists_net` (nets for regular weights; no consumer, M18 uses the unpacked lemmas).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-- `Λ` is a *net* associated to the weight `(φ, μ)` (paper, Lemma 37, p. 901): `Λ` is the zero
set of a multiplier for `(φ, μ)` (M09's `IsMultiplierWith`, with `0 < C` and separation constant
`0 < δ`), and for every `θ > 0` there is `t₀` with
`(1/2π) μ(D^{(1-θ)t}(z)) ≤ #(Λ ∩ D̄^t(z)) ≤ (1/2π) μ(D^{(1+θ)t}(z))` for all `z` and `t ≥ t₀`.
(This is the counting bound `(1/2π) μ(D^{t-ε(t)}) ≤ n(z, tρ(z)) ≤ (1/2π) μ(D^{t+ε(t)})`,
`ε(t) = o(t)`, obtained in the proof of Lemma 37 for the multiplier constructed in the proof of
Theorem 17.) -/
structure IsNet (φ : ℂ → ℝ) (μ : Measure ℂ) (Λ : Set ℂ) : Prop where
  exists_multiplier : ∃ (g : ℂ → ℂ) (C R δ : ℝ), 0 < C ∧ 0 < δ ∧
    IsMultiplierWith φ μ C R δ g ∧ {w | g w = 0} = Λ
  counting : ∀ θ : ℝ, 0 < θ → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t → ∀ z : ℂ,
    criticalDensity * μ (rhoBall μ z ((1 - θ) * t)) ≤ (countRho μ Λ z t : ℝ≥0∞) ∧
      (countRho μ Λ z t : ℝ≥0∞) ≤ criticalDensity * μ (rhoBall μ z ((1 + θ) * t))

/-- Nets exist (the multiplier constructed in the proof of Theorem 17, with the counting bound of
the proof of Lemma 37; from the counting form of Theorem 17 of M09). -/
theorem exists_isNet {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) :
    ∃ Λ : Set ℂ, IsNet φ μ Λ := by
  …

/-- **Lemma 37** (paper, p. 901): a net associated to `φ` has `D⁺_{Δφ}(Λ) = D⁻_{Δφ}(Λ) = 1/2π`. -/
theorem lemma37 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hΛ : IsNet φ μ Λ) :
    upperDensity μ Λ = criticalDensity ∧ lowerDensity μ Λ = criticalDensity := by
  …

/-! ## Multipliers: dual family, representation -/

/-- The explicit dual functions `g_a = dslope g a / g'(a) = g/((z - a) g'(a))` of a multiplier and
their properties (proof of Lemma 38, §4.7.2 of the blueprint). -/
private theorem dual_props {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hφ : IsDoublingWeight φ μ) (hC : 0 < C) (hδ : 0 < δ) :
    (∀ a, g a = 0 → deriv g a ≠ 0) ∧
    (∀ a, g a = 0 → ‖deriv g a‖⁻¹ ≤ C * massRadius μ a * Real.exp (-φ a)) ∧
    (∀ a, Differentiable ℂ fun z ↦ dslope g a z / deriv g a) ∧
    (∀ a, g a = 0 → ∀ z, z ≠ a → dslope g a z / deriv g a = g z / ((z - a) * deriv g a)) ∧
    (∀ a, g a = 0 → ∀ b, g b = 0 → dslope g a b / deriv g a = if a = b then 1 else 0) ∧
    ∀ a, g a = 0 → ∀ z, ‖dslope g a z / deriv g a‖ ≤
      (1 + 2 * C ^ 2 * max 1 R) * Real.exp (φ z - φ a) := by
  …

/-- **The dual family of a multiplier** (proof of Lemma 38): `g_λ(z) = g(z)/((z - λ) g'(λ))` is
entire, `g_λ(λ') = δ_{λλ'}` on `Z(g)`, and `|g_λ(z)| ≤ M e^{φ(z) - φ(λ)}`. -/
theorem IsMultiplierWith.exists_dualFamily {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ}
    {g : ℂ → ℂ} (hg : IsMultiplierWith φ μ C R δ g) (hφ : IsDoublingWeight φ μ) (hC : 0 < C)
    (hδ : 0 < δ) :
    ∃ (M : ℝ) (f : ℂ → ℂ → ℂ), 0 < M ∧ (∀ a, g a = 0 → Differentiable ℂ (f a)) ∧
      (∀ a, g a = 0 → ∀ b, g b = 0 → f a b = if a = b then 1 else 0) ∧
      ∀ a, g a = 0 → ∀ z, ‖f a z‖ ≤ M * Real.exp (φ z - φ a) := by
  …

/-- Norm-lemma helper: the decay weights `b_z(ζ) = 1/(1 + (|ζ - z|/ρ(z))^{m'})` are summable on a
separated set (with `(1 + x)`-weight as well), with explicit bounds on the sums. -/
private theorem normLeTsum_decay {μ : Measure ℂ} {Z : Set ℂ} {z : ℂ} {m' k : ℕ} {C₆ : ℝ}
    {x bz : ℂ → ℝ} (hx : ∀ ζ, x ζ = dist ζ z / massRadius μ z) (hρz0 : 0 < massRadius μ z)
    (hbz : ∀ ζ, bz ζ = 1 / (1 + x ζ ^ m')) (hkm' : k + 1 ≤ m') (hC₆ : 0 < C₆)
    (hwsumE : ∑' a : Z, ENNReal.ofReal ((1 + qdist μ z a) ^ (-(k : ℝ))) ≤ ENNReal.ofReal C₆) :
    (∀ ζ, 0 ≤ x ζ) ∧ (∀ ζ, 0 ≤ bz ζ) ∧ (∀ ζ, bz ζ ≤ 1) ∧ Summable (fun a : Z ↦ bz a) ∧
      Summable (fun a : Z ↦ (1 + x a) * bz a) ∧ ∑' a : Z, bz a ≤ 2 ^ m' * C₆ ∧
      ∑' a : Z, (1 + x a) * bz a ≤ 2 ^ m' * C₆ := by
  …

/-- Norm-lemma helper: a function of finite `F^∞` norm is bounded by `H e^{(1-ε)φ}`. -/
private theorem normLeTsum_bound_h {φ : ℂ → ℝ} {μ : Measure ℂ} {ε : ℝ} {h : ℂ → ℂ}
    (hh : MemFock (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • μ) ∞ h) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ ζ, ‖h ζ‖ ≤ H * Real.exp ((1 - ε) * φ ζ) := by
  …

/-- Norm-lemma helper: the series `L(ζ) = ∑_{λ ∈ Z} u(λ) f_λ(ζ)` is entire and interpolates `u`
on `Z`. -/
private theorem normLeTsum_series {φ : ℂ → ℝ} {Z : Set ℂ} {u : ℂ → ℂ} {f : ℂ → ℂ → ℂ}
    {bz : ℂ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hφc : Continuous φ) (hfd : ∀ a ∈ Z, Differentiable ℂ (f a))
    (hfδ : ∀ a ∈ Z, ∀ b ∈ Z, f a b = if a = b then 1 else 0) (hbz0 : ∀ ζ, 0 ≤ bz ζ)
    (hbsum : Summable fun a : Z ↦ bz a)
    (hT2 : ∀ a ∈ Z, ∀ ζ, ‖u a * f a ζ‖ ≤ K * Real.exp (φ ζ) * bz a) :
    Differentiable ℂ (fun ζ ↦ ∑' a : Z, u a * f a ζ) ∧
      ∀ b ∈ Z, ∑' a : Z, u a * f a b = u b := by
  …

/-- Norm-lemma helper: a point at distance `< c₀ ρ(ζ)` from `Z` is within `δ ρ(a)/2` of some
`a ∈ Z`. -/
private theorem normLeTsum_notF {μ : Measure ℂ} {Z : Set ℂ} {δ c₀ : ℝ} (hδ : 0 < δ)
    (hc₀0 : 0 < c₀) (hc₀δ : c₀ * (2 + δ) = δ) (hZne : Z.Nonempty) {ζ : ℂ}
    (hζ : ¬ c₀ * massRadius μ ζ ≤ infDist ζ Z) :
    ∃ a ∈ Z, dist ζ a < δ * massRadius μ a / 2 := by
  …

/-- Norm-lemma helper: the circles of radius `δ ρ(a)/2` around the points of `Z` lie in `F`. -/
private theorem normLeTsum_sphere {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hδ : 0 < δ) (hρ : ∀ z, 0 < massRadius μ z) {c₀ : ℝ}
    (hc₀ : c₀ = δ / (2 + δ)) (hZne : {w | g w = 0}.Nonempty) {a : ℂ} (ha : g a = 0) {w : ℂ}
    (hw : w ∈ sphere a (δ * massRadius μ a / 2)) :
    c₀ * massRadius μ w ≤ infDist w {w | g w = 0} := by
  …

/-- Norm-lemma helper: `F` contains points arbitrarily far from `z`. -/
private theorem normLeTsum_far {μ : Measure ℂ} {Z : Set ℂ} {δ : ℝ} {z : ℂ} {F : Set ℂ}
    (hδ : 0 < δ) (hρ : ∀ z, 0 < massRadius μ z)
    (hnotF : ∀ ζ ∉ F, ∃ a ∈ Z, dist ζ a < δ * massRadius μ a / 2)
    (hsph : ∀ a ∈ Z, ∀ w ∈ sphere a (δ * massRadius μ a / 2), w ∈ F) :
    ∀ D : ℝ, 0 < D → ∃ ζ ∈ F, D < dist ζ z := by
  …

/-- Norm-lemma helper (maximum principle and Liouville): an entire `Q`, bounded on `F` and
decaying like `1/|ζ - z|` there, vanishes at `z`. -/
private theorem normLeTsum_Q_zero {μ : Measure ℂ} {Z : Set ℂ} {δ MQ K₂ : ℝ} {z : ℂ}
    {F : Set ℂ} {Q : ℂ → ℂ} (hδ : 0 < δ) (hK₂ : 0 ≤ K₂) (hρ : ∀ z, 0 < massRadius μ z)
    (hQd : Differentiable ℂ Q) (hnotF : ∀ ζ ∉ F, ∃ a ∈ Z, dist ζ a < δ * massRadius μ a / 2)
    (hsph : ∀ a ∈ Z, ∀ w ∈ sphere a (δ * massRadius μ a / 2), w ∈ F)
    (hQbF : ∀ ζ ∈ F, ‖Q ζ‖ ≤ MQ)
    (hQdec : ∀ ζ ∈ F, 0 < dist ζ z → ‖Q ζ‖ ≤ K₂ * (massRadius μ z / dist ζ z)) :
    Q z = 0 := by
  …

/-- Norm-lemma helper: for `ζ` at distance `≥ c₀ ρ(ζ)` from `Z` and `a ∈ Z`: `ρ(a)/|ζ - a|` is
bounded by `1/c₀ + 1`. -/
private theorem normLeTsum_G1 {μ : Measure ℂ} {Z : Set ℂ} {c₀ : ℝ} (hρ : ∀ z, 0 < massRadius μ z)
    (hc₀0 : 0 < c₀) {ζ : ℂ} (hζ : c₀ * massRadius μ ζ ≤ infDist ζ Z) {a : ℂ} (ha : a ∈ Z) :
    0 < dist ζ a ∧ massRadius μ a / dist ζ a ≤ 1 / c₀ + 1 := by
  …

/-- Norm-lemma helper: the refined bound for `ρ(a)/|ζ - a|` with decay in `|a - z|`. -/
private theorem normLeTsum_G2 {μ : Measure ℂ} {K₁ : ℝ} {z ζ a : ℂ} (hρz0 : 0 < massRadius μ z)
    (hK₁ : 1 ≤ K₁) (hD : 0 < dist ζ z) (hG1 : massRadius μ a / dist ζ a ≤ K₁) :
    massRadius μ a / dist ζ a ≤
      2 * K₁ * (1 + dist a z / massRadius μ z) * (massRadius μ z / dist ζ z) := by
  …

/-- Norm-lemma helper: bound for the dual functions `f_a(ζ) = g(ζ)/((ζ - a) g'(a))`. -/
private theorem normLeTsum_fz {μ : Measure ℂ} {φ : ℂ → ℝ} {C : ℝ} {g : ℂ → ℂ} {f : ℂ → ℂ → ℂ}
    {ζ a : ℂ} (hinv : ‖deriv g a‖⁻¹ ≤ C * massRadius μ a * Real.exp (-φ a))
    (hform : f a ζ = g ζ / ((ζ - a) * deriv g a)) (hd : 0 < dist ζ a) :
    ‖f a ζ‖ ≤ ‖g ζ‖ * (C * massRadius μ a * Real.exp (-φ a)) / dist ζ a := by
  …

/-- Norm-lemma helper: bounds for the sums `S(ζ) = ∑_{a ∈ Z} b_z(a) ρ(a)/|ζ - a|`. -/
private theorem normLeTsum_S {μ : Measure ℂ} {Z : Set ℂ} {z ζ : ℂ} {bz x : ℂ → ℝ}
    {K₁ C₆' : ℝ} (hρ : ∀ z, 0 < massRadius μ z) (hbz0 : ∀ ζ, 0 ≤ bz ζ)
    (hbsum : Summable fun a : Z ↦ bz a) (hxbsum : Summable fun a : Z ↦ (1 + x a) * bz a)
    (hbtsum : ∑' a : Z, bz a ≤ C₆') (hxbtsum : ∑' a : Z, (1 + x a) * bz a ≤ C₆')
    (hK₁0 : 0 ≤ K₁) (hG1 : ∀ a ∈ Z, massRadius μ a / dist ζ a ≤ K₁)
    (hG2 : 0 < dist ζ z → ∀ a ∈ Z, massRadius μ a / dist ζ a ≤
      2 * K₁ * (1 + x a) * (massRadius μ z / dist ζ z)) :
    Summable (fun a : Z ↦ bz a * (massRadius μ a / dist ζ a)) ∧
      ∑' a : Z, bz a * (massRadius μ a / dist ζ a) ≤ K₁ * C₆' ∧
      (0 < dist ζ z → ∑' a : Z, bz a * (massRadius μ a / dist ζ a) ≤
        2 * K₁ * C₆' * (massRadius μ z / dist ζ z)) := by
  …

/-- Norm-lemma helper: the series `L` is bounded by `|g(ζ)|` times the sum `S(ζ)`. -/
private theorem normLeTsum_L_bound {μ : Measure ℂ} {φ : ℂ → ℝ} {Z : Set ℂ} {u : ℂ → ℂ}
    {f : ℂ → ℂ → ℂ} {bz : ℂ → ℝ} {K₀ C G : ℝ} {ζ : ℂ} (hK₀0 : 0 ≤ K₀)
    (hbz0 : ∀ ζ, 0 ≤ bz ζ) (hu : ∀ a ∈ Z, ‖u a‖ ≤ K₀ * Real.exp (φ a) * bz a)
    (hfz : ∀ a ∈ Z, ‖f a ζ‖ ≤ G * (C * massRadius μ a * Real.exp (-φ a)) / dist ζ a)
    (hsumT : Summable fun a : Z ↦ ‖u a * f a ζ‖)
    (hSsum : Summable fun a : Z ↦ bz a * (massRadius μ a / dist ζ a)) :
    ‖∑' a : Z, u a * f a ζ‖ ≤ G * (K₀ * C * ∑' a : Z, bz a * (massRadius μ a / dist ζ a)) := by
  …

/-- Norm-lemma helper: the pointwise bound for `Q = (h P - L)/g` on `F`. -/
private theorem normLeTsum_QF {C c₀ K₀ bz S E : ℝ} {Q Gv hv Pv L : ℂ} (hC : 0 < C)
    (hc₀0 : 0 < c₀) (hK₀0 : 0 ≤ K₀) (hbz0 : 0 ≤ bz) (hg0 : 0 < ‖Gv‖)
    (hFg : C⁻¹ * c₀ * E ≤ ‖Gv‖) (hΦQ : hv * Pv - L = Q * Gv)
    (hhP : ‖hv‖ * ‖Pv‖ ≤ K₀ * E * bz) (hLF : ‖L‖ ≤ ‖Gv‖ * (K₀ * C * S)) :
    ‖Q‖ ≤ K₀ * C * (bz / c₀ + S) := by
  …

/-- Norm-lemma helper: the peak function inherits the bound `C_p e^{ε(φ - φ(z))} b_z`. -/
private theorem normLeTsum_Pbound {φ : ℂ → ℝ} {ε C₁₈ Cp : ℝ} {z : ℂ} {P : ℂ → ℂ}
    {x bz : ℂ → ℝ} {m' : ℕ} (hCp : C₁₈ ≤ Cp) (hx0 : ∀ ζ, 0 ≤ x ζ)
    (hbz : ∀ ζ, bz ζ = 1 / (1 + x ζ ^ m'))
    (hPb : ∀ ζ, ‖P ζ‖ ≤ C₁₈ * Real.exp (ε * (φ ζ - φ z)) / (1 + x ζ ^ m')) (ζ : ℂ) :
    ‖P ζ‖ ≤ Cp * Real.exp (ε * (φ ζ - φ z)) * bz ζ := by
  …

/-- Norm-lemma helper: `|h(ζ)| |P(ζ)| ≤ K₀ e^{φ(ζ)} b_z(ζ)`. -/
private theorem normLeTsum_hhP {φ : ℂ → ℝ} {ε H Cp : ℝ} {z : ℂ} {h P : ℂ → ℂ} {bz : ℂ → ℝ}
    (hH0 : 0 ≤ H) (hhH : ∀ ζ, ‖h ζ‖ ≤ H * Real.exp ((1 - ε) * φ ζ))
    (hPb' : ∀ ζ, ‖P ζ‖ ≤ Cp * Real.exp (ε * (φ ζ - φ z)) * bz ζ) (ζ : ℂ) :
    ‖h ζ‖ * ‖P ζ‖ ≤ H * Cp * Real.exp (-(ε * φ z)) * Real.exp (φ ζ) * bz ζ := by
  …

/-- Norm-lemma helper: the terms of the interpolation series are dominated by `b_z(a)`. -/
private theorem normLeTsum_T2 {φ : ℂ → ℝ} {K₀ M : ℝ} {h P : ℂ → ℂ} {f : ℂ → ℂ → ℂ}
    {bz : ℂ → ℝ} {a : ℂ} (hK₀0 : 0 ≤ K₀) (hbz0 : ∀ ζ, 0 ≤ bz ζ)
    (hhP : ∀ ζ, ‖h ζ‖ * ‖P ζ‖ ≤ K₀ * Real.exp (φ ζ) * bz ζ) (ζ : ℂ)
    (hfM : ‖f a ζ‖ ≤ M * Real.exp (φ ζ - φ a)) :
    ‖h a * P a * f a ζ‖ ≤ K₀ * M * Real.exp (φ ζ) * bz a := by
  …

/-- Norm-lemma helper: `‖Q‖` is bounded on `F`. -/
private theorem normLeTsum_Qbdd {K₀ C c₀ K₁ C₆' b S q : ℝ} (hc₀0 : 0 < c₀) (hb : b ≤ 1)
    (hS : S ≤ K₁ * C₆') (hK₀C : 0 ≤ K₀ * C)
    (hq : q ≤ K₀ * C * (b / c₀ + S)) : q ≤ K₀ * C * (1 / c₀ + K₁ * C₆') := by
  …

/-- Norm-lemma helper: `‖Q‖` decays on `F`. -/
private theorem normLeTsum_Qdec {K₀ C c₀ K₁ C₆' b S q r : ℝ} (hc₀0 : 0 < c₀) (hb : b ≤ r)
    (hS : S ≤ 2 * K₁ * C₆' * r) (hK₀C : 0 ≤ K₀ * C)
    (hq : q ≤ K₀ * C * (b / c₀ + S)) : q ≤ K₀ * C * (1 / c₀ + 2 * K₁ * C₆') * r := by
  …

/-- Norm-lemma helper: lower bound `|g| ≥ C⁻¹ c₀ e^φ` on `F`, in particular `g ≠ 0` there. -/
private theorem normLeTsum_Fg {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ c₀ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hC : 0 < C) (hρ : ∀ z, 0 < massRadius μ z)
    (hc₀0 : 0 < c₀) {ζ : ℂ} (hζ : c₀ * massRadius μ ζ ≤ infDist ζ {w | g w = 0}) :
    C⁻¹ * c₀ * Real.exp (φ ζ) ≤ ‖g ζ‖ ∧ 0 < ‖g ζ‖ := by
  …

/-- Norm-lemma helper: the final estimate, from the representation `h(z) = ∑ h(λ) P(λ) f_λ(z)`. -/
private theorem normLeTsum_final {φ : ℂ → ℝ} {μ : Measure ℂ} {Z : Set ℂ} {ε Cp M H : ℝ}
    {z : ℂ} {m m' : ℕ} {h P : ℂ → ℂ} {f : ℂ → ℂ → ℂ} {x bz : ℂ → ℝ} (hCp : 0 ≤ Cp)
    (hM : 0 ≤ M) (hmm' : m ≤ m') (hx : ∀ ζ, x ζ = dist ζ z / massRadius μ z)
    (hx0 : ∀ ζ, 0 ≤ x ζ) (hbz : ∀ ζ, bz ζ = 1 / (1 + x ζ ^ m')) (hbz0 : ∀ ζ, 0 ≤ bz ζ)
    (hbsum : Summable fun a : Z ↦ bz a)
    (hhH : ∀ ζ, ‖h ζ‖ ≤ H * Real.exp ((1 - ε) * φ ζ))
    (hPb' : ∀ ζ, ‖P ζ‖ ≤ Cp * Real.exp (ε * (φ ζ - φ z)) * bz ζ)
    (hfM : ∀ a ∈ Z, ‖f a z‖ ≤ M * Real.exp (φ z - φ a))
    (hsumT : Summable fun a : Z ↦ ‖h a * P a * f a z‖)
    (hrep : h z = ∑' a : Z, h a * P a * f a z) :
    ENNReal.ofReal (‖h z‖ * Real.exp (-((1 - ε) * φ z))) ≤ ENNReal.ofReal (2 * Cp * M + 1) *
      ∑' a : Z, ENNReal.ofReal
        (‖h a‖ * Real.exp (-((1 - ε) * φ a)) / (1 + (dist (a : ℂ) z / massRadius μ z) ^ m)) := by
  …

/-- Norm-lemma helper: at a point `ζ` of `F`, the series `L` and the sum `S(ζ)` satisfy
`|L(ζ)| ≤ |g(ζ)| K₀ C S(ζ)` and `S` is bounded, resp. decays like `ρ(z)/|ζ - z|`. -/
private theorem normLeTsum_LS {φ : ℂ → ℝ} {μ : Measure ℂ} {C c₀ K₀ C₆' : ℝ} {g : ℂ → ℂ}
    {z ζ : ℂ} {h P : ℂ → ℂ} {f : ℂ → ℂ → ℂ} {x bz : ℂ → ℝ}
    (hρ : ∀ z, 0 < massRadius μ z) (hc₀0 : 0 < c₀)
    (hinv : ∀ a, g a = 0 → ‖deriv g a‖⁻¹ ≤ C * massRadius μ a * Real.exp (-φ a))
    (hform : ∀ a, g a = 0 → ∀ ζ, ζ ≠ a → f a ζ = g ζ / ((ζ - a) * deriv g a))
    (hx : ∀ ζ, x ζ = dist ζ z / massRadius μ z) (hbz0 : ∀ ζ, 0 ≤ bz ζ)
    (hbsum : Summable fun a : {w | g w = 0} ↦ bz a)
    (hxbsum : Summable fun a : {w | g w = 0} ↦ (1 + x a) * bz a)
    (hbtsum : ∑' a : {w | g w = 0}, bz a ≤ C₆')
    (hxbtsum : ∑' a : {w | g w = 0}, (1 + x a) * bz a ≤ C₆') (hK₀0 : 0 ≤ K₀)
    (hhP : ∀ ζ, ‖h ζ‖ * ‖P ζ‖ ≤ K₀ * Real.exp (φ ζ) * bz ζ)
    (hsumT : Summable fun a : {w | g w = 0} ↦ ‖h a * P a * f a ζ‖)
    (hζ : c₀ * massRadius μ ζ ≤ infDist ζ {w | g w = 0}) :
    ‖∑' a : {w | g w = 0}, h a * P a * f a ζ‖ ≤
        ‖g ζ‖ * (K₀ * C * ∑' a : {w | g w = 0}, bz a * (massRadius μ a / dist ζ a)) ∧
      ∑' a : {w | g w = 0}, bz a * (massRadius μ a / dist ζ a) ≤ (1 / c₀ + 1) * C₆' ∧
      (0 < dist ζ z → ∑' a : {w | g w = 0}, bz a * (massRadius μ a / dist ζ a) ≤
        2 * (1 / c₀ + 1) * C₆' * (massRadius μ z / dist ζ z)) := by
  …

/-- Norm-lemma helper: the entire function `Q = (h P - L)/g` vanishes at `z`
(estimates on `F`, then the maximum principle and Liouville's theorem). -/
private theorem normLeTsum_Q_vanish {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ c₀ K₀ C₆' : ℝ}
    {g : ℂ → ℂ} {z : ℂ} {m' : ℕ} {h P : ℂ → ℂ} {f : ℂ → ℂ → ℂ} {x bz : ℂ → ℝ} {Q : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hC : 0 < C) (hδ : 0 < δ)
    (hρ : ∀ z, 0 < massRadius μ z) (hc₀ : c₀ = δ / (2 + δ)) (hm'1 : 1 ≤ m')
    (hinv : ∀ a, g a = 0 → ‖deriv g a‖⁻¹ ≤ C * massRadius μ a * Real.exp (-φ a))
    (hform : ∀ a, g a = 0 → ∀ ζ, ζ ≠ a → f a ζ = g ζ / ((ζ - a) * deriv g a))
    (hx : ∀ ζ, x ζ = dist ζ z / massRadius μ z)
    (hbz : ∀ ζ, bz ζ = 1 / (1 + x ζ ^ m')) (hbz0 : ∀ ζ, 0 ≤ bz ζ) (hbz1 : ∀ ζ, bz ζ ≤ 1)
    (hbsum : Summable fun a : {w | g w = 0} ↦ bz a)
    (hxbsum : Summable fun a : {w | g w = 0} ↦ (1 + x a) * bz a)
    (hbtsum : ∑' a : {w | g w = 0}, bz a ≤ C₆')
    (hxbtsum : ∑' a : {w | g w = 0}, (1 + x a) * bz a ≤ C₆') (hC₆' : 0 ≤ C₆')
    (hK₀0 : 0 ≤ K₀)
    (hhP : ∀ ζ, ‖h ζ‖ * ‖P ζ‖ ≤ K₀ * Real.exp (φ ζ) * bz ζ)
    (hsumT : ∀ ζ, Summable fun a : {w | g w = 0} ↦ ‖h a * P a * f a ζ‖)
    (hQd : Differentiable ℂ Q)
    (hΦQ : ∀ ζ, h ζ * P ζ - ∑' a : {w | g w = 0}, h a * P a * f a ζ = Q ζ * g ζ) :
    Q z = 0 := by
  …

/-- **Pointwise domination on the zero set of a multiplier** (proof of Lemma 38, sampling part).
For `ε > 0` and `m ∈ ℕ` there is `C' > 0` such that every `h ∈ F^∞_{(1-ε)φ}` satisfies
`|h(z)| e^{-(1-ε)φ(z)} ≤ C' ∑_{λ ∈ Z(g)} |h(λ)| e^{-(1-ε)φ(λ)} / (1 + (|λ - z|/ρ(z))^m)`.
(From `h(z) = ∑_λ h(λ) P_z(λ) g(z)/((z - λ) g'(λ))`, `P_z` the peak function of Theorem 18 for
`ε`, which follows from the maximum principle and Liouville's theorem.) -/
theorem IsMultiplierWith.norm_le_tsum {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hφ : IsDoublingWeight φ μ) (hC : 0 < C) (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ h : ℂ → ℂ,
      MemFock (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • μ) ∞ h →
      ∀ z : ℂ, ENNReal.ofReal (‖h z‖ * Real.exp (-((1 - ε) * φ z))) ≤ ENNReal.ofReal C' *
        ∑' a : {w | g w = 0}, ENNReal.ofReal
          (‖h a‖ * Real.exp (-((1 - ε) * φ a)) / (1 + (dist (a : ℂ) z / massRadius μ z) ^ m)) := by
  …

/-- **Lemma 38, interpolation, for zero sets of multipliers**:
`Z(g) ∈ Int F^p_{(1+ε)φ}` for every `ε > 0` and `p ∈ [1, ∞]`. -/
theorem IsMultiplierWith.isInterpolating {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hφ : IsDoublingWeight φ μ) (hC : 0 < C) (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsInterpolating (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p {w | g w = 0} := by
  …

/-- **Lemma 38, interpolation part, in the form of the conclusion of `theorem17`** (used by M17,
Theorem 41): the zero set of an entire `g` with `ρ`-separated, `ρ`-dense zeros and
`|g| ≃ e^{φ} d(·, Z(g))/ρ` is in `Int F^p_{(1+ε)φ}` for every `ε > 0` and `p ∈ [1, ∞]`. -/
theorem lemma38_int {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    {R C : ℝ} (hg : Differentiable ℂ g) (hC : 0 < C) (hsep : IsRhoSeparated μ {w | g w = 0})
    (hdense : ∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z)
    (hbd : ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖ ∧
      ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)))
    {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsInterpolating (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p {w | g w = 0} := by
  …

/-- **Lemma 38, sampling, for zero sets of multipliers**:
`Z(g) ∈ Samp F^p_{(1-ε)φ}` for every `0 < ε < 1` and `p ∈ [1, ∞]`. -/
theorem IsMultiplierWith.isSampling {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hφ : IsDoublingWeight φ μ) (hC : 0 < C) (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsSampling (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • μ) p {w | g w = 0} := by
  …

/-- **Lemma 38** (paper, p. 901): a net `Λ` associated to `φ` is in `Int F^p_{(1+ε)φ}` and,
for `ε < 1`, in `Samp F^p_{(1-ε)φ}`, for all `ε > 0` and `1 ≤ p ≤ ∞`.  (The paper says "for all
`ε > 0`"; for `ε ≥ 1` the weight `(1-ε)φ` is not a doubling weight.) -/
theorem lemma38 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hΛ : IsNet φ μ Λ) {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsInterpolating (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p Λ ∧
      (ε < 1 → IsSampling (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • μ) p Λ) := by
  …

/-- **Nets for regular weights, packaged** (Theorem 17 + Lemma 37 + Lemma 38, sampling part):
there is a `ρ`-separated `S` with `D⁺_{Δφ}(S) = D⁻_{Δφ}(S) = 1/2π`
and `S ∈ Samp F^p_{(1-ε)φ}` for all `0 < ε < 1` and `p ∈ [1, ∞]`.  (Only the doubling-weight
part of `IsRegularWeight` is used.) -/
theorem exists_net {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K) :
    ∃ S : Set ℂ, IsRhoSeparated (densityMeasure w) S ∧
      upperDensity (densityMeasure w) S = criticalDensity ∧
      lowerDensity (densityMeasure w) S = criticalDensity ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ p : ℝ≥0∞, 1 ≤ p →
        IsSampling (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • densityMeasure w) p S := by
  …

end MMO
```

---

## 6. Implementation notes

- **File split and imports.** `Inclusions.lean` (§4.1–4.6) imports `Peak.lean` (M09: `theorem18`,
  `remark6`; through `Multiplier.lean` also `Local.lean`, M07, Bessel), `NoSampInt.lean` (M13: `corollary32`; through
  `SampInt.lean` and `WeakLimits.lean` also Lemma 27(a), the interpolation constant, `IsUniquenessSet`,
  Proposition 28(a), Lemma 29, `IsWeakLimit`) and `Regularization.lean` (M08: `exists_isRegularWeight_comparable`;
  through `Transfer.lean` the transfer lemmas `isSampling_iff_of_comparable`, `isRhoSeparated_iff_of_comparable`).
  `Nets.lean` imports `Inclusions.lean` and `Corona.lean` (M04, `lemma11_ratio`); `IsMultiplierWith` and
  `theorem17_counting` come from `Multiplier.lean`.
- **No circularity (review rv2 F5).** The chains `theorem36 → theorem36_regular → (U_p) → IsSampling.isUniquenessSet_top →
  corollary32` and `(U_p) → proposition28a, lemma29` are acyclic only if M13 does not use M14. **M13 must not use
  Theorems 35 or 36 (nor anything in `Inclusions.lean`/`Nets.lean`) in its Theorem 31, Corollaries 30 and 32,
  Proposition 28 or Lemma 29.** In particular Theorem 31 is proved directly for every `p ∈ [1, ∞]` (M13 S-21; the paper's
  "obvious modifications" for `p = ∞` would tempt a proof through Theorem 36), and Corollary 30 (⇐) through the proof
  of Lemma 29 with `ε_n = 0` (M13 S-16). The import graph enforces this: `Inclusions.lean` imports `NoSampInt.lean`, so
  M13 cannot import M14 without a cycle.
- **Weights `(1±ε)φ`.** Keep the exact syntactic forms `fun z ↦ (1 + ε) * φ z` and `ENNReal.ofReal (1 + ε) • μ`. When
  composing two scalings, rewrite with `funext` (`ring`) and `smul_smul`, `← ENNReal.ofReal_mul`.
- **`tsum` over `Λ`.** `∑' a : Λ` with `↑a`. For evaluation at `b ∈ Λ` use `tsum_eq_single ⟨b, hb⟩` and the
  `if a = b` form of (a). Summability in `ℂ` from the `ℝ≥0∞` bounds of `lemma6`: `ENNReal.tsum_coe_ne_top_iff_summable`
  plus `Summable.of_norm_bounded`.
- **Passing between `ℝ≥0∞` and `ℝ`.** `fockNorm` and `seqNorm` are in `ℝ≥0∞`; when finite, use `toReal` and
  `ENNReal.ofReal_toReal`. `ENNReal.ofReal (C⁻¹ * x) ≤ y` follows from `ENNReal.ofReal x ≤ ENNReal.ofReal C * y`,
  `0 < C`.
- **`eLpNorm` for `p < ∞`** is `(∫⁻ ‖·‖ₑ^{p.toReal} dσ)^{1/p.toReal}` (`eLpNorm_eq_lintegral_rpow_enorm_toReal`).
- **Hölder for sums.** Either `NNReal.inner_le_Lp_mul_Lq_tsum` or a direct convexity proof; the cleanest is to prove once
  `(Σ' a, A a * b a)^p ≤ (Σ' b)^(p-1) * Σ' A^p * b` in `ℝ≥0∞` as a private lemma.
- **Division lemma** (§4.1) is reused in `IsSampling.isUniquenessSet_top` (polynomial `π`) and in §4.7.3 (multiplier `g`).
- **Maximum principle** on `closedBall λ r`: `Complex.norm_le_of_forall_mem_frontier_norm_le` with `U = ball λ r`,
  `DiffContOnCl` from `Differentiable.diffContOnCl`, `frontier_ball`.
- **Lemma 37.** The limsup/liminf manipulations in `ℝ≥0∞` are as in M12's density stability; the bound
  `densityQuot μ Λ t z ≤ (1+η) crit` uses `ENNReal.div_le_of_le_mul`.

### 6.1 Implementation (2026-11, branch `impl/im-incl`): all of M14 is proved

`Inclusions.lean` and `Nets.lean` contain no `sorry`; the `sorryAx` in `#print axioms theorem35/theorem36/lemma38/…`
comes only from upstream declarations that were still `sorry` in the worktree (`theorem18`, `remark6`, `lemma27a`,
`IsInterpolating.exists_isInterpolatingWith`, `corollary32`, `IsSampling.isUniquenessSet`, `proposition28a`,
`lemma29`, `IsWeakLimit.isRegularWeight`, the M09 multiplier lemmas). `synthesis`,
`exists_differentiable_eq_mul_of_simple_zeros` and `isSampling_of_forall_le_tsum` are axiom-clean.

**Auxiliary file** `MarcoMassanedaOrtega/Inclusions/Estimates.lean` (namespace `MMO.Incl`, imported by
`Inclusions.lean`): (E') `inv_one_add_pow_le`, (E'') `inv_one_add_pow_le_of_le`, change of radius function in the
decay `inv_one_add_div_pow_le` (§3 (iii)), `inv_one_add_pow_le_inv` (`1/(1+x^m) ≤ 1/x`, `m ≥ 1`), Hölder for weighted
sums in `ℝ≥0∞` `tsum_mul_rpow_le` (finite Hölder `ENNReal.inner_le_Lp_mul_Lq` + `ENNReal.tsum_eq_iSup_sum`), its
integrated form `lintegral_tsum_rpow_le` (the common core of `synthesis` and `isSampling_of_forall_le_tsum`),
`differentiable_tsum` (local summable majorant ⇒ entire), `summable_of_tsum_ofReal_ne_top`,
`fockNorm_eq_lintegral_sigma` (continuous data, `p < ∞`), `seqNorm_congr`, `seqNorm_indicator`.
**Private helpers:** `exists_dualFamily_of_isInterpolating` (Step 0 of §4.4), `exists_eq_prod_mul`,
`exists_isSampling_one_add` (the `lemma29 ∘ (U_p)` line of §4.6) in `Inclusions.lean`; `dual_props` (the explicit dual
functions `dslope g a / g'(a)` and all their properties) in `Nets.lean`.

**Deviations from §4 (all simplifications; no statement changed, no hypothesis unused):**
1. The pointwise bound `|f(z)| e^{-φ(z)} ≤ C ‖f‖_{F^p_φ}` is M07's (proved) `norm_le_fockNorm`, not the first part of
   `remark6`; `remark6` (second part) is used only in the finite case of `IsSampling.isUniquenessSet_top`.
2. `synthesis`, holomorphy (§4.2 step 3): no finiteness argument. On `D(z₀, ρ(z₀)/4)` the Lipschitz property of `ρ`
   gives `1 + |z₀-a|/ρ(a) ≤ 2(1 + |z-a|/ρ(a))` for **every** `a`, so `b_a(z) ≤ 2^m b_a(z₀)` is a summable majorant.
3. `IsSampling.isUniquenessSet_top`, `p < ∞`: the zeros `λ_1,…,λ_m` (`m = ⌈m₅⌉₊`, chosen with
   `Set.Infinite.exists_subset_card_eq`) are divided out one at a time with `dslope` (`exists_eq_prod_mul`, induction on
   the `Finset`), so no derivative of `∏(z-λ_j)` is computed. `Q ∈ F^p_φ` from the single pointwise bound
   `|Q(z)| e^{-φ(z)} ≤ K (1 + |z|/ρ(0))^{-m}` (compactness on `|z| ≤ R₀ = 1 + 2Σ|λ_j|`, `|z-λ_j| ≥ |z|/2` outside) and
   the first conjunct of `lemma5b_sigma` at `0`.
4. Lemma 34(e) uses `lemma5b_sigma` for the scaled measure `ν = (1+ε)μ` itself (same doubling constant), with the decay
   converted from `ρ_μ(a)` to `ρ_ν(a)` and `|z-a| ≥ Rρ_μ(a) ⇒ |z-a|/ρ_ν(a) ≥ R/A`; no comparison `σ_ν ≤ A²σ_μ` is
   needed. Exponents: `k = ⌈m₅⌉₊`, `m' = max(m, m₀, k+1)`, `R = A K₁^q C₅/η`.
5. Lemma 37: `η → 0` by `ge_of_tendsto` for `η ↦ ofReal(1+η)·x` along `𝓝[>] 0` (both directions; the lower one in
   the form `crit ≤ (1+η) D⁻`).
6. `IsMultiplierWith.norm_le_tsum` (§4.7.3 step 8): no dominated convergence. On `F = {infDist(ζ, Λ) ≥ c₀ρ(ζ)}` one
   has `ρ(λ)/|ζ-λ| ≤ 2(1/c₀+1)(1 + |λ-z|/ρ(z)) ρ(z)/|ζ-z|` (cases `|λ-z| ≤ |ζ-z|/2` or not), whence, with Lemma 6 at
   exponent `k = ⌈m₆⌉₊ ≤ m'-1`, `|Q(ζ)| ≤ K₂ ρ(z)/|ζ-z|` on `F`. Points of `F` arbitrarily far from `z`: if
   `ζ₁ = z + D + 1 ∉ F`, the point `λ + δρ(λ)/2` of the circle around the nearest `λ` lies in `F` and has real part
   `> Re z + D`. Since `Q` is constant (maximum principle on the discs `D(λ, δρ(λ)/2)` + Liouville), `Q ≡ 0`. The
   division `Q = Φ/g` uses the general `exists_differentiable_eq_mul_of_simple_zeros` (simple zeros from
   `norm_deriv_bounds`).
7. `theorem36_regular`: `ε = √(1+ε₀) - 1`; `theorem36` transfers with `isSampling_iff_of_comparable` using
   `Measurable φ` (continuity) and `Measurable ψ` (`hreg.doublingWeight`), as in the approved statement (NOTEBOOK I-01).
8. Declaration order: `theorem36c` now precedes `theorem36a` (it is used there).

**[NOTEBOOK] candidates from the implementation:** none beyond §1.1 (items 1–15 were all confirmed by the formal proofs;
items 6, 8, 10, 13, 14 are exactly the routes formalized).

---

## 7. Interface: needed from other modules

Resolved: every name below exists in the scaffold with the statement used here. The only upstream objects in M14
*statements* are `IsMultiplierWith` (M09, in `Nets.lean`) and `IsUniquenessSet` (M13, in
`IsSampling.isUniquenessSet_top`); everything else is used in proofs only.
- **M02** (`Doubling/Basic.lean`): uses `IsDoublingWeight.exists_isDoublingMeasure` (§4.2, §4.6, §4.7.1),
  `IsDoublingWeight.isDoublingMeasure hφ hd` (§4.6 step 3), `IsDoublingWeight.const_mul hφ hc` (§3, §4.3, §4.6,
  §4.7.3), `isDoublingWith_smul`, `IsDoublingMeasure.smul` (§3), `massRadius_smul_comparison Cd c hc` (§3 (i)–(iii),
  §4.6 step 3), `IsDoublingMeasure.{massRadius_pos, continuous_massRadius}` (§4.2 step 3),
  `IsDoublingMeasure.lipschitzWith_massRadius` (§4.7.2, §4.7.3 step 6), `IsDoublingMeasure.measure_ball_pos` (§4.7.1).
- **M03** (`Integrals.lean`): uses `isRhoSeparated_iff` (§4.2, §4.7.4), `IsRhoSeparatedWith`, `lemma6 Cd δ hδ` (both
  conjuncts, §3; §4.2, §4.5, §4.7.3), `lemma5b_sigma Cd` (both conjuncts, §3; §4.2, §4.4 (e), §4.5),
  `IsDoublingMeasure.sigmaMeasure_ball_lt_top` (§4.5).
- **M04** (`Corona.lean`): uses `lemma11_ratio Cd η hη` (§4.7.1).
- **M07** (`Local.lean`): uses `bessel_inequality hφ hp hsep` (`∃ B : ℝ≥0`, §3; in §4.4 (d), §4.5).
- **M08** (`Regularization.lean`, `Transfer.lean`): uses `exists_isRegularWeight_comparable hφ`,
  `isSampling_iff_of_comparable hC hφ hρ p Λ` (both directions), `isRhoSeparated_iff_of_comparable hρ hC Λ` (§4.6).
- **M09** (`Multiplier.lean`, `Peak.lean`): uses `IsMultiplierWith` (statements of `Nets.lean`; fields `differentiable`,
  `separated`, `dense`, `le_norm`, `norm_le`), `IsMultiplierWith.isRhoSeparated hg hδ` (§4.7.2, §4.7.4),
  `IsMultiplierWith.norm_deriv_bounds hg hφ hδ ha` (§4.7.2), `exists_isMultiplierWith_iff` (§2.7),
  `theorem17_counting hφ` (§4.7.1), `theorem18 φ μ hφ ε hε m` (`∃ C : ℝ` without sign, handled by `max(C₁₈, 1)`; §4.3,
  §4.6, §4.7.3), `remark6 φ μ hφ p hp` (both parts; §3, §4.4, §4.5).
- **M12** (`WeakLimits.lean`): uses `IsWeakLimit φ w Λ φ* w* Λ*`, `IsWeakLimit.isRegularWeight hφ hL` (§4.6).
- **M13** (`SampInt.lean`, `NoSampInt.lean`): uses `IsUniquenessSet` (statement), `lemma27a hφ hp hΛ`,
  `IsInterpolating.exists_isInterpolatingWith hφ hp hΛ` (`M : ℝ≥0`, §4.4), `IsSampling.isUniquenessSet hφ h`,
  `corollary32 hφ hp hS hF` (§4.5), `proposition28a hφ hp hsep hS hL`, `lemma29 hφ h` (§4.6).
- **Mathlib**: the names listed in the header.
