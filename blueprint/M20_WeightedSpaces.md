# M20 — Generalised weighted spaces (§2.3): Lemma 16 and `weightedSpace` (P3)

**Lean file:** `MarcoMassanedaOrtega/WeightedSpaces.lean`.

**Paper:** introduction, p. 863 (the spaces `{f : ∫ |f|^p e^{−pφ} ρ^α < ∞}`); §2.3, pp. 879–880
(the spaces `F^p_{φ,α}`, Lemma 16 and its proof, the claim after Lemma 16).

**Statements covered.** `lemma16`, `lemma16_weight` (the claim after Lemma 16, corrected),
`weightedSpace` (main statement, exact copy of `comparator/statements.lean`), `weightedSpace_fockNorm`
(the weighted space is `F^p_ψ` with equivalent norms).

**Depends on** (resolved; every name checked against the scaffold statement).
- **M02** (`Doubling/Basic.lean`): uses `IsDoublingWeight.isDoublingMeasure` (§3.2, §3.3),
  `IsDoublingMeasure.{smul, measure_ball_massRadius}` (§3.1), `IsDoublingMeasure.massRadius_pos`
  (§3.3), `measure_rhoBall_bounds` (§3.1), `continuous_massRadius_any` (§3.4, measurability of the
  densities).
- **M08** (`Regularization.lean`, `Transfer.lean`): uses `theorem14_regular` (§3.3: the regularised
  weight `φ̃ = φ + V`, `Δφ̃ = w̃ dm`, regular, comparable to `φ`), `smoothedDens`,
  `contDiff_smoothedDens`, `smoothedDens_bounds`, `smoothedDens_deriv_bounds` (§3.1),
  `IsComparableWeight` (its fields, §3.3), `isDoublingWith_of_comparable_measure`,
  `massRadius_comparison_of_comparable_measure` (§3.3).
- **Bridge** (`Bridge.lean`): uses `isSubharmonicWeight_iff_oc` (§3.2, to apply
  `OC.IsSubharmonicWeight.integrable_mul`).
- **OC** (vendored): uses `OC.integral_mul_laplacian_of_contDiffOn` (`∫ U Δχ = ∫ ΔU χ` for `U ∈ C²`),
  `OC.IsSubharmonicWeight.integrable_mul`, `OC.continuous_laplacian`, `OC.hasCompactSupport_laplacian`
  (§3.2).
- **Mathlib:** `ContDiff.rpow` (with constant exponent), `ContDiff.log`, `Real.log_rpow`,
  `Real.rpow_def_of_pos`, `Real.rpow_add`, `Real.rpow_le_rpow`, `Real.rpow_neg`, `Real.exp_le_exp`,
  `InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane`, `withDensity_mono`, `withDensity_smul'`,
  `integral_withDensity_eq_integral_toReal_smul`, `eLpNorm_eq_lintegral_rpow_enorm_toReal`,
  `lintegral_withDensity_eq_lintegral_mul_non_measurable` (the integrand `f` is arbitrary),
  `lintegral_mono`, `ENNReal.rpow_le_rpow`, `ENNReal.mul_rpow_of_nonneg`, `Measurable.pow_const`
  (real exponents through the instance `Real.hasMeasurablePow`), `Measurable.ennreal_ofReal`.

**Used by.** Nothing downstream (P3 is a corollary). `lemma16`/`lemma16_weight` could be used by
M14/M16/M18 if they need `(1 ± ε)φ`-type perturbations with `ρ`-weights.

---

## 1. The paper

**Introduction** (p. 863). "This is the case of the weighted spaces of holomorphic functions
`{f ∈ H(ℂ) : ∫ |f|^p e^{−pφ} ρ^α < ∞}`, with `φ` a subharmonic function with doubling Laplacian and
`α ∈ ℝ`. For any such space there exists a subharmonic function `ψ` with doubling Laplacian such that
`C⁻¹ e^{−pφ} ρ^α ≤ e^{−pψ} ≤ C e^{−pφ} ρ^α` and `C⁻¹ ρ_ψ ≤ ρ_φ ≤ C ρ_ψ` for some `C > 1`, see
subsection 2.3. Therefore the weighted space coincides with `F^p_ψ`. Among these two particular
families of spaces seem of special interest. The first one is the usual weighted `L^p`-spaces of
entire functions, obtained with `α = 0`. The second case arises when `α = −2`; the standard `F^p_φ`
spaces coincide with `{f ∈ H(ℂ) : ∫ |f|^p e^{−pφ} Δφ < ∞}`."

**§2.3** (p. 879). `F^p_{φ,α} = {f ∈ H(ℂ) : ‖f‖^p_{p,α} = ∫ |f|^p e^{−pφ} ρ^{αp−2} < ∞}`.

**Lemma 16.** "Let `φ` be a subharmonic function with a doubling Laplacian. For any `ε > 0`, there
exists a function `ρ'` such that `ρ_φ ≃ ρ'` and `|Δ log ρ'| ≤ ε/ρ_φ²`."

"From this it follows that `F^p_{φ,α}` can be written as `F^p_ψ` for a suitable subharmonic `ψ` with
doubling Laplacian. If we have a `φ` already regularised by the above process, then
`ψ = φ − α log ρ'` will satisfy `(1 − αε)Δφ ≤ Δψ ≤ (1 + αε)Δφ`. Therefore `Δψ` is a doubling measure.
Furthermore, `e^{−ψ} = e^{−φ}ρ'^α ≃ e^{−φ}ρ^α` and `ρ_ψ ≃ ρ_φ`, hence `F^p_ψ` and `F^p_{φ,α}` are the
same space."

**Proof of Lemma 16** (pp. 879–880). `ρ_r := ρ_{φ/r}`; by (4) there is `0 < ε < m` with
(9) `r^ε ρ_φ ≲ ρ_r ≲ r^m ρ_φ`. Take `Λ` with `{D(λ, ρ_r(λ)/2)}` covering `ℂ` and
`{D(λ, ρ_r(λ)/10)}` pairwise disjoint; `χ` smooth, supported in `D(0,1)`, `= 1` on `D(0,1/2)`,
`|∇χ| ≤ 2`, `|∇²χ| ≤ 4`; `χ_λ(z) = χ(|z−λ|/ρ_r(λ))`, `ρ'_r = ∑_λ ρ_r(λ) χ_λ`. Then, with `C` depending
on the doubling constant but not on `r`: `C⁻¹ρ_r ≤ ρ'_r ≤ Cρ_r`, `|∇ρ'_r| ≤ C`, `|∇²ρ'_r| ≤ C/ρ_r`,
and `|Δ log ρ'_r| ≤ |∇ρ_r|²/ρ_r² + |∇²ρ_r|/ρ ≤ C/ρ_r²`; by (9), picking `r` large gives the lemma.

### 1.1 Problems [NOTEBOOK]

- **[NOTEBOOK E] normalisation in the introduction** (p. 863). The norm of `F^p_ψ` is
  `∫ |f|^p e^{−pψ} ρ_ψ^{−2}`, so `{∫ |f|^p e^{−pφ} ρ^α < ∞} = F^p_ψ` (with equivalent norms) requires
  `e^{−pψ} ρ_ψ^{−2} ≃ e^{−pφ} ρ^α`, not the printed `e^{−pψ} ≃ e^{−pφ}ρ^α` (which gives the space with
  weight `ρ^{α−2}`). Equivalently, the printed display is right with `α + 2` in place of `α`. §2.3 is
  internally consistent: its space has the weight `ρ^{αp−2}` and `e^{−ψ} ≃ e^{−φ}ρ^α` gives
  `e^{−pψ}ρ_ψ^{−2} ≃ e^{−pφ}ρ^{αp−2}`. The intro's `α` corresponds to §2.3's `(α + 2)/p`. The Lean
  statement `weightedSpace` is the corrected form (with the intro's normalisation).
- **[NOTEBOOK G] the case `α = −2`** (p. 863). `α = −2` gives `F^p_φ` by definition; the further
  identification with `{∫ |f|^p e^{−pφ} Δφ < ∞}` needs `Δφ ≃ ρ⁻² dm`, which holds for regular weights
  (e.g. after Theorem 14, but then for `Δφ̃`, not `Δφ`). For a general (possibly singular) doubling
  `Δφ`, `∫ |f|^p e^{−pφ} dΔφ ≲ ‖f‖^p_{F^p_φ}` follows from subharmonicity (Lemma 19(a)), but the
  converse inequality is not proved in the paper. Not formalised.
- **[NOTEBOOK T] the claim after Lemma 16** (p. 879, SOURCE_DIFFERENCES B33).
  "`(1 − αε)Δφ ≤ Δψ ≤ (1 + αε)Δφ`" is impossible for `α < 0` and needs a constant: for a regularised
  `φ` only `Δφ ≥ K⁻¹ρ⁻²` holds, so `|α Δ log ρ'| ≤ |α| ε ρ⁻² ≤ K|α|ε Δφ` and
  `(1 − K|α|ε)Δφ ≤ Δψ ≤ (1 + K|α|ε)Δφ`. Lean: `lemma16_weight` (with `ε` absorbing `K|β|`).
- **[NOTEBOOK G] implicit regularity.** `Δ log ρ'` must be a function: `ρ'` must be `C²` (true for the
  locally finite sum `∑ ρ_r(λ)χ_λ`), and `Δψ = Δφ − αΔ log ρ'` as distributions (integration by parts
  against the `C²` function `log ρ'`). For "`Δψ` is a doubling measure" one needs `Δψ ≥ 0`, i.e.
  `ε < 1/(K|α|)`, and then `Δψ ≃ Δφ`; and `ρ_ψ ≃ ρ_φ` follows because comparable doubling measures
  have comparable mass radii (`massRadius_comparison_of_comparable_measure`).
- **[NOTEBOOK T] estimate (9)** (p. 879). The exponents are `γ` and `1/γ` from (4): `ρ_r(z)` is the
  radius with `μ(D(z, ρ_r(z))) = r`, and (4) gives `(r/A)^γ ρ_φ ≤ ρ_r ≤ (Ar)^{1/γ} ρ_φ` for `r ≥ A`.
  The letter `ε` in (9) clashes with the `ε` of Lemma 16.
- **[NOTEBOOK T] the cut-off** (p. 880). A `χ` with `χ = 1` on `D(0, 1/2)` and support in `D(0,1)`
  cannot have `|∇χ| ≤ 2` (the radial derivative must exceed `2` somewhere on `[1/2, 1)`) nor
  `|∇²χ| ≤ 4` (it must reach `16`); any fixed bounds `M₁, M₂` work. `χ_λ(z) = χ(|z − λ|/ρ_r(λ))`
  applies `χ` to a real number: take `χ` radial.
- **[NOTEBOOK G] `|∇ρ'_r| ≤ C` with `C` independent of `r`** (p. 880). This is **correct**: the
  sums run over `λ` with `z ∈ D(λ, ρ_r(λ))` (printed `D(λ)`); there `ρ_r(λ) ≃ ρ_r(z)` (Corollary 3 for
  `μ/r`) and the number of such `λ` is bounded by a constant depending only on the doubling constant
  of `μ/r` (disjointness of the discs `D(λ, ρ_r(λ)/10)` and doubling), and `μ/r` has the same
  doubling constant as `μ`. Then `|∇ρ'_r| ≤ ∑ ρ_r(λ) M₁/ρ_r(λ) ≤ C` and
  `|∇²ρ'_r| ≤ ∑ ρ_r(λ) M₂/ρ_r(λ)² ≤ C/ρ_r(z)`.
- **[NOTEBOOK T] the final estimate** (p. 880, B34). `|Δ log ρ'_r| ≤ |∇ρ'_r|²/ρ'^2_r + |∇²ρ'_r|/ρ'_r`
  (primes missing, wrong denominator); with the bounds above it is `≤ C/ρ_r²`.
- **[NOTEBOOK S] proof of Lemma 16 via the smoothing of M08.** Instead of a covering and a partition of
  unity, take `ρ' = w_r^{−1/2}` where `w_r` is the smoothed density of `μ/r` (M08): `w_r ≃ ρ_r⁻²`,
  `|∇w_r| ≲ ρ_r⁻³`, `|∇²w_r| ≲ ρ_r⁻⁴` with constants depending only on the doubling constant, which
  gives `|Δ log ρ'| = ½|Δ log w_r| ≲ ρ_r⁻²` directly.

## 2. Design decisions

1. **Normalisation.** `weightedSpace` uses the introduction's normalisation (weight `ρ^α`, any
   `α ∈ ℝ`) and the correct comparison `e^{−pψ} ρ_ν⁻² ≃ e^{−pφ} ρ_μ^α`; §2.3's `F^p_{φ,α}` is the case
   `α ↦ αp − 2`. `weightedSpace_fockNorm` states the equality of spaces as an equivalence of norms
   (`eLpNorm` of `f e^{−φ}` against `ρ_μ^α dm`).
2. **Construction.** `ψ = φ̃ − β log ρ'` with `β = (α + 2)/p`, `φ̃` from `theorem14_regular` and `ρ'`
   from `lemma16` applied to `Δφ̃ = w̃ dm` (doubling constant `Cd'`), with
   `ε = 1/(2(1 + |β|)K')`, so that `Δψ = w'` with `w̃/2 ≤ w' ≤ 3w̃/2`.
3. `lemma16` returns a `C^∞` `ρ'` (needed to state `|Δ log ρ'|` with Mathlib's `Laplacian.laplacian`);
   constants uniform in `μ` (depending on `Cd`, `ε`).
4. `lemma16_weight` is stated for regular weights and any `β ∈ ℝ`, `ε > 0`, with the density `w'` of
   `Δ(φ − β log ρ')` explicitly sandwiched: `(1 − ε)w ≤ w' ≤ (1 + ε)w`.

## 3. Detailed proofs

### 3.1 `lemma16`
Let `K, C_D` be the constants of `smoothedDens_bounds Cd`, `smoothedDens_deriv_bounds Cd`, and `(γ, A₄)`
those of `measure_rhoBall_bounds Cd` (`0 < γ ≤ 1`). Put `C₁ = C_D K + C_D² K²` and
`r = max(2A₄, A₄ (C₁/ε)^{1/(2γ)})`.

Given `μ` with `IsDoublingMeasure μ Cd`, put `μ_r = ofReal(r⁻¹) • μ` (doubling with constant `Cd`,
`IsDoublingMeasure.smul`), `ρ_r = massRadius μ_r`, `w_r = smoothedDens μ_r` and `ρ' = w_r^{−1/2}`.
1. `w_r ∈ C^∞` and `w_r > 0` (`contDiff_smoothedDens`, `smoothedDens_bounds`), so `ρ' ∈ C^∞`
   (`ContDiff.rpow` with constant exponent) and `ρ' > 0`.
2. `K^{−1/2}ρ_r ≤ ρ' ≤ K^{1/2}ρ_r` (from `K⁻¹ρ_r⁻² ≤ w_r ≤ Kρ_r⁻²`).
3. **Laplacian.** `log ρ' = −½ log w_r` (`Real.log_rpow`). For `g = log ∘ w_r`:
   `Dg = Dw_r/w_r` and `D²g(v,v) = D²w_r(v,v)/w_r − (Dw_r(v))²/w_r²`. Since
   `Δg = D²g(1,1) + D²g(I,I)` (`InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane`),
   `|Δg| ≤ 2(‖D²w_r‖/w_r + ‖Dw_r‖²/w_r²) ≤ 2(C_Dρ_r⁻⁴ · Kρ_r² + C_D²ρ_r⁻⁶ · K²ρ_r⁴) = 2C₁ρ_r⁻²`.
   Hence `|Δ log ρ'| ≤ C₁ ρ_r⁻²`.
4. **Comparison of `ρ_r` with `ρ`.** `μ_r(D(z, ρ_r(z))) = 1` (`IsDoublingMeasure.measure_ball_massRadius`)
   gives `μ(D(z, ρ_r(z))) = r`. Let
   `t = ρ_r(z)/ρ(z)`, so `μ(D^t(z)) = r ≥ 2A₄`. If `t ≤ 1`, `μ(D^t(z)) ≤ A₄ max(t^γ, t^{1/γ}) ≤ A₄ < r`;
   so `t > 1`, and `r ≤ A₄ t^{1/γ}`, `r ≥ A₄⁻¹ t^γ`. Hence `(r/A₄)^γ ρ ≤ ρ_r ≤ (A₄ r)^{1/γ} ρ`.
5. By 3, 4 and the choice of `r`: `|Δ log ρ'| ≤ C₁ (r/A₄)^{−2γ} ρ⁻² ≤ ε ρ⁻²`.
6. By 2, 4: `ρ' ≤ K^{1/2}(A₄r)^{1/γ} ρ` and `ρ ≤ K^{1/2}(r/A₄)^{−γ} ρ'`;
   `C = max(1, K^{1/2}(A₄r)^{1/γ}, K^{1/2}(r/A₄)^{−γ})` depends only on `Cd, ε`.

### 3.2 `lemma16_weight`
Put `K₁ = max(K, 1)`, `ε₁ = min(ε, 1/2)` and `ε' = ε₁/((1 + |β|)K₁) > 0` (the constant `C` must be
chosen before `φ`; for a regular weight `K ≥ 1`, so `K₁ = K`), and take `C` from `lemma16 Cd ε'`
(depending on `Cd, K, β, ε`). Let `(φ, w)` be regular with constants `Cd, K`, `ν₀ = densityMeasure w`,
`ρ_w = massRadius ν₀`; `IsDoublingMeasure ν₀ Cd` (`IsDoublingWeight.isDoublingMeasure h.doublingWeight
h.doublingWith`). `lemma16` applied to `ν₀` gives `ρ' ∈ C^∞`, `ρ' > 0`, `ρ' ≃ ρ_w` with constant `C`,
and `|Δ log ρ'| ≤ ε'ρ_w⁻²`. Put `w' = w − β Δ(log ρ')`.
1. `|βΔ log ρ'| ≤ |β|ε'ρ_w⁻² ≤ |β|ε' K w ≤ ε₁ w` (regular: `w ≥ K⁻¹ρ_w⁻²`; `K ≤ K₁`). Hence
   `(1 − ε)w ≤ (1 − ε₁)w ≤ w' ≤ (1 + ε₁)w ≤ (1 + ε)w`, and `w' ≥ w/2 > 0`.
2. `IsSubharmonicWeight univ (φ − β log ρ') (densityMeasure w')`: continuity (`φ` continuous,
   `log ρ'` smooth); `densityMeasure w'` finite on compacts (`w'` continuous: `OC.continuous_laplacian`);
   carried trivially; for a test function `χ`:
   `∫ (φ − β log ρ')Δχ = ∫ χ dν₀ − β ∫ Δ(log ρ') χ` (`h.doublingWeight.weight.laplacian_eq` and
   `OC.integral_mul_laplacian_of_contDiffOn` with `Ω = univ`, `U = log ρ' ∈ C²`; integrability of
   `φΔχ` by `OC.IsSubharmonicWeight.integrable_mul` (through `isSubharmonicWeight_iff_oc`; `Δχ` is
   continuous with compact support, `OC.continuous_laplacian`, `OC.hasCompactSupport_laplacian`), and
   of `log ρ' · Δχ` because it is continuous with compact support)
   `= ∫ χ (w − βΔ log ρ') dm = ∫ χ d(densityMeasure w')`
   (`w, w' ≥ 0`; `integral_withDensity_eq_integral_toReal_smul`).

### 3.3 `weightedSpace`
Fix `φ, μ, α`, `p ≥ 1`; `β = (α + 2)/p` (`p ≠ 0`).
1. *Regularise.* Obtain `Cd` and `hd : IsDoublingWith μ Cd` (`hφ.doubling`) and apply
   `theorem14_regular Cd`: `φ̃ = φ + V`, `w̃ = smoothedDens μ`, `ν̃ = densityMeasure w̃`, with
   `IsRegularWeight φ̃ w̃ Cd' K'` and `IsComparableWeight φ μ φ̃ ν̃ C₁`
   (`|φ − φ̃| ≤ C₁`, `ρ_ν̃ ≤ C₁ρ_μ`, `ρ_μ ≤ C₁ρ_ν̃`).
2. *Perturb.* `lemma16_weight Cd' K' β (1/2)` gives `ρ'` with `ρ' ≤ C₂ρ_ν̃`, `ρ_ν̃ ≤ C₂ρ'`, and `w'` with
   `IsSubharmonicWeight univ ψ ν` for `ψ = φ̃ − β log ρ'`, `ν = densityMeasure w'`, and
   `w̃/2 ≤ w' ≤ 3w̃/2`.
3. *`ν` is doubling.* `ofReal(1/2) • ν̃ ≤ ν ≤ ofReal(3/2) • ν̃` (`withDensity_mono`, `withDensity_smul'`),
   so `IsDoublingWith ν (Cd' · 3)` (`isDoublingWith_of_comparable_measure`); `ν ≠ 0` (`w' > 0`).
   Hence `IsDoublingWeight ψ ν`.
4. *Radii.* `ν̃` is doubling, `IsDoublingMeasure ν̃ Cd'` (`IsDoublingWeight.isDoublingMeasure` with
   the fields `doublingWeight`, `doublingWith` of the regular class), so
   `massRadius_comparison_of_comparable_measure Cd' (1/2) (3/2)` gives `C₃` with
   `ρ_ν ≤ C₃ρ_ν̃`, `ρ_ν̃ ≤ C₃ρ_ν`; so `ρ_ν ≤ C₃C₁ρ_μ`, `ρ_μ ≤ C₁C₃ρ_ν`, i.e.
   `(C₁C₃)⁻¹ρ_μ ≤ ρ_ν ≤ C₁C₃ρ_μ`. Also `ρ' ≤ C₂C₁ρ_μ`, `ρ_μ ≤ C₁C₂ρ'`.
5. *Pointwise.* `e^{−pψ} = e^{−pφ̃} e^{pβ log ρ'} = e^{−pφ̃} ρ'^{α+2}` (`pβ = α + 2`,
   `Real.rpow_def_of_pos`). With `|φ̃ − φ| ≤ C₁` and `p > 0`: `e^{−pC₁}e^{−pφ} ≤ e^{−pφ̃} ≤ e^{pC₁}e^{−pφ}`.
   With `L = C₁C₂ ≥ 1`: `L^{−|α+2|}ρ_μ^{α+2} ≤ ρ'^{α+2} ≤ L^{|α+2|}ρ_μ^{α+2}` (monotonicity of
   `t ↦ t^{α+2}`, increasing or decreasing according to the sign of `α + 2`: `Real.rpow_le_rpow`,
   and `Real.rpow_neg` for negative exponents). With `L' = C₁C₃`:
   `L'^{−2}ρ_μ^{−2} ≤ ρ_ν^{−2} ≤ L'^2 ρ_μ^{−2}`. Multiply, and use `ρ_μ^{α+2}ρ_μ^{−2} = ρ_μ^α`
   (`Real.rpow_add`, `ρ_μ > 0` by `IsDoublingMeasure.massRadius_pos` for `hφ.isDoublingMeasure hd`;
   `(ρ²)⁻¹ = ρ^{(−2 : ℝ)}`):
   `C⁻¹ e^{−pφ}ρ_μ^α ≤ e^{−pψ}(ρ_ν²)⁻¹ ≤ C e^{−pφ}ρ_μ^α` with
   `C = max(C₁C₃, e^{pC₁} L^{|α+2|} L'^2) ≥ 1`, which also gives the radius comparison of the statement.

### 3.4 `weightedSpace_fockNorm`
Take `ψ, ν, C` from `weightedSpace` and `C' = max(C, 1)`. Let `f : ℂ → ℂ` be **arbitrary** (not
necessarily measurable: the statement quantifies over all `f`). With `p' = ofReal p` (`p' ≠ 0, ∞`
since `p ≥ 1`, `p'.toReal = p`), `fockNorm ψ ν p' f = eLpNorm (f e^{−ψ}) p' σ_ν` (`p' ≠ ∞`), and:
1. *Unfolding.* `eLpNorm g p' m = (∫⁻ ‖g‖ₑ^p dm)^{1/p}` (`eLpNorm_eq_lintegral_rpow_enorm_toReal`,
   valid for every `g`, measurable or not).
2. *Densities.* `σ_ν = volume.withDensity d_ν`, `d_ν(z) = ofReal((ρ_ν(z)²)⁻¹)`, and the target measure
   is `volume.withDensity d_α`, `d_α(z) = ofReal(ρ_μ(z)^α)`. Both densities are measurable
   (`(continuous_massRadius_any μ).measurable`, then `Measurable.pow_const` for the natural power `2`
   and the real power `α` (instance `Real.hasMeasurablePow`), `Measurable.inv`, `Measurable.ennreal_ofReal`)
   and finite everywhere (`ENNReal.ofReal_lt_top`). Hence, for every `G : ℂ → ℝ≥0∞`,
   `∫⁻ G d(volume.withDensity d) = ∫⁻ d · G dm` by
   `lintegral_withDensity_eq_lintegral_mul_non_measurable volume hd (ae_of_all _ hfin) G`, which needs
   no measurability of `G` (`lintegral_withDensity_eq_lintegral_mul` would need `G` measurable).
3. *Pointwise.* `‖f e^{−ψ}‖ₑ^p d_ν = ofReal(‖f‖^p e^{−pψ}(ρ_ν²)⁻¹)` and
   `‖f e^{−φ}‖ₑ^p d_α = ofReal(‖f‖^p e^{−pφ}ρ_μ^α)` (`ENNReal.ofReal_rpow_of_nonneg`,
   `ENNReal.ofReal_mul`, `Real.mul_rpow`, `Real.exp` of a product); by `weightedSpace`,
   `‖f‖^p e^{−pψ}(ρ_ν²)⁻¹ ≤ C ‖f‖^p e^{−pφ}ρ_μ^α` and conversely.
4. *Integrate and take `1/p` powers.* `lintegral_mono` (no measurability needed),
   `lintegral_const_mul'` (`ofReal C ≠ ∞`; no measurability), `ENNReal.rpow_le_rpow` (`1/p ≥ 0`),
   `ENNReal.mul_rpow_of_nonneg`: the constant is `C^{1/p} ≤ C'` (`C' ≥ 1`, `1/p ≤ 1`).

**Truth of `weightedSpace`.** The statement in `comparator/statements.lean` is true as written: the
construction above proves it for every `α ∈ ℝ` and every real `p ≥ 1` (the hypothesis `p ≥ 1` is
used through `p > 0`; `p ≠ 0` is needed to define `β`, and for `p = 0` the statement would be false
in general, since it would force `ρ_ν⁻² ≃ ρ_μ^α`).

## 4. Interface: needed from other modules
Resolved; signatures as in the scaffold files.
- **M02** (`Doubling/Basic.lean`): uses `IsDoublingWeight.isDoublingMeasure` (§3.2, §3.3),
  `IsDoublingMeasure.{smul, measure_ball_massRadius, massRadius_pos}` (§3.1, §3.3),
  `measure_rhoBall_bounds` (§3.1), `continuous_massRadius_any` (§3.4).
- **M08** (`Regularization.lean`, `Transfer.lean`): uses `theorem14_regular` (§3.3; its conjuncts, in
  order: `IsRegularWeight`, `IsComparableWeight`, `ContDiff w`, `ContDiff ψ`, `‖Dw‖` bound, sandwich),
  `smoothedDens`, `contDiff_smoothedDens`, `smoothedDens_bounds`, `smoothedDens_deriv_bounds` (§3.1),
  `IsComparableWeight`, `isDoublingWith_of_comparable_measure`,
  `massRadius_comparison_of_comparable_measure` (§3.3).
- **Bridge** (`Bridge.lean`): uses `isSubharmonicWeight_iff_oc` (§3.2).
- **OC** (vendored): uses `OC.integral_mul_laplacian_of_contDiffOn`, `OC.IsSubharmonicWeight.integrable_mul`,
  `OC.continuous_laplacian`, `OC.hasCompactSupport_laplacian` (§3.2).

## 5. Lean statements (verbatim copy of `MarcoMassanedaOrtega/WeightedSpaces.lean`, proofs omitted)

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Regularization

/-!
# M20 — Generalised weighted spaces (paper, §2.3, pp. 863 and 879): Lemma 16 and `weightedSpace`

See `blueprint/M20_WeightedSpaces.md`.

The introduction (p. 863) considers `{f : ∫ |f|^p e^{-pφ} ρ^α dm < ∞}` and displays
`e^{-pψ} ≃ e^{-pφ} ρ^α`; with the norm `∫ |f|^p e^{-pψ} ρ_ψ^{-2}` of `F^p_ψ` the correct
requirement is `e^{-pψ} ρ_ψ^{-2} ≃ e^{-pφ} ρ^α` (NOTEBOOK).  §2.3 uses `ρ^{αp-2}` instead and
`ψ = φ - α log ρ'`, which is consistent.  Here: `ψ = φ̃ - ((α + 2)/p) log ρ'`, with `φ̃` the
regularised weight of Theorem 14 and `ρ'` from Lemma 16 applied to `Δφ̃`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## The Laplacian of `log w` -/

/-- `D²(log w)(v, v) = D²w(v, v)/w - (Dw(v))²/w²` for a positive `C²` function `w`. -/
private theorem iteratedFDeriv_two_log_apply {w : ℂ → ℝ} (hw : ContDiff ℝ 2 w)
    (hpos : ∀ x, 0 < w x) (z v : ℂ) :
    iteratedFDeriv ℝ 2 (fun x ↦ Real.log (w x)) z ![v, v] =
      iteratedFDeriv ℝ 2 w z ![v, v] / w z - (fderiv ℝ w z v) ^ 2 / w z ^ 2 := by
  …

/-- `|Δ log w| ≤ 2(‖D²w‖/w + ‖Dw‖²/w²)` for a positive `C²` function `w`. -/
private theorem abs_laplacian_log_le {w : ℂ → ℝ} (hw : ContDiff ℝ 2 w) (hpos : ∀ x, 0 < w x)
    (z : ℂ) :
    |Laplacian.laplacian (fun x ↦ Real.log (w x)) z| ≤
      2 * (‖iteratedFDeriv ℝ 2 w z‖ / w z + ‖fderiv ℝ w z‖ ^ 2 / w z ^ 2) := by
  …

/-! ## Lemma 16 -/

/-- `ρ'^2 = w⁻¹` for `ρ' = exp(-½ log w)`. -/
private theorem exp_neg_half_log_sq {x : ℝ} (hx : 0 < x) :
    Real.exp (-(1 / 2) * Real.log x) ^ 2 = x⁻¹ := by
  …

/-- Two-sided comparison between `ρ' = exp(-½ log w)` and the radius `ρ_r` when
`K⁻¹/ρ_r² ≤ w ≤ K/ρ_r²`. -/
private theorem lemma16_two_sided {K w ρr : ℝ} (hK1 : 1 ≤ K) (hρr : 0 < ρr) (hwz : 0 < w)
    (hw1 : K⁻¹ / ρr ^ 2 ≤ w) (hw2 : w ≤ K / ρr ^ 2) :
    Real.exp (-(1 / 2) * Real.log w) ≤ K * ρr ∧ ρr ≤ K * Real.exp (-(1 / 2) * Real.log w) := by
  …

/-- The radius of `r⁻¹ μ` is at least `T` times the radius of `μ`, when `μ(D^T(z)) ≤ A T^{1/γ}`
and `r = 2 A T^{1/γ}`. -/
private theorem lemma16_hlow {μ : Measure ℂ} {Cd : ℝ≥0} {r T A γ : ℝ}
    (hμr : IsDoublingMeasure (ENNReal.ofReal r⁻¹ • μ) Cd) (hr : r = 2 * A * T ^ (1 / γ))
    (hr0 : 0 < r) (hA : 0 < A) (hT1 : 1 ≤ T) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hball : ∀ z, μ (rhoBall μ z T) ≤ ENNReal.ofReal (A * max (T ^ γ) (T ^ (1 / γ)))) (z : ℂ) :
    T * massRadius μ z ≤ massRadius (ENNReal.ofReal r⁻¹ • μ) z := by
  …

/-- **Lemma 16** (p. 879): for every `ε > 0` there is a smooth `ρ' ≃ ρ_μ` with
`|Δ log ρ'| ≤ ε/ρ_μ²`; the comparison constant depends only on `Cd` and `ε`. -/
theorem lemma16 (Cd : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∃ ρ' : ℂ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ρ' ∧ (∀ z, 0 < ρ' z) ∧
      (∀ z, ρ' z ≤ C * massRadius μ z ∧ massRadius μ z ≤ C * ρ' z) ∧
      ∀ z, |Laplacian.laplacian (fun ζ ↦ Real.log (ρ' ζ)) z| ≤ ε / massRadius μ z ^ 2 := by
  …

/-! ## The claim after Lemma 16 -/

/-- `w' ≤ a w` pointwise gives `w' dm ≤ a (w dm)`. -/
private theorem densityMeasure_le_smul {w w' : ℂ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ z, w' z ≤ a * w z) : densityMeasure w' ≤ ENNReal.ofReal a • densityMeasure w := by
  …

/-- `a w ≤ w'` pointwise gives `a (w dm) ≤ w' dm`. -/
private theorem smul_densityMeasure_le {w w' : ℂ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ z, a * w z ≤ w' z) : ENNReal.ofReal a • densityMeasure w ≤ densityMeasure w' := by
  …

/-- **The claim after Lemma 16** (p. 879), corrected (NOTEBOOK, B33): for a regular weight `φ`
(density `w`) and any `β ∈ ℝ`, `ε > 0`, there is a smooth `ρ' ≃ ρ` such that `φ - β log ρ'` is a
weight with Laplacian `w' dm`, `(1 - ε) w ≤ w' ≤ (1 + ε) w`.  (The paper's
`(1 ∓ αε) Δφ` needs `|α|` and a constant `K`, since only `Δφ ≃ ρ⁻²` holds.) -/
theorem lemma16_weight (Cd : ℝ≥0) (K β ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ φ w : ℂ → ℝ, IsRegularWeight φ w Cd K → ∃ ρ' w' : ℂ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ρ' ∧ (∀ z, 0 < ρ' z) ∧
      (∀ z, ρ' z ≤ C * massRadius (densityMeasure w) z ∧
        massRadius (densityMeasure w) z ≤ C * ρ' z) ∧
      IsSubharmonicWeight univ (fun z ↦ φ z - β * Real.log (ρ' z)) (densityMeasure w') ∧
      ∀ z, (1 - ε) * w z ≤ w' z ∧ w' z ≤ (1 + ε) * w z := by
  …

/-! ## Generalised weighted spaces -/

/-- `a ≤ L b` and `b ≤ L a` give `|log a - log b| ≤ log L`. -/
private theorem abs_log_sub_log_le {a b L : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : a ≤ L * b)
    (h2 : b ≤ L * a) : |Real.log a - Real.log b| ≤ Real.log L := by
  …

/-- A measure squeezed between two positive multiples of a nonzero measure is nonzero. -/
private theorem ne_zero_of_smul_le {μ ν : Measure ℂ} (hμ : μ ≠ 0) {a : ℝ} (ha : 0 < a)
    (h : ENNReal.ofReal a • μ ≤ ν) : ν ≠ 0 := by
  …

/-- Transitivity of two-sided comparisons: `x ≍_C y` and `y ≍_D z` give `x ≍_{D C} z`. -/
private theorem two_sided_trans {x y z C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h1 : x ≤ C * y ∧ y ≤ C * x) (h2 : y ≤ D * z ∧ z ≤ D * y) :
    x ≤ D * C * z ∧ z ≤ D * C * x := by
  …

/-- **§2.3, generalized weighted spaces** (paper, pp. 863 and 879, with the normalisation
corrected, NOTEBOOK): for `α ∈ ℝ` and `1 ≤ p < ∞` there is a weight `ψ` with doubling Laplacian
`ν`, `ρ_ν ≃ ρ_μ` and `e^{-pψ} ρ_ν⁻² ≃ e^{-pφ} ρ_μ^α`; hence
`{f entire : ∫ |f|^p e^{-pφ} ρ^α dm < ∞} = F^p_ψ` with equivalent norms. -/
theorem weightedSpace (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (α p : ℝ)
    (hp : 1 ≤ p) :
    ∃ (ψ : ℂ → ℝ) (ν : Measure ℂ) (C : ℝ), 0 < C ∧ IsDoublingWeight ψ ν ∧
      (∀ z, C⁻¹ * massRadius μ z ≤ massRadius ν z ∧ massRadius ν z ≤ C * massRadius μ z) ∧
      ∀ z, C⁻¹ * (Real.exp (-p * φ z) * massRadius μ z ^ α) ≤
          Real.exp (-p * ψ z) * (massRadius ν z ^ 2)⁻¹ ∧
        Real.exp (-p * ψ z) * (massRadius ν z ^ 2)⁻¹ ≤
          C * (Real.exp (-p * φ z) * massRadius μ z ^ α) := by
  …

/-- Comparison of weighted `L^p` norms (for arbitrary `g₁, g₂`, measurable or not): if the
densities are positive and measurable, `‖g₁‖^p d₁ ≤ C ‖g₂‖^p d₂` pointwise and `g₁` is
`AEStronglyMeasurable` whenever `g₂` is, then `‖g₁‖_{L^p(d₁ dm)} ≤ C^{1/p} ‖g₂‖_{L^p(d₂ dm)}`. -/
private theorem eLpNorm_withDensity_le {p : ℝ} (hp : 0 < p) {g₁ g₂ : ℂ → ℂ} {d₁ d₂ : ℂ → ℝ}
    (hd₁ : Measurable d₁) (hd₂ : Measurable d₂) (hd₂0 : ∀ z, 0 < d₂ z)
    (hmeas : AEStronglyMeasurable g₂ volume → AEStronglyMeasurable g₁ volume) {C : ℝ}
    (hC : 0 < C) (h : ∀ z, ‖g₁ z‖ ^ p * d₁ z ≤ C * (‖g₂ z‖ ^ p * d₂ z)) :
    eLpNorm g₁ (ENNReal.ofReal p) (volume.withDensity fun z ↦ ENNReal.ofReal (d₁ z)) ≤
      ENNReal.ofReal C ^ (1 / p) *
        eLpNorm g₂ (ENNReal.ofReal p) (volume.withDensity fun z ↦ ENNReal.ofReal (d₂ z)) := by
  …

/-- `‖f e^{-ψ}‖^p = ‖f‖^p e^{-pψ}`. -/
private theorem norm_mul_exp_rpow (f : ℂ) (x p : ℝ) :
    ‖f * (Real.exp (-x) : ℂ)‖ ^ p = ‖f‖ ^ p * Real.exp (-p * x) := by
  …

/-- **The weighted space is a Fock space** (p. 863): with `ψ, ν` as in `weightedSpace`,
`(∫ |f|^p e^{-pφ} ρ^α dm)^{1/p} ≃ ‖f‖_{F^p_ψ}` for every `f`. -/
theorem weightedSpace_fockNorm (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ)
    (α p : ℝ) (hp : 1 ≤ p) :
    ∃ (ψ : ℂ → ℝ) (ν : Measure ℂ) (C : ℝ), 0 < C ∧ IsDoublingWeight ψ ν ∧
      (∀ z, C⁻¹ * massRadius μ z ≤ massRadius ν z ∧ massRadius ν z ≤ C * massRadius μ z) ∧
      ∀ f : ℂ → ℂ,
        fockNorm ψ ν (ENNReal.ofReal p) f ≤ ENNReal.ofReal C *
          eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) (ENNReal.ofReal p)
            (volume.withDensity fun z ↦ ENNReal.ofReal (massRadius μ z ^ α)) ∧
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) (ENNReal.ofReal p)
            (volume.withDensity fun z ↦ ENNReal.ofReal (massRadius μ z ^ α)) ≤
          ENNReal.ofReal C * fockNorm ψ ν (ENNReal.ofReal p) f := by
  …

end MMO
```

## 6. Implementation notes
- `WeightedSpaces.lean` imports `Regularization.lean` only.
- In `lemma16`, keep `w_r` and its derivative bounds from M08 (`smoothedDens_deriv_bounds` gives
  `‖fderiv‖` and `‖iteratedFDeriv ℝ 2‖`); compute `iteratedFDeriv ℝ 2 (log ∘ w_r)` via
  `fderiv (fun x ↦ fderiv w_r x / w_r x)` or bound `Δ(log ∘ w_r) = Δw_r/w_r − ‖∇w_r‖²/w_r²` directly
  (product/quotient rules for `Laplacian.laplacian` are not in Mathlib; work with
  `InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane` and `iteratedFDeriv_two_apply`).
- `Real.exp (-p * ψ z) = Real.exp (-p * φ̃ z) * ρ' z ^ (α + 2)` with `ψ = φ̃ − β log ρ'`,
  `p β = α + 2`: `Real.rpow_def_of_pos`, `Real.exp_add`, `field_simp` for `p * ((α+2)/p) = α + 2`.
- `(massRadius ν z ^ 2)⁻¹` is a natural power; convert with `Real.rpow_natCast` and `Real.rpow_neg`
  to combine with `massRadius μ z ^ α` (real power).

### 6.1 Formal proof (branch `impl/im-weighted`)

All four statements are proved (`#print axioms`: `propext`, `Classical.choice`, `Quot.sound` only; every
upstream declaration used is already proved). `weightedSpace` is character-identical to
`comparator/statements.lean`. No frozen statement has an unused hypothesis (`hε` and `hp` are used; `K` is
consumed by `IsRegularWeight`). The file builds without warnings.

**Auxiliary lemmas added** (all `private`, in `WeightedSpaces.lean`):
- `iteratedFDeriv_two_log_apply`: `D²(log w)(v,v) = D²w(v,v)/w − (Dw(v))²/w²` for `w ∈ C²`, `w > 0`
  (`iteratedFDeriv_two_apply`, `fderiv (log ∘ w) = w⁻¹ • Dw` by `HasFDerivAt.log`, then
  `HasFDerivAt.fun_smul` of `hasDerivAt_inv ∘ w` and `D(Dw)`).
- `abs_laplacian_log_le`: `|Δ log w| ≤ 2(‖D²w‖/w + ‖Dw‖²/w²)`
  (`InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane`, `le_opNorm` with `‖1‖ = ‖I‖ = 1`).
- `exp_neg_half_log_sq`: `exp(−½ log x)² = x⁻¹`.
- `densityMeasure_le_smul`, `smul_densityMeasure_le`: `w' ≤ a w` (resp. `a w ≤ w'`) pointwise gives
  `w' dm ≤ a(w dm)` (resp. `a(w dm) ≤ w' dm`) (`withDensity_mono`, `withDensity_smul'`).
- `abs_log_sub_log_le`: `a ≤ Lb`, `b ≤ La` ⟹ `|log a − log b| ≤ log L`.
- `ne_zero_of_smul_le`: `a μ ≤ ν`, `a > 0`, `μ ≠ 0` ⟹ `ν ≠ 0`.
- `eLpNorm_withDensity_le`: for **arbitrary** `g₁, g₂ : ℂ → ℂ`, measurable densities `d₁, d₂` with `d₂ > 0`,
  `‖g₁‖^p d₁ ≤ C‖g₂‖^p d₂` pointwise and "`g₂` AESM ⟹ `g₁` AESM" (w.r.t. `volume`):
  `‖g₁‖_{L^p(d₁dm)} ≤ C^{1/p}‖g₂‖_{L^p(d₂dm)}`.
- `norm_mul_exp_rpow`: `‖f e^{−x}‖^p = ‖f‖^p e^{−px}`.

**Deviations from §3.**
- `lemma16` (§3.1): `ρ' = exp(−½ log w_r)` (`= w_r^{−1/2}`; smoothness by `Real.contDiff_exp`,
  `ContDiff.log`, no `ContDiff.rpow`), and `log ρ' = (−½) • log ∘ w_r` definitionally after `Real.log_exp`, so
  `InnerProductSpace.laplacian_smul` applies. The scale is `T = max(1, C₁/ε)`, `r = 2A T^{1/γ}`; the lower bound
  `ρ_r ≥ Tρ` comes without a case analysis on `t = ρ_r/ρ`: by the upper bound of `measure_rhoBall_bounds`
  (`T ≥ 1`, so the `max` is `T^{1/γ}`), `μ_r(D(z, Tρ(z))) ≤ r⁻¹ · A T^{1/γ} = 1/2 < 1`, hence `Tρ < ρ_r`
  (`measure_ball_lt_one_iff`). Then `C₁ρ_r⁻² ≤ (C₁/T²)ρ⁻² ≤ ερ⁻²`. The upper bound `ρ_r ≤ A'ρ` is
  `massRadius_smul_comparison Cd r⁻¹` (instead of `(A r)^{1/γ}`), and `C = K A'` (using `K^{1/2} ≤ K`).
- `lemma16_weight` (§3.2): as written; the integrability of `log ρ'·Δχ`, `χw`, `χΔ log ρ'` is "continuous
  with compact support"; `finite_of_compact` through `densityMeasure w' ≤ (1+ε)(densityMeasure w)`.
- `weightedSpace` (§3.3): step 5 is done in logarithmic form, which avoids the sign split on `α + 2`:
  with `X = −pφ + α log ρ_μ` and `Y = −pψ − 2 log ρ_ν`,
  `Y − X = p(φ − φ̃) + (α+2)(log ρ' − log ρ_μ) − 2(log ρ_ν − log ρ_μ)` (from `pβ = α + 2`), so
  `|Y − X| ≤ M := pC₁ + |α+2| log(C₁C₂) + 2 log(C₁C₃)` and `C = max(C₁C₃, e^M)`.
- `weightedSpace_fockNorm` (§3.4): **the claim of step 1 is wrong in this Mathlib**:
  `eLpNorm_eq_lintegral_rpow_enorm_toReal` needs `AEStronglyMeasurable` (otherwise `eLpNorm = ∞`). The proof
  splits on the measurability of `f e^{−φ}` (resp. `f e^{−ψ}`) w.r.t. `volume`: the two are AESM together
  (factor `e^{φ−ψ}`, continuous and nonvanishing); in the AESM case they are AESM for `d dm`
  (`withDensity_absolutelyContinuous`) and the blueprint argument applies (`lintegral_withDensity_eq_lintegral_mul_non_measurable`); otherwise the
  right-hand side `eLpNorm` is `∞` for `d₂ dm` (`withDensity_absolutelyContinuous'`, `d₂ > 0`), and `C > 0`.
  `C' = max(C, 1)` and `C^{1/p} ≤ C'`.

No new mistake of the paper was found beyond §1.1.
