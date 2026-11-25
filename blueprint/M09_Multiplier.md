# M09 — The multiplier (Theorem 17), peak functions (Theorem 18), point evaluations (Lemma 21, Remark 6)

**Lean files:**
- `MarcoMassanedaOrtega/Multiplier.lean`: `IsMultiplierWith`, `theorem17_strong`, `IsMultiplierWith.replace_zero`,
  `theorem17_uniform`, `theorem17`, `IsMultiplierWith.isRhoSeparated`, `exists_isMultiplierWith_iff`,
  `theorem17_counting`, `IsMultiplierWith.norm_deriv_bounds`, `exists_countRho_ge`.
- `MarcoMassanedaOrtega/Peak.lean`: `theorem18_strong`, `theorem18`, `remark6_uniform`, `remark6`.

**Paper:** pp. 880–881 (Theorem 17 and proof), p. 882 (Theorem 18 and proof), p. 886 (Lemma 21, Remark 6).

**Main statements** (exact copies of `comparator/statements.lean`): `theorem17`, `theorem18`, `remark6`.

**Depends on** (resolved list in §7).
- M00: `IsDoublingWeight`, `IsDoublingWith`, `IsDoublingMeasure`, `massRadius`, `fockNorm`, `MemFock`,
  `IsRhoSeparated`, `rhoBall`, `rhoClosedBall`, `countRho`, `criticalDensity`, `sigmaMeasure`, `qdist`.
- M02 (`Doubling/Basic.lean`): `IsDoublingWeight.isDoublingMeasure`, `IsDoublingMeasure.massRadius_pos`,
  `.lipschitzWith_massRadius`, `.continuous_massRadius`, `.tendsto_measure_ball_atTop`, `.smul`,
  `measure_rhoBall_bounds`, `corollary3`, `massRadius_comparison`, `massRadius_smul_comparison`,
  `massRadius_antitone_measure`, `isDoublingWith_smul`, `IsDoublingWeight.const_mul`, `massRadius_le_add_dist`,
  `massRadius_nonneg`.
- M03 (`Integrals.lean`): `lemma5b_sigma`, `countRho_le`, `IsRhoSeparatedWith`, `IsRhoSeparatedWith.mono`,
  `isRhoSeparated_iff`.
- M05/M06 (`Partition.lean`, `CellPotentials.lean`, `Discretization.lean`; quoted in §7): `remark3`,
  `IsQuasiSquarePartition` (fields, `.separated`, `.sum_restrict`), `corollary10`, `lemma15`, `IsBalancedCells`,
  `cellSum`, `atomSet`, `isBalancedCells_of_partition`, `exists_multiplier_of_balancedCells`,
  `balancedCells_nearField`, `balancedCells_atomSet_finite`.
- M07 (`Local.lean`): `norm_le_fockNorm`.
- Mathlib (names checked):
  - `dslope`, `dslope_same`, `dslope_of_ne`, `sub_smul_dslope`, `continuousAt_dslope_same`, `differentiableOn_dslope` (with `univ ∈ 𝓝 a`);
  - `Metric.infDist`, `infDist_le_dist_of_mem`, `continuous_infDist_pt`, `IsCompact.exists_isMinOn`;
  - `Set.exists_subset_encard_eq`, `Summable.tsum_subtype_add_tsum_subtype_compl`, `analyticOrderAt`, `le_of_tendsto`;
  - `measure_iUnion`, `Measure.count`, `integral_sum_measure`;
  - `pow_add_pow_le` (`x^n + y^n ≤ (x+y)^n`); `Real.rpow_le_rpow`, `Real.mul_rpow`, `Real.rpow_add` (explicit `t₀`
    in `theorem17_counting`, §4.5′; explicit `r` in `exists_countRho_ge`, §4.2); `mul_le_mul_right`
    (`b ≤ c → a * b ≤ a * c`).

**Used by.**
- M10 (Theorem C): `theorem18_strong` with `ε = 1`.
- M13: `theorem18_strong Cd 1 one_pos m` with the lower bound (Lemma 27(c), (d), Proposition 28).
- M14: `theorem18`, `remark6` (Lemma 34, Theorems 35, 36); `theorem17_strong`, `theorem17_counting` (Lemma 37, nets:
  `exists_isNet`); `IsMultiplierWith`, `IsMultiplierWith.norm_deriv_bounds`, `IsMultiplierWith.isRhoSeparated` and
  `theorem17` (Lemma 38, `IsNet`).
- M18: the separation of a net, read off its multiplier (M14's `IsNet.exists_multiplier`,
  `IsMultiplierWith.isRhoSeparated`).
- M17 uses no M09 statement; its Theorem 41 repeats the construction of §4.1 with the M05/M06 machinery.

---

## 1. The paper

**Theorem 17** (p. 880). "Let `φ` be a subharmonic function such that `Δφ` is a doubling measure. There exists an entire
function `g` such that (a) the zero-sequence `Z(g)` of `g` is `ρ_φ`-separated and `sup_{z∈ℂ} d_φ(z, Z(g)) < ∞`;
(b) `|g(z)| ≃ e^{φ(z)} d_φ(z, Z(g))` for all `z ∈ ℂ`. The function `g` can be chosen so that, moreover, it vanishes on a
prescribed `z₀ ∈ ℂ`."

*Proof (paper, pp. 880–881).*
- Take a partition with `μ(R_p) = 2πmN` and the points of Lemma 15 in `CR_p`. Let
  `log|g| = φ − (1/2π)∫ log|z−ζ| (Δφ − 2πΣδ_λ)`.
- For `z ∈ R_{p₀}` split `log|g(z)| − φ(z) = S₁ + S₂` (far cells, `p ∉ I_{p₀}`, and near cells), where
  `I_{p₀} = {p : (2R_p) ∩ R_{p₀} ≠ ∅}`.
- `|S₁|` is bounded by the Taylor expansion and the moments.
- `S₂ ≤ C₂ + log(|z−Λ|/ρ(z))` and `−S₂ ≤ log(ρ(z)/|z − Λ|) + C(δ)·#(Λ ∩ ∪_{I_{p₀}} R_p)`.

**Theorem 18** (p. 882). "Take `ε > 0` and `m ∈ ℕ`. There exists `C > 0` such that for all `η ∈ ℂ` there is an entire
function `P_η` with `P_η(η) = 1` and `|P_η(z)| ≤ C e^{ε(φ(z)−φ(η))} 1/(1 + d_φ^m(z,η))`."

*Proof (paper).*
- Let `h` be a multiplier for `εφ` with zero sequence `Σ` such that `{η} ∪ Σ` is `ρ`-separated.
- "It follows from the construction of the multiplier that for each `M ∈ ℕ` there exists `r > 0` such that
  `#(Σ ∩ B(λ, r)) ≳ M` for all `λ`."
- `P_η(z) = c_η h(z) ρ^M(η) / ((z−σ_1)⋯(z−σ_M) e^{εφ(η)})` with `σ_i ∈ Σ ∩ B(η,r)`, and `c_η ≃ 1`.
- Three regions:
  - i) `z ∈ ∪ B(σ_i, ε)`;
  - ii) `z ∈ B(η,K) ∖ ∪B(σ_i,ε)`;
  - iii) `z ∉ B(η, K)`.
- "This and Lemma 4(b) give the result."

**Lemma 21** (p. 886). "There exists `C > 0` such that `C⁻¹ e^{2φ(z)} ≤ K_φ(z,z) ≤ C e^{2φ(z)}`."
*Proof (paper).* `√K(z,z) = sup{|f(z)| : ‖f‖_{F²} ≤ 1}`. The upper bound is Lemma 19(a). For the lower bound take
`f_z = c₀ e^{φ(z)} P_z` and bound `|f_z|² e^{−2φ}ρ^{−2} ≤ c₀C Δφ /(1 + d^{2m})`, then use Lemma 5(b).

**Remark 6** (p. 886). "This argument and Lemma 19(a) show that for any `p ∈ [1, ∞]`,
`sup{|f(z)| : f ∈ F^p_φ, ‖f‖ ≤ 1} ≃ e^{φ(z)}`."

### Issues found

- **[NOTEBOOK] Theorem 17 proof, p. 880 (T, B35).** "`μ(R_p) = 2πmN`": `N` is undefined. It should be `2πmk` with `k`
  from Lemma 15.
- **[NOTEBOOK] Theorem 17, prescribed zero, p. 880 (G).** "The function `g` can be chosen so that it vanishes on a
  prescribed `z₀`" is not proved. We prove it by moving the zero nearest to `z₀` onto `z₀`
  (`IsMultiplierWith.replace_zero`, §4.3), with constants depending only on `C_μ`.
- **[NOTEBOOK] Theorem 17 proof, `S₂` upper bound, p. 881 (G, implicit step).**
  - The bound `S₂ ≤ C₂ + log(|z−Λ|/ρ(z))` is obtained by keeping one point `λ'` of `Λ` in the near cells. The paper does
    not say why `log(|z − λ'|/ρ)` is comparable to `log(|z − Λ|/ρ)`. The printed definition of the near cells
    (`I_{p₀} = {p : 2R_p ∩ R_{p₀} ≠ ∅}`, with `R_p` the dilated cells `CR_p`) does suffice; the missing two-line
    argument is:
    - if `λ` lies in a far cell `R_p` (`2R_p ∩ R_{p₀} = ∅`) and `z ∈ R_{p₀}`, then `|z − λ| ≳ diam R_p ≃ ρ(a_p)`, and
      `ρ(z) ≤ ρ(λ) + |z − λ| ≲ ρ(a_p) + |z − λ|` (Lipschitz), hence `|z − λ| ≳ ρ(z)`;
    - so either the nearest point `λ*` of `Λ` lies in a near cell (take `λ' = λ*`), or `|z − Λ| ≳ ρ(z)`; in the latter
      case any `λ' ∈ R_{p₀}` (each cell holds `mk ≥ 1` points) has `log(|z−λ'|/ρ) ≤ log γ ≤ log(|z−Λ|/ρ) + C`.
    The printed bound holds with a larger `C₂`. (An earlier draft of this entry claimed that the printed definition of
    "near" fails; review rv6, F6, showed that this was overstated.)
  - The formal proof is unaffected: it uses M06's near field over `ball z (Lρ(z))` (§4.1).
- **Theorem 17 proof, p. 881, the factor `1/2π` (no NOTEBOOK entry).** The bound
  `∫_{D^γ(z)} log(2γρ(z)/|z−ζ|) dμ` is written without the factor `1/2π` of `μ_p = (1/2π)μ|R_p`. This is not an error:
  the integrand is `≥ log 2 > 0` on `D^γ(z)` and `1/2π < 1`, so the printed quantity is a valid (lossy) upper bound.
  (An earlier draft listed it as a typo; refuted by rv6, §4.)
- **[NOTEBOOK] Theorem 18 needs zeros avoiding `η`, p. 882 (G).**
  - The proof takes "a multiplier for `εφ` … such that `{η} ∪ Σ` is `ρ`-separated". Theorem 17 does not offer this.
  - The construction allows it, through the free choice of the `m`-gons in Lemma 15.
  - We include avoidance of a separated set `Λ₀` in `theorem17_strong`. It comes from M06's `lemma15`, which takes
    `Γ = Λ₀`.
- **[NOTEBOOK] Theorem 18 proof, "`#(Σ ∩ B(λ,r)) ≳ M`" (G, T).**
  - It is claimed to "follow from the construction". It follows from the counting bound (`exists_countRho_ge`, §4.2).
    It also follows from the density of `Σ` alone, with the sublinear growth of `ρ` (Lemma 2): the discs `D^R(x_i)`,
    `x_i = η + t_iρ(η)`, `t_{i+1} = 2t_i`, are disjoint for `t_1` large, and each contains a zero (rv6, note 13). We
    use the counting route, which M14 needs anyway.
  - The disc must be `D^r(λ) = D(λ, rρ(λ))`, not the Euclidean `B(λ,r)`. Likewise `B(σ_i, ε)` and `B(η, K)` in the
    region analysis must be `D(σ_i, ε'ρ(η))` and `D(η, Kρ(η))`: `ρ` is not bounded.
- **[NOTEBOOK] Theorem 18 proof (T, B36).** `ε` is reused for the radius of the balls `B(σ_i, ε)`, while `ε` is already
  the weight factor of `εφ`.
- **[NOTEBOOK] Theorem 18 proof (T, minor).** For a multiplier of `εφ`, `|h| ≃ e^{εφ} d_{εφ}(z, Σ)`, not
  `e^{εφ}d_φ(z,Σ)`. The two are comparable with constants depending on `ε`, because `ρ_{εφ} ≃ ρ_φ`
  (`massRadius_smul_comparison`).
- **[NOTEBOOK] Theorem 18 proof, end (G).**
  - "This and Lemma 4(b) give the result" requires the number `M` of divided zeros to be larger than `m` by the
    polynomial-comparability exponent of Lemma 4(b), whose printed exponent is wrong (B1).
  - In the form `(1 + |z−η|/ρ(η))^{−m}` (README §2.5) no conversion is needed and `M = m` suffices.
- **[NOTEBOOK] Theorem 18, lower bound (S).**
  - Theorem C (p. 884) and Lemma 27(c), (d) (p. 891) need `|P_η(z)| ≳ e^{ε(φ(z)−φ(η))}` on `D^r(η)`. The paper gets it
    from Lemma 19(b), which requires a regularised `φ`.
  - It follows directly from the multiplier bounds and the avoidance `d(η, Σ) ≳ ρ(η)`.
  - We include it in `theorem18_strong`.
- **[NOTEBOOK] Lemma 21 proof, p. 886 (T, B37).** `c₀C` should be `c₀²C²`: `|f_z|² = c₀²e^{2φ(z)}|P_z|²`.
- **[NOTEBOOK] Lemma 21 proof (D).**
  - The bound uses `ρ^{−2} ≃ Δφ`, which holds only for regularised weights (§3 assumes Remark 5).
  - For a general doubling weight, integrate against `σ` directly: `lemma5b_sigma` replaces Lemma 5(b).
- **[NOTEBOOK] Remark 6 (S).** Lemma 19(a) is stated for `p < ∞`; for `p = ∞` the upper bound is immediate. The
  constant can be chosen independent of `p ∈ [1,∞]` (`remark6_uniform`).

---

## 2. Design decisions

1. **`IsMultiplierWith φ μ C R δ g`** packages the multiplier property with explicit constants:
   - `g` entire;
   - `Z(g)` `δ`-separated (`IsRhoSeparatedWith`);
   - `R`-dense: every `z` has a zero within `Rρ(z)`;
   - `C⁻¹e^{φ}d(z,Z)/ρ(z) ≤ |g(z)| ≤ C e^{φ}d(z,Z)/ρ(z)`.

   `d_φ` is replaced by `infDist z Z / ρ(z)` (README §2.5). The density makes them comparable (Lemma 4(a)), but we never
   need that. Users in §4 (weak limits of multipliers, Lemma 38) work with this structure.
2. **`theorem17_strong`, uniform in `(Cd, δ₀)`, with:**
   - **Avoidance** of a `ρ`-separated set `Λ₀` (constant `δ₀`): `Z(g) ∩ Λ₀ = ∅`, and `Z(g) ∪ Λ₀` is `ρ`-separated with
     a constant `δ = δ(Cd, δ₀)`. All constants depend on `(Cd, δ₀)`, matching M06's `lemma15`, where the separation of
     `Γ ∪ ⋃Z_k` depends on that of `Γ`.
     - The hypothesis `0 < δ₀` is needed: for `δ₀ ≤ 0` the separation hypothesis is vacuous, `Λ₀ = ℂ` is allowed, and
       disjointness is impossible.
     - Theorem 18 uses `Λ₀ = {η}`.
     - §8 (Theorem B, strict inequality) uses the weight `2εφ` with `Λ₀ = Λ`. `Λ` is `ρ_φ`-separated, hence
       `ρ_{2εΔφ}`-separated with constant `δ_Λ/A_{2ε}`, since `ρ_φ ≤ ρ_{2εΔφ} ≤ A_{2ε}ρ_φ` for `2ε ≤ 1`
       (`massRadius_smul_comparison`). The constants then depend on `ε`, which is fixed in that argument.
     - A two-scale version, with `Λ₀` separated only at a finer scale `ρ_{μ₀} ≤ ρ_μ` and constants independent of the
       ratio, is also true. It would need a generalisation of M06's `lemma15`, and no user needs it.
   - **Counting bound** with an explicit error `ε(t) = C₁(1 + t)^κ`, `κ < 1`, for all `t ≥ 0`. For `t < 0` the rpow of a
     negative base is junk; `t ≥ 0` is all that is used. `ε(t)/t → 0`, which is the hypothesis of Lemma 11 (M04).
     Lemma 37 (M14) gets `D^± = 1/2π` from it.
   - **No prescribed zero** in the strong form (not needed by any user together with the counting bound). The construction
     could include it: M06's `lemma15` allows prescribed atoms, with `Γ = Λ₀ ∪ {z₀}` and `Λ'_{k₀} = {z₀}`. We obtain it
     instead through `replace_zero`, which uses only the multiplier property.
3. **`theorem17_uniform`:** prescribed zero, uniform constants. `theorem17` (main) follows.
4. **`IsMultiplierWith.replace_zero`:** moves one zero `a` to a point `w` with `|w − a| ≤ Kρ(a)`, keeping the multiplier
   property with new constants. The hypothesis `g w = 0 → w = a` excludes a double zero; the separation of the new zero
   set is a hypothesis. Theorem 18 could also use it to avoid `η`, but `theorem17_strong` already provides avoidance.
5. **`theorem18_strong`:**
   - constants depending only on `(Cd, ε, m)`;
   - decay `(1 + |z − η|/ρ(η))^{−m}`, which is stronger than `1/(1 + (|z−η|/ρ(η))^m)`;
   - the lower bound on `D^r(η)`.

   `theorem18` (main) follows with `C' = 2C`. Equivalence with the paper's `d_φ` form: README §2.5, NOTEBOOK N-03.
6. **`remark6_uniform`:** one constant for all `p ∈ [1,∞]` and all doubling weights with constant `Cd`.
7. **Multipliers in §4 (M14).** M14 states everything with `IsMultiplierWith φ μ C R δ g` and explicit `hC : 0 < C`,
   `hδ : 0 < δ`. `exists_isMultiplierWith_iff` (no hypotheses) is the equivalence with the unbundled form "entire,
   `ρ`-separated and `ρ`-dense zero set, `|g| ≃ e^φ d(·,Z)/ρ` for some constants" (the fields of `theorem17` without
   the prescribed zero). `theorem17_counting` gives the net of Lemma 37: a multiplier with the counting bound in the
   ratio form `(1/2π)μ(D^{(1∓θ)t}(z))`, `t ≥ t₀(θ)`, as M14's `IsNet.counting` requires; with it `exists_isNet` is
   `⟨_, ⟨⟨g, C, R, δ, hC, hδ, hg, rfl⟩, hcount⟩⟩`.

---

## 3. Notation and constants

- `ρ = ρ_μ = massRadius μ`, `Z = Z(g) = {w | g w = 0}`, `d(z,Z) = infDist z Z`.
- `corollary3 Cd`: `A₃ ≥ 1`, `γ₃ > 0` with `A₃⁻¹s^{−γ₃} ≤ ρ(x)/ρ(ζ) ≤ A₃s^{γ₃}` for `s ≥ 1`, `|x−ζ| ≤ sρ(x)`. Write
  `Λ(s) := A₃ max(s,1)^{γ₃}`.
- `massRadius_comparison Cd`: `A_c, δ_c ∈ (0,1)` with `ρ(ζ) ≤ A_c ρ(z)(1 + |z−ζ|/ρ(z))^{1−δ_c}`.
- `measure_rhoBall_bounds Cd`: `γ, A_γ`; `m(s) := A_γ max(s^γ, s^{1/γ})`.

---

## 4. Detailed proofs

### 4.1 `theorem17_strong`

We use the M05/M06 statements quoted in §7. The prescribed-zero route of M06 §5.2 (`Γ = {z₀}`,
`Λ'_{k₀} = {z₀}`, `N_k = mN − [k = k₀]`) is **not** used: the prescribed zero is obtained afterwards by
`IsMultiplierWith.replace_zero` (§4.3, §4.5).

**Constants, in the order fixed** (all depending only on `Cd`, and on `δ₀` from step 4 on). `lemma15` has the
quantifier order `∃ N₀(m), ∀ A K, ∃ B(m,A,K), ∀ δ N₁, ∃ c₀(δ,N₁)`, which is exactly what is needed.
1. `remark3 Cd` gives `L, a, A`, independent of the mass `s` of the cells (uniform form, scale `ρ_{s⁻¹μ'}`; not
   `remark3'`, whose constants depend on `s`).
2. `m := max(1, m₀, m₀')`, with `m₀, m₀'` the thresholds of `exists_multiplier_of_balancedCells Cd a` and
   `balancedCells_nearField Cd a` (the statements give `∃ m₀ : ℕ`, no lower bound; the `1` ensures `1 ≤ m`, as
   `isBalancedCells_of_partition` requires).
3. `lemma15 Cd m` gives `N₀ = N₀(m) ≥ 1`. Put `N := N₀`. With `A` from step 1 and `K := 1`, `lemma15` gives
   `B = B(m, A, 1) > 0`.
4. Scales.
   - `μ' := ofReal((2π)⁻¹)•μ` (cell mass measure) and `ν := ofReal(N⁻¹)•μ' = ofReal((2πN)⁻¹)•μ` (scale measure).
     Both are doubling with constant `Cd` (`IsDoublingMeasure.smul`). Write `ρ' := ρ_ν`.
   - `ρ ≤ ρ'` (`massRadius_antitone_measure` with `ν ≤ μ`, as `(2πN)⁻¹ ≤ 1`; its hypothesis `∃ r > 0, 1 ≤ ν(D(z,r))`
     holds by `IsDoublingMeasure.tendsto_measure_ball_atTop` for `ν`) and `ρ' ≤ A₀ρ` with `A₀ = A₀(Cd, N) ≥ 1` from
     `massRadius_smul_comparison Cd (2πN)⁻¹` (`ν = ofReal((2πN)⁻¹)•μ` by `smul_smul`, `ENNReal.ofReal_mul`).
   - `δ := min(a, δ₀/A₀) > 0` and `N₁ := N`; `lemma15` (whose `δ` and `N₁` come after `B`) gives `c₀ = c₀(δ, N) > 0`.
     No re-run of step 3 is needed.
5. `isBalancedCells_of_partition Cd (K := N)` (`μ' ≤ ofReal N • ν`; indeed `μ' = ofReal N • ν`) gives `E`.
   Corollary3 constants `Λ(s)` and `massRadius_comparison` constants for `ν`.
6. Density radius `R' := (A+B)Λ(A)` at scale `ρ'`, and near radius `L₀ := R' + 1`. `N_L` bounds the number of zeros in
   `D(z, L₀ρ'(z))`, by separation and doubling (`countRho_le Cd c₀` for `ν` and the `c₀`-separated `Z`, at
   `r = L₀ ≥ 1`). `C_nf := balancedCells_nearField … L₀`.

**Construction.**
- For `Λ₀` `δ₀`-separated for `μ`: since `ρ ≤ ρ' ≤ A₀ρ`, it is `δ₀/A₀`-separated for `ν`, and `IsRhoSeparatedWith.mono`
  lowers the constant to `δ = min(a, δ₀/A₀)`.
- `remark3 Cd` applied to `μ'` with `s := N` gives `R` with `IsQuasiSquarePartition μ' (ofReal N⁻¹ • μ') N L a A R`,
  i.e. `IsQuasiSquarePartition μ' ν N L a A R`.
- Apply `lemma15` (with `A`, `K = 1`, `δ`, `N₁ = N`) to:
  - reference measure `ν`;
  - centres `c_k := (R k).centre`, which are `a`-separated, hence `δ`-separated, at scale `ρ'`
    (`IsQuasiSquarePartition.separated`);
  - `α_k := μ'|R_k`, carried by `D̄(c_k, Aρ'(c_k))` (`subset_closedBall`), of mass `N = N + #∅` (`measure_eq`);
  - `Λ'_k := ∅` (so `#Λ'_k = 0 ≤ 1·N`), `N_k := N ∈ [N₀, N₁]`, and `Γ := Λ₀` (`δ`-separated for `ν`).
- This gives `Z_k` with `#Z_k = N`, `Z_k ⊆ D̄(c_k, Bρ'(c_k))`, the moments of `μ'|R_k` up to order `< m`, pairwise
  disjoint, disjoint from `Λ₀`, and `Λ₀ ∪ ⋃ Z_k` `c₀`-separated for `ν`.
- `isBalancedCells_of_partition` (with `μ := μ'`, reference `ν`, `K = N`, `B' := max A B ≥ A`, atoms `Z_k` within
  `B'ρ'(c_k)`, moments `∫_{R_k} ζ^j dμ' = Σ_{Z_k} w^j` for `j < m`) gives
  `IsBalancedCells ν a B' (max N 0) E m c (fun k ↦ μ'|R_k) 0 Z`.
- The hypothesis of `exists_multiplier_of_balancedCells` is
  `∫χ dμ = 2π∫χ dμ' = 2π Σ_k ∫_{R_k} χ dμ'`, by `IsQuasiSquarePartition.sum_restrict` and `integral_sum_measure`.
  It gives `g` entire, `g(w) = 0 ↔ w ∈ Z := atomSet Z`, simple zeros, and `log|g| = φ − cellSum` off `Z`.

**Avoidance and separation.**
- `Disjoint Z Λ₀` comes from `∀ k, Disjoint (Z k) Γ`.
- `Z ∪ Λ₀` is `c₀`-separated for `ν`, hence for `μ`, since `ρ ≤ ρ'`. The separation constant of the statement is
  `c₀`; then `Z` itself is `c₀`-separated for `μ` (`IsRhoSeparatedWith.mono`).

**Density.**
- Every `z` lies in some `R_k`, and `Z_k ≠ ∅`.
- For `x ∈ Z_k`: `|z − x| ≤ (A + B)ρ'(c_k) ≤ (A+B)Λ(A)ρ'(z) ≤ (A+B)Λ(A)A₀ρ(z)`. So `R := (A+B)Λ(A)A₀`. This also
  shows `d(z,Z) ≤ R'ρ'(z)` with `R' ≥ (A+B)Λ(A)`.

**Near field and bounds.** Let `z ∉ Z`.
- `balancedCells_nearField` gives `|cellSum(z) + Σ_{w ∈ Z ∩ D(z, L₀ρ'(z))} log(|z−w|/ρ'(z))| ≤ C_nf`.
- Since `log|g| − φ = −cellSum`:
  `|log|g(z)| − φ(z) − Σ_{w ∈ Z ∩ D(z,L₀ρ'(z))} log(|z − w|/ρ'(z))| ≤ C_nf`.
- Let `x*` be a nearest zero: `d := d(z,Z) = |z − x*| ≤ R'ρ'(z) < L₀ρ'(z)`. It exists because `Z ∩ D̄(z, R'ρ'(z))` is
  finite (`balancedCells_atomSet_finite`) and nonempty.
- **Upper.** Every other term is `log(|z−w|/ρ'(z)) < log L₀`, and there are at most `N_L` terms. So
  `Σ ≤ log(d/ρ'(z)) + N_L log⁺ L₀`.
- **Lower.** For `w ≠ x*` in the sum: `|z − w| ≥ |w − x*|/2 ≥ (c₀/2)max(ρ'(w),ρ'(x*))`. And `ρ'(w) ≥ ρ'(z)/Λ(L₀)`
  (corollary3). So each term is `≥ −ℓ := log(c₀/(2Λ(L₀)))` (or `0` if this is positive), and
  `Σ ≥ log(d/ρ'(z)) − N_L ℓ`.
- **Convert.** `ρ ≤ ρ' ≤ A₀ρ` gives `|log(d/ρ'(z)) − log(d/ρ(z))| ≤ log A₀`.
- Hence `|log|g(z)| − φ(z) − log(d/ρ(z))| ≤ C_nf + N_L(log⁺L₀ + ℓ) + log A₀ =: log C`.
- For `z ∈ Z` both sides of the multiplier bounds vanish (`infDist_zero_of_mem`). This proves
  `IsMultiplierWith φ μ C R δ g`.

**Counting bound.** Every cell `k` has exactly `N = (2π)⁻¹μ(R_k)` zeros (`#Z_k = N`), all in
`S_k := D̄(c_k, B'ρ'(c_k)) ⊇ R_k`, with `B' := max(A,B)`. Moreover `S_k ⊆ D̄(c_k, Tρ(c_k))` with `T := B'A₀`.

Apply M05's `corollary10 Cd T` to `μ`, the cover `R_k`, the sets `S_k` and the centres `c_k`. It gives `A₁, δ₁` such that,
with `ε₁(s) := A₁(1 + s)^{1−δ₁}`:
`⋃_{S_k ∩ D^s(z) ≠ ∅} S_k ⊆ D^{s+ε₁(s)}(z)` and `D^{s−ε₁(s)}(z) ⊆ ⋃_{S_k ⊆ D^s(z)} R_k`.

Let `κ := 1 − δ₁` and `C₁ := 1 + 2^κ A₁`. Fix `z`, `t ≥ 0`. The counting uses disjoint unions (`Measure.count`,
`measure_iUnion`), `μ(R_k) = 2πN`, and `ofReal(1/2π)·ofReal(2πN) = N`.
- **Lower bound.** Cells with `S_k ⊆ D^t(z)` have all `N` zeros in `D̄^t(z)`. So
  `#(Z ∩ D̄^t(z)) ≥ (2π)⁻¹ μ(⋃_{S_k ⊆ D^t(z)} R_k) ≥ (2π)⁻¹ μ(D^{t − ε₁(t)}(z))`.
  Monotonicity in the radius finishes, since `ε₁(t) ≤ C₁(1+t)^κ`.
- **Upper bound.**
  - A cell with a zero in `D̄^t(z)` meets `D^{t+1}(z)`. So
    `#(Z ∩ D̄^t(z)) ≤ (2π)⁻¹ μ(⋃_{S_k ∩ D^{t+1}(z) ≠ ∅} R_k) ≤ (2π)⁻¹μ(D^{t+1+ε₁(t+1)}(z))`.
  - And `1 + ε₁(t+1) ≤ (1+t)^κ + 2^κA₁(1+t)^κ = C₁(1+t)^κ`.

(Without `corollary10`, the two inclusions follow directly: for `ζ ∈ S_k`, `ρ(c_k) ≲ ρ(ζ)` by corollary3, and
`ρ(ζ) ≲ ρ(z)(1+t)^{1−δ_c}` by `massRadius_comparison`.)

### 4.2 `exists_countRho_ge`

- Take `γ, A_γ` from `measure_rhoBall_bounds`.
- Choose `s₀ := max(1, (2πMA_γ)^{1/γ})`, so `(2π)⁻¹A_γ⁻¹ s₀^γ ≥ M`.
- Since `κ < 1`, `t − C₁(1+t)^κ → ∞`. Explicitly, `r := max(2s₀ + 1, (2|C₁|)^{1/(1−κ)}) > 0` works for every `κ < 1`:
  `(1+r)^{1−κ} ≥ r^{1−κ} ≥ 2|C₁|` (`Real.rpow_le_rpow`, `1 − κ > 0`), so `|C₁|(1+r)^κ ≤ (1+r)/2`
  (`Real.rpow_add`: `(1+r)^κ (1+r)^{1−κ} = 1+r`), hence `r − C₁(1+r)^κ ≥ r − (1+r)/2 = (r−1)/2 ≥ s₀`.
- Then `μ(D^{r − C₁(1+r)^κ}(z)) ≥ μ(D^{s₀}(z)) ≥ A_γ⁻¹ s₀^γ` (monotonicity in the radius, `massRadius_nonneg`; for
  `s₀ ≥ 1`, `γ ≤ 1` the minimum in `measure_rhoBall_bounds` is `s₀^γ`), so the hypothesis at `t = r` gives
  `countRho μ Z z r ≥ M` (in `ℝ≥0∞`, then in `ℕ∞` via `ENat.toENNReal_le`).
- `r` depends only on `(Cd, C₁, κ, M)`.

### 4.3 `IsMultiplierWith.replace_zero`

Setting: `g` multiplier `(C,R,δ)`, `a ∈ Z`, `|w − a| ≤ Kρ(a)`, `g w = 0 → w = a`, and `Z̃ := insert w (Z ∖ {a})`
`δ'`-separated. Let `g̃(z) := (z − w)·dslope g a z` and `s := ρ(a)`.
- **Entire:** `dslope g a` is entire (`differentiableOn_dslope` on `univ`), and so is `g̃`.
- **Zeros.** For `z ≠ a`, `dslope g a z = g(z)/(z − a)` (`dslope_of_ne`, `slope`, `g(a) = 0`); `dslope g a a = g'(a) ≠ 0`
  (`norm_deriv_bounds`, §4.4). Hence `Z(g̃) = Z̃`, using `w ∉ Z ∖ {a}`.
- **Density.**
  - If the zero of `g` nearest to `z` (within `Rρ(z)`) is not `a`, it lies in `Z̃`.
  - Otherwise `|z − w| ≤ Rρ(z) + Ks`, and `s ≤ ρ(z) + |z − a| ≤ (1+R)ρ(z)`.
  - So `R' := R + K(1+R)` works.
- **Bounds.** By continuity of both sides (`φ`, `ρ`, `d(·,Z̃)` and `g̃` are continuous), it suffices to treat `z ∉ {a}`.
  - Then `|g̃(z)| = |g(z)||z−w|/|z−a|`.
  - Write `|g̃(z)| ρ(z)e^{−φ(z)}/d(z,Z̃) = [|g(z)|ρe^{−φ}/d(z,Z)] · G(z)` with
    `G(z) := (d(z,Z)/|z−a|)·(|z−w|/d(z,Z̃))`. The first factor lies in `[C⁻¹, C]`.
  - When `d(z,Z) = 0` or `d(z,Z̃) = 0`, use the original inequalities directly.
  - **Far region, `|z − a| ≥ 2Ks`.**
    - `|z − w|/|z − a| ∈ [1/2, 3/2]`.
    - With `Z' := Z ∖ {a}`: `d(z,Z) = min(d(z,Z'), |z−a|)` and `d(z,Z̃) = min(d(z,Z'), |z−w|)`.
    - Hence `d(z,Z) ≤ 2d(z,Z̃)` and `d(z,Z̃) ≤ (3/2)d(z,Z)`, and `G ∈ [1/3, 3]`.
  - **Near region, `|z − a| < 2Ks`.** Here `|z − w| ≤ 3Ks`, and `ρ(w) ≥ s/Λ(K)` (corollary3).
    - *Upper bound on `G`.*
      - If `w` is a nearest point of `Z̃` to `z`: `G = d(z,Z)/|z−a| ≤ 1`.
      - Otherwise let `λ' ∈ Z'` be nearest, with `|z − λ'| ≤ |z − w|`. Separation of `Z` gives
        `|λ' − a| ≥ δ max(ρ(λ'), s) ≥ δs`.
      - If `|z−λ'| ≥ δs/2`: `G ≤ 1·|z−w|/|z−λ'| ≤ 3Ks/(δs/2) = 6K/δ`.
      - If `|z − λ'| < δs/2`: then `|z−a| ≥ δs/2` and `d(z,Z) ≤ |z−λ'|`, so `G ≤ |z−w|/|z−a| ≤ 6K/δ`.
    - *Upper bound on `G⁻¹ = (d(z,Z̃)/|z−w|)·(|z−a|/d(z,Z))`.* The same argument with roles exchanged:
      - if `a` is nearest in `Z`, `G⁻¹ ≤ 1`;
      - otherwise `λ' ∈ Z'` is nearest. Separation of `Z̃` gives `|λ' − w| ≥ δ'ρ(w) ≥ δ's/Λ(K)`, and the two
        sub-cases give `G⁻¹ ≤ 2Ks/(δ's/(2Λ(K))) = 4KΛ(K)/δ'`.
  - So `G ∈ [G₀⁻¹, G₀]` with `G₀ := max(3, 6K/δ, 4KΛ(K)/δ')`, and `C' := C G₀`.

### 4.4 `IsMultiplierWith.norm_deriv_bounds`

- Let `a ∈ Z`, `s := ρ(a) > 0` (`hφ`, `massRadius_pos`). For `0 < |z − a| < (δ/2)s`, `d(z,Z) = |z − a|`: any other zero
  `λ'` has `|λ' − a| ≥ δs`, so `|z − λ'| > δs/2`.
- Dividing the multiplier bounds by `|z − a|`:
  `C⁻¹e^{φ(z)}/ρ(z) ≤ |dslope g a z| ≤ Ce^{φ(z)}/ρ(z)`, using `g(z)/(z−a) = dslope g a z`.
- Let `z → a` along `𝓝[≠] a`:
  - `dslope g a` is continuous at `a` (`continuousAt_dslope_same`, `g` differentiable), with value `g'(a)`;
  - `φ` and `ρ` are continuous, and `ρ(a) > 0`;
  - `le_of_tendsto` (the punctured neighbourhood filter is `NeBot` in `ℂ`) gives the bounds at `a`.

### 4.5 `theorem17_uniform` and `theorem17`

**`theorem17_uniform`.**
- `theorem17_strong Cd 1 one_pos` with `Λ₀ = ∅` (trivially separated) gives a multiplier `g₀` with constants `(C,R,δ)`.
- **Nearest zero.** Given `z₀`, the set `Z₀ ∩ D̄(z₀, Rρ(z₀))` is nonempty (density) and compact (closed: zero set of a
  continuous function). `IsCompact.exists_isMinOn` gives `a` minimising `|z₀ − ·|` over `Z₀`.
- **Hypotheses of `replace_zero`** with `w = z₀`:
  - `K := R Λ(R)`: since `ρ(z₀) ≤ Λ(R)ρ(a)` (corollary3), `|z₀ − a| ≤ Rρ(z₀) ≤ Kρ(a)`;
  - `g₀ z₀ = 0 → z₀ = a`, since then `|z₀ − a| = 0` by minimality;
  - `insert z₀ (Z₀ ∖ {a})` is `δ'`-separated with `δ' := δ/(2+δ)`.
- **Proof of the separation.** For `λ ∈ Z₀ ∖ {a}`:
  - `|z₀ − λ| ≥ |z₀ − a|` by minimality, so `|λ − a| ≤ 2|z₀ − λ|`, hence `|z₀ − λ| ≥ (δ/2)max(ρ(λ),ρ(a))`;
  - `ρ(z₀) ≤ ρ(a) + |z₀ − a|` (Lipschitz), so `max(ρ(λ),ρ(z₀)) ≤ max(ρ(λ),ρ(a)) + |z₀−λ| ≤ (2/δ + 1)|z₀−λ|`;
  - pairs inside `Z₀ ∖ {a}` are `δ ≥ δ'` separated.
- `replace_zero Cd C R δ K δ'` gives `(C', R')`, and `g := (z − z₀)·dslope g₀ a z` vanishes at `z₀`.

**`theorem17`.** Obtain `Cd` from `hφ.doubling`. `theorem17_uniform Cd` gives `g`. Then `IsRhoSeparated` follows from
`IsRhoSeparatedWith` with `δ > 0` (`isRhoSeparated_iff`), and the remaining fields are those of `IsMultiplierWith`.

### 4.5′ For M14: `IsMultiplierWith.isRhoSeparated`, `exists_isMultiplierWith_iff`, `theorem17_counting`

**`IsMultiplierWith.isRhoSeparated`.** `⟨δ, hδ, hg.separated⟩`: `IsRhoSeparated μ Z` is by definition
`∃ δ > 0, ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → δ·max(ρ(a),ρ(b)) ≤ |a − b|`, and the inner formula is `IsRhoSeparatedWith μ δ Z`
(or use `isRhoSeparated_iff`).

**`exists_isMultiplierWith_iff`** (no hypotheses).
- `→`: from `⟨C, R, δ, hC, hδ, hg⟩`: `hg.differentiable`; `hg.isRhoSeparated hδ`; `⟨R, hg.dense⟩`;
  `⟨C, hC, fun z ↦ ⟨hg.le_norm z, hg.norm_le z⟩⟩`.
- `←`: from `⟨hd, ⟨δ, hδ, hsep⟩, ⟨R, hR⟩, ⟨C, hC, hb⟩⟩` build `⟨C, R, δ, hC, hδ, ⟨hd, hsep, hR, fun z ↦ (hb z).1,
  fun z ↦ (hb z).2⟩⟩` (`isRhoSeparated_iff` if the definitional unfolding is not accepted).

So the unbundled multiplier property (the four conjuncts of the right-hand side) is equivalent to
`∃ C R δ, 0 < C ∧ 0 < δ ∧ IsMultiplierWith φ μ C R δ g`.

**`theorem17_counting`.** Obtain `Cd` from `hφ.doubling` and apply `theorem17_strong Cd 1 one_pos`, which gives
`C, R, δ, C₁, κ` with `0 < κ < 1`, and then, for `(φ, μ)` and `Λ₀ := ∅` (`IsRhoSeparatedWith μ 1 ∅` is vacuous), a
multiplier `g` with the counting bound
`(1/2π)μ(D^{t−ε(t)}(z)) ≤ #(Z ∩ D̄^t(z)) ≤ (1/2π)μ(D^{t+ε(t)}(z))` for `t ≥ 0`, `ε(t) := C₁(1+t)^κ`.
Take this `g` with `(C, R, δ)`. Given `θ > 0`, let `t₀ := max(1, (2^κC₁/θ)^{1/(1−κ)}) > 0`. For `t ≥ t₀`:
- `(1 + t)^κ ≤ (2t)^κ = 2^κ t^κ` (`t ≥ 1`, `Real.rpow_le_rpow`, `Real.mul_rpow`), and
  `t^{1−κ} ≥ t₀^{1−κ} ≥ 2^κC₁/θ`, so `ε(t) ≤ 2^κC₁t^κ ≤ θ t^{1−κ}t^κ = θt` (`Real.rpow_add`).
- Hence `(1 − θ)t ≤ t − ε(t)` and `t + ε(t) ≤ (1 + θ)t`.
- **Monotonicity in the radius.** `r ↦ μ(D^r(z)) = μ(ball z (rρ(z)))` is monotone, because `ρ(z) ≥ 0`
  (`massRadius_nonneg`; `ball_subset_ball`, `measure_mono`; for negative radii the ball is empty).
- Lower bound: `criticalDensity·μ(D^{(1−θ)t}(z)) ≤ ofReal(1/2π)·μ(D^{t−ε(t)}(z)) ≤ #(Z ∩ D̄^t(z))`;
  upper bound: `#(Z ∩ D̄^t(z)) ≤ ofReal(1/2π)·μ(D^{t+ε(t)}(z)) ≤ criticalDensity·μ(D^{(1+θ)t}(z))`.
  `criticalDensity = ofReal(1/(2π))` by definition (`rfl`), and `mul_le_mul_right` (in this Mathlib:
  `b ≤ c → a * b ≤ a * c`; or `gcongr`) transfers the monotonicity.

### 4.6 `theorem18_strong`

**Setup.**
- `ν := ENNReal.ofReal ε • μ`, weight `εφ`. Then `IsDoublingWeight (εφ) ν` (`IsDoublingWeight.const_mul`, M02)
  and `IsDoublingWith ν Cd` (`isDoublingWith_smul`).
- `A_ε ≥ 1` from `massRadius_smul_comparison Cd ε`: `A_ε⁻¹ρ_μ ≤ ρ_ν ≤ A_ερ_μ`.
- `theorem17_strong Cd 1 one_pos` gives `(C_h, R_h, δ_h, C₁, κ)`. Apply it to `(εφ, ν)` with `Λ₀ := {η}`
  (`IsRhoSeparatedWith ν 1 {η}` holds trivially). This gives `h` with:
  - `IsMultiplierWith (εφ) ν C_h R_h δ_h h`;
  - `η ∉ Z(h)`, and `Z(h) ∪ {η}` `δ_h`-separated. Hence `c_hρ_ν(η) ≤ |σ − η|` for every zero `σ`, with `c_h := δ_h`;
  - the counting bound.
- `exists_countRho_ge Cd C₁ κ hκ m` (`hκ : κ < 1` from `theorem17_strong`) gives `r_m`; applied to `ν`
  (`IsDoublingMeasure ν Cd`), `Z(h)` and `η` with the lower counting bound, `#(Z(h) ∩ D̄_ν^{r_m}(η)) ≥ m`. Choose a finite `S ⊆ Z(h)` with
  `#S = m`, `|σ − η| ≤ r_mρ_ν(η)` for `σ ∈ S` (`Set.exists_subset_encard_eq`, then `Set.Finite.toFinset`).

**The function.**
- `h` vanishes on `S`, so `h = Π_{σ∈S}(z − σ) · Q` with `Q` entire. Proof by induction on `S` with `dslope`: if `F`
  vanishes on `insert σ S'` then `dslope F σ` vanishes on `S'` (`dslope_of_ne`, `σ ∉ S'`), and
  `F = (z−σ)·dslope F σ` (`sub_smul_dslope`). This is a private auxiliary lemma of `Peak.lean` (§8), not part of
  the frozen interface.
- `Q(η) ≠ 0`: `h(η) ≠ 0`, since `d(η, Z) ≥ c_hρ_ν(η) > 0` and the lower multiplier bound applies.
- Put `P := Q/Q(η)`, so `P(η) = 1`.

**Two estimates of `Q(η)`.** Use `d(η,Z) ∈ [c_hρ_ν(η), R_hρ_ν(η)]` and `|η − σ| ∈ [c_hρ_ν(η), r_mρ_ν(η)]`:
- `|Q(η)| ≥ C_h⁻¹c_h e^{εφ(η)} (r_mρ_ν(η))^{−m}`;
- `|Q(η)| ≤ C_hR_h e^{εφ(η)} (c_hρ_ν(η))^{−m}`.

**Upper bound.**
- For `z ∉ S`: `|Q(z)| ≤ C_h e^{εφ(z)} (d(z,Z)/ρ_ν(z)) / Π|z − σ|`, so
  `|P(z)| ≤ C_h²c_h⁻¹ r_m^m e^{ε(φ(z)−φ(η))} Φ(z)`, with `Φ(z) := (d(z,Z)/ρ_ν(z)) ρ_ν(η)^m / Π_{σ∈S}|z−σ|`.
- Points of `S` are handled by continuity.
- Let `B := 2max(r_m,1)`, `q_ν := |z−η|/ρ_ν(η)`.
- **Case `q_ν ≥ B`.**
  - `|z − σ| ≥ |z−η| − r_mρ_ν(η) ≥ |z−η|/2`, and `d(z,Z)/ρ_ν(z) ≤ R_h`.
  - So `Φ ≤ R_h 2^m q_ν^{−m} ≤ R_h 4^m (1+q_ν)^{−m}`, since `1 + q_ν ≤ 2q_ν`.
- **Case `q_ν < B`.**
  - If `m = 0`, `Φ ≤ R_h`. Otherwise let `σ* ∈ S` minimise `|z − σ|`; `d(z,Z) ≤ |z − σ*|`, so
    `Φ ≤ (ρ_ν(η)/ρ_ν(z)) ρ_ν(η)^{m−1}/Π_{σ≠σ*}|z − σ|`.
  - For `σ ≠ σ*` in `S`: `|z−σ| ≥ |σ − σ*|/2 ≥ (δ_h/2)ρ_ν(σ) ≥ (δ_h/2)ρ_ν(η)/Λ(r_m)`, and
    `ρ_ν(z) ≥ ρ_ν(η)/Λ(B)` (corollary3 for `ν`).
  - So `Φ ≤ Λ(B)(2Λ(r_m)/δ_h)^{m−1} ≤ Λ(B)(2Λ(r_m)/δ_h)^{m−1}(1+B)^m (1+q_ν)^{−m}`.
- **Conversion to `ρ_μ`.** `ρ_ν(η) ≤ A_ερ_μ(η)` gives `1 + q_ν ≥ (1 + q_μ)/A_ε`, so
  `(1 + q_ν)^{−m} ≤ A_ε^m(1 + q_μ)^{−m}`.
- `C := C_h²c_h⁻¹r_m^m A_ε^m max(R_h4^m, Λ(B)(2Λ(r_m)/δ_h)^{m−1}(1+B)^m)`.

**Lower bound.** `r := c_h/(2A_ε)`. For `z ∈ D_μ^r(η)`:
- `|z − η| < rρ_μ(η) ≤ (c_h/2)ρ_ν(η)`;
- so `d(z,Z) ≥ (c_h/2)ρ_ν(η)`, `ρ_ν(z) ≤ (1 + c_h/2)ρ_ν(η)` and `|z − σ| ≤ (c_h/2 + r_m)ρ_ν(η)`;
- hence `|Q(z)| ≥ C_h⁻¹e^{εφ(z)} (c_h/2)/(1 + c_h/2) · ((c_h/2 + r_m)ρ_ν(η))^{−m}`;
- with the upper estimate of `|Q(η)|`: `|P(z)| ≥ c e^{ε(φ(z)−φ(η))}`, where
  `c := C_h⁻²R_h⁻¹(c_h/2)/(1 + c_h/2)·(c_h/(c_h/2 + r_m))^m`.

All constants depend only on `(Cd, ε, m)`.

### 4.7 `theorem18`

- Obtain `Cd` from `hφ.doubling`; `theorem18_strong Cd ε hε m` gives `C`. Take `C' := 2C`.
- For `q ≥ 0`: if `m ≥ 1`, `1 + q^m = 1^m + q^m ≤ (1+q)^m` (`pow_add_pow_le zero_le_one hq hm`, with
  `hm : m ≠ 0`), so `C/(1+q)^m ≤ C/(1+q^m) ≤ 2C/(1+q^m)`.
- If `m = 0`: `(1+q)^0 = 1` and `1 + q^0 = 2`, so `C = 2C/2`.

### 4.8 `remark6_uniform` and `remark6`

**Constants.**
- `m₀, C_σ(·)` from `lemma5b_sigma Cd`. Let `M := ⌈m₀⌉₊` and `C_σ := C_σ(M)`, so
  `∫ (1 + |z−ζ|/ρ(z))^{−M} dσ(ζ) ≤ C_σ` for every `z`.
- `C_P` from `theorem18_strong Cd 1 one_pos M`.
- `C₀` from `norm_le_fockNorm Cd`.
- `c₀ := (C_P max(1, C_σ))⁻¹` and `C := max(C₀, c₀⁻¹)`.

**Upper bound.** `norm_le_fockNorm`, using `MemFock → Differentiable` and `C ≥ C₀`.

**Lower bound.** Let `f := c₀ e^{φ(z)} P_z`, with `P_z` the peak function at `η = z`. Then
`|f(ζ)|e^{−φ(ζ)} ≤ c₀C_P(1 + |ζ − z|/ρ(z))^{−M}`.
- `p = ∞`: `fockNorm ≤ c₀C_P ≤ 1`.
- `p < ∞`, `p' = p.toReal ≥ 1`: `(1+q)^{−Mp'} ≤ (1+q)^{−M}`, so
  `∫ (|f|e^{−φ})^{p'} dσ ≤ (c₀C_P)^{p'} C_σ`, hence `fockNorm ≤ c₀C_P C_σ^{1/p'} ≤ c₀C_P max(1,C_σ) = 1`.
- `|f(z)| = c₀e^{φ(z)} ≥ C⁻¹e^{φ(z)}`, and `MemFock` holds (`f` entire, norm `≤ 1 < ∞`).

**`remark6`.** Obtain `Cd` from `hφ.doubling` and specialise.

---

## 5. Lean statements (verbatim copies of the scaffold files)

### 5.1 `MarcoMassanedaOrtega/Multiplier.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Local
import MarcoMassanedaOrtega.Discretization

/-!
# M09 — The multiplier (paper, Theorem 17, pp. 880–881)

Blueprint: `blueprint/M09_Multiplier.md`.

* `IsMultiplierWith φ μ C R δ g`: `g` is a multiplier for `φ` with explicit constants: entire,
  zero set `ρ`-separated (`δ`) and `ρ`-dense (`R`), `|g| ≃ e^φ d(·, Z(g))/ρ` (`C`).
* `theorem17_strong`: the uniform construction (constants depending only on `Cd` and the
  separation `δ₀` of `Λ₀`), with zeros avoiding a given separated set `Λ₀`, `Z ∪ Λ₀` separated,
  and the counting bound
  `(1/2π) μ(D^{t - ε(t)}(z)) ≤ #(Z ∩ D̄^t(z)) ≤ (1/2π) μ(D^{t + ε(t)}(z))`,
  `ε(t) = C₁ (1 + t)^κ`, `κ < 1` (used by Lemma 37 and by §8).
* `IsMultiplierWith.replace_zero`: moving one zero; `theorem17_uniform` (prescribed zero `z₀`,
  uniform constants); `theorem17` (the main statement).
* `IsMultiplierWith.norm_deriv_bounds`: `|g'(λ)| ≃ e^{φ(λ)}/ρ(λ)` at the zeros (used by
  Lemma 38).
* `exists_countRho_ge`: a lower counting bound gives `#(Z ∩ D̄^r(z)) ≥ M` for some `r = r(M)`
  (used by Theorem 18).
* For §4 (M14): `IsMultiplierWith.isRhoSeparated`, `exists_isMultiplierWith_iff` (the bundled
  form with some constants `C, δ > 0` is equivalent to the unbundled fields of `theorem17`), and
  `theorem17_counting` (a multiplier whose zero set has the counting bound
  `(1/2π) μ(D^{(1-θ)t}(z)) ≤ #(Z ∩ D̄^t(z)) ≤ (1/2π) μ(D^{(1+θ)t}(z))` for `t ≥ t₀(θ)`; nets).

The construction uses the partitions of M05 (`Partition.lean`) and the cell-potential machinery
of M06 (`CellPotentials.lean`, `Discretization.lean`); the exact interface is listed in the
blueprint, §"Interface: needed from other modules".
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-- `g` is a **multiplier** for the weight `φ` (paper, Theorem 17 and p. 880), with explicit
constants: `g` is entire, its zero set `Z(g)` is `ρ`-separated with constant `δ` and `ρ`-dense
(`d(z, Z(g)) ≤ R ρ(z)`), and `C⁻¹ e^{φ(z)} d(z, Z(g))/ρ(z) ≤ |g(z)| ≤ C e^{φ(z)} d(z, Z(g))/ρ(z)`.
-/
structure IsMultiplierWith (φ : ℂ → ℝ) (μ : Measure ℂ) (C R δ : ℝ) (g : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ g
  separated : IsRhoSeparatedWith μ δ {w | g w = 0}
  dense : ∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z
  le_norm : ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖
  norm_le : ∀ z, ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z))

/-! ## Auxiliary lemmas -/

/-! Helpers shared with `Peak.lean` (namespace `MMO.M09`). -/

namespace M09

/-- A continuous inequality that holds off a countable set holds everywhere. -/
theorem le_of_forall_notMem_countable {f₁ f₂ : ℂ → ℝ} (h₁ : Continuous f₁)
    (h₂ : Continuous f₂) {S : Set ℂ} (hS : S.Countable) (h : ∀ z ∉ S, f₁ z ≤ f₂ z) (z : ℂ) :
    f₁ z ≤ f₂ z := by
  …

/-- `g(z) = (z - a) · dslope g a z` at a zero `a` of `g`. -/
theorem eq_sub_mul_dslope {g : ℂ → ℂ} {a : ℂ} (ha : g a = 0) (z : ℂ) :
    g z = (z - a) * dslope g a z := by
  …

/-- The divided difference of an entire function is entire. -/
theorem differentiable_dslope {g : ℂ → ℂ} (hg : Differentiable ℂ g) (a : ℂ) :
    Differentiable ℂ (dslope g a) :=
  differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 hg.differentiableOn)

end M09

/-- Monotonicity of `r ↦ μ(D^r(z))`. -/
private theorem measure_rhoBall_mono_radius (μ : Measure ℂ) (z : ℂ) {r r' : ℝ} (h : r ≤ r') :
    μ (rhoBall μ z r) ≤ μ (rhoBall μ z r') :=
  measure_mono (ball_subset_ball (mul_le_mul_of_nonneg_right h (massRadius_nonneg μ z)))

/-- The zero set of a multiplier with `δ > 0` is `ρ`-separated. -/
theorem IsMultiplierWith.isRhoSeparated {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hδ : 0 < δ) : IsRhoSeparated μ {w | g w = 0} :=
  ⟨δ, hδ, hg.separated⟩

/-- The constant of a multiplier (with `δ > 0`) is positive. -/
private theorem IsMultiplierWith.const_pos {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) (hδ : 0 < δ) :
    0 < C := by
  …

/-- **Bundled and unbundled multipliers**: `IsMultiplierWith` for some constants `C, δ > 0` is
equivalent to the fields of `theorem17` without the prescribed zero (entire, `ρ`-separated and
`ρ`-dense zero set, `|g| ≃ e^φ d(·, Z(g))/ρ`), the form in which §4 (M14) uses multipliers. -/
theorem exists_isMultiplierWith_iff {φ : ℂ → ℝ} {μ : Measure ℂ} {g : ℂ → ℂ} :
    (∃ C R δ : ℝ, 0 < C ∧ 0 < δ ∧ IsMultiplierWith φ μ C R δ g) ↔
      Differentiable ℂ g ∧ IsRhoSeparated μ {w | g w = 0} ∧
        (∃ R : ℝ, ∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ z,
          C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖ ∧
            ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) := by
  …

/-- **Derivative of a multiplier at its zeros**: `|g'(a)| ≃ e^{φ(a)}/ρ(a)` (paper, p. 902,
"the growth condition of the multiplier gives `|f'(λ)| ≃ e^{φ(λ)}/ρ(λ)`"). -/
theorem IsMultiplierWith.norm_deriv_bounds {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ}
    {g : ℂ → ℂ} (hg : IsMultiplierWith φ μ C R δ g) (hφ : IsDoublingWeight φ μ) (hδ : 0 < δ)
    {a : ℂ} (ha : g a = 0) :
    C⁻¹ * (Real.exp (φ a) / massRadius μ a) ≤ ‖deriv g a‖ ∧
      ‖deriv g a‖ ≤ C * (Real.exp (φ a) / massRadius μ a) := by
  …

/-- **Many points in large discs** (paper, proof of Theorem 18, "for each `M` there exists `r`
such that `#(Σ ∩ B(λ, r)) ≳ M`"): a lower counting bound as in `theorem17_strong` gives
`#(Z ∩ D̄^r(z)) ≥ M` with `r = r(Cd, C₁, κ, M)`. -/
theorem exists_countRho_ge (Cd : ℝ≥0) (C₁ κ : ℝ) (hκ : κ < 1) (M : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (Z : Set ℂ) (z : ℂ),
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal (1 / (2 * Real.pi)) *
          μ (rhoBall μ z (t - C₁ * (1 + t) ^ κ)) ≤ (countRho μ Z z t : ℝ≥0∞)) →
        (M : ℕ∞) ≤ countRho μ Z z r := by
  …

/-- Separation transfers between measures with comparable mass radii. -/
private theorem IsRhoSeparatedWith.of_massRadius_le {μ ν : Measure ℂ} {δ K : ℝ} {S : Set ℂ}
    (h : IsRhoSeparatedWith ν δ S) (hδ : 0 ≤ δ) (hK : 0 < K)
    (hρ : ∀ z, massRadius μ z ≤ K * massRadius ν z) : IsRhoSeparatedWith μ (δ / K) S := by
  …

/-- Theorem 17 (strong form): the multiplier bounds for `μ` from those for the rescaled
measure `ν` (comparable radii). -/
private theorem theorem17_strong_fields {φ : ℂ → ℝ} {μ ν : Measure ℂ} {g : ℂ → ℂ} {S : Set ℂ}
    {Cg Rg A₀ : ℝ} (hρ : ∀ z, 0 < massRadius μ z) (hCg : 0 < Cg) (hA₀0 : 0 < A₀)
    (hρν : ∀ z, A₀⁻¹ * massRadius μ z ≤ massRadius ν z ∧
      massRadius ν z ≤ A₀ * massRadius μ z) (hν : ∀ z, 0 < massRadius ν z)
    (hgdense : ∀ z, ∃ w ∈ S, dist z w ≤ Rg * massRadius ν z)
    (hgb : ∀ z, Cg⁻¹ * (Real.exp (φ z) * (infDist z S / massRadius ν z)) ≤ ‖g z‖ ∧
      ‖g z‖ ≤ Cg * (Real.exp (φ z) * (infDist z S / massRadius ν z))) :
    (∀ z, ∃ w ∈ S, dist z w ≤ (max Rg 0 * A₀ + 1) * massRadius μ z) ∧
      (∀ z, (Cg * A₀)⁻¹ * (Real.exp (φ z) * (infDist z S / massRadius μ z)) ≤ ‖g z‖) ∧
      ∀ z, ‖g z‖ ≤ Cg * A₀ * (Real.exp (φ z) * (infDist z S / massRadius μ z)) := by
  …

/-- Theorem 17 (strong form), counting bound: each cell `R_k` carries as many zeros as its mass
(`μ'(R_k) = N`), and unions of cells compare with discs (Corollary 10). -/
private theorem theorem17_strong_count {μ μ' ν : Measure ℂ} {Gset : Set ℂ} {Rb : ℕ → Set ℂ}
    {Z : ℕ → Finset ℂ} {A₁ C₁ κ B' A₀ : ℝ} {c : ℕ → ℂ} (hρ : ∀ z, 0 < massRadius μ z)
    (hκ0 : 0 < κ) (hA₁ : 0 < A₁) (hC₁ : C₁ = 1 + 2 ^ κ * A₁)
    (hkey : ∀ I : Set ℕ, Measure.count (⋃ k ∈ I, (Z k : Set ℂ)) = μ' (⋃ k ∈ I, Rb k))
    (hcount_eq : ∀ z t, (countRho μ Gset z t : ℝ≥0∞) =
      Measure.count (Gset ∩ rhoClosedBall μ z t))
    (hZset : Gset = atomSet Z) (hμ'_def : μ' = ENNReal.ofReal (1 / (2 * Real.pi)) • μ)
    (hB' : 0 < B') (hρν : ∀ z, massRadius ν z ≤ A₀ * massRadius μ z)
    (hRB : ∀ k, Rb k ⊆ closedBall (c k) (B' * massRadius ν (c k)))
    (hZB : ∀ k, ∀ w ∈ Z k, dist w (c k) ≤ B' * massRadius ν (c k)) (hRuniv : (⋃ k, Rb k) = univ)
    (hcor : ∀ (R S : ℕ → Set ℂ) (c : ℕ → ℂ), (⋃ k, R k) = univ → (∀ k, R k ⊆ S k) →
      (∀ k, S k ⊆ closedBall (c k) (B' * A₀ * massRadius μ (c k))) → ∀ (z : ℂ) (s : ℝ), 0 ≤ s →
      (⋃ k ∈ {k | (S k ∩ rhoBall μ z s).Nonempty}, S k) ⊆
          rhoBall μ z (s + A₁ * (1 + s) ^ κ) ∧
        rhoBall μ z (s - A₁ * (1 + s) ^ κ) ⊆ ⋃ k ∈ {k | S k ⊆ rhoBall μ z s}, R k)
    (z : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (1 / (2 * Real.pi)) * μ (rhoBall μ z (t - C₁ * (1 + t) ^ κ)) ≤
        (countRho μ Gset z t : ℝ≥0∞) ∧
      (countRho μ Gset z t : ℝ≥0∞) ≤
        ENNReal.ofReal (1 / (2 * Real.pi)) * μ (rhoBall μ z (t + C₁ * (1 + t) ^ κ)) := by
  …

/-- Theorem 17 (strong form): the distributional identity `∫ χ dμ = 2π ∑_k ∫ χ d(μ'|R_k)` for the
rescaled measure `μ' = (2π)⁻¹ μ` and a partition `(R_k)`. -/
private theorem theorem17_strong_hlap {μ μ' : Measure ℂ} {Rb : ℕ → Set ℂ}
    [IsLocallyFiniteMeasure μ'] (h2π : 0 < 1 / (2 * Real.pi))
    (hμ'_def : μ' = ENNReal.ofReal (1 / (2 * Real.pi)) • μ)
    (hsum : Measure.sum (fun k ↦ μ'.restrict (Rb k)) = μ') :
    ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      ∫ ζ, χ ζ ∂μ = 2 * Real.pi * ∑' k, (∫ ζ, χ ζ ∂((fun k ↦ μ'.restrict (Rb k)) k) -
        ∫ ζ, χ ζ ∂((0 : ℕ → Measure ℂ) k)) := by
  …

/-- Theorem 17 (strong form): comparison of the radii of `μ` and of `ν = c₂ μ`. -/
private theorem theorem17_strong_rescale {μ ν : Measure ℂ} {A₀ : ℝ} (hA₀0 : 0 < A₀)
    (hρν : ∀ z, A₀⁻¹ * massRadius μ z ≤ massRadius ν z ∧
      massRadius ν z ≤ A₀ * massRadius μ z) :
    ∀ z, massRadius μ z ≤ A₀ * massRadius ν z := fun z ↦ by
  have h := (hρν z).1
  rw [inv_mul_le_iff₀ hA₀0] at h
  exact h

/-- Theorem 17 (strong form): each cell `R_k` carries as many zeros as its `μ'`-mass. -/
private theorem theorem17_strong_hkey {μ' : Measure ℂ} {N : ℕ} {Z : ℕ → Finset ℂ}
    {Rb : ℕ → Set ℂ} (hZcard : ∀ k, (Z k).card = N)
    (hZdisj : Pairwise (Function.onFun Disjoint Z))
    (hRdisj : Pairwise (Function.onFun Disjoint Rb)) (hRm : ∀ k, MeasurableSet (Rb k))
    (hRmass : ∀ k, μ' (Rb k) = ENNReal.ofReal (N : ℝ)) (I : Set ℕ) :
    Measure.count (⋃ k ∈ I, (Z k : Set ℂ)) = μ' (⋃ k ∈ I, Rb k) := by
  …

/-- Theorem 17 (strong form): the counting function of the zero set of a continuous `g`. -/
private theorem theorem17_strong_count_eq {μ : Measure ℂ} {g : ℂ → ℂ} (hg : Continuous g)
    (z : ℂ) (t : ℝ) :
    (countRho μ {w | g w = 0} z t : ℝ≥0∞) =
      Measure.count ({w | g w = 0} ∩ rhoClosedBall μ z t) := by
  …

/-- Theorem 17 (strong form), conclusion: the multiplier `g` with zero set `atomSet Z` is a
multiplier for `μ`, its zeros avoid `Λ₀`, and `Z(g) ∪ Λ₀` is separated. -/
private theorem theorem17_strong_finish {φ : ℂ → ℝ} {μ ν : Measure ℂ} {g : ℂ → ℂ} {Λ₀ : Set ℂ}
    {Z : ℕ → Finset ℂ} {Cg Rg A₀ c₀ : ℝ} (hρ : ∀ z, 0 < massRadius μ z) (hCg : 0 < Cg)
    (hA₀0 : 0 < A₀) (hc₀ : 0 < c₀)
    (hρν : ∀ z, A₀⁻¹ * massRadius μ z ≤ massRadius ν z ∧ massRadius ν z ≤ A₀ * massRadius μ z)
    (hν : ∀ z, 0 < massRadius ν z) (hgd : Differentiable ℂ g)
    (hZset : {w | g w = 0} = atomSet Z)
    (hgdense : ∀ z, ∃ w ∈ atomSet Z, dist z w ≤ Rg * massRadius ν z)
    (hgb : ∀ z, Cg⁻¹ * (Real.exp (φ z) * (infDist z (atomSet Z) / massRadius ν z)) ≤ ‖g z‖ ∧
      ‖g z‖ ≤ Cg * (Real.exp (φ z) * (infDist z (atomSet Z) / massRadius ν z)))
    (hZΛ₀ : ∀ k, Disjoint (Z k : Set ℂ) Λ₀)
    (hZsep : IsRhoSeparatedWith ν c₀ (Λ₀ ∪ ⋃ k, (Z k : Set ℂ))) :
    IsMultiplierWith φ μ (Cg * A₀) (max Rg 0 * A₀ + 1) (c₀ / A₀) g ∧
      Disjoint {w | g w = 0} Λ₀ ∧ IsRhoSeparatedWith μ (c₀ / A₀) ({w | g w = 0} ∪ Λ₀) := by
  …

/-- **Theorem 17, uniform strong form.**  Given `δ₀ > 0`, with constants depending only on
`(Cd, δ₀)`: for every set `Λ₀` that is `ρ`-separated with constant `δ₀` there is a multiplier `g`
for `φ` whose zeros avoid `Λ₀`, such that `Z(g) ∪ Λ₀` is `ρ`-separated with constant `δ`
(depending only on `Cd, δ₀`), and whose zeros satisfy the counting bound
`(1/2π) μ(D^{t - ε(t)}(z)) ≤ #(Z(g) ∩ D̄^t(z)) ≤ (1/2π) μ(D^{t + ε(t)}(z))` with
`ε(t) = C₁ (1 + t)^κ`, `κ < 1`.

Proof: the cells `R_k` of a quasi-square partition for `μ'` are filled with the zeros given by
Lemma 15 (avoiding `Λ₀`), these zeros form balanced cells, and the multiplier comes from
`multiplier_of_balancedCells`; the counting bound compares unions of cells with discs
(Corollary 10). -/
theorem theorem17_strong (Cd : ℝ≥0) (δ₀ : ℝ) (hδ₀ : 0 < δ₀) :
    ∃ (C R δ C₁ κ : ℝ), 0 < C ∧ 0 < R ∧ 0 < δ ∧ 0 < C₁ ∧ 0 < κ ∧ κ < 1 ∧
      ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ Λ₀ : Set ℂ, IsRhoSeparatedWith μ δ₀ Λ₀ →
      ∃ g : ℂ → ℂ, IsMultiplierWith φ μ C R δ g ∧ Disjoint {w | g w = 0} Λ₀ ∧
        IsRhoSeparatedWith μ δ ({w | g w = 0} ∪ Λ₀) ∧
        ∀ (z : ℂ) (t : ℝ), 0 ≤ t →
          ENNReal.ofReal (1 / (2 * Real.pi)) * μ (rhoBall μ z (t - C₁ * (1 + t) ^ κ)) ≤
              (countRho μ {w | g w = 0} z t : ℝ≥0∞) ∧
            (countRho μ {w | g w = 0} z t : ℝ≥0∞) ≤
              ENNReal.ofReal (1 / (2 * Real.pi)) * μ (rhoBall μ z (t + C₁ * (1 + t) ^ κ)) := by
  …

/-- **Multipliers with the counting bound** (nets, Lemma 37): a multiplier whose zero set `Z`
satisfies, for every `θ > 0` and `t ≥ t₀(θ)`,
`(1/2π) μ(D^{(1-θ)t}(z)) ≤ #(Z ∩ D̄^t(z)) ≤ (1/2π) μ(D^{(1+θ)t}(z))`. -/
theorem theorem17_counting {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) :
    ∃ (g : ℂ → ℂ) (C R δ : ℝ), 0 < C ∧ 0 < δ ∧ IsMultiplierWith φ μ C R δ g ∧
      ∀ θ : ℝ, 0 < θ → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t → ∀ z : ℂ,
        criticalDensity * μ (rhoBall μ z ((1 - θ) * t)) ≤ (countRho μ {w | g w = 0} z t : ℝ≥0∞) ∧
          (countRho μ {w | g w = 0} z t : ℝ≥0∞) ≤
            criticalDensity * μ (rhoBall μ z ((1 + θ) * t)) := by
  …

/-- Geometry of moving one zero, first inequality: `|z - w| d(z, Z) ≤ G₀ |z - a| d(z, Z̃)`. -/
private theorem infDist_replace_left {μ : Measure ℂ} {Z : Set ℂ} {a w : ℂ} {δ K G₀ : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (hG2 : 2 ≤ G₀) (hGδ : 6 * K ≤ G₀ * δ) (ha : a ∈ Z)
    (hsep : IsRhoSeparatedWith μ δ Z) (hwa : dist w a ≤ K * massRadius μ a) (z : ℂ) :
    dist z w * infDist z Z ≤ G₀ * dist z a * infDist z (insert w (Z \ {a})) := by
  …

/-- Geometry of moving one zero, second inequality: `|z - a| d(z, Z̃) ≤ G₀ |z - w| d(z, Z)`. -/
private theorem infDist_replace_right {μ : Measure ℂ} {Z : Set ℂ} {a w : ℂ} {δ' K Λ G₀ : ℝ}
    (hδ' : 0 < δ') (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) (hG2 : 2 ≤ G₀) (hGδ' : 4 * K * Λ ≤ G₀ * δ')
    (ha : a ∈ Z) (hsep' : IsRhoSeparatedWith μ δ' (insert w (Z \ {a})))
    (hwZ : w ∈ Z → w = a) (hwa : dist w a ≤ K * massRadius μ a)
    (hρw : massRadius μ a ≤ Λ * massRadius μ w) (z : ℂ) :
    dist z a * infDist z (insert w (Z \ {a})) ≤ G₀ * dist z w * infDist z Z := by
  …

/-- **Geometry of moving one zero**: if `a ∈ Z` is moved to `w` with `|w - a| ≤ K ρ(a)`, then
`|z - w| d(z, Z) ≤ G₀ |z - a| d(z, Z̃)` and `|z - a| d(z, Z̃) ≤ G₀ |z - w| d(z, Z)`, with
`Z̃ = (Z \ {a}) ∪ {w}`. -/
private theorem infDist_replace_point_bounds {μ : Measure ℂ} {Z : Set ℂ} {a w : ℂ}
    {δ δ' K Λ G₀ : ℝ}
    (hδ : 0 < δ) (hδ' : 0 < δ') (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) (hG2 : 2 ≤ G₀)
    (hGδ : 6 * K ≤ G₀ * δ) (hGδ' : 4 * K * Λ ≤ G₀ * δ') (ha : a ∈ Z)
    (hsep : IsRhoSeparatedWith μ δ Z) (hsep' : IsRhoSeparatedWith μ δ' (insert w (Z \ {a})))
    (hwZ : w ∈ Z → w = a) (hwa : dist w a ≤ K * massRadius μ a)
    (hρw : massRadius μ a ≤ Λ * massRadius μ w) (z : ℂ) :
    dist z w * infDist z Z ≤ G₀ * dist z a * infDist z (insert w (Z \ {a})) ∧
      dist z a * infDist z (insert w (Z \ {a})) ≤ G₀ * dist z w * infDist z Z :=
  ⟨infDist_replace_left hδ hK hG2 hGδ ha hsep hwa z,
    infDist_replace_right hδ' hK hΛ hG2 hGδ' ha hsep' hwZ hwa hρw z⟩

/-- Moving one zero: `g̃(z) |z - a| = |z - w| |g(z)|` with `g̃ = (z - w) · dslope g a`. -/
private theorem replace_zero_hoff {g : ℂ → ℂ} {a w : ℂ} (ha : g a = 0) (z : ℂ) :
    ‖(z - w) * dslope g a z‖ * dist z a = dist z w * ‖g z‖ := by
  …

/-- Moving one zero: the lower bound for `g̃` off `a`. -/
private theorem replace_zero_hlow {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ G₀ : ℝ} {g : ℂ → ℂ}
    {a w : ℂ} {Z' : Set ℂ} (hg : IsMultiplierWith φ μ C R δ g) (hρ : ∀ z, 0 < massRadius μ z)
    (hC : 0 < C) (hG0 : 0 < G₀) (ha : g a = 0)
    (hgeom : ∀ z, dist z a * infDist z Z' ≤ G₀ * dist z w * infDist z {z | g z = 0}) (z : ℂ)
    (hza : z ≠ a) :
    (max C 1 * G₀)⁻¹ * (Real.exp (φ z) * (infDist z Z' / massRadius μ z)) ≤
      ‖(z - w) * dslope g a z‖ := by
  …

/-- Moving one zero: the upper bound for `g̃` off `a`. -/
private theorem replace_zero_hup {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ G₀ : ℝ} {g : ℂ → ℂ}
    {a w : ℂ} {Z' : Set ℂ} (hg : IsMultiplierWith φ μ C R δ g) (hρ : ∀ z, 0 < massRadius μ z)
    (hC : 0 < C) (hG0 : 0 < G₀) (ha : g a = 0)
    (hgeom : ∀ z, dist z w * infDist z {z | g z = 0} ≤ G₀ * dist z a * infDist z Z') (z : ℂ)
    (hza : z ≠ a) :
    ‖(z - w) * dslope g a z‖ ≤
      max C 1 * G₀ * (Real.exp (φ z) * (infDist z Z' / massRadius μ z)) := by
  …

/-- Moving one zero: the zero set of `(z - w) · dslope g a`. -/
private theorem replace_zero_mem {g : ℂ → ℂ} {a w : ℂ} (ha : g a = 0) (hderiv : deriv g a ≠ 0)
    (x : ℂ) : (x - w) * dslope g a x = 0 ↔ x ∈ insert w ({z | g z = 0} \ {a}) := by
  …

/-- **Moving one zero of a multiplier.**  If `g` is a multiplier, `a` a zero of `g`, `w` a point
with `|w - a| ≤ K ρ(a)` that is not another zero of `g`, and `(Z(g) \ {a}) ∪ {w}` is separated
with constant `δ'`, then `(z - w) · (g(z)/(z - a))` is a multiplier, with constants depending
only on `Cd, C, R, δ, K, δ'`. -/
theorem IsMultiplierWith.replace_zero (Cd : ℝ≥0) (C R δ K δ' : ℝ) (hδ : 0 < δ) (hδ' : 0 < δ') :
    ∃ C' R' : ℝ, 0 < C' ∧ 0 < R' ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ g : ℂ → ℂ, IsMultiplierWith φ μ C R δ g →
      ∀ a w : ℂ, g a = 0 → dist w a ≤ K * massRadius μ a → (g w = 0 → w = a) →
        IsRhoSeparatedWith μ δ' (insert w ({z | g z = 0} \ {a})) →
        IsMultiplierWith φ μ C' R' δ' (fun z ↦ (z - w) * dslope g a z) := by
  …

/-- **Theorem 17, uniform form with a prescribed zero**: constants depending only on `Cd`. -/
theorem theorem17_uniform (Cd : ℝ≥0) :
    ∃ C R δ : ℝ, 0 < C ∧ 0 < R ∧ 0 < δ ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ z₀ : ℂ, ∃ g : ℂ → ℂ, IsMultiplierWith φ μ C R δ g ∧ g z₀ = 0 := by
  …

/-- **Theorem 17** (paper, p. 880): the multiplier.  There is an entire `g`, vanishing at a
prescribed `z₀`, whose zero set `Z` is `ρ`-separated and `ρ`-dense (every `z` is within
`R ρ(z)` of `Z`; equivalently `sup_z d_φ(z, Z) < ∞`), with `|g(z)| ≃ e^{φ(z)} d(z, Z)/ρ(z)`
(equivalently `≃ e^{φ(z)} d_φ(z, Z)`, by Lemma 4(a)). -/
theorem theorem17 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (z₀ : ℂ) :
    ∃ (g : ℂ → ℂ) (R C : ℝ), Differentiable ℂ g ∧ g z₀ = 0 ∧ 0 < C ∧
      IsRhoSeparated μ {w | g w = 0} ∧
      (∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z) ∧
      ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖ ∧
        ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) := by
  …

end MMO
```

### 5.2 `MarcoMassanedaOrtega/Peak.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Multiplier

/-!
# M09 — Peak functions and point evaluations (paper, Theorem 18, p. 882; Lemma 21 and
Remark 6, p. 886)

Blueprint: `blueprint/M09_Multiplier.md`.

* `theorem18_strong`: uniform constants (depending on `Cd, ε, m`), decay
  `(1 + |z - η|/ρ(η))^{-m}`, and the lower bound `|P_η| ≥ c e^{ε(φ - φ(η))}` on `D^r(η)` (needed
  by Theorem C and Lemma 27; the paper derives it from Lemma 19(b)).
* `theorem18`: the main statement.
* `remark6_uniform`, `remark6`: `sup {|f(z)| : ‖f‖_{F^p_φ} ≤ 1} ≃ e^{φ(z)}`, uniformly in
  `p ∈ [1, ∞]`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Auxiliary lemmas -/

/-- **Division by finitely many zeros**: an entire function vanishing on a finite set `S` is
`Π_{σ ∈ S} (z - σ)` times an entire function. -/
theorem exists_eq_prod_mul_of_eq_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F) (S : Finset ℂ)
    (hS : ∀ σ ∈ S, F σ = 0) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ ∀ z, F z = (∏ σ ∈ S, (z - σ)) * Q z := by
  …

/-- Far from a cluster of points, the product of the distances is large. -/
private theorem pow_le_prod_dist_of_far {S : Finset ℂ} {η z : ℂ} {ρ₀ : ℝ}
    (hS : ∀ σ ∈ S, dist σ η ≤ ρ₀) (hz : 2 * ρ₀ ≤ dist z η) :
    (dist z η / 2) ^ S.card ≤ ∏ σ ∈ S, ‖z - σ‖ := by
  …

/-- Near a separated cluster, the product of the distances is at least the distance to the
nearest point times `τ^{#S - 1}`. -/
private theorem le_prod_dist_of_near {S : Finset ℂ} {z σ₀ : ℂ} {τ : ℝ} (hσ₀ : σ₀ ∈ S)
    (hmin : ∀ σ ∈ S, ‖z - σ₀‖ ≤ ‖z - σ‖) (hτ : 0 ≤ τ)
    (hsep : ∀ σ ∈ S, σ ≠ σ₀ → 2 * τ ≤ dist σ σ₀) :
    ‖z - σ₀‖ * τ ^ (S.card - 1) ≤ ∏ σ ∈ S, ‖z - σ‖ := by
  …

/-- **The geometric estimate for peak functions**: with `s = ρ(η)`,
`d(z, Z) s^m (1 + |z - η|/s)^m ≤ K ρ(z) Π_{σ ∈ S} |z - σ|` for a separated, `R`-dense `Z` and
`m` points `S ⊆ Z ∩ D̄(η, r s)`. -/
private theorem peak_geom (Cd : ℝ≥0) (R δ r : ℝ) (m : ℕ) (hR : 0 < R) (hδ : 0 < δ) (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ ν : Measure ℂ, IsDoublingMeasure ν Cd → ∀ (Z : Set ℂ) (η : ℂ),
      IsRhoSeparatedWith ν δ Z → (∀ z, ∃ w ∈ Z, dist z w ≤ R * massRadius ν z) →
      ∀ S : Finset ℂ, S.card = m → (∀ σ ∈ S, σ ∈ Z ∧ dist σ η ≤ r * massRadius ν η) →
      ∀ z, infDist z Z * massRadius ν η ^ m * (1 + dist z η / massRadius ν η) ^ m ≤
        K * massRadius ν z * ∏ σ ∈ S, ‖z - σ‖ := by
  …

/-- Off the finite set `S`, the upper bound for `‖Q z / Q η‖ (1 + |z - η|/s)^m` (first half of
`peak_of_multiplier`). -/
private theorem peak_of_multiplier_off {Cd : ℝ≥0} {ν : Measure ℂ} {ψ : ℂ → ℝ}
    {C δ r K : ℝ} {m : ℕ} {h : ℂ → ℂ} {R : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hr : 0 < r)
    (hK : 0 < K) (hν : IsDoublingMeasure ν Cd) (hh : IsMultiplierWith ψ ν C R δ h) {η : ℂ}
    {S : Finset ℂ} {Q : ℂ → ℂ}
    (hnormh : ∀ z, ‖h z‖ = (∏ σ ∈ S, ‖z - σ‖) * ‖Q z‖) (hQη0 : 0 < ‖Q η‖)
    (hQη_ge : C⁻¹ * Real.exp (ψ η) * δ / (r * massRadius ν η) ^ m ≤ ‖Q η‖)
    (hgeom' : ∀ z, infDist z {w | h w = 0} * massRadius ν η ^ m *
      (1 + dist z η / massRadius ν η) ^ m ≤ K * massRadius ν z * ∏ σ ∈ S, ‖z - σ‖)
    (z : ℂ) (hz : z ∉ (S : Set ℂ)) :
    ‖Q z / Q η‖ * (1 + dist z η / massRadius ν η) ^ m ≤
      C * C * K * r ^ m / δ * Real.exp (ψ z - ψ η) := by
  …

/-- Near `η`, the lower bound for `‖Q z / Q η‖` (second half of `peak_of_multiplier`). -/
private theorem peak_of_multiplier_lower {Cd : ℝ≥0} {ν : Measure ℂ} {ψ : ℂ → ℝ}
    {C R δ r : ℝ} {m : ℕ} {h : ℂ → ℂ} (hC : 0 < C) (hR : 0 < R) (hδ : 0 < δ) (hr : 0 < r)
    (hν : IsDoublingMeasure ν Cd) (hh : IsMultiplierWith ψ ν C R δ h) {η : ℂ} {S : Finset ℂ}
    {Q : ℂ → ℂ} (hS : S.card = m)
    (hSZ : ∀ σ ∈ S, h σ = 0 ∧ dist σ η ≤ r * massRadius ν η)
    (hZη : ∀ σ ∈ {w | h w = 0}, δ * massRadius ν η ≤ dist σ η)
    (hZne : {w | h w = 0}.Nonempty)
    (hnormh : ∀ z, ‖h z‖ = (∏ σ ∈ S, ‖z - σ‖) * ‖Q z‖) (hQη0 : 0 < ‖Q η‖)
    (hQη_le : ‖Q η‖ ≤ C * Real.exp (ψ η) * R / (δ * massRadius ν η) ^ m)
    (z : ℂ) (hz : dist z η < δ / 2 * massRadius ν η) :
    C⁻¹ * C⁻¹ * R⁻¹ * ((δ / 2) / (1 + δ / 2)) * (δ / (δ / 2 + r)) ^ m *
      Real.exp (ψ z - ψ η) ≤ ‖Q z / Q η‖ := by
  …

/-- **Peak functions from a multiplier** (single scale): if `h` is a multiplier for `ψ` (at the
scale `ρ_ν`) not vanishing at `η`, with `Z(h) ∪ {η}` separated, and `S` consists of `m` zeros
of `h` within `r ρ(η)` of `η`, then `P = (h/Π_{σ∈S}(z - σ)) / (same at η)` satisfies
`|P(z)| (1 + |z - η|/ρ(η))^m ≤ K₁ e^{ψ(z) - ψ(η)}` and `|P(z)| ≥ K₂ e^{ψ(z) - ψ(η)}` on
`D(η, (δ/2) ρ(η))`. -/
private theorem peak_of_multiplier (Cd : ℝ≥0) (C R δ r : ℝ) (m : ℕ) (hC : 0 < C) (hR : 0 < R)
    (hδ : 0 < δ) (hr : 0 < r) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ ∀ (ψ : ℂ → ℝ) (ν : Measure ℂ), IsDoublingMeasure ν Cd →
      Continuous ψ → ∀ h : ℂ → ℂ, IsMultiplierWith ψ ν C R δ h → ∀ η : ℂ, h η ≠ 0 →
      IsRhoSeparatedWith ν δ ({w | h w = 0} ∪ {η}) →
      ∀ S : Finset ℂ, S.card = m → (∀ σ ∈ S, h σ = 0 ∧ dist σ η ≤ r * massRadius ν η) →
      ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P η = 1 ∧
        (∀ z, ‖P z‖ * (1 + dist z η / massRadius ν η) ^ m ≤ K₁ * Real.exp (ψ z - ψ η)) ∧
        ∀ z, dist z η < δ / 2 * massRadius ν η → K₂ * Real.exp (ψ z - ψ η) ≤ ‖P z‖ := by
  …

/-! ## Theorem 18, Lemma 21 and Remark 6 -/

/-- **Theorem 18, uniform strong form**: for `ε > 0` and `m ∈ ℕ` there are `C, c, r > 0`
depending only on `(Cd, ε, m)` such that for every doubling weight with constant `Cd` and every
`η` there is an entire `P` with `P(η) = 1`,
`|P(z)| ≤ C e^{ε(φ(z) - φ(η))} (1 + |z - η|/ρ(η))^{-m}` on `ℂ`, and
`|P(z)| ≥ c e^{ε(φ(z) - φ(η))}` on `D^r(η)`. -/
theorem theorem18_strong (Cd : ℝ≥0) (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃ C c r : ℝ, 0 < C ∧ 0 < c ∧ 0 < r ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ η : ℂ, ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P η = 1 ∧
        (∀ z, ‖P z‖ ≤
          C * Real.exp (ε * (φ z - φ η)) / (1 + dist z η / massRadius μ η) ^ m) ∧
        ∀ z ∈ rhoBall μ η r, c * Real.exp (ε * (φ z - φ η)) ≤ ‖P z‖ := by
  …

/-- **Theorem 18** (paper, p. 882): peak functions.  Given `ε > 0` and `m ∈ ℕ` there is `C` such
that for every `η` there is an entire `P_η` with `P_η(η) = 1` and
`|P_η(z)| ≤ C e^{ε(φ(z) - φ(η))} / (1 + (|z - η|/ρ(η))^m)`.  (The paper writes `d_φ(z, η)^m`;
by Lemma 4 the two forms are equivalent for statements quantified over all `m`.) -/
theorem theorem18 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (ε : ℝ) (hε : 0 < ε)
    (m : ℕ) :
    ∃ C : ℝ, ∀ η : ℂ, ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P η = 1 ∧
      ∀ z, ‖P z‖ ≤ C * Real.exp (ε * (φ z - φ η)) / (1 + (dist z η / massRadius μ η) ^ m) := by
  …

/-- The `F^p_φ` norm of the peak function of `remark6_uniform` is at most `1`
(norm estimate step). -/
private theorem remark6_uniform_norm_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφc : Continuous φ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {z : ℂ} {M : ℕ} {f : ℂ → ℂ} (hfd : Differentiable ℂ f)
    {c₀ CP Cσ' : ℝ} (hc₀ : 0 < c₀) (hCP : 0 < CP) (hCσ' : 1 ≤ Cσ') (hc₀CP : c₀ * CP * Cσ' = 1)
    (hc₀CP1 : c₀ * CP ≤ 1)
    (hfb : ∀ ζ, ‖f ζ‖ * Real.exp (-φ ζ) ≤ c₀ * CP * ((1 + qdist μ z ζ) ^ M)⁻¹)
    (hqb : ∀ ζ, ((1 + qdist μ z ζ) ^ M)⁻¹ ≤ 1)
    (hσM : ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-(M : ℝ))) ∂(sigmaMeasure μ) ≤
      ENNReal.ofReal Cσ') :
    fockNorm φ μ p f ≤ 1 := by
  …

/-- **Lemma 21 and Remark 6, uniform form**: one constant `C = C(Cd)` for all doubling weights
with constant `Cd`, all `p ∈ [1, ∞]` and all `z`. -/
theorem remark6_uniform (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ z : ℂ,
        (∀ f : ℂ → ℂ, MemFock φ μ p f →
          ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C * fockNorm φ μ p f) ∧
        ∃ f : ℂ → ℂ, MemFock φ μ p f ∧ fockNorm φ μ p f ≤ 1 ∧ C⁻¹ * Real.exp (φ z) ≤ ‖f z‖ := by
  …

/-- **Lemma 21 and Remark 6** (paper, p. 886): for every `p ∈ [1, ∞]`,
`sup {|f(z)| : ‖f‖_{F^p_φ} ≤ 1} ≃ e^{φ(z)}`.  (For `p = 2` the left side is `√K_φ(z,z)`, so this
is Lemma 21, `K_φ(z,z) ≃ e^{2φ(z)}`.) -/
theorem remark6 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
      (∀ f : ℂ → ℂ, MemFock φ μ p f →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C * fockNorm φ μ p f) ∧
      ∃ f : ℂ → ℂ, MemFock φ μ p f ∧ fockNorm φ μ p f ≤ 1 ∧ C⁻¹ * Real.exp (φ z) ≤ ‖f z‖ := by
  …

end MMO
```

---

## 6. Intended uses (one constant for a whole family)

- **Translated weights.** §4 applies Theorem 18 and Theorem 17 to `φ_{x_n}`, whose Laplacians are doubling with the same
  `Cd` (M11). `theorem18_strong Cd ε m` and `theorem17_uniform Cd` give constants independent of `n`.
- **`(1 + ε)φ`, `εφ`, `2εφ`.** The Laplacian `cμ` is doubling with the same `Cd` (`isDoublingWith_smul`), so the strong
  forms apply with constants independent of `c`. The comparison `ρ_{cμ} ≃ ρ_μ`, whose constant depends on `c`, is needed
  only when converting to `ρ_μ`.
- **Nets (Lemma 37).** `theorem17_strong Cd 1 one_pos` with `Λ₀ = ∅`. The counting bound gives
  `(1/2π)μ(D^{t−ε(t)}) ≤ n(z,tρ(z)) ≤ (1/2π)μ(D^{t+ε(t)})` with `ε(t)/t → 0`, and Lemma 11 gives `D^± = 1/2π`.
  `theorem17_counting` packages this in the form of M14's `IsNet.counting` (`ε(t) ≤ θt` for `t ≥ t₀(θ)`).
- **§8 (Theorem B, strict inequality).**
  - Use `theorem17_strong Cd δ'` for the weight `2εφ`, with Laplacian `ν := ofReal(2ε)•Δφ` (doubling `Cd`), and
    `Λ₀ := Λ`. Here `δ' := δ_Λ/A_{2ε}`.
  - This works because `Λ` is `δ_Λ`-separated for `Δφ`, and `ρ_{Δφ} ≤ ρ_ν ≤ A_{2ε}ρ_{Δφ}` for `2ε ≤ 1`
    (`massRadius_smul_comparison`; a smaller measure has a larger mass radius). So `Λ` is `δ'`-separated for `ν`.
  - Result: `Σ ∪ Λ` is `ρ_ν`-separated, hence `ρ_φ`-separated (`ρ_φ ≤ ρ_ν`), with a constant depending on `Cd`, `δ_Λ`
    and `ε`. This suffices, since `ε` is fixed in that argument.
  - The density of `Σ` relative to `Δφ` follows from the counting bound for `ν`. Since `ν = 2εΔφ`, the discs of
    `D^±_{Δφ}` are discs of `ν`-radius `tρ_φ/ρ_ν ≥ t/A_{2ε} → ∞`.
- **Lemma 38.** `theorem17` (or `theorem17_uniform`) for `εφ*` with a prescribed zero `z₀ ∉ Λ*` gives a zero outside
  `Λ*`. The bounds
  `|f'(λ)| ≃ e^{φ(λ)}/ρ(λ)` come from `norm_deriv_bounds`.
- **Theorem C, Lemma 27(c), (d).** `theorem18_strong` with `ε = 1` and its lower bound on `D^r(η)`.

---

## 7. Interface: needed from other modules

- **M02** (`Doubling/Basic.lean`): uses `IsDoublingWeight.isDoublingMeasure`, `IsDoublingMeasure.massRadius_pos`
  (§4.4), `.lipschitzWith_massRadius` (§4.1, §4.6), `.continuous_massRadius` (§4.3, §4.4),
  `.tendsto_measure_ball_atTop` (§4.1, step 4), `.smul` (§4.1), `measure_rhoBall_bounds` (§4.2), `corollary3` (§4.1,
  §4.3, §4.5, §4.6), `massRadius_comparison` (§4.1, remark), `massRadius_smul_comparison` (§4.1, §4.6),
  `massRadius_antitone_measure` (§4.1), `isDoublingWith_smul`, `IsDoublingWeight.const_mul` (§4.6),
  `massRadius_le_add_dist` (§4.3, §4.5), `massRadius_nonneg` (§4.2, §4.5′).
- **M03** (`Integrals.lean`): uses `lemma5b_sigma` (first conjunct, §4.8), `countRho_le` (§4.1, step 6),
  `IsRhoSeparatedWith`, `IsRhoSeparatedWith.mono` (§4.1), `isRhoSeparated_iff` (§4.5, §4.5′).
- **M05** (`Partition.lean`): uses `remark3` (§4.1, step 1), `IsQuasiSquarePartition` (fields `iUnion_eq`,
  `measure_eq`, `subset_closedBall`), `IsQuasiSquarePartition.separated`, `.sum_restrict`, `corollary10` (§4.1).
- **M06** (`Discretization.lean`, `CellPotentials.lean`): uses `lemma15`, `isBalancedCells_of_partition`,
  `exists_multiplier_of_balancedCells`, `balancedCells_nearField`, `balancedCells_atomSet_finite`, `IsBalancedCells`,
  `cellSum`, `atomSet` (§4.1).
- **M07** (`Local.lean`): uses `norm_le_fockNorm` (§4.8).
- **OC** (vendored): nothing directly (M06's `exists_multiplier_of_balancedCells` rests on
  `OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus`).

The M05/M06 statements used in §4.1, `remark3` and `lemma15` verbatim (identical to the scaffold), the others
summarised:

```lean
theorem remark3 (Cd : ℝ≥0) :
    ∃ L a A : ℝ, 1 ≤ L ∧ 0 < a ∧ 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ s : ℝ, 0 < s → ∃ R : ℕ → Box, IsQuasiSquarePartition μ (ENNReal.ofReal s⁻¹ • μ) s L a A R

theorem lemma15 (Cd : ℝ≥0) (m : ℕ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ A K : ℝ, ∃ B : ℝ, 0 < B ∧ ∀ (δ : ℝ) (N₁ : ℕ), 0 < δ →
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (c : ℕ → ℂ) (α : ℕ → Measure ℂ) (Λ' : ℕ → Finset ℂ) (N : ℕ → ℕ) (Γ : Set ℂ),
        (∀ k l, k ≠ l → δ * max (massRadius μ (c k)) (massRadius μ (c l)) ≤ dist (c k) (c l)) →
        (∀ k, α k (closedBall (c k) (A * massRadius μ (c k)))ᶜ = 0) →
        (∀ k, α k univ = ((N k + (Λ' k).card : ℕ) : ℝ≥0∞)) →
        (∀ k, N₀ ≤ N k ∧ N k ≤ N₁) → (∀ k, ((Λ' k).card : ℝ) ≤ K * N k) →
        (∀ k, ∀ w ∈ Λ' k, dist w (c k) ≤ A * massRadius μ (c k)) → IsRhoSeparatedWith μ δ Γ →
        ∃ Z : ℕ → Finset ℂ, (∀ k, (Z k).card = N k) ∧
          (∀ k, ∀ w ∈ Z k, dist w (c k) ≤ B * massRadius μ (c k)) ∧
          (∀ k, ∀ j < m, ∑ w ∈ Z k, w ^ j = ∫ ζ, ζ ^ j ∂(α k) - ∑ w ∈ Λ' k, w ^ j) ∧
          Pairwise (Function.onFun Disjoint Z) ∧ (∀ k, Disjoint (Z k : Set ℂ) Γ) ∧
          IsRhoSeparatedWith μ c₀ (Γ ∪ ⋃ k, (Z k : Set ℂ))
```

- `IsQuasiSquarePartition μ ν s L a A R`: fields `ratio`, `pairwise_disjoint`, `iUnion_eq`, `measure_eq`
  (`μ (R k) = ofReal s`), `ball_subset`, `subset_closedBall` (`R k ⊆ D̄(c_k, Aρ_ν(c_k))`); lemmas
  `IsQuasiSquarePartition.separated` (centres `a`-separated at scale `ρ_ν`), `.sum_restrict`, `.centre_mem`,
  `Box.measurableSet_toSet`.
- `corollary10 (Cd) (T)`: for a cover `R`, cells `S k ⊇ R k` inside `D̄(c_k, Tρ(c_k))`, `ε(s) = A(1+s)^{1−δ}`:
  `⋃_{S_k ∩ D^s(z) ≠ ∅} S_k ⊆ D^{s+ε(s)}(z)` and `D^{s−ε(s)}(z) ⊆ ⋃_{S_k ⊆ D^s(z)} R_k` (counting bound).
- `isBalancedCells_of_partition (Cd) (K)`: `∃ E, ∀ μ ν, IsDoublingMeasure ν Cd → μ ≤ ofReal K • ν → ∀ s L a A B R,
  IsQuasiSquarePartition μ ν s L a A R → A ≤ B → ∀ m Λ, 1 ≤ m → (atoms within Bρ_ν(c_k)) → (disjoint) →
  (moments of μ|R_k of order < m) → IsBalancedCells ν a B (max s 0) E m centres (μ|R_k) 0 Λ`.
- `exists_multiplier_of_balancedCells (Cd) (δ) (hδ)`: `∃ m₀, ∀ m ≥ m₀, ∀ A M E μ, IsDoublingMeasure μ Cd → ∀ φ ν,
  IsSubharmonicWeight univ φ ν → ∀ c α β Λ, IsBalancedCells μ δ A M E m c α β Λ →
  (∫χ dν = 2π Σ' (∫χ dα_k − ∫χ dβ_k)) → ∃ g, Differentiable ℂ g ∧ (g w = 0 ↔ w ∈ atomSet Λ) ∧
  (simple zeros) ∧ ∀ z ∉ atomSet Λ, log‖g z‖ = φ z − cellSum α β Λ z`.
- `balancedCells_nearField (Cd) (δ) (hδ)`: `∃ m₀, ∀ m ≥ m₀, ∀ A M E L, 0 < L → ∃ C > 0, …, ∀ z ∉ atomSet Λ,
  |cellSum α β Λ z + ∑ᶠ w ∈ atomSet Λ ∩ ball z (Lρ(z)), log(‖z − w‖/ρ(z))| ≤ C` (a `finsum` over a finite set, by
  `balancedCells_atomSet_finite`, so not the junk value `0`).

`lemma15` has the quantifier order `N₀(m)`, then `B(m, A, K)`, then `c₀(δ, N₁)`, as §4.1 needs.

## 8. Implementation notes

- **Imports.** `Multiplier.lean` imports `MarcoMassanedaOrtega.Local` (M07) and `MarcoMassanedaOrtega.Discretization`
  (M06; through it `CellPotentials`, `Partition` (M05), `Integrals`, `Doubling/Basic` and `Bridge`). `Peak.lean`
  imports `Multiplier.lean`, which covers everything it uses (`norm_le_fockNorm`, `lemma5b_sigma`).
- **Auxiliary lemmas** (private, not part of the frozen interface; names provisional):
  - `exists_eq_prod_mul` (division by `Π(z − σ)`, §4.6);
  - `infDist` attained on a locally finite closed set (§4.1);
  - the near-cell counting (§4.1, step 6).
- **Junk values.**
  - `Real.log 0 = 0` appears in `cellPot` at nodes, and is irrelevant: the near-field estimate is for `z ∉ Z`.
  - `infDist z ∅ = 0` cannot occur: `Z ≠ ∅` by density.
- **`ℕ∞` vs `ℝ≥0∞`.** `countRho` is `ℕ∞`; the counting bound casts it to `ℝ≥0∞` (`ENat.toENNReal`).
  `exists_countRho_ge` concludes in `ℕ∞` (`(M : ℕ∞) ≤ …`).

### 8.1 Implementation notes (formal proof, branch `impl/im-multiplier`)

**Status.** All 13 statements of `Multiplier.lean` and `Peak.lean` are proved: no `sorry`, no warnings in the two
files, statements unchanged (`check_statements.py scaffold-reviewed`), and every frozen hypothesis is used (the
unused-variables linter is silent). `#print axioms`: `IsMultiplierWith.replace_zero`, `.isRhoSeparated`,
`exists_isMultiplierWith_iff`, `.norm_deriv_bounds`, `exists_countRho_ge` depend on `[propext, Classical.choice,
Quot.sound]` only. The others also have `sorryAx`, which comes only from upstream statements: in main as of
2026-11-04 (M05 and M07 proved) the remaining sources are M06's `lemma15`, `isBalancedCells_of_partition` and
`multiplier_of_balancedCells` (`theorem17_strong`, and through it `theorem17_uniform`, `theorem17`,
`theorem17_counting`, `theorem18_strong`, `theorem18`, `remark6_uniform`, `remark6`).

**Auxiliary declarations.**
- Public, in the namespace `MMO.M09` (used by both files; the namespace prevents clashes with other modules):
  `M09.le_of_forall_notMem_countable` (a continuous inequality on `ℂ` that holds off a countable set holds
  everywhere: `Set.Countable.dense_compl`, `isClosed_le`), `M09.eq_sub_mul_dslope` (`g a = 0 ⟹
  g z = (z − a)·dslope g a z`), `M09.differentiable_dslope` (`differentiableOn_dslope` on `univ`).
- Private, `Multiplier.lean`: `measure_rhoBall_mono_radius`; `IsMultiplierWith.const_pos` (`δ > 0` forces
  `C > 0`: if `C ≤ 0` then `g ≡ 0`, and `0`, `δρ(0)/2` are two zeros violating separation);
  `IsRhoSeparatedWith.of_massRadius_le` (`ρ_μ ≤ Kρ_ν` turns `δ`-separation for `ν` into `δ/K`-separation for `μ`);
  `infDist_replace_point_bounds` (the geometry of §4.3, see below).
- Private, `Peak.lean`: `exists_eq_prod_mul_of_eq_zero` (division by `Π_{σ∈S}(z−σ)`, by `Finset.induction_on` with
  `dslope`), `pow_le_prod_dist_of_far`, `le_prod_dist_of_near`, `peak_geom`, `peak_of_multiplier` (§4.6).

**Deviations from §4.**
- §4.1 `theorem17_strong`: the near-field step is not redone here. M06's `multiplier_of_balancedCells` (the two-sided
  bound packaged once for Theorems 17 and 41, M06 §3.10) is applied with `A := B' = max A B`, `M := max N 0`,
  `E` from `isBalancedCells_of_partition Cd N`, `c₁ := c₀`, `D := A` (every `z` lies in some
  `R_k ⊆ D̄(c_k, Aρ_ν(c_k))`). Scale changes use only the two-sided bound `A₀⁻¹ρ_μ ≤ ρ_ν ≤ A₀ρ_μ` of
  `massRadius_smul_comparison Cd ((N:ℝ)⁻¹·(1/2π))` (`ν = ofReal N⁻¹ • μ' = ofReal c₂ • μ` by `smul_smul`,
  `ENNReal.ofReal_mul`), not `massRadius_antitone_measure`; hence the output constants are `δ := c₀/A₀` (for both
  `Z` and `Z ∪ Λ₀`), `C := C_g A₀`, `R := max(R_g, 0) A₀ + 1`, and `Λ₀` is passed to `lemma15` with separation
  `min(a, δ₀/A₀)`. The test-function identity is `∫χ dμ = 2π∫χ dμ' = 2π Σ_k ∫_{R_k} χ dμ'`
  (`integral_smul_measure`, `IsQuasiSquarePartition.sum_restrict`, `integral_sum_measure`, `χ` integrable because
  continuous with compact support and `μ'` locally finite). Counting: for every `I ⊆ ℕ`,
  `count(⋃_{k∈I} Z_k) = μ'(⋃_{k∈I} R_k)` (`measure_biUnion` on both sides, `Measure.count_apply_finset`,
  `#Z_k = N = μ'(R_k)`), and `countRho = count(Z ∩ D̄^t(z))` (`Measure.count_apply`, `Z` closed). `corollary10` is
  applied once at `s = t` (lower bound, cells `S_k ⊆ D^t(z)`) and once at `s = t + 1` (upper bound, cells meeting
  `D^{t+1}(z)`, using `D̄^t ⊆ D^{t+1}`), with `κ := 1 − δ₁`, `C₁ := 1 + 2^κ A₁`.
- §4.3 `replace_zero`: constants `G₀ := max(2, 6K₊/δ, 4K₊Λ/δ')` (the blueprint's `3` is not needed: in the far
  region both ratios are `≤ 2`), `Λ := A₃ max(K,1)^γ` (corollary3 at `(a, w)`), `C' := max(C,1)·G₀`,
  `R' := R₊ + K₊(1 + R₊) + 1` (`R₊ = max R 0`, `K₊ = max K 0`); inside the proof `K ≥ 0` (from
  `dist w a ≤ Kρ(a)`) and `C > 0` (`const_pos`). The comparison of `d(z,Z)` and `d(z,Z̃)` is proved in the
  multiplicative form `|z−w| d(z,Z) ≤ G₀|z−a| d(z,Z̃)` and `|z−a| d(z,Z̃) ≤ G₀|z−w| d(z,Z)`, valid for **every** `z`
  (no case `d = 0` needed), by bounding `dist z y` from below for each `y` of the other set (`Metric.le_infDist`).
  The two bounds of `g̃` are proved off `a` from `|g̃(z)|·|z−a| = |z−w|·|g(z)|`, and extended to `z = a` by
  `M09.le_of_forall_notMem_countable` (both sides continuous). `w = a` is allowed (then `g̃ = g`).
- §4.5 `theorem17_uniform`: the nearest zero `a` comes from `IsClosed.exists_infDist_eq_dist` (no compactness
  argument); `K := R·A₃ max(R,1)^γ`, `δ' := δ/(2+δ)` as in the blueprint.
- §4.4 `norm_deriv_bounds` is sign-agnostic in `C` (it divides by `|z − a| > 0` only).
- §4.2 `exists_countRho_ge`: as in the blueprint, `s₀ = max(1, (2πMA_γ)^{1/γ})`,
  `r = max(2s₀+1, (2|C₁|)^{1/(1−κ)})`.
- §4.6 `theorem18_strong`: the estimates are proved once for a generic multiplier at a single scale
  (`peak_of_multiplier`: `IsMultiplierWith ψ ν C R δ h`, `h(η) ≠ 0`, `Z(h) ∪ {η}` `δ`-separated, `#S = m`,
  `S ⊆ Z(h) ∩ D̄(η, rρ_ν(η))`), then instantiated with `ψ = εφ`, `ν = ofReal ε • μ`, `S` from
  `exists_countRho_ge` and `Set.exists_subset_encard_eq`; the conversion `1 + q_μ ≤ A_ε(1 + q_ν)` and
  `r := δ_h/(2A_ε)` are done at the end. The key estimate (`peak_geom`) is multiplicative:
  `d(z,Z) s^m (1+q)^m ≤ K ρ_ν(z) Π_{σ∈S}|z−σ|`, `s = ρ_ν(η)`, with far/near threshold `B := 2r + 1` (instead of
  `2max(r,1)`) and `K := R 4^m + Λ_B(1+B)^m/τ^{m−1}`, `τ := δ/(2Λ_r)` (the separation of `S` is
  `|σ − σ'| ≥ 2τ ρ_ν(η)`). The upper bound is proved off `S` and extended to `S` by continuity. Constants:
  `C = C_h² K r_m^m δ_h⁻¹ A_ε^m`, `c = C_h⁻² R_h⁻¹ ((δ_h/2)/(1 + δ_h/2)) (δ_h/(δ_h/2 + r_m))^m`.
- §4.8 `remark6_uniform`: as in the blueprint, with `C_σ' := max(1, C_σ)` and `c₀ := (C_P C_σ')⁻¹`; the
  `eLpNorm` is expanded with `eLpNorm_eq_lintegral_rpow_enorm_toReal`, whose measurability hypothesis holds because
  `f e^{−φ}` is continuous; `(1+q)^{−Mp'} ≤ (1+q)^{−M}` is `ENNReal.rpow_le_self_of_le_one`.

**Paper.** No new mistakes or gaps were found during the formal proof; the issues listed in §1 cover everything
that the formalization needed.
