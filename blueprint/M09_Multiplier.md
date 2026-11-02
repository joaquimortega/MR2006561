# M09 — The multiplier (Theorem 17), peak functions (Theorem 18), point evaluations (Lemma 21, Remark 6)

**Lean files:**
- `MarcoMassanedaOrtega/Multiplier.lean`: `IsMultiplierWith`, `theorem17_strong`, `IsMultiplierWith.replace_zero`,
  `theorem17_uniform`, `theorem17`, `IsMultiplierWith.norm_deriv_bounds`, `exists_countRho_ge`.
- `MarcoMassanedaOrtega/Peak.lean`: `theorem18_strong`, `theorem18`, `remark6_uniform`, `remark6`.

**Paper:** pp. 880–881 (Theorem 17 and proof), p. 882 (Theorem 18 and proof), p. 886 (Lemma 21, Remark 6).

**Main statements** (exact copies of `comparator/statements.lean`): `theorem17`, `theorem18`, `remark6`.

**Depends on.**
- M00: `IsDoublingWeight`, `IsDoublingWith`, `massRadius`, `fockNorm`, `MemFock`, `IsRhoSeparated`, `rhoBall`,
  `countRho`.
- M02:
  - `IsDoublingWeight.isDoublingMeasure`, `IsDoublingMeasure.massRadius_pos`, `.lipschitzWith_massRadius`,
    `.continuous_massRadius`, `.smul`;
  - `measure_rhoBall_bounds`, `corollary3`, `massRadius_comparison`, `massRadius_smul_comparison`;
  - not in M02, so stated here: `isDoublingWith_smul`, `IsDoublingWeight.const_mul` (in `Peak.lean`), and
    `massRadius_le_add_dist` (in `Local.lean`, M07).
- M03: `lemma5a`, `lemma5b_sigma`, `IsRhoSeparatedWith`, `IsRhoSeparatedWith.mono`.
- M05/M06 (draft in worktree `bp-geom`, commit `54fe030`; **interface §7**): `remark3'`, `IsQuasiSquarePartition`,
  `lemma15`, `IsBalancedCells`, `cellSum`, `atomSet`, `isBalancedCells_of_partition`,
  `exists_multiplier_of_balancedCells`, `balancedCells_nearField`, `balancedCells_atomSet_finite`.
- M07: `norm_le_fockNorm`, `massRadius_le_add_dist`.
- Vendored OC: through M06's `exists_multiplier_of_balancedCells`, which uses
  `OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus`.
- Mathlib (names checked):
  - `dslope`, `dslope_same`, `dslope_of_ne`, `sub_smul_dslope`, `continuousAt_dslope_same`, `differentiableOn_dslope` (with `univ ∈ 𝓝 a`);
  - `Metric.infDist`, `infDist_le_dist_of_mem`, `continuous_infDist_pt`, `IsCompact.exists_isMinOn`;
  - `Set.exists_subset_encard_eq`, `Summable.tsum_subtype_add_tsum_subtype_compl`, `analyticOrderAt`, `le_of_tendsto`;
  - `measure_iUnion`, `Measure.count`.

**Used by.**
- M10 (Theorem C): `theorem18_strong` with `ε = 1`.
- M13:
  - Lemma 27(a) uses `remark6_uniform`;
  - Lemma 27(c), (d) use `theorem18_strong` with the lower bound.
- M14:
  - Lemma 34 and Theorem 35 use `theorem18_strong`;
  - Lemma 37 (nets) uses the counting bound of `theorem17_strong`;
  - Lemma 38 uses `IsMultiplierWith`, `norm_deriv_bounds`, and `theorem17_uniform` for `εφ*` with a prescribed zero.
- M16, M18 (Theorem 39, Lemma 45, Theorem B necessity): a net `Σ` for `2εφ` with `Λ ∪ Σ` `ρ_φ`-separated. This is
  `theorem17_strong` for the weight `2εφ` with `Λ₀ = Λ`, which is `ρ_{2εΔφ}`-separated because
  `ρ_{2εΔφ} ≃ ρ_{Δφ}` for fixed `ε` (§6), plus the counting bound.
- M17 does its own construction with the M06 machinery.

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
- **[NOTEBOOK] Theorem 17 proof, `S₂` upper bound, p. 881 (G).**
  - The bound `S₂ ≤ … − log(2γρ(z)/|z−Λ|)` uses the point of `Λ` nearest to `z`. That point must belong to a cell of
    `I_{p₀}`.
  - This holds only if `I_{p₀}` contains every cell that meets `D(z, Rρ(z))`, with `R` the density radius
    (`sup d_φ(z,Λ) < ∞`). "`(2R_p) ∩ R_{p₀} ≠ ∅`" does not guarantee this.
  - We define "near" by `|z − a_p| < K₀ρ(a_p)`, with `K₀` chosen after the density radius (§4.1, step 5).
- **[NOTEBOOK] Theorem 17 proof, p. 881 (T, harmless).** The integral bound `∫_{D^γ(z)} log(2γρ(z)/|z−ζ|) dμ` lacks
  the factor `1/2π` (`μ_p = (1/2π)μ|R_p`).
- **[NOTEBOOK] Theorem 18 needs zeros avoiding `η`, p. 882 (G).**
  - The proof takes "a multiplier for `εφ` … such that `{η} ∪ Σ` is `ρ`-separated". Theorem 17 does not offer this.
  - The construction allows it, through the free choice of the `m`-gons in Lemma 15.
  - We include avoidance of a separated set `Λ₀` in `theorem17_strong`. It comes from M06's `lemma15`, which takes
    `Γ = Λ₀`.
- **[NOTEBOOK] Theorem 18 proof, "`#(Σ ∩ B(λ,r)) ≳ M`" (G, T).**
  - It is claimed to "follow from the construction". It follows from the counting bound (`exists_countRho_ge`, §4.5).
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

---

## 3. Notation and constants

- `ρ = ρ_μ = massRadius μ`, `Z = Z(g) = {w | g w = 0}`, `d(z,Z) = infDist z Z`.
- `corollary3 Cd`: `A₃ ≥ 1`, `γ₃ > 0` with `A₃⁻¹s^{−γ₃} ≤ ρ(x)/ρ(ζ) ≤ A₃s^{γ₃}` for `s ≥ 1`, `|x−ζ| ≤ sρ(x)`. Write
  `Λ(s) := A₃ max(s,1)^{γ₃}`.
- `massRadius_comparison Cd`: `A_c, δ_c ∈ (0,1)` with `ρ(ζ) ≤ A_c ρ(z)(1 + |z−ζ|/ρ(z))^{1−δ_c}`.
- `measure_rhoBall_bounds Cd`: `γ, A_γ`; `m(s) := A_γ max(s^γ, s^{1/γ})`.
- `lemma5a Cd`: `C₅`.

---

## 4. Detailed proofs

### 4.1 `theorem17_strong`

We use the M05/M06 API as drafted in `bp-geom` (§7).

**Constants, in the order fixed** (all depending only on `Cd`, and on `δ₀` from step 4 on).
1. `remark3 Cd` gives `L, a, A`, independent of the mass `s` of the cells.
2. `m := max` of the thresholds `m₀(Cd, a)` of `exists_multiplier_of_balancedCells` and `balancedCells_nearField`.
3. `lemma15 Cd m a A (K := 1)` gives `N₀ = N₀(m)`. Put `N := N₀` and `N₁ := N`, which gives `B, c₀`. This assumes the
   quantifier order requested in §7 (`N₀` before `N₁`).
4. Scales.
   - `μ' := ofReal((2π)⁻¹)•μ` (cell mass measure) and `ν := ofReal(N⁻¹)•μ' = ofReal((2πN)⁻¹)•μ` (scale measure).
     Both are doubling with constant `Cd` (`IsDoublingMeasure.smul`). Write `ρ' := ρ_ν`.
   - `massRadius_smul_comparison Cd (2πN)⁻¹` gives `A₀ = A₀(Cd, N)` with `ρ ≤ ρ' ≤ A₀ρ`, using `(2πN)⁻¹ ≤ 1`.
   - Set `δ₀' := min(δ₀/A₀, a)`, and rerun step 3 with `δ := δ₀'` for `Γ` if `lemma15` uses one `δ` for both the centres
     and `Γ`.
5. `isBalancedCells_of_partition Cd (K := N)` (`μ' ≤ N•ν`) gives `E`. Corollary3 constants `Λ(s)` and
   `massRadius_comparison` constants for `ν`.
6. Density radius `R' := (A+B)Λ(A)` at scale `ρ'`, and near radius `L₀ := R' + 1`. `N_L` bounds the number of zeros in
   `D(z, L₀ρ'(z))`, by separation and doubling (`countRho_le`). `C_nf := balancedCells_nearField … L₀`.

**Construction.**
- For `Λ₀` `δ₀`-separated for `μ`: since `ρ ≤ ρ' ≤ A₀ρ`, it is `δ₀/A₀`-separated for `ν`, and `IsRhoSeparatedWith.mono`
  lowers the constant to `δ₀'`.
- `remark3 Cd` applied to `μ'` with `s := N` gives `R` with `IsQuasiSquarePartition μ' ν N L a A R`.
- Apply `lemma15` with:
  - reference measure `ν`;
  - centres `c_k := (R k).centre`, which are `a`-separated at scale `ρ'` (`IsQuasiSquarePartition.separated`);
  - `α_k := μ'|R_k`, carried by `D̄(c_k, Aρ'(c_k))` (`subset_closedBall`), of mass `N` (`measure_eq`);
  - `Λ'_k := ∅`, `N_k := N`, and `Γ := Λ₀`.
- This gives `Z_k` with `#Z_k = N`, `Z_k ⊆ D̄(c_k, Bρ'(c_k))`, the moments of `μ'|R_k` up to order `< m`, pairwise
  disjoint, disjoint from `Λ₀`, and `Λ₀ ∪ ⋃ Z_k` `c₀`-separated for `ν`.
- `isBalancedCells_of_partition` (with `μ := μ'`, reference `ν`, `K = N`) gives
  `IsBalancedCells ν a B N E m c (fun k ↦ μ'|R_k) 0 Z`.
- The hypothesis of `exists_multiplier_of_balancedCells` is
  `∫χ dμ = 2π∫χ dμ' = 2π Σ_k ∫_{R_k} χ dμ'`, by `IsQuasiSquarePartition.sum_restrict` and `integral_sum_measure`.
  It gives `g` entire, `g(w) = 0 ↔ w ∈ Z := atomSet Z`, simple zeros, and `log|g| = φ − cellSum` off `Z`.

**Avoidance and separation.**
- `Disjoint Z Λ₀` comes from `∀ k, Disjoint (Z k) Γ`.
- `Z ∪ Λ₀` is `c₀`-separated for `ν`, hence for `μ`, since `ρ ≤ ρ'`. Take `δ := c₀`; then `Z` itself is `δ`-separated
  for `μ` (`IsRhoSeparatedWith.mono`).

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

*Alternative without M06's near field.* If `balancedCells_nearField` is not available in this form, the near field can
be done by hand from the far field (`balancedCells_farField`) as in the paper's `S₂`:
- **Moment zero.** `cellPot_k = (2π)⁻¹∫_{R_k} log(L/|z − ζ|) dμ + Σ_{x∈Z_k} log(|z − x|/L)` for near cells, with
  `L := 2γρ(z)`.
- **Upper bound.** Keep only the nearest zero, and bound the integral by `lemma5a`.
- **Lower bound.** Separation, with a bounded number of near cells.

### 4.2 `exists_countRho_ge`

- Take `γ, A_γ` from `measure_rhoBall_bounds`.
- Choose `s₀ := max(1, (2πMA_γ)^{1/γ})`, so `(2π)⁻¹A_γ⁻¹ s₀^γ ≥ M`.
- Since `κ < 1`, `t − C₁(1+t)^κ → ∞`. Concretely:
  - for `κ ≤ 0`, `(1+t)^κ ≤ 1`, so take `r := s₀ + |C₁|`;
  - for `0 < κ < 1`, take `r` with `r ≥ s₀ + |C₁|(1+r)^κ`, which exists by `tendsto_rpow_div` / `isLittleO` of
    `(1+t)^κ` against `t`.
- Then `μ(D^{r − C₁(1+r)^κ}(z)) ≥ A_γ⁻¹ s₀^γ`, so `countRho μ Z z r ≥ M` (in `ℝ≥0∞`, then in `ℕ∞` via `ENat.toENNReal_le`).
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

### 4.6 `theorem18_strong`

**Setup.**
- `ν := ENNReal.ofReal ε • μ`, weight `εφ`. Then `IsDoublingWeight (εφ) ν` (`IsDoublingWeight.const_mul`, `Peak.lean`)
  and `IsDoublingWith ν Cd` (`isDoublingWith_smul`).
- `A_ε ≥ 1` from `massRadius_smul_comparison Cd ε`: `A_ε⁻¹ρ_μ ≤ ρ_ν ≤ A_ερ_μ`.
- `theorem17_strong Cd 1 one_pos` gives `(C_h, R_h, δ_h, C₁, κ)`. Apply it to `(εφ, ν)` with `Λ₀ := {η}`
  (`IsRhoSeparatedWith ν 1 {η}` holds trivially). This gives `h` with:
  - `IsMultiplierWith (εφ) ν C_h R_h δ_h h`;
  - `η ∉ Z(h)`, and `Z(h) ∪ {η}` `δ_h`-separated. Hence `c_hρ_ν(η) ≤ |σ − η|` for every zero `σ`, with `c_h := δ_h`;
  - the counting bound.
- `exists_countRho_ge Cd C₁ κ m` gives `r_m`, with `#(Z(h) ∩ D̄_ν^{r_m}(η)) ≥ m`. Choose a finite `S ⊆ Z(h)` with
  `#S = m`, `|σ − η| ≤ r_mρ_ν(η)` for `σ ∈ S` (`Set.exists_subset_encard_eq`, then `Set.Finite.toFinset`).

**The function.**
- `h` vanishes on `S`, so `h = Π_{σ∈S}(z − σ) · Q` with `Q` entire. Proof by induction on `S` with `dslope`: if `F`
  vanishes on `insert σ S'` then `dslope F σ` vanishes on `S'` (`dslope_of_ne`, `σ ∉ S'`), and
  `F = (z−σ)·dslope F σ` (`sub_smul_dslope`). This is an auxiliary lemma to add in `Peak.lean`.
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
- For `q ≥ 0`: if `m ≥ 1`, `1 + q^m ≤ (1+q)^m` (`add_pow_le_pow_mul_pow_of_sq_le_sq` or the binomial theorem), so
  `C/(1+q)^m ≤ 2C/(1+q^m)`.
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

## 5. Lean statements (verbatim)

`Multiplier.lean`:

```lean
structure IsMultiplierWith (φ : ℂ → ℝ) (μ : Measure ℂ) (C R δ : ℝ) (g : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ g
  separated : IsRhoSeparatedWith μ δ {w | g w = 0}
  dense : ∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z
  le_norm : ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖
  norm_le : ∀ z, ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z))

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
              ENNReal.ofReal (1 / (2 * Real.pi)) * μ (rhoBall μ z (t + C₁ * (1 + t) ^ κ)) :=
  sorry

theorem IsMultiplierWith.replace_zero (Cd : ℝ≥0) (C R δ K δ' : ℝ) (hδ : 0 < δ) (hδ' : 0 < δ') :
    ∃ C' R' : ℝ, 0 < C' ∧ 0 < R' ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ g : ℂ → ℂ, IsMultiplierWith φ μ C R δ g →
      ∀ a w : ℂ, g a = 0 → dist w a ≤ K * massRadius μ a → (g w = 0 → w = a) →
        IsRhoSeparatedWith μ δ' (insert w ({z | g z = 0} \ {a})) →
        IsMultiplierWith φ μ C' R' δ' (fun z ↦ (z - w) * dslope g a z) := sorry

theorem theorem17_uniform (Cd : ℝ≥0) :
    ∃ C R δ : ℝ, 0 < C ∧ 0 < R ∧ 0 < δ ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ z₀ : ℂ, ∃ g : ℂ → ℂ, IsMultiplierWith φ μ C R δ g ∧ g z₀ = 0 :=
  sorry

theorem theorem17 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (z₀ : ℂ) :
    ∃ (g : ℂ → ℂ) (R C : ℝ), Differentiable ℂ g ∧ g z₀ = 0 ∧ 0 < C ∧
      IsRhoSeparated μ {w | g w = 0} ∧
      (∀ z, ∃ w, g w = 0 ∧ dist z w ≤ R * massRadius μ z) ∧
      ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) ≤ ‖g z‖ ∧
        ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z {w | g w = 0} / massRadius μ z)) := sorry

theorem IsMultiplierWith.norm_deriv_bounds {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ}
    {g : ℂ → ℂ} (hg : IsMultiplierWith φ μ C R δ g) (hφ : IsDoublingWeight φ μ) (hδ : 0 < δ)
    {a : ℂ} (ha : g a = 0) :
    C⁻¹ * (Real.exp (φ a) / massRadius μ a) ≤ ‖deriv g a‖ ∧
      ‖deriv g a‖ ≤ C * (Real.exp (φ a) / massRadius μ a) := sorry

theorem exists_countRho_ge (Cd : ℝ≥0) (C₁ κ : ℝ) (hκ : κ < 1) (M : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (Z : Set ℂ) (z : ℂ),
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal (1 / (2 * Real.pi)) *
          μ (rhoBall μ z (t - C₁ * (1 + t) ^ κ)) ≤ (countRho μ Z z t : ℝ≥0∞)) →
        (M : ℕ∞) ≤ countRho μ Z z r := sorry
```

`Peak.lean`:

```lean
theorem isDoublingWith_smul {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingWith μ Cd) (c : ℝ≥0∞) :
    IsDoublingWith (c • μ) Cd := sorry

theorem IsDoublingWeight.const_mul {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {c : ℝ} (hc : 0 < c) : IsDoublingWeight (fun z ↦ c * φ z) (ENNReal.ofReal c • μ) := sorry

theorem theorem18_strong (Cd : ℝ≥0) (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃ C c r : ℝ, 0 < C ∧ 0 < c ∧ 0 < r ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ η : ℂ, ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P η = 1 ∧
        (∀ z, ‖P z‖ ≤
          C * Real.exp (ε * (φ z - φ η)) / (1 + dist z η / massRadius μ η) ^ m) ∧
        ∀ z ∈ rhoBall μ η r, c * Real.exp (ε * (φ z - φ η)) ≤ ‖P z‖ := sorry

theorem theorem18 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (ε : ℝ) (hε : 0 < ε)
    (m : ℕ) :
    ∃ C : ℝ, ∀ η : ℂ, ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P η = 1 ∧
      ∀ z, ‖P z‖ ≤ C * Real.exp (ε * (φ z - φ η)) / (1 + (dist z η / massRadius μ η) ^ m) :=
  sorry

theorem remark6_uniform (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ z : ℂ,
        (∀ f : ℂ → ℂ, MemFock φ μ p f →
          ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C * fockNorm φ μ p f) ∧
        ∃ f : ℂ → ℂ, MemFock φ μ p f ∧ fockNorm φ μ p f ≤ 1 ∧ C⁻¹ * Real.exp (φ z) ≤ ‖f z‖ :=
  sorry

theorem remark6 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
      (∀ f : ℂ → ℂ, MemFock φ μ p f →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C * fockNorm φ μ p f) ∧
      ∃ f : ℂ → ℂ, MemFock φ μ p f ∧ fockNorm φ μ p f ≤ 1 ∧ C⁻¹ * Real.exp (φ z) ≤ ‖f z‖ :=
  sorry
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
- **§8 (Theorem B, strict inequality).**
  - Use `theorem17_strong Cd δ'` for the weight `2εφ`, with Laplacian `ν := ofReal(2ε)•Δφ` (doubling `Cd`), and
    `Λ₀ := Λ`. Here `δ' := δ_Λ/A_{2ε}`.
  - This works because `Λ` is `δ_Λ`-separated for `Δφ`, and `ρ_{Δφ} ≤ ρ_ν ≤ A_{2ε}ρ_{Δφ}` for `2ε ≤ 1`
    (`massRadius_smul_comparison`; a smaller measure has a larger mass radius). So `Λ` is `δ'`-separated for `ν`.
  - Result: `Σ ∪ Λ` is `ρ_ν`-separated, hence `ρ_φ`-separated (`ρ_φ ≤ ρ_ν`), with a constant depending on `Cd`, `δ_Λ`
    and `ε`. This suffices, since `ε` is fixed in that argument.
  - The density of `Σ` relative to `Δφ` follows from the counting bound for `ν`. Since `ν = 2εΔφ`, the discs of
    `D^±_{Δφ}` are discs of `ν`-radius `tρ_φ/ρ_ν ≥ t/A_{2ε} → ∞`.
- **Lemma 38.** `theorem17_uniform` for `εφ*` with a prescribed zero `z₀ ∉ Λ*` gives a zero outside `Λ*`. The bounds
  `|f'(λ)| ≃ e^{φ(λ)}/ρ(λ)` come from `norm_deriv_bounds`.
- **Theorem C, Lemma 27(c), (d).** `theorem18_strong` with `ε = 1` and its lower bound on `D^r(η)`.

---

## 7. Interface: needed from other modules

### From M05/M06 (draft in worktree `bp-geom`, commit `54fe030`; used as is)

The proof of `theorem17_strong` (§4.1) uses these statements of the M05/M06 draft (`Partition.lean`, `CellPotentials.lean`,
`Discretization.lean`), quoted from that draft:
- `remark3' (Cd) (s) (hs : 0 < s) : ∃ L a A, … ∀ μ, IsDoublingMeasure μ Cd → ∃ R : ℕ → Box,
  IsQuasiSquarePartition μ μ s L a A R`.
- `IsQuasiSquarePartition` fields `iUnion_eq`, `pairwise_disjoint`, `measure_eq`, `subset_closedBall`, and the lemmas
  `IsQuasiSquarePartition.separated`, `.sum_restrict`, `Box.measurableSet_toSet`.
- `lemma15 (Cd) (m) (δ A K) (hδ) (N₁) : ∃ N₀ B c₀, … ∀ μ c α Λ' N Γ, … IsRhoSeparatedWith μ δ Γ → ∃ Z, …
  (∀ k, Disjoint (Z k : Set ℂ) Γ) ∧ IsRhoSeparatedWith μ c₀ (Γ ∪ ⋃ k, (Z k : Set ℂ))`.
- `isBalancedCells_of_partition`, `exists_multiplier_of_balancedCells` (zero set `= atomSet`, simple zeros,
  `log|g| = φ − cellSum` off the atoms), `balancedCells_nearField`, `balancedCells_atomSet_finite`.
- `corollary10 (Cd) (T)` (M05), for the counting bound.

**One request to M06 (quantifier order in `lemma15`).**
- `lemma15` takes `N₁` as a parameter and then provides `N₀`, but its hypotheses require `N₀ ≤ N_k ≤ N₁`. As stated, a
  user cannot guarantee `N₀ ≤ N₁`.
- In M06's own proof `N₀ = max(m,1)²` does not depend on `N₁`, as in `exists_separated_psum`. The statement should read
  `∃ N₀, 1 ≤ N₀ ∧ ∀ N₁, ∃ B c₀, …`, or keep `B` before `N₁` as in `exists_separated_psum`.
- Theorem 17 uses `N_k = N := N₀` (and Theorem 41 uses `N₁ := Mn` with `n` large).

**If M06's `balancedCells_nearField` changes form,** §4.1 contains a self-contained near-field argument from the far field
(`balancedCells_farField`) and `lemma5a`.

### From M02 (not provided there; stated in this worktree, sorry'd)

- `massRadius_nonneg`, `massRadius_le_add_dist`, `continuous_massRadius_any` (`Local.lean`, M07): `ρ` is nonnegative
  and 1-Lipschitz for **every** measure. Used for measurability of `σ`'s density in Fatou (M07), and in M10.
- `isDoublingWith_smul`, `IsDoublingWeight.const_mul` (`Peak.lean`): the weight `cφ` with Laplacian `cμ`.
  - Used for `εφ` in Theorem 18. M14 needs `const_mul` for `(1+ε)φ` and M18 for `2εφ`, so the coordinator may want to
    move these to M02.
  - Proof: `∫ cφ Δχ = c∫χ dμ = ∫χ d(cμ)` (`integral_smul_measure`, `ENNReal.toReal_ofReal`); the same doubling constant
    (`mul_le_mul_left'`); `cμ ≠ 0`.

### From M01 / vendored OC (exist)

Only through M06's `exists_multiplier_of_balancedCells`: `OC.IsWeakLogModulus` and
`OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus` (`LogModulusWeak.lean`, unconditional).

## 8. Implementation notes

- **Imports.** `Multiplier.lean` needs `MarcoMassanedaOrtega.Bridge` (for `OC.IsWeakLogModulus`) and M06's
  `CellPotentials`.
- **Auxiliary lemmas** to add (new declarations are allowed after the freeze):
  - `exists_eq_prod_mul` (division by `Π(z − σ)`, §4.6);
  - `infDist` attained on a locally finite closed set (§4.1);
  - the near-cell counting (§4.1, step 6).
- **Junk values.**
  - `Real.log 0 = 0` appears in `cellPot` at nodes, and is irrelevant: the near-field estimate is for `z ∉ Z`.
  - `infDist z ∅ = 0` cannot occur: `Z ≠ ∅` by density.
- **`ℕ∞` vs `ℝ≥0∞`.** `countRho` is `ℕ∞`; the counting bound casts it to `ℝ≥0∞` (`ENat.toENNReal`).
  `exists_countRho_ge` concludes in `ℕ∞` (`(M : ℕ∞) ≤ …`).
