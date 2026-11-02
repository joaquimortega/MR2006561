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
  - proposed: `IsDoublingWeight.const_mul`, `isDoublingWith_smul`, `massRadius_le_add_dist` (§7).
- M03: `lemma5a`, `lemma5b_sigma`, `IsRhoSeparatedWith`, `IsDoublingMeasure.locallyIntegrable_log_norm_sub` (`bp-core`).
- M06 (cell potentials, **interface §7**): `IsCellSystem`, `nodeSet`, `cellPot`, `multPot`, `exists_cellSystem`,
  `multPot_props`, `farField_tsum_le`.
- M07: `norm_le_fockNorm`.
- Vendored OC: `OC.IsWeakLogModulus`, `OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus` (`LogModulusWeak.lean`).
- Mathlib (names checked):
  - `dslope`, `dslope_same`, `dslope_of_ne`, `sub_smul_dslope`, `continuousAt_dslope_same`, `Differentiable.dslope`
    (via `differentiableOn_dslope`);
  - `Metric.infDist`, `infDist_le_dist_of_mem`, `continuous_infDist_pt`, `IsCompact.exists_isMinOn`;
  - `Set.exists_subset_encard_eq`, `Summable.tsum_subtype_add_tsum_subtype_compl`, `analyticOrderAt`, `le_of_tendsto`;
  - `measure_iUnion`, `Measure.count`.

**Used by.**
- M10 (Theorem C): `theorem18_strong` with `ε = 1`.
- M13:
  - Lemma 27(a) uses `remark6_uniform`;
  - Lemma 27(c), (d) use `theorem18_strong` with the lower bound;
  - Theorem 31 uses `IsMultiplierWith.norm_deriv_bounds`.
- M14:
  - Lemma 34 and Theorem 35 use `theorem18_strong`;
  - Lemma 37 (nets) uses the counting bound of `theorem17_strong`;
  - Lemma 38 uses `IsMultiplierWith`, `norm_deriv_bounds`, and `theorem17_uniform` for `εφ*` with a prescribed zero.
- M16, M18 (Theorem 39, Lemma 45, Theorem B necessity): a net `Σ` for `2εφ` with `Λ ∪ Σ` `ρ_φ`-separated. This is
  `theorem17_strong` with `μ₀ = Δφ`, `μ = 2εΔφ` (two scales), plus the counting bound.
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
  - We include avoidance of a separated set `Λ₀` in `theorem17_strong`. It comes from the M06 interface
    `exists_cellSystem`.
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
2. **`theorem17_strong`, uniform in `Cd`, with:**
   - **Avoidance at two scales.** `Λ₀` is separated with respect to a second measure `μ₀` with `ρ_{μ₀} ≤ ρ_μ`.
     - Case `μ₀ = μ`: Theorem 18 with `Λ₀ = {η}`.
     - Case `μ₀ = Δφ`, `μ = 2εΔφ`: §8, Theorem B necessity, where `Λ` is `ρ_φ`-separated and `Σ` is a net for `2εφ`.
       There `Λ` is *not* `ρ_{2εφ}`-separated, so a single-scale statement would not apply.
   - The zeros keep the distance `c δ₀ ρ_{μ₀}(a)` from every `a ∈ Λ₀`, and `Z(g) ∪ Λ₀` is `ρ_{μ₀}`-separated with
     constant `c δ₀`.
   - The hypothesis `δ₀ ≤ 1` is needed. For `δ₀ ≫ 1` the demanded avoidance `cδ₀ρ(a)` would exceed the density radius
     of the zeros, which is impossible.
   - The hypothesis `ρ_{μ₀} ≤ ρ_μ` is needed. Otherwise forbidden discs could cover whole cells.
   - **Junk values.** If `μ₀` is not doubling, `massRadius μ₀` may vanish. The conclusions are then weaker, but remain
     true:
     - `massRadius` is 1-Lipschitz for every measure (§7, `massRadius_le_add_dist`);
     - the union separation is therefore still provable;
     - disjointness `Z ∩ Λ₀ = ∅` is not claimed, since it fails when `ρ_{μ₀} ≡ 0`. For doubling `μ₀` it follows from
       avoidance and `ρ_{μ₀} > 0`.
   - **Counting bound** with an explicit error `ε(t) = C₁(1 + t)^κ`, `κ < 1`, for all `t ≥ 0`. For `t < 0` the rpow of a
     negative base is junk; `t ≥ 0` is all that is used. `ε(t)/t → 0`, which is the hypothesis of Lemma 11 (M04).
     Lemma 37 (M14) gets `D^± = 1/2π` from it.
   - **No prescribed zero** in the strong form. Moving a zero changes counts by `±1`, which would spoil the exact counting
     bound; no user needs both features at once.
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

**Constants, in the order fixed:**
1. `m := max(m₀^{(multPot_props)}(Cd), m₀^{(farField)}(Cd))`, the moment order.
2. `exists_cellSystem Cd m` gives `n₀ ≥ 1`, `A`, `δ`, `c₀`. Increase `A` to `max(A, 1)`; `IsCellSystem` is monotone in
   `A` for the fields `subset` and `nodes_subset`.
3. `Λ₁ := Λ(A)`. For every cell `p` and every `ζ ∈ R_p ∪ Zc_p` (so `|ζ − a_p| ≤ Aρ(a_p)`), corollary3 gives
   `Λ₁⁻¹ ρ(a_p) ≤ ρ(ζ) ≤ Λ₁ρ(a_p)`.
4. **Density radius** `R := 2AΛ₁`.
   - Every `z` lies in some `R_p` (`iUnion_eq`), and `Zc_p ≠ ∅` (`card = n₀ ≥ 1`).
   - For `x ∈ Zc_p`: `|z − x| ≤ 2Aρ(a_p) ≤ 2AΛ₁ρ(z)`.
5. **Near threshold** `K₀ := R Λ(R) Λ₁ + 3A + 1` (so `K₀ ≥ 2A`, as `farField_tsum_le` requires).
   - Claim: if `x*` is a node with `|z − x*| ≤ Rρ(z)` and `x* ∈ Zc_{p*}`, then `|z − a_{p*}| < K₀ρ(a_{p*})`.
   - Proof: `ρ(z) ≤ Λ(R)ρ(x*)` (corollary3 at `z`) and `ρ(x*) ≤ Λ₁ρ(a_{p*})`. So
     `|z − a_{p*}| ≤ Rρ(z) + Aρ(a_{p*}) ≤ (RΛ(R)Λ₁ + A)ρ(a_{p*})`.
6. **Near cells** `N(z) := {p : |z − a_p| < K₀ ρ(a_p)}`, `Λ₂ := Λ(K₀)`, `γ' := (K₀ + A)Λ₂`.
   - For `p ∈ N(z)`: `Λ₂⁻¹ρ(z) ≤ ρ(a_p) ≤ Λ₂ ρ(z)` (corollary3 at `a_p`).
   - All points of `R_p ∪ Zc_p` lie within `(K₀ + A)ρ(a_p) ≤ γ'ρ(z)` of `z`.
   - The cells `R_p`, `p ∈ N(z)`, are disjoint, of mass `2πn₀`, and lie in `D(z, 2γ'ρ(z))`. Hence
     `#N(z) ≤ N₁ := ⌊m(2γ')/(2πn₀)⌋`.
   - Nodes `x` of near cells satisfy `ρ(x) ≥ Λ₁⁻¹ρ(a_p) ≥ (Λ₁Λ₂)⁻¹ρ(z)`.
7. `C_far := farField_tsum_le Cd … m n₀ A K₀`.
8. `C_up := −log(2γ') + (2π)⁻¹ C₅ m(2γ') + C_far` and `C_low := log(2γ') + N₁n₀ ℓ + C_far`, with
   `ℓ := |log(δ/(4γ'Λ₁Λ₂))|`. Set `C := exp(max(C_up, C_low, 0))`.
9. `c := min(c₀/2, δ, 1)`.
10. `κ := 1 − δ_c ∈ (0,1)` and `C₁ := 2AΛ₁A_c + 1`.

**Construction.**
- Given `(φ, μ)`, `μ₀`, `δ₀`, `Λ₀`: `exists_cellSystem` gives `(R, a, Zc)` with `IsCellSystem μ n₀ m A R a Zc`, the
  separation `IsRhoSeparatedWith μ δ (nodeSet Zc)`, and avoidance with `c₀`.
- Let `Z := nodeSet Zc` and `U := multPot μ R Zc`.
- `multPot_props` gives:
  - summability for every `z`;
  - `Z` locally finite;
  - `U ∈ L¹_loc`, `U` continuous on `Zᶜ`;
  - `∫ U Δχ = 2π Σᶠ_{x∈Z} χ(x) − ∫ χ dμ`.
- **Log-modulus.** Let `v := φ + U` and `n := Z.indicator 1 : ℂ → ℕ`. Then `OC.IsWeakLogModulus univ n v`:
  - `finite_support`: from local finiteness of `Z`;
  - `locallyIntegrableOn`: `φ` is continuous, `U ∈ L¹_loc`;
  - `continuousOn`: on `univ ∖ support n = Zᶜ`;
  - `laplacian_eq`: `∫ vΔχ = ∫ χ dμ + 2πΣᶠ_{x∈Z}χ(x) − ∫χ dμ = 2π Σᶠ ζ, n(ζ)χ(ζ)`. The split uses `integral_add`, with
    `φΔχ` and `UΔχ` integrable because `Δχ` is continuous with compact support.
- `OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus` with `Ω = univ`, `c = 0` (`hΩ`: `closedBall 0 r ⊆ univ` for
  `r > |z|`) gives `g`:
  - analytic on `ℂ`;
  - `|g(z)| = e^{v(z)}` for `z ∉ Z`;
  - `analyticOrderAt g z = n z`.
- Hence `g(x) = 0` iff `x ∈ Z`: order `1 ≠ 0` at nodes; elsewhere `|g| = e^v > 0`. All zeros are simple.

**Near-field estimate (for `z ∉ Z`).** Write `U(z) = Σ_{p∈N(z)} cellPot_p(z) + Σ_{p∉N(z)} cellPot_p(z)`
(`Summable.tsum_subtype_add_tsum_subtype_compl`). The second sum has absolute value `≤ C_far`. For the first:
- `d := d(z,Z) ≤ Rρ(z)` (step 4) is attained at a node `x*` ∈ `Zc_{p*}`. `Z` is closed and locally finite, so
  `Z ∩ D̄(z, Rρ(z))` is finite and nonempty; use `Finset.exists_min_image`. By step 5, `p* ∈ N(z)`.
- **Moment zero.** `#Zc_p = n₀ = (2π)⁻¹μ(R_p)`, so for `p ∈ N(z)`, with `L := 2γ'ρ(z)`:
  `cellPot_p(z) = Σ_{x∈Zc_p} log(|z−x|/L) + (2π)⁻¹∫_{R_p} log(L/|z−ζ|) dμ(ζ)`. The constants
  `n₀ log L − (2π)⁻¹μ(R_p) log L` cancel; the integrals are finite by `locallyIntegrable_log_norm_sub`.
- For nodes of near cells, `|z−x| ≤ γ'ρ(z) < L`, so `log(|z−x|/L) < 0`. For `ζ ∈ R_p`, `p ∈ N(z)`: `log(L/|z−ζ|) ≥ log 2`.
- **Upper bound.**
  - Keep only the node `x*` and drop the other (negative) node terms.
  - The integrals over the disjoint near cells add up to at most
    `(2π)⁻¹∫_{D(z,L)} log(L/|z−ζ|) dμ ≤ (2π)⁻¹∫_{D(z,L)} log(2L/|z−ζ|) dμ ≤ (2π)⁻¹C₅ μ(D(z,L))`, by `lemma5a`.
  - And `μ(D(z,L)) = μ(D^{2γ'}(z)) ≤ m(2γ')`.
  - Hence `Σ_{N(z)} ≤ log(d/ρ(z)) − log(2γ') + (2π)⁻¹C₅ m(2γ')`.
- **Lower bound.**
  - Drop the (positive) integrals, so `Σ_{N(z)} ≥ log(d/L) + Σ_{x ≠ x*} log(|z−x|/L)`, the sum over nodes of near cells.
  - For such `x ≠ x*`: `|z−x| ≥ d = |z − x*|`, so `|x−x*| ≤ 2|z−x|`. Separation gives
    `|z−x| ≥ (δ/2)max(ρ(x),ρ(x*)) ≥ (δ/2)(Λ₁Λ₂)⁻¹ρ(z)`. So each term is `≥ log(δ/(4γ'Λ₁Λ₂)) ≥ −ℓ`.
  - There are at most `N₁n₀` terms. Hence `Σ_{N(z)} ≥ log(d/ρ(z)) − log(2γ') − N₁n₀ℓ`.
- Therefore `log(d/ρ(z)) − C_low ≤ U(z) ≤ log(d/ρ(z)) + C_up`.

**Multiplier bounds.**
- For `z ∉ Z`: `|g(z)| = e^{φ(z)}e^{U(z)}`, and `e^{log(d/ρ)} = d/ρ` (`d > 0`), so
  `C⁻¹e^{φ}d/ρ ≤ |g| ≤ Ce^{φ}d/ρ`.
- For `z ∈ Z`: `g(z) = 0` and `d = 0` (`infDist_zero_of_mem`); both sides vanish.
- Separation (from `exists_cellSystem`) and density (step 4) complete `IsMultiplierWith φ μ C R δ g`.

**Avoidance and union separation.**
- `exists_cellSystem` gives `c₀δ₀ρ_{μ₀}(a) ≤ |x − a|` for `x ∈ Z`, `a ∈ Λ₀`; and `c ≤ c₀`.
- Union separation with constant `cδ₀`, for distinct `u, v ∈ Z ∪ Λ₀`:
  - **`u, v ∈ Z`:** `|u − v| ≥ δ max(ρ_μ) ≥ δ max(ρ_{μ₀}) ≥ cδ₀ max(ρ_{μ₀})`, since `ρ_{μ₀} ≤ ρ_μ`, `c ≤ δ`, `δ₀ ≤ 1`.
  - **`u, v ∈ Λ₀`:** `≥ δ₀ max ≥ cδ₀ max`, as `c ≤ 1`.
  - **`u ∈ Z`, `v = a ∈ Λ₀`:** let `t := |u − a| ≥ c₀δ₀ρ_{μ₀}(a)`. By `massRadius_le_add_dist`,
    `max(ρ_{μ₀}(u), ρ_{μ₀}(a)) ≤ ρ_{μ₀}(a) + t ≤ t(1 + 1/(c₀δ₀))`. Hence
    `t ≥ (c₀δ₀/(1 + c₀δ₀)) max ≥ (c₀δ₀/2) max ≥ cδ₀ max`, using `c₀δ₀ ≤ 1`.
  - If `ρ_{μ₀}(a) = 0`, the same computation gives `max ≤ t` and `cδ₀ ≤ 1`.

**Counting bound.** Fix `z`, `t ≥ 0`, and `ε := C₁(1+t)^κ`.
- For any cell `p` and any `ζ ∈ R_p ∪ Zc_p` with `|ζ − z| ≤ tρ(z)`:
  - `ρ(ζ) ≤ A_cρ(z)(1+t)^κ` (`massRadius_comparison`; `x ↦ x^κ` is monotone on `[1,∞)`);
  - hence `2Aρ(a_p) ≤ 2AΛ₁ρ(ζ) ≤ (C₁ − 1)(1+t)^κ ρ(z) < ε ρ(z)`.
- **Lower bound.**
  - Let `P_low := {p : R_p ∩ D^{t−ε}(z) ≠ ∅}`. For `p ∈ P_low`, pick `ζ ∈ R_p` with `|ζ − z| < (t−ε)ρ(z) ≤ tρ(z)`.
  - Every `x ∈ Zc_p` has `|x − z| ≤ |x − a_p| + |a_p − ζ| + |ζ − z| < 2Aρ(a_p) + (t − ε)ρ(z) < tρ(z)`, so
    `Zc_p ⊆ D̄^t(z)`.
  - `#(Z ∩ D̄^t(z)) = Σ'_p #(Zc_p ∩ D̄^t(z))` (disjoint union; use `Measure.count` and `measure_iUnion`) `≥ Σ'_{P_low} n₀`.
  - `Σ'_{P_low} n₀ = (2π)⁻¹ Σ'_{P_low} μ(R_p) = (2π)⁻¹ μ(⋃_{P_low}R_p) ≥ (2π)⁻¹ μ(D^{t−ε}(z))`, since the cells cover
    `ℂ` and `D^{t−ε}(z) ⊆ ⋃_{P_low}R_p`.
  - `ENNReal.ofReal(1/2π) · ofReal(2πn₀) = n₀`.
- **Upper bound.**
  - Let `P_up := {p : Zc_p ∩ D̄^t(z) ≠ ∅}`. Then `#(Z ∩ D̄^t(z)) ≤ Σ'_{P_up} n₀ = (2π)⁻¹μ(⋃_{P_up}R_p)`.
  - For `p ∈ P_up` with node `x`, `|x − z| ≤ tρ(z)`, and any `ζ ∈ R_p`:
    `|ζ − z| ≤ 2Aρ(a_p) + tρ(z) < (t + ε)ρ(z)`. So `⋃_{P_up}R_p ⊆ D^{t+ε}(z)`.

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
- `theorem17_strong Cd` with `μ₀ = μ`, `δ₀ = 1`, `Λ₀ = ∅` gives a multiplier `g₀` with constants `(C,R,δ)`.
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
- `ν := ENNReal.ofReal ε • μ`, weight `εφ`. Then `IsDoublingWeight (εφ) ν` (`IsDoublingWeight.const_mul`, M02 proposed)
  and `IsDoublingWith ν Cd` (`isDoublingWith_smul`).
- `A_ε ≥ 1` from `massRadius_smul_comparison Cd ε`: `A_ε⁻¹ρ_μ ≤ ρ_ν ≤ A_ερ_μ`.
- `theorem17_strong Cd` gives `(C_h, R_h, δ_h, c_h, C₁, κ)`. Apply it to `(εφ, ν)` with `μ₀ := ν`, `δ₀ := 1`,
  `Λ₀ := {η}` (`IsRhoSeparatedWith ν 1 {η}` holds trivially). This gives `h` with:
  - `IsMultiplierWith (εφ) ν C_h R_h δ_h h`;
  - `c_hρ_ν(η) ≤ |σ − η|` for every zero `σ`;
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

theorem theorem17_strong (Cd : ℝ≥0) :
    ∃ (C R δ c C₁ κ : ℝ), 0 < C ∧ 0 < R ∧ 0 < δ ∧ 0 < c ∧ 0 < C₁ ∧ 0 < κ ∧ κ < 1 ∧
      ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ (μ₀ : Measure ℂ) (δ₀ : ℝ) (Λ₀ : Set ℂ), 0 < δ₀ → δ₀ ≤ 1 →
        (∀ z, massRadius μ₀ z ≤ massRadius μ z) → IsRhoSeparatedWith μ₀ δ₀ Λ₀ →
      ∃ g : ℂ → ℂ, IsMultiplierWith φ μ C R δ g ∧
        (∀ w, g w = 0 → ∀ a ∈ Λ₀, c * δ₀ * massRadius μ₀ a ≤ dist w a) ∧
        IsRhoSeparatedWith μ₀ (c * δ₀) ({w | g w = 0} ∪ Λ₀) ∧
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
- **Nets (Lemma 37).** `theorem17_strong` with `Λ₀ = ∅`, `μ₀ = μ`, `δ₀ = 1`. The counting bound gives
  `(1/2π)μ(D^{t−ε(t)}) ≤ n(z,tρ(z)) ≤ (1/2π)μ(D^{t+ε(t)})` with `ε(t)/t → 0`, and Lemma 11 gives `D^± = 1/2π`.
- **§8 (Theorem B, strict inequality).**
  - Use `theorem17_strong` for the weight `2εφ`: `μ := ofReal(2ε)•Δφ`, `μ₀ := Δφ`, `Λ₀ := Λ` (`ρ_φ`-separated with
    `δ₀ ≤ 1`).
  - `ρ_{Δφ} ≤ ρ_{2εΔφ}` holds for `2ε ≤ 1`: a smaller measure has a larger mass radius (`sInf` over a smaller set).
  - Result: `Σ ∪ Λ` is `ρ_φ`-separated, with constant depending on `Cd` and `δ₀`.
  - The density of `Σ` relative to `Δφ` follows from the counting bound for `2εΔφ`.
- **Lemma 38.** `theorem17_uniform` for `εφ*` with a prescribed zero `z₀ ∉ Λ*` gives a zero outside `Λ*`. The bounds
  `|f'(λ)| ≃ e^{φ(λ)}/ρ(λ)` come from `norm_deriv_bounds`.
- **Theorem C, Lemma 27(c), (d).** `theorem18_strong` with `ε = 1` and its lower bound on `D^r(η)`.

---

## 7. Interface: needed from other modules

The statements below were typechecked in a scratch file importing `MarcoMassanedaOrtega.Integrals` (all compile with
`sorry`). No statement of M09 mentions them, so there is no provisional file under `Interface/`.

### From M06 (`CellPotentials.lean`, `Discretization.lean`), proposed names

```lean
/-- (M06) A *cell system* for `μ`: cells `R p` (a measurable partition of `ℂ` into sets of
mass `2π n₀`), centres `a p`, node sets `Zc p` with `n₀` points each, everything within
`A ρ(a p)` of `a p`, nodes of different cells disjoint, and the moments `0, …, m - 1` of the nodes
equal to those of `(2π)⁻¹ μ|R p`. -/
structure IsCellSystem (μ : Measure ℂ) (n₀ m : ℕ) (A : ℝ) (R : ℕ → Set ℂ) (a : ℕ → ℂ)
    (Zc : ℕ → Finset ℂ) : Prop where
  measurableSet : ∀ p, MeasurableSet (R p)
  pairwise_disjoint : Pairwise (Function.onFun Disjoint R)
  iUnion_eq : (⋃ p, R p) = univ
  measure_eq : ∀ p, μ (R p) = ENNReal.ofReal (2 * Real.pi * n₀)
  subset : ∀ p, R p ⊆ closedBall (a p) (A * massRadius μ (a p))
  card : ∀ p, (Zc p).card = n₀
  nodes_subset : ∀ p, ∀ x ∈ Zc p, dist x (a p) ≤ A * massRadius μ (a p)
  nodes_disjoint : Pairwise (Function.onFun Disjoint fun p ↦ (Zc p : Set ℂ))
  moments : ∀ p, ∀ k < m,
    (∑ x ∈ Zc p, x ^ k) = (2 * Real.pi : ℂ)⁻¹ * ∫ ζ in R p, ζ ^ k ∂μ

def nodeSet (Zc : ℕ → Finset ℂ) : Set ℂ := ⋃ p, (Zc p : Set ℂ)

/-- The potential of `∑_{x ∈ Zc p} δ_x - (2π)⁻¹ μ|R p`. -/
def cellPot (μ : Measure ℂ) (R : ℕ → Set ℂ) (Zc : ℕ → Finset ℂ) (p : ℕ) (z : ℂ) : ℝ :=
  (∑ x ∈ Zc p, Real.log ‖z - x‖) - (2 * Real.pi)⁻¹ * ∫ ζ in R p, Real.log ‖z - ζ‖ ∂μ

def multPot (μ : Measure ℂ) (R : ℕ → Set ℂ) (Zc : ℕ → Finset ℂ) (z : ℂ) : ℝ :=
  ∑' p, cellPot μ R Zc p z

/-- (M05 Theorem 8 + M06 Lemma 15) cells and nodes, separated, avoiding a separated set. -/
theorem exists_cellSystem (Cd : ℝ≥0) (m : ℕ) :
    ∃ (n₀ : ℕ) (A δ c : ℝ), 0 < n₀ ∧ 0 < A ∧ 0 < δ ∧ 0 < c ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (μ₀ : Measure ℂ) (δ₀ : ℝ) (Λ₀ : Set ℂ), 0 < δ₀ → δ₀ ≤ 1 →
        (∀ z, massRadius μ₀ z ≤ massRadius μ z) → IsRhoSeparatedWith μ₀ δ₀ Λ₀ →
      ∃ (R : ℕ → Set ℂ) (a : ℕ → ℂ) (Zc : ℕ → Finset ℂ), IsCellSystem μ n₀ m A R a Zc ∧
        IsRhoSeparatedWith μ δ (nodeSet Zc) ∧
        ∀ x ∈ nodeSet Zc, ∀ b ∈ Λ₀, c * δ₀ * massRadius μ₀ b ≤ dist x b := sorry

/-- (M06) Convergence, local finiteness, regularity and Laplacian of `multPot`. -/
theorem multPot_props (Cd : ℝ≥0) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (n₀ : ℕ) (A : ℝ) (μ : Measure ℂ), IsDoublingMeasure μ Cd →
      ∀ (R : ℕ → Set ℂ) (a : ℕ → ℂ) (Zc : ℕ → Finset ℂ), IsCellSystem μ n₀ m A R a Zc →
        (∀ z, Summable fun p ↦ cellPot μ R Zc p z) ∧
        (∀ K : Set ℂ, IsCompact K → (K ∩ nodeSet Zc).Finite) ∧
        LocallyIntegrable (multPot μ R Zc) ∧
        ContinuousOn (multPot μ R Zc) (nodeSet Zc)ᶜ ∧
        ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
          ∫ z, multPot μ R Zc z * Laplacian.laplacian χ z =
            2 * Real.pi * ∑ᶠ x ∈ nodeSet Zc, χ x - ∫ z, χ z ∂μ := sorry

/-- (M06) Far field: the cells far from `z` contribute a bounded amount. -/
theorem farField_tsum_le (Cd : ℝ≥0) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (n₀ : ℕ) (A K₀ : ℝ), 2 * A ≤ K₀ → ∃ C : ℝ, 0 < C ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (R : ℕ → Set ℂ) (a : ℕ → ℂ) (Zc : ℕ → Finset ℂ), IsCellSystem μ n₀ m A R a Zc →
      ∀ z : ℂ, ∑' p : {p : ℕ // K₀ * massRadius μ (a p) ≤ dist z (a p)},
        ENNReal.ofReal |cellPot μ R Zc p z| ≤ ENNReal.ofReal C := sorry
```

**Why these are true, and how M06 can prove them.**
- **`exists_cellSystem`.**
  - Use Theorem 8 (M05) with cells of mass `2πn₀`, `n₀ = mk` (`k` from [O, Lemma 5] / `OC.exists_multiset_psum`).
  - Replace each quadrature node `σ_j` by the `m`-gon `σ_j + ρ(σ_j)τ_jω^l`, `l < m`. This preserves the moments of
    order `< m`. (The paper's "degree less than `m − 1`" should read "less than `m`", B27.)
  - Separation (Lemma 15(b)) and avoidance are both choices of `τ_j` in a fixed annulus `τ₁ ≤ |τ| ≤ τ₂`.
  - **Avoidance.** The forbidden discs `D(b, cδ₀ρ_{μ₀}(b))` around `b ∈ Λ₀` near `σ_j` have total area
    `≤ 4c²·Σ π(δ₀ρ_{μ₀}(b)/2)² ≤ 4c²·π(C'ρ(σ_j))²`. The discs `D(b, δ₀ρ_{μ₀}(b)/2)` are disjoint, with
    `ρ_{μ₀} ≤ ρ_μ ≃ ρ(σ_j)` nearby.
  - So the set of bad `τ` has area `≤ 4πmC'²c²`, independent of `δ₀`. For `c = c(Cd)` small there is a good `τ_j`.
  - The previously placed nodes nearby are boundedly many, and they also exclude a set of `τ` of small area. A
    recursive (Besicovitch-family) choice as in the paper gives both properties.
- **`multPot_props`.**
  - Moment cancellation and the Taylor estimate `|log|z−ζ| − T_{a_p}(ζ)| ≤ 2(|ζ − a_p|/|z − a_p|)^m` give
    `|cellPot_p(z)| ≤ 4n₀(Aρ(a_p)/|z−a_p|)^m` for far cells.
  - Summability then follows from `lemma5b'` (`m ≥ m₀(Cd)`).
  - The Laplacian identity follows termwise from `OC.integral_logPotential_mul_laplacian` and
    `OC.integral_log_norm_sub_mul_laplacian`, plus dominated convergence for the tail.
  - These are the OC `multPot_props_plane` arguments, adapted to global doubling and unbounded `ρ`.
- **`farField_tsum_le`.**
  - For far cells, `|z − ζ| ≥ |z − a_p|/2` and `ρ(a_p) ≃ ρ(ζ)` for `ζ ∈ R_p`.
  - So `Σ_far 4n₀A^m (ρ(a_p)/|z−a_p|)^m ≲ ∫ (1 + |z−ζ|/ρ(ζ))^{−m} dμ(ζ) ≤ C` by `lemma5b'`.

If M06 provides a stronger statement (e.g. the full near/far estimate `|U(z) − log(d(z,Z)/ρ(z))| ≤ C`), §4.1 shortens
accordingly. If M06 does **not** provide avoidance, `theorem17_strong` is still provable for `Λ₀ = ∅` and, via
`replace_zero`, for finite `Λ₀` (in particular Theorem 18). The general two-scale avoidance needed by §8 then has to be
added to M06's Lemma 15.

### From M02 (proposed)

```lean
/-- `cφ` is a doubling weight with Laplacian `cμ`, for `c > 0`. -/
theorem IsDoublingWeight.const_mul {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {c : ℝ} (hc : 0 < c) : IsDoublingWeight (fun z ↦ c * φ z) (ENNReal.ofReal c • μ)

theorem isDoublingWith_smul {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingWith μ Cd) (c : ℝ≥0∞) :
    IsDoublingWith (c • μ) Cd

/-- `ρ` is 1-Lipschitz for every measure (no doubling needed). -/
theorem massRadius_le_add_dist (μ : Measure ℂ) (z w : ℂ) :
    massRadius μ z ≤ massRadius μ w + dist z w
```

`IsDoublingWeight.const_mul` is also needed by M14 for `(1+ε)φ`. Proof:
- `∫ cφ Δχ = c∫χ dμ = ∫χ d(cμ)` (`integral_smul_measure`, `ENNReal.toReal_ofReal`);
- doubling with the same constant;
- `cμ ≠ 0`.

### From M01 / vendored OC (exist)

- `OC.IsWeakLogModulus` (fields `finite_support`, `locallyIntegrableOn`, `continuousOn`, `laplacian_eq`);
- `OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus`. Its statement is quoted in the vendored
  `LogModulusWeak.lean`, with `Ω = univ`.

---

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
