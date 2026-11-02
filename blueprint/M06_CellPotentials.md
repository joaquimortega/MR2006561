# M06 — Cell potentials and discretization: Lemma 15 and the machinery of Theorems 14, 17, 41

**Lean files:** `MarcoMassanedaOrtega/CellPotentials.lean` (balanced cells, potentials, multiplier),
`MarcoMassanedaOrtega/Discretization.lean` (Lemma 15). Namespace `MMO`.

**Paper:** pp. 876–877 (Lemma 15 and its proof), pp. 877–879 (proof of Theorem 14: the potential, `I₁`, `I₂`),
pp. 880–881 (proof of Theorem 17: `S₁`, `S₂`), pp. 906–908 (proof of Theorem 41: construction of `Σ` and `h`).
PDF pages 15–20, 45–47.

**Statements covered.**

| Paper | Lean | Remark |
|---|---|---|
| Lemma 15 (p. 876) | `lemma15` | signed, avoiding a separated set; any integer mass (NOTEBOOK B17) |
| one cell of Lemma 15 | `exists_separated_psum` | Newton–Vieta + roots of unity + pigeonhole |
| the potential `∫ log|z−ζ| dσ`, `σ = Σ_k σ_k` | `IsBalancedCells`, `cellPot`, `cellSum`, `atomSet` | |
| log-integrability of the cell measures | `IsLogTame`, `isLogTame_zero`, `isLogTame_of_le_smul`, `isLogTame_of_le_smul_sigma` | |
| Taylor + moments, one cell | `abs_cellPot_le_of_far` | |
| `I₁`, `S₁` (far field) | `balancedCells_farField` | also absolute summability |
| `I₂`, `S₂` (near field) | `balancedCells_nearField` | two-sided, with the atoms |
| local finiteness, continuity, `L¹_loc` | `balancedCells_atomSet_finite`, `balancedCells_continuousOn`, `balancedCells_locallyIntegrable` | |
| `Δ ∫ log|z−ζ| dσ = 2πσ` | `balancedCells_laplacian` | |
| "there exists `h` entire with `log|h| = v`" (pp. 880, 908) | `exists_multiplier_of_balancedCells` | via vendored `LogModulus` |
| glue: partition → balanced cells | `isBalancedCells_of_partition` | Theorems 17, 41, 44 |

**Depends on.**
- M00/M02/M03 core API: `IsDoublingMeasure` and `.{massRadius_pos, continuous_massRadius, lipschitzWith_massRadius,
  measure_ball_massRadius, measure_singleton, measure_closedBall_lt_top, measure_ball_two_pow_le, smul}`,
  `massRadius_comparison`, `corollary3`, `lemma5a`, `lemma5a_offCenter`, `IsDoublingMeasure.locallyIntegrable_log_norm_sub`,
  `sigma_rhoBall_bounds`, `IsDoublingMeasure.sigmaMeasure_ball_lt_top`, `IsRhoSeparatedWith`, `IsRhoSeparatedWith.mono`,
  `lemma6` (second form, `qdist μ a z`), `countRho_le`, `encard_setOf_mem_rhoBall_le`.
- M05: `IsQuasiSquarePartition` (`.separated`, `.subset_closedBall`, `.measure_eq`), `Box.measurableSet_toSet`.
- Vendored OC (proved): `OC.exists_multiset_psum`, `OC.msPsum`, `OC.sum_shift_rootsOfUnity_pow`,
  `OC.integral_eval_eq_of_moments`, `OC.integrable_pow_sub` (`Quadrature.lean`); `OC.integral_logPotential_mul_laplacian`,
  `OC.integral_log_norm_sub_mul_laplacian`, `OC.locallyIntegrable_log_norm_sub`, `OC.integrableOn_log_norm_sub_closedBall`,
  `OC.integrableOn_log_norm_sub_uniform`, `OC.continuous_laplacian`, `OC.hasCompactSupport_laplacian`
  (`Potential/Fundamental.lean`); `OC.IsWeakLogModulus`, **`OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus`**
  (`LogModulusWeak.lean`, unconditional).
- Not vendored, to be copied with provenance (§7): from `../MR1949832/OrtegaCerdaMultipliers/Multiplier/Kernel.lean`
  (commit `0b811f4`) the plane lemmas `abs_log_sub_log_add_taylor_le`, `abs_kerPlane_sub_taylorPlane_le`,
  `exists_poly_taylorPlane`, `cellPot_eq_sub_poly` (adapted to signed cells); from `Multiplier/Potential.lean`
  `abs_kerPlane_sub_trunc_le`, `continuous_setIntegral_kerPlane` (truncation argument, to be re-done with `lemma5a`),
  `integrableOn_nodes_kerPlane`, `continuousAt_nodes_kerPlane`, `integral_nodes_kerPlane_mul_laplacian`,
  `tsum_eq_sum_add_tsum_ite`, `finsum_nodeCount_mul`.
- Mathlib: `Complex.norm_log_sub_logTaylor_le`, `Complex.logTaylor`, `Complex.log_re`, `MeasureTheory.integral_re`,
  `integral_finsetSum`, `MeasureTheory.integral_tsum`, `continuousOn_tsum`, `Summable.of_norm_bounded`,
  `Summable.of_nonneg_of_le`, `norm_tsum_le_tsum_norm`, `tsum_range` (additive of `tprod_range`),
  `ENNReal.summable_toReal`, `MeasureTheory.lintegral_mono'`, `MeasureTheory.lintegral_smul_measure`,
  `MeasureTheory.integral_zero_measure`, `MeasureTheory.Measure.restrict_apply`, `AnalyticAt.analyticOrderAt_eq_zero`,
  `AnalyticAt.analyticOrderAt_eq_natCast`, `AnalyticOnNhd.differentiableOn`, `Real.log_exp`, `Complex.isPrimitiveRoot_exp`,
  `Real.mul_le_sin`, `Complex.norm_exp_ofReal_mul_I`, `Complex.norm_exp_I_mul_ofReal_sub_one`, `Set.Finite.subset`,
  `Nat.strongRec'`, `finsum_mem_eq_finite_toFinset_sum`, `ENNReal.summable_toReal`, `ENNReal.tsum_coe_ne_top_iff_summable`,
  `MeasureTheory.integral_sum_measure`, `MeasureTheory.tendsto_measure_iInter_atTop`, `TendstoLocallyUniformly.continuous`,
  `MeasureTheory.continuous_of_dominated`, `measurable_of_tendsto_metrizable'`, `MeasureTheory.Measure.addHaar_smul`,
  `MeasureTheory.Measure.integral_comp_smul`.

**Used by.**
- M08, Theorem 14: `IsBalancedCells μ δ A M E m c ν̃ (μ|R) ∅`, `balancedCells_nearField` (with no atoms: `|U| ≤ C`),
  `balancedCells_continuousOn` (continuity everywhere), `balancedCells_laplacian` (`Δψ = ν̃`), `lemma15`,
  `isLogTame_of_le_smul`, `isLogTame_of_le_smul_sigma`.
- M09, Theorem 17 (and Theorem 18, Lemma 21 through it): `lemma15` with `Γ = {z₀}`, `isBalancedCells_of_partition`,
  `exists_multiplier_of_balancedCells`, `balancedCells_nearField`.
- M14, Lemma 37 (nets): the structure of the construction of Theorem 17 (`N` atoms per cell, all within `Bρ(c_k)`).
- M17, Theorem 41: `lemma15` with `Γ = Λ`, `Λ'_k = Λ ∩ R_k`; `isBalancedCells_of_partition` for `(1−ε)Δφ/2π`;
  `exists_multiplier_of_balancedCells` for the weight `(1−ε)φ`; `balancedCells_nearField`.
- M18, Theorem 44: nets avoiding `Λ` (`lemma15` with `Γ = Λ`).

---

## 1. The paper

**Lemma 15 (p. 876).** "Let `μ` be a positive doubling measure in `ℂ`. Fix `m ∈ ℕ`. There exist `k ∈ ℕ` and `C > 0` such
that for any partition `{R_p}_p` as in Theorem 8 with `μ(R_p) = mk` there are points `λ^{(p)}_1, …, λ^{(p)}_{mk} ∈ CR_p` such
that (a) `μ_p = μ|R_p` and `ν_p = Σ_{j=1}^{mk} δ_{λ^{(p)}_j}` have the same first `m` moments. (b) `Λ = {λ^{(p)}_j}_{p,j}` is a
`ρ`-separated sequence."

*Proof (printed, pp. 876–877).* "By Lemma 5 of [Or], there exists `k ∈ ℕ` such that for all measure `μ_p` supported in a
rectangle `R_p` with total mass `mk`, there are points `σ^{(p)}_1, …, σ^{(p)}_k ∈ R_p` such that `μ_p` and
`m Σ_{j=1}^k δ_{σ^{(p)}_j}` have the same first `m` moments. In order to get a separated sequence replace each `σ^p_j` by
`m` points `γ^{(p)}_{j,l} = σ^{(p)}_j + ρ(σ^{(p)}_j) τ^{(p)}_j e^{i2πl/m}`, `l = 0, …, m−1`, lying on a circle around
`σ^{(p)}_j`. Since for all polynomials `p` of degree less than `m − 1`, `m p(σ^{(p)}_j) = Σ_{l=0}^{m−1} p(γ^{(p)}_{j,l})`, the
measures `μ_p` and `Σ_{j,l} δ_{γ^{(p)}_{j,l}}` have still the same first `m` moments. We will be done as soon as we see that
the `τ^{(p)}_j` can be chosen uniformly bounded and so that `Λ = {γ^{(p)}_{j,l}}` is `ρ`-separated. For this we use a
Besicovitch's lemma: the family `{R_p}_p` can be split in `q` families … such that two rectangles of the same family are
far apart, in the sense that `MR^l_p ∩ MR^l_{p'} = ∅` … For the first family it is easy to choose `τ^{(p)}_j` such that the
resulting sequence `Γ₁` is `ρ`-separated. Next we choose `τ^{(p)}_j`, `p ∈ I₂`, so that `Γ₂ ∩ Γ₁` is `ρ`-separated … Choosing
`τ^{(p)}_j` recursively in this way we obtain `Λ = Γ₁ ∪ … ∪ Γ_q` `ρ`-separated."

- **[NOTEBOOK] (= B27, T).** "polynomials of degree less than `m − 1`" should be "less than `m`" (the averaging identity
  `Σ_{l<m} (σ + τe^{2πil/m})^t = mσ^t` holds for `t < m`, which is what "the same first `m` moments" needs).
- **[NOTEBOOK] (= B28, T).** "`Γ₂ ∩ Γ₁` is `ρ`-separated" should be `Γ₂ ∪ Γ₁`.
- **[NOTEBOOK] (E, inherited from [Or]).** "points `σ^{(p)}_j ∈ R_p`" (Chebyshev-type quadrature with nodes inside the
  rectangle) is false for general measures; this was found in the formalization of [Or] (MR1949832, blueprint
  `M06_Quadrature.md` §0). The relaxed form (nodes within `2m·r` of the centre, `r` the radius of a disc containing the
  support) suffices, since Lemma 15 only claims `λ ∈ CR_p`. Here the points lie in `D̄(c_p, Bρ(c_p))`.
- **[NOTEBOOK] (G).** The choice of the `τ`'s is only sketched ("it is easy to choose"): one must show that the circles
  around *coinciding or close* base points `σ_j` (the nodes of [Or, Lemma 5] are `k`-fold repeated) can be separated, and
  that later families can avoid earlier ones with uniformly bounded `τ`. We replace this by an explicit one-cell lemma with
  circles of distinct radii and a pigeonhole choice of rotations, applied greedily cell after cell (§4).
- **[NOTEBOOK] (= B17, G).** In the proof of Theorem 41 (p. 907) Lemma 15 is applied to the signed cell measures
  `μ̃_k = μ_k − Σ_{λ∈Λ∩R_k} δ_λ` with "`μ̃(R_k) = m_k n` … Notice that `m_k ∈ ℕ`, since `μ(R_k) ∈ ℕ`", which does not follow
  (`m_k = M − #(Λ∩R_k)/n`). Lemma 15 is also needed in a form where the new points avoid `Λ` ("it is clear that we can choose
  the `τ^k_j` … so that `Λ ∪ Σ` is `ρ`-separated"), and Theorem 17 needs a prescribed zero `z₀` (stated without proof on
  p. 880). Our `lemma15` covers all three: any integer number of points `N_k ∈ [N₀, N₁]`, prescribed atoms `Λ'_k`
  subtracted from the cell measure, avoidance of a separated set `Γ`; the prescribed zero is `Γ = Λ'_{k₀} = {z₀}`.
- **[NOTEBOOK] (= B35, T).** Theorem 17's proof takes "`μ(R_p) = 2πmN`" with `N` undefined (it is `k` of Lemma 15).

**Proof of Theorem 14, the potential (pp. 877–879).** "`ψ(z) = φ(z) + (1/2π)∫ log|z−ζ| (ν̃ − Δφ)(ζ)`." Split
`2π(ψ − φ) = Σ_{p∈I_{p₀}} ∫ log|z−ζ|(ν̃_p − μ_p) + Σ_{p∉I_{p₀}} …`. "Let `p_M` denote the `M`-th Taylor polynomial of
`log(|z−ζ|/ρ(z))`. Since `ν̃_p − μ_p` have vanishing moments of order less or equal to `M`, we can estimate
`I₁ := |Σ_{p∉I} ∫ log|z−ζ|(ν̃_p − μ_p)| = |Σ_{p∉I} ∫ (log(|z−ζ|/ρ(z)) − p_M(ζ))(ν̃_p − μ_p)| ≤ Σ_{p∉I} ∫ (ρ(z)/|z−ζ|)^M (ν̃_p + μ_p)`."
Then (8) and Lemma 5(b) give `I₁ ≤ C`; and `I₂ := |Σ_{p∈I} ∫ log|z−ζ|(ν̃_p − μ_p)| = |Σ_{p∈I} ∫ log(2γρ(z)/|z−ζ|)(ν̃_p − μ_p)|
≲ ∫_{D^γ(z)} log(2γρ(z)/|z−ζ|)(ν̃ + μ)`, finite by Lemma 5(a).

- **[NOTEBOOK] (= B31, T).** "moments of order less or equal to `M`" / "`M`-th Taylor polynomial": only the moments of
  order `0, …, M−1` agree; the Taylor polynomial must have degree `< M`.
- **[NOTEBOOK] (G).** The Taylor remainder is `≲ (|ζ − a_p|/|z − a_p|)^M ≲ (ρ(a_p)/|z − a_p|)^M`, expanded at the centre
  `a_p` of the cell, not `(ρ(z)/|z−ζ|)^M`; and a polynomial in `ζ` is killed by the moments only if it is the real part of a
  *holomorphic* polynomial (the Taylor polynomial of `ζ ↦ log|z−ζ|` at `a_p` is `log|z−a_p| − Re Σ_{j<M} ((ζ−a_p)/(z−a_p))^j/j`).
  With the correct remainder the sum over far cells is `Σ_p (1 + |z−a_p|/ρ(a_p))^{−M}`, bounded by Lemma 6 applied to the
  separated set of centres; this is how we argue (§3.4). (The paper's route through (8) and `d_φ^{δM}` also works but needs
  Lemma 4.)
- **[NOTEBOOK] (S).** In `I₂` the moment condition is used only for `j = 0` (equal masses), which allows replacing
  `log|z−ζ|` by `log(|z−ζ|/(2γρ(z)))`.

**Proof of Theorem 17 (pp. 880–881).** "Let `g` be a holomorphic function satisfying
`log|g| = φ − (1/2π)∫ log|z−ζ|(Δφ − 2πΣ_λ δ_λ)`, which exists because the Laplacian of the term at the right hand side is a
sum of Dirac masses." Then `log|g(z)| − φ(z) = S₁(z) + S₂(z)` with `S₁` (far, bounded "as in the proof of Theorem 14") and
`S₂ = Σ_{p∈I} ∫ log(2γρ(z)/|z−ζ|)(μ_p − ν_p) ≤ C₂ + log(|z−Λ|/ρ(z))`, `−S₂ ≤ log(ρ(z)/|z−Λ|) + C(δ)#(Λ ∩ ⋃_{p∈I} R_p)`.

- **[NOTEBOOK] (G).** The existence of `g` ("because the Laplacian … is a sum of Dirac masses") needs: absolute
  convergence of the series of cell potentials, continuity off the zeros, local integrability, and the distributional
  identity `Δ(φ − U) = 2πΣδ_λ`; then the Weierstrass-type theorem for prescribed `log|g|` (formalized in MR1949832 as
  `LogModulus`). All are proved in this module (§3.6–3.8).
- **[NOTEBOOK] (G).** "The function `g` can be chosen so that, moreover, it vanishes on a prescribed `z₀`" is not proved.
  It follows from our `lemma15` with `Γ = {z₀}` and `Λ'_{k₀} = {z₀}` for the cell containing `z₀`.

**Proof of Theorem 41, construction of `Σ` and `h` (pp. 907–908).** `μ := (1−ε)Δφ/2π`, `μ̃ = μ − Σ_{λ∈Λ} δ_λ`,
`μ̃_k = μ_k − Σ_{λ∈Λ∩R_k} δ_λ`, points `σ^k_j ∈ CR_k` with `ν_k = μ̃_k − Σ_j δ_{σ^k_j}` having vanishing first `m` moments,
`w(z) = ∫ log|z−ζ| dν(ζ)`, `v = (1−ε)φ − log|g| − w`, "`Δv = 2πΣ_{σ∈Σ} δ_σ`, there exists `h` entire … such that
`log|h| = v`". Estimate of `w` off `D^τ(Λ ∪ Σ)`: the own cell by moments and Lemma 5(a) (`+K|log τ|`), the others "as in
the estimate of `I₁`".

- **[NOTEBOOK] (S).** The auxiliary function `g` (vanishing on `Λ`) is unnecessary: `f = gh` satisfies
  `log|f| = (1−ε)φ − w`, and `Δ((1−ε)φ − w) = 2π Σ_{Λ∪Σ} δ`. So `f` is directly the multiplier of the balanced cells
  `α_k = μ|R_k`, atoms `Λ_k = (Λ ∩ R_k) ∪ Σ_k`, for the weight `(1−ε)φ` (§5.3). This avoids the weight
  `(1−ε)φ − log|g|`, which is not continuous.
- **[NOTEBOOK] (T).** In the estimate of the own cell, the bound `K|log τ|` needs the nearest atom to be at distance
  `≥ τρ(z)` and all atoms of the near cells at distance `≲ ρ(z)`; this is `balancedCells_nearField` with `L` fixed.

---

## 2. Design decisions

### 2.1 Balanced cells
A family of **balanced cells** (`IsBalancedCells μ δ A M E m c α β Λ`) at the scale `ρ = ρ_μ` (`μ` doubling, the
*reference measure*) is:
- centres `c : ℕ → ℂ`, pairwise `δ max(ρ(c_k), ρ(c_l)) ≤ |c_k − c_l|` (for a quasi-square partition: `δ = a`);
- for each `k`: finite positive measures `α_k`, `β_k` (mass `≤ M`) and a `Finset` of atoms `Λ_k` (`#Λ_k ≤ M`), all carried
  by `D̄(c_k, Aρ(c_k))`; atoms of different cells are distinct (`disjoint_atoms`);
- `α_k`, `β_k` are **log-tame** (`IsLogTame μ E`): logarithmic energy at scale `ρ(z)`,
  `∫ log⁺(ρ(z)/|z−ζ|) dα_k(ζ) ≤ E`, at every `z`, and continuous potential `z ↦ ∫ log|z−ζ| dα_k`;
- **moments**: `∫ ζ^j dα_k = ∫ ζ^j dβ_k + Σ_{w∈Λ_k} w^j` for `j < m` (complex Bochner integrals).
The signed cell measure is `σ_k = α_k − β_k − Σ_{w∈Λ_k} δ_w`, and
`cellPot α β Λ k z = ∫ log|z−ζ| dα_k − ∫ log|z−ζ| dβ_k − Σ_{w∈Λ_k} log|z−w|`, `cellSum = Σ'_k cellPot k`.

Why this shape:
- *Signed measures* are differences of positive measures plus atoms. All three users fit (§5): Theorem 14
  (`α = ν̃_k`, `β = μ|R_k`, no atoms), Theorem 17 (`α = (2π)⁻¹μ|R_k`, `β = 0`, atoms = Lemma 15 points), Theorem 41
  (`α = (1−ε)(2π)⁻¹ μ|R_k`, `β = 0`, atoms = `(Λ∩R_k) ∪ Σ_k`). Mathlib's `SignedMeasure` would complicate the integrals
  and the Laplacian (vendored lemmas are for positive measures).
- *Atoms separate from the diffuse part*, because the near-field estimate is two-sided only for the diffuse part; the atoms
  produce the `log(|z−w|/ρ(z))` terms of Theorems 17/41.
- *Log-tameness instead of "`α ≤ Kμ`"*: the bumps `ν̃_k` of Theorem 14 are not dominated by `μ` (only by `σ = ρ^{−2}dm`). The
  two instance lemmas `isLogTame_of_le_smul` (for `α ≤ Kμ`) and `isLogTame_of_le_smul_sigma` (for `α ≤ Kσ`) cover all uses.
  The energy bound excludes atoms (a doubling `μ` has continuous positive `ρ`), so the diffuse parts never see the junk
  value `log 0 = 0`.
- *Centres separated* (not a partition): Lemma 6 (`lemma6`, second form, `qdist μ a z = |a − z|/ρ(a)`) bounds the far field
  directly; `countRho_le` bounds the number of near cells; no partition structure is needed in this module.
- *Moment threshold.* All analytic theorems are `∃ m₀ : ℕ, ∀ m ≥ m₀, …`; `m₀ = ⌈m₀'⌉₊ + 1` with `m₀'` from
  `lemma6 Cd δ`. In particular `m ≥ 1`, so the zeroth moment gives the mass balance `α_k(ℂ) = β_k(ℂ) + #Λ_k`.
- *Junk values.* At an atom `w`, `log|z − w|` is `Real.log 0 = 0`. Summability, local integrability and the Laplacian hold
  everywhere (atoms are a null set); the near-field estimate, the continuity and the identity `log|g| = φ − U` are stated
  off the atoms.

### 2.2 The near-field estimate
`balancedCells_nearField`: for every `L > 0` there is `C` with
`|U(z) + Σ_{w ∈ atoms, |z−w| < Lρ(z)} log(|z−w|/ρ(z))| ≤ C` for `z` off the atoms (`∑ᶠ` over the finite set
`atomSet Λ ∩ ball z (Lρ(z))`). With no atoms this is `|U| ≤ C` (Theorem 14). For Theorem 17 it gives
`log|g(z)| − φ(z) = Σ_{near atoms} log(|z−w|/ρ(z)) + O(1)`, and the separation of the atoms turns the sum into
`log(d(z,Λ)/ρ(z)) + O(1)` (M09). For Theorem 41 the same with `(1−ε)φ` (M17).

### 2.3 The multiplier
`exists_multiplier_of_balancedCells`: hypotheses `IsSubharmonicWeight univ φ ν` and `ν = 2πΣ_k(α_k − β_k)` *tested on smooth
compactly supported functions*. In Theorem 17, `ν = Δφ`, `α_k = (2π)⁻¹ Δφ|R_k`, `β = 0`, and the identity is the partition
property `μ = Σ_k μ|R_k` (`IsQuasiSquarePartition.sum_restrict`). Conclusion: `g` entire, `g(w) = 0 ⟺ w ∈ atomSet Λ`,
`g'(w) ≠ 0` on the atoms, and `log|g| = φ − U` off the atoms. The reference measure `μ` of the cells (which fixes `ρ`) and
the Laplacian `ν` of `φ` are independent arguments.

### 2.4 Lemma 15
- **One cell** (`exists_separated_psum`, purely Euclidean at scale `r`): `N` distinct points within `Br` of `c` with
  prescribed centred power sums of order `1 ≤ t < m` (`‖q_t‖ ≤ KNr^t`), `c₀r`-separated and `c₀r`-away from at most `P`
  forbidden points. Quantifier order `∃ N₀, ∀ K, ∃ B, ∀ P N₁, ∃ c₀`: **`N₀` depends only on `m`, `B` only on `m, K`**;
  in particular `B` does not depend on `P`, which is what lets the greedy construction compute `P` from `B`.
- **Global** (`lemma15`), with the same alternation `∃ N₀(m), ∀ A K, ∃ B(m,A,K), ∀ δ N₁, ∃ c₀(Cd,m,A,K,δ,N₁)`: the
  users choose the number of points (`mN`, `Mk`, `Mn`) *after* `N₀`, and the separation `δ` may depend on that choice
  (Theorem 41: the separation of `Λ` at the scale `ρ_{μ/s}` depends on `s = Mn`). Cells (separated centres `c_k`, measures `α_k` carried by `D̄(c_k, Aρ(c_k))`), prescribed atoms
  `Λ'_k` in the same discs, numbers `N_k ∈ [N₀, N₁]` with `α_k(ℂ) = N_k + #Λ'_k` and `#Λ'_k ≤ KN_k`, and a `δ`-separated
  set `Γ` to avoid. Output: `Z_k` with `#Z_k = N_k`, `Z_k ⊆ D̄(c_k, Bρ(c_k))`, `Σ_{Z_k} w^j = ∫ζ^j dα_k − Σ_{Λ'_k} w^j`
  (`j < m`), the `Z_k` pairwise disjoint and disjoint from `Γ`, and `Γ ∪ ⋃_k Z_k` `c₀`-separated. The cells are processed
  in the order `k = 0, 1, 2, …`; cell `k` avoids `Γ` and all points already placed.
- The bound `N_k ≤ N₁` is necessary (uniform separation of `N_k` points in a disc of radius `Bρ` forces `N_k ≲ (B/c₀)²`).
  In the applications `N_k ≤ mN`, `Mk` or `Mn`.

### 2.5 The partition glue
`isBalancedCells_of_partition` packages the routine verification of the fields for `α_k = μ|R_k`, `β = 0` and atoms with the
moments of `μ|R_k`, for a quasi-square partition at scale `ρ_ν` with `μ ≤ Kν`. In the applications `μ` is the
partitioned measure, `ν = s⁻¹μ` (the uniform `remark3`) and `K = s` (see §5 for why the uniform form is needed).

---

## 3. Detailed proofs: the potential

Fix `Cd`, `δ > 0`, and `μ` with `IsDoublingMeasure μ Cd`; `ρ = ρ_μ`. Let `hC : IsBalancedCells μ δ A M E m c α β Λ`. Put
`A₊ := max A 0` (if `A < 0` every support is empty, `α_k = β_k = 0`, `Λ_k = ∅`, `U ≡ 0`, and everything is trivial; so
assume `A ≥ 0`). Note `M ≥ 0` (`card_le`). Constants of the core API: `(A₁, δ₁, η₁)` of `massRadius_comparison Cd`,
`(m₀', C₆(m))` of `lemma6 Cd δ`, `(C_c, s_c)` of `countRho_le Cd δ`, `C₅` of `lemma5a Cd`. Set `m₀ := ⌈m₀'⌉₊ + 1` and assume
`m ≥ m₀` (so `m ≥ 1` and `(m:ℝ) ≥ m₀'`).

### 3.0 Basic facts
- *Centres.* `δ > 0`, `ρ > 0` and `separated` give `c` injective, and `range c` is `IsRhoSeparatedWith μ δ`.
- *Mass balance.* The moment `j = 0` gives `(α_k ℂ).toReal = (β_k ℂ).toReal + #Λ_k` (`integral_const`, `Finset.sum_const`).
- *No atoms.* If `IsLogTame μ E γ` then `γ{a} = 0` for all `a`: otherwise, with `w := γ{a} > 0`, for `z → a` (`z ≠ a`)
  `∫⁻ ofReal(log(ρ(z)/|z−ζ|)) dγ ≥ w·ofReal(log(ρ(z)/|z−a|)) → ∞` (`ρ` continuous, `ρ(a) > 0`), contradicting `≤ ofReal E`.
- *Integrability.* For a log-tame `γ` carried by a bounded set and finite, `ζ ↦ log|z−ζ|` is `γ`-integrable for every `z`:
  `|log(|z−ζ|/ρ(z))| ≤ log⁺(R/ρ(z)) + log⁺(ρ(z)/|z−ζ|)` on the support (`|z−ζ| ≤ R`), and the second term has integral
  `≤ E`; `γ{z} = 0`.
- **(G1) far threshold.** Let `T := max (2A₊) 1` and `L₀ := max 1 ((2TA₁)^{1/δ₁})`. If `|z − c_k| ≥ L₀ρ(z)` then
  `|z − c_k| ≥ Tρ(c_k)`. Proof: `q := |z−c_k|/ρ(z) ≥ 1`, `ρ(c_k) ≤ A₁ρ(z)(1+q)^{1−δ₁} ≤ 2A₁ q^{1−δ₁}ρ(z)`, and
  `q^{δ₁} ≥ 2TA₁`.
- **(G2) near cells sit in a disc.** If `|z − c_k| < Lρ(z)` (`L ≥ 1`), then `ρ(c_k) ≤ A₁(1+L)^{1−δ₁}ρ(z)` and
  `D̄(c_k, A₊ρ(c_k)) ⊆ D̄(z, B_Lρ(z))`, `B_L := L + A₊A₁(1+L)^{1−δ₁}`.
- **(G3) number of near cells.** `#{k : |z − c_k| < Lρ(z)} ≤ N_L := ⌈C_c L^{s_c}⌉₊` for `L ≥ 1` (`countRho_le` for
  `range c` at radius `L`, injectivity of `c`).
- **(G4) local finiteness.** For bounded `K ⊆ D̄(0, R₁)` and `T' ≥ 0`, the set of `k` with
  `D̄(c_k, T'ρ(c_k)) ∩ K ≠ ∅` is finite: if `ζ ∈ K` and `|ζ − c_k| ≤ T'ρ(c_k)` then
  `ρ(c_k) ≤ A₁(1+T')^{η₁}ρ(ζ) ≤ A₁(1+T')^{η₁}(ρ(0) + R₁)` (second inequality of `massRadius_comparison`, Lipschitz `ρ`), so
  `|c_k| ≤ R₂ := R₁ + T'A₁(1+T')^{η₁}(ρ(0)+R₁)`, and there are at most `C_c r^{s_c}` centres in `D̄(0, rρ(0))`,
  `r := max 1 (R₂/ρ(0))`. Similarly `{k : ∃ z ∈ K, |z − c_k| < Lρ(z)}` is finite (`ρ ≤ ρ(0) + R₁` on `K`).

### 3.1 Log-tame measures
- `isLogTame_zero`: `∫⁻ f ∂0 = 0` (`lintegral_zero_measure`), `∫ f ∂0 = 0` (constant, continuous).
- `isLogTame_of_le_smul Cd K`: `E := max K 0 · C₅`. Let `α ≤ ofReal K • μ`, `α(D̄(c,R)ᶜ) = 0`.
  *Energy:* the integrand `ofReal(log(ρ(z)/|z−ζ|))` vanishes off `D(z, ρ(z))` (and at `ζ = z`, junk `log 0 = 0`) and is
  `≤ ofReal(log(2ρ(z)/dist z ζ))` on it; `lintegral_mono'` and `lintegral_smul_measure` give
  `≤ ofReal K · ∫⁻_{D(z,ρ(z))} ofReal(log(2ρ(z)/dist z ζ)) dμ ≤ ofReal K · ofReal C₅ · μ(D(z,ρ(z))) = ofReal(KC₅)`
  (`lemma5a` with `r = ρ(z)`, `measure_ball_massRadius`).
  *Continuity* (truncation, as OC's `continuous_setIntegral_kerPlane`): for `0 < t ≤ 1` let
  `p_t(z) := ∫ log max(|z−ζ|, t) dα(ζ)`; the integrand is jointly continuous and bounded on compact sets
  (support bounded), so `p_t` is continuous (`continuous_of_dominated`). For `|z − z₀| < t`:
  `|p(z) − p_t(z)| = ∫_{D(z,t)} log(t/|z−ζ|) dα ≤ K∫_{D(z,t)} log(2t/|z−ζ|) dμ ≤ KC₅ μ(D(z,t)) ≤ KC₅ μ(D(z₀, 2t))`
  (`lemma5a`; `α{z} = 0`). Since `μ(D(z₀, 2t)) → μ{z₀} = 0` as `t → 0` (`tendsto_measure_iInter_atTop`, `measure_singleton`), `p` is
  a locally uniform limit of continuous functions, hence continuous (`TendstoLocallyUniformly.continuous`).
- `isLogTame_of_le_smul_sigma Cd K`: `E := max K 0 · (4 I₀ + A_σ log 2)`, where `I₀ := ∫_{D(0,1/2)} log(1/|w|) dm(w)`
  (finite: `OC.integrableOn_log_norm_sub_closedBall`) and `A_σ` is `sigma_rhoBall_bounds Cd 1` at `r = 1`.
  *Energy:* `∫⁻ ofReal(log(ρ(z)/|z−ζ|)) dσ = ∫⁻_{D(z,ρ(z))} … ρ(ζ)^{−2} dm`. On `D(z, ρ(z)/2)`, `ρ(ζ) ≥ ρ(z)/2` (Lipschitz),
  so this part is `≤ 4ρ(z)^{−2} ∫_{D(z,ρ(z)/2)} log(ρ(z)/|z−ζ|) dm = 4 I₀` (translation and dilation by `ρ(z)`,
  `MeasureTheory.Measure.integral_comp_smul` and translation invariance). On the annulus
  `ρ(z)/2 ≤ |z−ζ| < ρ(z)` the log is `≤ log 2` and `σ(D(z,ρ(z))) ≤ A_σ`. Multiply by `K`.
  *Continuity:* on the bounded support, `ρ ≥ ρ_min > 0` (continuous, positive, compact closure), so
  `α ≤ (K/ρ_min²) • volume.restrict (D̄(c,R))`; Lebesgue measure is doubling (`Cd = 4`) and the truncation argument applies
  verbatim (or: convolution of the locally integrable `log|·|` with a bounded compactly supported density is continuous).

### 3.2 One cell far away (`abs_cellPot_le_of_far`)
Let `d := |z − c| ≥ 2r` (if `r < 0` everything is empty and both sides vanish; if `r = 0` the cell is carried by `{c}` and
`cellPot = (α(ℂ) − β(ℂ) − #Λ) log|z−c| = 0` by mass balance; so assume `r > 0`, whence `z ≠ c`). For `ζ ∈ D̄(c, r)` put
`u := (ζ − c)/(z − c)`, `|u| ≤ r/d ≤ 1/2`. Then `z − ζ = (z − c)(1 − u)` and
`log|z−ζ| = log|z−c| + Re log(1 − u)` (`Complex.log_re`). With
`T(ζ) := log|z − c| + Re(logTaylor m (−u))` (`logTaylor m x = Σ_{j<m} (−1)^{j+1} x^j/j`, so `logTaylor m (−u) = −Σ_{1≤j<m} u^j/j`),
`Complex.norm_log_sub_logTaylor_le (m−1)` gives `|log|z−ζ| − T(ζ)| ≤ |u|^m (1 − |u|)^{−1}/m ≤ 2(r/d)^m`.
`T = Re ∘ P` with `P` a polynomial in `ζ` of degree `< m` (OC `exists_poly_taylorPlane`). The moments give
`∫P dα_k − ∫P dβ_k − Σ_{Λ_k} P(w) = 0` (linear combination of `ζ^j`, `j < m`; `OC.integrable_pow_sub`), so (taking real parts,
`integral_re`)
`cellPot_k(z) = ∫(log|z−ζ| − T) dα_k − ∫(log|z−ζ| − T) dβ_k − Σ_{Λ_k}(log|z−w| − T(w))` (OC `cellPot_eq_sub_poly`, adapted),
and each integrand is bounded by `2(r/d)^m` on the supports (`α_k`, `β_k` carried by `D̄(c,r)`; atoms in `D̄(c,r)`). Hence
`|cellPot_k(z)| ≤ 2(α_k(ℂ) + β_k(ℂ) + #Λ_k)(r/d)^m`. Integrability of `log|z − ·|` on `D̄(c,r)`: bounded there
(`d − r ≤ |z−ζ| ≤ d + r`).

### 3.3 Atoms: local finiteness (`balancedCells_atomSet_finite`)
By (G4) with `T' = A₊`, only finitely many cells have atoms in a bounded `K`; each `Λ_k` is finite.

### 3.4 Far field and summability (`balancedCells_farField`)
Given `m ≥ m₀`, `A`, `M`, `E`: `L₀` from (G1), `C := 6M A₊^m 2^m C₆(m) + 1`. Fix `z`. For `k` with `|z − c_k| ≥ L₀ρ(z)`:
by (G1) `|z − c_k| ≥ 2A₊ρ(c_k)` and `≥ ρ(c_k)`; §3.2 with `r = A₊ρ(c_k)` gives
`|cellPot_k(z)| ≤ 6M(A₊ρ(c_k)/|z−c_k|)^m ≤ 6MA₊^m 2^m (1 + qdist μ (c k) z)^{−m}`, using
`ρ(c_k)/|z−c_k| ≤ 2/(1 + |z−c_k|/ρ(c_k))` (as `|z−c_k| ≥ ρ(c_k)`) and `dist (c k) z = dist z (c k)`. By `lemma6`
(second conjunct, `Λ = range c`) and `tsum_range` (injective `c`),
`Σ_k ofReal((1 + qdist μ (c k) z)^{−m}) ≤ ofReal C₆(m)`; so the real series `Σ_k (1+qdist)^{−m}` is summable with sum
`≤ C₆` (`ENNReal.summable_toReal`, `ENNReal.tsum_toReal_eq`). The indicator series is dominated termwise, hence summable
(`Summable.of_nonneg_of_le`) with sum `≤ C`. The remaining `k` (`|z − c_k| < L₀ρ(z)`) are finitely many (G3), so
`k ↦ |cellPot_k(z)|` is summable (`summable_of_finite_support`-type split: `Summable.add` of a finitely supported part
and the dominated part).

### 3.5 Near field (`balancedCells_nearField`)
Given `m ≥ m₀`, `A, M, E` and `L > 0`. Let `L' := max (max L₀ (2L)) 1`, `B := B_{L'}` (G2), `N' := N_{L'}` (G3), `C_far` from
§3.4, and
`C := C_far + N'·(2(M log⁺B + E) + M·max(|log L|, log⁺B)) + 1`.
Fix `z ∉ atomSet Λ`; `Near := {k : |z − c_k| < L'ρ(z)}` (finite, `#Near ≤ N'`).
1. *Split.* `U(z) = Σ_{k∈Near} cellPot_k(z) + Σ'_k 1_{k∉Near} cellPot_k(z)` (summability from §3.4; OC
   `tsum_eq_sum_add_tsum_ite`). Since `L' ≥ L₀`, `|Σ'_{k∉Near}| ≤ C_far` (§3.4).
2. *Near cells, diffuse part.* For `k ∈ Near` all supports and atoms are in `D̄(z, Bρ(z))` (G2). By mass balance (§3.0)
   `cellPot_k(z) = D_k(z) − Σ_{w∈Λ_k} log(|z−w|/ρ(z))` with
   `D_k(z) := ∫ log(|z−ζ|/ρ(z)) dα_k − ∫ log(|z−ζ|/ρ(z)) dβ_k` (subtract `log ρ(z)` times the equal masses; `α_k{z} = 0`,
   `β_k{z} = 0`; `z ∉ Λ_k`). For `γ ∈ {α_k, β_k}`: on the support `log(|z−ζ|/ρ(z)) ≤ log B` and its negative part is
   `log⁺(ρ(z)/|z−ζ|)`, so `∫|log(|z−ζ|/ρ(z))| dγ ≤ M log⁺B + E`. Hence `|D_k(z)| ≤ 2(M log⁺B + E)`.
3. *Atoms.* `Atoms_z := atomSet Λ ∩ D(z, Lρ(z))`. If `k ∉ Near` and `w ∈ Λ_k`, then
   `|z−w| ≥ |z−c_k| − A₊ρ(c_k) ≥ |z−c_k|/2 ≥ L'ρ(z)/2 ≥ Lρ(z)` (G1, `L' ≥ 2L`), so `w ∉ Atoms_z`. Hence (disjoint `Λ_k`)
   `Σ_{k∈Near} Σ_{w∈Λ_k} log(|z−w|/ρ(z)) = Σ_{w∈Atoms_z} log(|z−w|/ρ(z)) + Σ_{w ∈ Rest} log(|z−w|/ρ(z))`,
   `Rest := (⋃_{k∈Near} Λ_k) ∖ Atoms_z`. For `w ∈ Rest`, `Lρ(z) ≤ |z−w| ≤ Bρ(z)`, so `|log(|z−w|/ρ(z))| ≤ max(|log L|, log⁺B)`;
   `#Rest ≤ N'M`.
4. *Conclusion.* `|U(z) + Σ_{w∈Atoms_z} log(|z−w|/ρ(z))| ≤ C_far + N'·2(M log⁺B + E) + N'M max(|log L|, log⁺B) < C`.
   (`∑ᶠ w ∈ Atoms_z` equals the `Finset` sum because `Atoms_z` is finite, §3.3; `finsum_mem_eq_finite_toFinset_sum`.)

### 3.6 Continuity and local integrability
- `balancedCells_continuousOn`: fix `z₀ ∉ atomSet Λ`. The atom set is locally finite (§3.3), hence closed, so there is
  `0 < t₀ ≤ L₀ρ(z₀)/2` with `D(z₀, 2t₀) ∩ atomSet Λ = ∅`. Let `K := D̄(z₀, t₀)` and
  `F := {k : ∃ z ∈ K, |z − c_k| < L₀ρ(z)} ∪ {k : |z₀ − c_k| < L₀ρ(z₀)}` (finite, G4). For `k ∉ F` and `z ∈ K`:
  `|z₀ − c_k| ≥ L₀ρ(z₀)`, so `|z − c_k| ≥ |z₀ − c_k| − t₀ ≥ |z₀ − c_k|/2`, and (G1 at `z`, since `|z − c_k| ≥ L₀ρ(z)` as
  `k ∉ F`) §3.2 gives `|cellPot_k(z)| ≤ 6M(A₊ρ(c_k)/|z−c_k|)^m ≤ b_k := 6M A₊^m 2^m (ρ(c_k)/|z₀ − c_k|)^m`, with
  `Σ b_k < ∞` (§3.4 at `z₀`; `|z₀ − c_k| ≥ ρ(c_k)` by G1 at `z₀`). For `k ∈ F`, `cellPot_k` is continuous on `K` (diffuse parts continuous by `IsLogTame`;
  atoms outside `D(z₀, 2t₀)`, so `log|z − w|` is continuous on `K`), hence bounded by some `b_k`. Each `cellPot_k` is
  continuous on `K`, `sup_K |cellPot_k| ≤ b_k`, `Σ b_k < ∞`: `continuousOn_tsum` gives `U` continuous on `K`, a
  neighbourhood of `z₀`.
- `balancedCells_locallyIntegrable`: on a compact `K` the same bound holds for `k ∉ F_K` (finite set from G4); for
  `k ∈ F_K`, `cellPot_k` is integrable on `K` (continuous diffuse part plus `Σ log|z−w|`, locally integrable,
  `OC.locallyIntegrable_log_norm_sub`). So `|U| ≤ Σ_{k∈F_K}|cellPot_k| + Σ_k b_k` on `K`, integrable. Measurability: `U` is
  the pointwise limit of the (measurable) partial sums (`measurable_of_tendsto_metrizable'`, summability everywhere).

### 3.7 The Laplacian (`balancedCells_laplacian`)
Let `χ` be smooth with compact support `K := tsupport χ`, `‖Δχ‖_∞ =: D_χ` (`OC.continuous_laplacian`,
`OC.hasCompactSupport_laplacian`). Let `F_K` be the finite set of §3.6 for `K`.
1. *Interchange.* `∫ U Δχ = Σ'_k ∫ cellPot_k Δχ` by `MeasureTheory.integral_tsum`: each `cellPot_k Δχ` is
   `AEStronglyMeasurable`, and `Σ_k ∫⁻ |cellPot_k Δχ| ≤ Σ_{k∈F_K} ∫_K |cellPot_k| D_χ + Σ_{k∉F_K} b_k D_χ vol(K) < ∞`.
2. *One cell.* `∫ cellPot_k Δχ = ∫(∫log|z−ζ|dα_k)Δχ − ∫(∫log|z−ζ|dβ_k)Δχ − Σ_{w∈Λ_k}∫ log|z−w|Δχ` (each integrable), and
   `OC.integral_logPotential_mul_laplacian` (finite measure carried by the compact `D̄(c_k, A₊ρ(c_k))`) and
   `OC.integral_log_norm_sub_mul_laplacian` give `= 2π(∫χ dα_k − ∫χ dβ_k − Σ_{w∈Λ_k} χ(w))`.
3. The right-hand series has only finitely many nonzero terms (cells whose support meets `K`, G4), so it is summable and
   `Σ'_k 2π(…) = 2π Σ'_k (…)` (`tsum_mul_left`).

### 3.8 The multiplier (`exists_multiplier_of_balancedCells`)
Let `n := (atomSet Λ).indicator 1 : ℂ → ℕ` and `v := φ − U`. Check `OC.IsWeakLogModulus univ n v`:
- `finite_support`: `support n = atomSet Λ`, finite on compacts (§3.3).
- `locallyIntegrableOn`: `φ` continuous (`IsSubharmonicWeight.continuousOn`), `U` locally integrable (§3.6).
- `continuousOn` on `univ ∖ support n = (atomSet Λ)ᶜ` (§3.6).
- `laplacian_eq`: for a test function `χ`,
  `∫ vΔχ = ∫ φΔχ − ∫ UΔχ = ∫χ dν − 2πΣ'_k(∫χdα_k − ∫χdβ_k − Σ_{Λ_k}χ)` (`IsSubharmonicWeight.laplacian_eq`, §3.7; both
  integrands integrable) `= 2πΣ'_k(∫χdα_k − ∫χdβ_k) − 2πΣ'_k(…) = 2πΣ'_k Σ_{w∈Λ_k} χ(w)` (hypothesis on `ν`, `tsum_sub`;
  finitely many nonzero terms) `= 2π ∑ᶠ ζ, n(ζ)χ(ζ)` (disjoint `Λ_k`, finitely many atoms in `K`; OC `finsum_nodeCount_mul`).
Then `OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus` (with `Ω = univ`, `c = 0`; `hΩ` trivial) gives `g` analytic on a
neighbourhood of `univ` (so `Differentiable ℂ g`, `AnalyticOnNhd.differentiableOn`), `‖g z‖ = exp(v z)` where `n z = 0`,
and `analyticOrderAt g z = n z`.
- `g w = 0 ↔ w ∈ atomSet Λ`: `AnalyticAt.analyticOrderAt_eq_zero` (`order = 0 ↔ g w ≠ 0`) and `n w = 0 ↔ w ∉ atomSet Λ`.
- `deriv g w ≠ 0` on atoms: `analyticOrderAt g w = 1`, so `g =ᶠ (· − w) • h₁` with `h₁` analytic, `h₁ w ≠ 0`
  (`AnalyticAt.analyticOrderAt_eq_natCast`), and `deriv g w = h₁ w`.
- Off the atoms `log‖g z‖ = log(exp(v z)) = φ z − U z` (`Real.log_exp`).

### 3.9 Partition glue (`isBalancedCells_of_partition`)
Given `hP : IsQuasiSquarePartition μ ν s L a A R`, `μ ≤ ofReal K • ν`, `ν` doubling `Cd`, `A ≤ B`, `1 ≤ m`, atoms in
`D̄(c_k, Bρ_ν(c_k))`, disjoint, with `∫_{R_k} ζ^j dμ = Σ_{Λ_k} w^j` (`j < m`). Take `E` from `isLogTame_of_le_smul Cd K`
(chosen before `μ, ν`). Fields:
`separated` (`hP.separated`, `δ = a`); `measure_α_le` (`μ(R_k) = ofReal s ≤ ofReal (max s 0)`); `measure_β_le` (`0`);
`card_le` (moment `j = 0`: `#Λ_k = (μ(R_k)).toReal = max s 0`); `support_α` (`R_k ⊆ D̄(c_k, Aρ_ν) ⊆ D̄(c_k, Bρ_ν)`;
`Measure.restrict_apply`); `support_β` (`0`); `atoms_mem`; `disjoint_atoms`; `tame_α` (`μ|R_k ≤ μ ≤ K ν`, bounded
support); `tame_β` (`isLogTame_zero`); `moments` (`∫ ζ^j ∂0 = 0`, `integral_zero_measure`).

---

## 4. Detailed proofs: Lemma 15

### 4.1 One cell (`exists_separated_psum`)
Let `m' := max m 1` and `N₀ := m'²` (depends on `m` only). Given `K`: `K' := max K 0`, `D := 2m'(2K'+1) ≥ 2`,
`B := 2 + 3Dm' + D` (depends on `m, K`). Given `P, N₁`, let
`S₁ := P + m'`, `S₂ := P + 1`, `c₀ := min 1 (min (4/((N₁+1)S₂)) (2/S₁))`. Given `c`, `r > 0`, `N ∈ [N₀, N₁]`, `q`, `F`:
1. *Decomposition.* `k := N / m' ≥ m'` (as `N ≥ m'²`), `e := N % m' < m'`, `N = m'k + e`.
2. *Extra points.* Candidates `x_s := c + r·exp(2πis/S₁)`, `s < S₁`; distinct candidates are `≥ 4r/S₁ ≥ 2c₀r` apart
   (chord `2r sin(πd/S₁) ≥ 2r sin(π/S₁) ≥ 4r/S₁`, `Real.mul_le_sin`, for `S₁ ≥ 2`; if `S₁ = 1` there is one candidate and
   `e = 0`). Each `f ∈ F` is at distance `< c₀r` from at most one candidate. So at least `S₁ − P = m' > e` candidates are at
   distance `≥ c₀r` from `F`; let `E` be `e` of them.
3. *Base points.* `p_t := (q_t − Σ_{x∈E}(x − c)^t)/k` for `1 ≤ t < m`, `p_t := 0` otherwise. For `1 ≤ t < m`:
   `‖p_t‖ ≤ (K'N r^t + e r^t)/k ≤ (2m'K' + 1) r^t ≤ m'((2K'+1)r)^t` (`N/k < m' + 1 ≤ 2m'`, `e ≤ k`). So
   `OC.exists_multiset_psum m' p ((2K'+1) r)` gives a multiset `W = {w_1, …, w_{m'}}` (enumerated by `Multiset.toList`) with
   `Σ_i w_i^t = p_t` for `1 ≤ t ≤ m'` and `|w_i| ≤ 2m'(2K'+1)r = Dr`.
4. *Circles.* `τ_i := (2 + 3Di) r`, `i = 1, …, m'`; `ζ_k := exp(2πi/k)`. For a rotation index `s < S₂` the circle points
   are `y_{i,s,l} := c + w_i + τ_i exp(2πi s/(kS₂)) ζ_k^l`, `l < k`. Over all `(s, l)` these are the `kS₂` equally spaced
   points `c + w_i + τ_i exp(2πi(s + S₂l)/(kS₂))`, pairwise `≥ 8r/(kS₂) ≥ 2c₀r` apart (`τ_i ≥ 2r`; `kS₂ ≥ 2`, else trivial).
   So each `f ∈ F` is `c₀r`-close to points of at most one rotation index `s` on circle `i`; as `#F ≤ P < S₂`, there is a safe
   `s_i`. Put `Y_i := {y_{i,s_i,l} : l < k}`.
5. *`Z := E ∪ ⋃_i Y_i`.* Separation:
   within `Y_i`: chord `2τ_i sin(π/k) ≥ 8r/k ≥ c₀r`; between `Y_i`, `Y_{i'}` (`i < i'`): `|y − c| ∈ [τ_i − Dr, τ_i + Dr]` and
   `τ_{i'} − τ_i − 2Dr ≥ Dr ≥ 2r`; between `E` and `Y_i`: `|x − c| = r` and `|y − c| ≥ τ_1 − Dr = (2+2D)r ≥ 6r`; within `E`:
   `≥ 4r/S₁ ≥ c₀r`; from `F`: by the choices in 2 and 4. Hence the `N = e + m'k` points are distinct (`Z.card = N`), and
   `|w − c| ≤ τ_{m'} + Dr = Br` for all `w ∈ Z`.
6. *Power sums,* `1 ≤ t < m` (so `t < m ≤ m' ≤ k`): `Σ_{l<k}(w_i + τ_i e^{iθ_i}ζ_k^l)^t = k w_i^t`
   (`OC.sum_shift_rootsOfUnity_pow`, `Complex.isPrimitiveRoot_exp`), so
   `Σ_{w∈Z}(w − c)^t = Σ_{x∈E}(x − c)^t + k Σ_i w_i^t = Σ_E (x−c)^t + k p_t = q_t`.

### 4.2 The global construction (`lemma15`)
Constants, in the order of the statement. `N₀` from `exists_separated_psum m`. Given `A, K`:
`K_cell := (1 + 2K₊) max(1, A₊)^m` and `B` from `exists_separated_psum m` at `K_cell` (so `B = B(m, A, K)`). Given `δ, N₁`:
let `(A₁, δ₁, η₁)` be as in §3,
`A₂ := A₁(1 + B)^{η₁}(B + 2)`, `L₂ := B A₂ + B + 1`, `(C_c, s_c)` from `countRho_le Cd δ`, `Q := ⌈C_c L₂^{s_c}⌉₊`,
`P_Γ := ⌈C_c (B+1)^{s_c}⌉₊`, `P := Q N₁ + P_Γ`; `c₀` from `exists_separated_psum` for `(P, N₁)`; finally
`c₁ := min δ (c₀/(1 + B + c₀))` is the separation constant of the conclusion (named `c₀` in the Lean statement).

Data for cell `k`: `r_k := ρ(c_k)`, `q_k(t) := ∫(ζ − c_k)^t dα_k − Σ_{w∈Λ'_k}(w − c_k)^t`. Bound:
`‖q_k(t)‖ ≤ (α_k(ℂ) + #Λ'_k)(A₊r_k)^t = (N_k + 2#Λ'_k)(A₊ r_k)^t ≤ (1+2K₊)N_k max(1,A₊)^m r_k^t = K_cell N_k r_k^t` for
`t < m` (`OC.norm_integral_pow_sub_le`-type estimate; `#Λ'_k ≤ KN_k`).

Recursion (`Nat.strongRec`): suppose `Z_j` are defined for `j < k`. Let
`F_k := ((Γ ∩ D̄(c_k, (B+1)r_k)) ∪ ⋃_{j<k} (Z_j ∩ D̄(c_k, (B+1)r_k)))` as a `Finset` (`Γ ∩ bounded` is finite, §3.0/G4).
- `#(Γ ∩ D̄(c_k,(B+1)r_k)) ≤ P_Γ` (`countRho_le` for `Γ` at `c_k`, radius `B + 1 ≥ 1`).
- If `Z_j ∩ D̄(c_k, (B+1)r_k) ∋ w` then `ρ(c_j) ≤ A₁(1+B)^{η₁}ρ(w)` (`|w − c_j| ≤ Bρ(c_j)`, `massRadius_comparison`) and
  `ρ(w) ≤ (B+2)r_k` (Lipschitz), so `|c_j − c_k| ≤ Bρ(c_j) + (B+1)r_k ≤ L₂ r_k`; at most `Q` such `j` (`countRho_le` for the
  centres at `c_k`, radius `L₂`), each contributing `≤ N₁` points.
So `#F_k ≤ P`, and `exists_separated_psum` (centre `c_k`, scale `r_k`, `N_k`, `q_k`, `F_k`) defines `Z_k`.

Verification.
- `#Z_k = N_k`, `Z_k ⊆ D̄(c_k, Br_k)`.
- *Moments.* `Σ_{Z_k}(w−c_k)^t = q_k(t)` for `1 ≤ t < m` and `#Z_k = N_k = α_k(ℂ) − #Λ'_k` (`t = 0`). So the multiset
  `Λ'_k + Z_k` has the centred moments of `α_k` of order `< m`, and `OC.integral_eval_eq_of_moments` (polynomial `X^j`) gives
  `∫ζ^j dα_k = Σ_{Λ'_k} w^j + Σ_{Z_k} w^j`.
- *Disjointness and separation.* Let `w ∈ Z_k` and `w'` a different point of `Γ ∪ ⋃_{j<k} Z_j` with `|w − w'| < c₀r_k`. Then
  `|w' − c_k| ≤ (B + c₀) r_k ≤ (B+1)r_k`, so `w' ∈ F_k`, contradicting `|w − f| ≥ c₀r_k` for `f ∈ F_k`. The same argument with
  `w' = w` shows `Z_k ∩ Γ = ∅` and `Z_k ∩ Z_j = ∅` (`j < k`). Hence for `w ∈ Z_k` and any other `w'` of the final set that is
  either in `Z_k` or placed earlier: `d := |w−w'| ≥ c₀r_k`, `ρ(w) ≤ (1+B)r_k ≤ (1+B)d/c₀` and `ρ(w') ≤ ρ(w) + d`, so
  `d ≥ (c₀/(1+B+c₀)) max(ρ(w), ρ(w')) ≥ c₁ max(…)`. Pairs with both points in `Γ` are `δ`-separated. Every pair is of one of
  these forms (order the two cells), so `Γ ∪ ⋃_k Z_k` is `c₁`-separated.

---

## 5. Instances

**Order of the choices (all instances).** The moment threshold `m₀ = m₀(Cd, δ)` of §3 depends on the separation `δ` of the
centres, and the cell mass depends on `m`. So the separation of the centres must not depend on the mass: use the
*uniform* partition `remark3` (constants `L, a, A` depending only on `Cd`, scale `ρ_ν` with `ν = s⁻¹μ`), not `remark3'`.
Order: `(L, a, A) := remark3 Cd` → `m ≥ m₀(Cd, a)` → `N₀ := N₀(m)` (`lemma15`) → the mass `s` (`mN`, `Mk`, `Mn`, with the
number of points `≥ N₀`) → the partition for `s` and the reference `ν := s⁻¹μ` → `B := B(m, A, K)` → `δ` (the separation of
`Γ` at scale `ρ_ν`, `min` with `a`) and `N₁` → `c₀`. All later constants (`E`, `M = s`, the near-field `C`) may depend on
`s`; the users only need uniformity in the weight, not in `s`. Finally `ρ_ν ≃ ρ_μ` with constants depending on `s`
(`massRadius_smul_comparison`). `isBalancedCells_of_partition` needs `A ≤ B'`: take `B' := max A B`.

### 5.1 Theorem 14 (M08)
`μ = Δφ`, cells `R_k` of `μ`-mass `Mk` (`remark3`, scale `ρ_ν`, `ν = (Mk)⁻¹μ`), centres `c_k`, `a`-separated at scale `ρ_ν`. `lemma15` with
`α_k = μ|R_k`, `Λ' = ∅`, `Γ = ∅`, `N_k = Mk` gives points `Z_k`, separated. Bumps:
`ν̃_k := Σ_{λ∈Z_k} b_λ`, `b_λ := X(|ζ−λ|/(rρ(λ)))/(∫X(|ζ'−λ|/(rρ(λ)))dm(ζ')) dm`. Then `IsBalancedCells ν a B' (Mk) E m c ν̃ (μ|R) ∅` (reference `ν`):
supports in `D̄(c_k, (B + 2r(1+B))ρ(c_k))`; `ν̃_k ≤ (Mk(1+2r)²/(πr²)) • σ` (density of `b_λ` `≤ 1/(πr²ρ(λ)²)` and
`ρ(ζ) ≤ (1+2r)ρ(λ)` on its support), and `σ_μ ≤ A'² σ_ν` (`ρ_ν ≤ A'ρ_μ`), so tame (reference `ν`) by
`isLogTame_of_le_smul_sigma`; `μ|R_k ≤ Mk • ν` tame by `isLogTame_of_le_smul` (`K = Mk`); moments: `∫ζ^j db_λ = λ^j` (radial measure, mean value property) and `Σ_{Z_k} λ^j = ∫ζ^j dμ|R_k`. Then
`ψ := φ + U/(2π)`: continuous (`balancedCells_continuousOn` with `atomSet ∅ = ∅`), `|ψ − φ| ≤ C/(2π)` (`balancedCells_nearField`,
no atoms), `Δψ = μ + Σ_k(ν̃_k − μ|R_k) = ν̃` (`balancedCells_laplacian`, `IsQuasiSquarePartition.sum_restrict`).

### 5.2 Theorem 17 (M09)
`μ = Δφ`, `μ' := ofReal (2π)⁻¹ • μ` (doubling `Cd`); `m ≥ m₀(Cd, a)`, `N` with `mN − 1 ≥ N₀(m)`, `s := mN`; cells `R_k` of
`μ'`-mass `s` at scale `ρ_ν`, `ν := s⁻¹μ'` (`remark3`); `k₀` with `z₀ ∈ R_{k₀}`. `lemma15` (reference `ν`, `δ = a`,
`K = 1`, `N₁ = mN`) with `α_k = μ'|R_k`, `Γ = {z₀}`, `Λ'_{k₀} = {z₀}`, `Λ'_k = ∅` (`k ≠ k₀`), `N_k = mN − [k = k₀]`. Atoms
`Λ_k := Λ'_k ∪ Z_k`; `isBalancedCells_of_partition` (`μ := μ'`, `ν`, `K = s`, `B' = max A B`); multiplier hypothesis: `∫χ dμ = 2π ∫χ dμ' = 2π Σ_k ∫_{R_k} χ dμ'` (`sum_restrict`,
`integral_sum_measure`). `exists_multiplier_of_balancedCells` gives `g`, `g(z₀) = 0`, zero set `= Γ ∪ ⋃ Z_k`
(`c₀`-separated), and `balancedCells_nearField` gives `|log|g(z)| − φ(z) − Σ_{w near} log(|z−w|/ρ_{μ'}(z))| ≤ C`. M09 then
concludes with separation and `ρ_ν ≃ ρ_μ` (here `ρ_{μ'}` is replaced by `ρ_ν` throughout).

### 5.3 Theorem 41 (M17)
`μ' := ofReal ((1−ε)/(2π)) • Δφ`; `m ≥ m₀(Cd, a)`; `M, n` as in the paper with moreover `2εMn ≥ N₀(m)`; `s := Mn`; cells of
`μ'`-mass `s` at scale `ρ_ν`, `ν := s⁻¹μ'` (`remark3`); `Γ := Λ`, separated at scale `ρ_ν` with some `δ_Λ(s) > 0`
(`ρ_ν ≃_s ρ_μ`), `δ := min a δ_Λ(s)`; `Λ'_k := (Λ ∩ R_k).toFinset`, `N_k := Mn − #Λ'_k ∈ [2εMn, Mn]` (Theorem 43),
`K := 1/(2ε)`, `N₁ := Mn`. `lemma15` gives `Σ_k := Z_k`; atoms `Λ_k := Λ'_k ∪ Z_k`; `isBalancedCells_of_partition`; the weight `(1−ε)φ` has
Laplacian `ofReal(1−ε) • Δφ = 2πμ'` (M17), so `exists_multiplier_of_balancedCells` gives `f` with zero set exactly `Λ ∪ Σ`,
`log|f| = (1−ε)φ − U`; `balancedCells_nearField` gives (iii) of the paper for `f` (NOTEBOOK: `f = gh` directly).

### 5.4 Theorem 44 (M18) and Lemma 37 (M14)
Theorem 44: as 5.2 for the weight `2εφ`, with `Γ := Λ`, no prescribed point. Lemma 37: each cell has exactly `mN` atoms
(mass balance), all in `S_k := D̄(c_k, Bρ(c_k)) ⊇ R_k`; `corollary10` with these `S_k`.

---

## 6. Lean statements (verbatim)

### 6.1 `MarcoMassanedaOrtega/CellPotentials.lean`

```lean
import MarcoMassanedaOrtega.Partition
import OrtegaCerdaMultipliers.LogModulusWeak

/-!
# M06 — Cell potentials (paper, pp. 877–881, 907–908)

Blueprint: `blueprint/M06_CellPotentials.md`.

The analytic machinery shared by Theorem 14 (regularisation), Theorem 17 (the multiplier) and
Theorem 41 (sufficiency for interpolation).  A family of *balanced cells* consists of centres
`c k` (`δ`-separated at the scale `ρ = ρ_μ`) and, for each cell, two finite positive measures
`α k`, `β k` without atoms and a finite set of atoms `Λ k`, all within `A ρ(c k)` of `c k`, such
that the signed measure `σ_k = α_k - β_k - Σ_{w ∈ Λ_k} δ_w` has vanishing moments of order `< m`.
The potential is
`U(z) = Σ_k ∫ log|z - ζ| dσ_k(ζ)` (`cellSum`).

Instances (see the blueprint, §3):
* Theorem 14: `α_k = ν̃_k` (smooth bumps), `β_k = μ|R_k`, no atoms;
* Theorem 17: `α_k = (2π)⁻¹ μ|R_k`, `β_k = 0`, `Λ_k` the points of Lemma 15;
* Theorem 41: `α_k = (1-ε)(2π)⁻¹ μ|R_k`, `β_k = 0`, `Λ_k = (Λ ∩ R_k) ∪ Σ_k`.

Results: per-cell Taylor bound (`abs_cellPot_le_of_far`), absolute summability and far field
(`balancedCells_farField`), the near-field estimate (`balancedCells_nearField`: `U(z)` equals
`-Σ_{w ∈ atoms ∩ D(z, Lρ(z))} log(|z - w|/ρ(z))` up to a bounded error), continuity off the atoms,
local integrability, the distributional Laplacian `ΔU = 2π Σ_k σ_k`, and the multiplier
(`exists_multiplier_of_balancedCells`, via the vendored `OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Tame measures -/

/-- A measure `α` is *log-tame* at the scale `ρ_μ` with energy `E`: its logarithmic energy at the
scale `ρ_μ(z)` is at most `E` at every point, and its logarithmic potential is continuous.
(The first condition excludes atoms when `μ` is doubling.) -/
structure IsLogTame (μ : Measure ℂ) (E : ℝ) (α : Measure ℂ) : Prop where
  logEnergy_le : ∀ z : ℂ,
    ∫⁻ ζ, ENNReal.ofReal (Real.log (massRadius μ z / ‖z - ζ‖)) ∂α ≤ ENNReal.ofReal E
  continuous_logPot : Continuous fun z ↦ ∫ ζ, Real.log ‖z - ζ‖ ∂α

theorem isLogTame_zero (μ : Measure ℂ) (E : ℝ) : IsLogTame μ E 0 := sorry

/-- Measures dominated by a doubling measure with bounded support are log-tame (by Lemma 5(a)). -/
theorem isLogTame_of_le_smul (Cd : ℝ≥0) (K : ℝ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ α : Measure ℂ,
      α ≤ ENNReal.ofReal K • μ → (∃ (c : ℂ) (r : ℝ), α (closedBall c r)ᶜ = 0) →
        IsLogTame μ E α := sorry

/-- Measures dominated by `dσ = ρ⁻² dm` with bounded support are log-tame (the smooth bumps of
Theorem 14). -/
theorem isLogTame_of_le_smul_sigma (Cd : ℝ≥0) (K : ℝ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ α : Measure ℂ,
      α ≤ ENNReal.ofReal K • sigmaMeasure μ → (∃ (c : ℂ) (r : ℝ), α (closedBall c r)ᶜ = 0) →
        IsLogTame μ E α := sorry

/-! ## Balanced cells -/

/-- **Balanced cells** at the scale `ρ = ρ_μ`: centres `c k`, pairwise `δ`-separated; finite
log-tame measures `α k`, `β k` of mass `≤ M` and at most `M` atoms `Λ k`, all carried by
`D̄(c k, A ρ(c k))`; atoms of different cells distinct; and the signed measures
`α_k - β_k - Σ_{w ∈ Λ_k} δ_w` have vanishing complex moments of order `< m`. -/
structure IsBalancedCells (μ : Measure ℂ) (δ A M E : ℝ) (m : ℕ) (c : ℕ → ℂ)
    (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ) : Prop where
  separated : ∀ k l, k ≠ l →
    δ * max (massRadius μ (c k)) (massRadius μ (c l)) ≤ dist (c k) (c l)
  measure_α_le : ∀ k, α k univ ≤ ENNReal.ofReal M
  measure_β_le : ∀ k, β k univ ≤ ENNReal.ofReal M
  card_le : ∀ k, ((Λ k).card : ℝ) ≤ M
  support_α : ∀ k, α k (closedBall (c k) (A * massRadius μ (c k)))ᶜ = 0
  support_β : ∀ k, β k (closedBall (c k) (A * massRadius μ (c k)))ᶜ = 0
  atoms_mem : ∀ k, ∀ w ∈ Λ k, dist w (c k) ≤ A * massRadius μ (c k)
  disjoint_atoms : Pairwise (Function.onFun Disjoint Λ)
  tame_α : ∀ k, IsLogTame μ E (α k)
  tame_β : ∀ k, IsLogTame μ E (β k)
  moments : ∀ k, ∀ j < m, ∫ ζ, ζ ^ j ∂(α k) = ∫ ζ, ζ ^ j ∂(β k) + ∑ w ∈ Λ k, w ^ j

/-- The logarithmic potential of the cell `k`:
`∫ log|z - ζ| dα_k - ∫ log|z - ζ| dβ_k - Σ_{w ∈ Λ_k} log|z - w|`. -/
def cellPot (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ) (k : ℕ) (z : ℂ) : ℝ :=
  ∫ ζ, Real.log ‖z - ζ‖ ∂(α k) - ∫ ζ, Real.log ‖z - ζ‖ ∂(β k) - ∑ w ∈ Λ k, Real.log ‖z - w‖

/-- The potential `U(z) = Σ_k ∫ log|z - ζ| dσ_k(ζ)`. -/
def cellSum (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ) (z : ℂ) : ℝ :=
  ∑' k, cellPot α β Λ k z

/-- The set of all atoms `⋃_k Λ_k`. -/
def atomSet (Λ : ℕ → Finset ℂ) : Set ℂ :=
  ⋃ k, (Λ k : Set ℂ)

/-- **Per-cell far-field bound** (Taylor expansion of `log|z - ζ|` at `c` plus moment
cancellation): if the cell is carried by `D̄(c, r)` and `2r ≤ |z - c|`, then
`|∫ log|z - ζ| dσ_k| ≤ 2 ‖σ_k‖ (r/|z - c|)^m`. -/
theorem abs_cellPot_le_of_far {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ} {k m : ℕ} {c z : ℂ}
    {r : ℝ} (hαf : IsFiniteMeasure (α k)) (hβf : IsFiniteMeasure (β k))
    (hα : α k (closedBall c r)ᶜ = 0) (hβ : β k (closedBall c r)ᶜ = 0)
    (hΛ : ∀ w ∈ Λ k, dist w c ≤ r)
    (hmom : ∀ j < m, ∫ ζ, ζ ^ j ∂(α k) = ∫ ζ, ζ ^ j ∂(β k) + ∑ w ∈ Λ k, w ^ j) (hm : 1 ≤ m)
    (hz : 2 * r ≤ dist z c) :
    |cellPot α β Λ k z| ≤
      2 * ((α k univ).toReal + (β k univ).toReal + (Λ k).card) * (r / dist z c) ^ m := sorry

/-- **Absolute summability and far field**: for `m` larger than a threshold depending only on
`Cd` and `δ`, `Σ_k |∫ log|z - ζ| dσ_k|` converges for every `z`, and the part over the cells with
`|z - c_k| ≥ L₀ ρ(z)` is bounded by a constant `C = C(Cd, δ, m, A, M)`. -/
theorem balancedCells_farField (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ A M E : ℝ, ∃ L₀ C : ℝ, 0 < L₀ ∧ 0 < C ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ)
        (Λ : ℕ → Finset ℂ), IsBalancedCells μ δ A M E m c α β Λ → ∀ z : ℂ,
        Summable (fun k ↦ |cellPot α β Λ k z|) ∧
          ∑' k, {k | L₀ * massRadius μ z ≤ dist z (c k)}.indicator
            (fun k ↦ |cellPot α β Λ k z|) k ≤ C := sorry

/-- **Near field** (the paper's `I₂`, `S₂`; pp. 879, 881, 908): off the atoms,
`U(z) = -Σ_{w ∈ atoms, |z - w| < Lρ(z)} log(|z - w|/ρ(z)) + O(1)`, with a bound depending only on
`Cd, δ, m, A, M, E, L`.  In particular `|U| ≤ C` when there are no atoms. -/
theorem balancedCells_nearField (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ A M E L : ℝ, 0 < L → ∃ C : ℝ, 0 < C ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ)
        (Λ : ℕ → Finset ℂ), IsBalancedCells μ δ A M E m c α β Λ → ∀ z : ℂ, z ∉ atomSet Λ →
        |cellSum α β Λ z + ∑ᶠ w ∈ atomSet Λ ∩ ball z (L * massRadius μ z),
            Real.log (‖z - w‖ / massRadius μ z)| ≤ C := sorry

/-- The atoms are locally finite. -/
theorem balancedCells_atomSet_finite {Cd : ℝ≥0} {δ A M E : ℝ} {m : ℕ} {μ : Measure ℂ}
    {c : ℕ → ℂ} {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ} (hμ : IsDoublingMeasure μ Cd)
    (hδ : 0 < δ) (hcells : IsBalancedCells μ δ A M E m c α β Λ) (K : Set ℂ)
    (hK : Bornology.IsBounded K) : (K ∩ atomSet Λ).Finite := sorry

/-- `U` is continuous off the atoms. -/
theorem balancedCells_continuousOn (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (A M E : ℝ) (μ : Measure ℂ), IsDoublingMeasure μ Cd →
      ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ),
        IsBalancedCells μ δ A M E m c α β Λ → ContinuousOn (cellSum α β Λ) (atomSet Λ)ᶜ := sorry

/-- `U` is locally integrable. -/
theorem balancedCells_locallyIntegrable (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (A M E : ℝ) (μ : Measure ℂ), IsDoublingMeasure μ Cd →
      ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ),
        IsBalancedCells μ δ A M E m c α β Λ → LocallyIntegrable (cellSum α β Λ) := sorry

/-- **The distributional Laplacian** `ΔU = 2π Σ_k σ_k`:
`∫ U Δχ = 2π Σ_k (∫ χ dα_k - ∫ χ dβ_k - Σ_{w ∈ Λ_k} χ(w))` for test functions `χ`. -/
theorem balancedCells_laplacian (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (A M E : ℝ) (μ : Measure ℂ), IsDoublingMeasure μ Cd →
      ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ),
        IsBalancedCells μ δ A M E m c α β Λ → ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ →
          HasCompactSupport χ →
          ∫ z, cellSum α β Λ z * Laplacian.laplacian χ z =
            2 * Real.pi * ∑' k, (∫ ζ, χ ζ ∂(α k) - ∫ ζ, χ ζ ∂(β k) - ∑ w ∈ Λ k, χ w) := sorry

/-- **The multiplier** (pp. 880, 908): if `Δφ = ν` and `ν = 2π Σ_k (α_k - β_k)` as distributions,
there is an entire `g` vanishing exactly on the atoms, with simple zeros, and
`log|g| = φ - U` off the atoms. -/
theorem exists_multiplier_of_balancedCells (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (A M E : ℝ) (μ : Measure ℂ), IsDoublingMeasure μ Cd →
      ∀ (φ : ℂ → ℝ) (ν : Measure ℂ), IsSubharmonicWeight univ φ ν →
      ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ),
        IsBalancedCells μ δ A M E m c α β Λ →
        (∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
          ∫ ζ, χ ζ ∂ν = 2 * Real.pi * ∑' k, (∫ ζ, χ ζ ∂(α k) - ∫ ζ, χ ζ ∂(β k))) →
        ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ w, g w = 0 ↔ w ∈ atomSet Λ) ∧
          (∀ w ∈ atomSet Λ, deriv g w ≠ 0) ∧
          ∀ z, z ∉ atomSet Λ → Real.log ‖g z‖ = φ z - cellSum α β Λ z := sorry

/-- **Balanced cells from a quasi-square partition** (Theorems 17 and 41): the cells
`α_k = μ|R_k`, `β_k = 0`, with atoms `Λ_k` carried by `D̄(c_k, B ρ_ν(c_k))` that match the
moments of `μ|R_k` of order `< m` (e.g. those of `lemma15`). -/
theorem isBalancedCells_of_partition (Cd : ℝ≥0) (K : ℝ) :
    ∃ E : ℝ, ∀ (μ ν : Measure ℂ), IsDoublingMeasure ν Cd → μ ≤ ENNReal.ofReal K • ν →
      ∀ (s L a A B : ℝ) (R : ℕ → Box), IsQuasiSquarePartition μ ν s L a A R → A ≤ B →
      ∀ (m : ℕ) (Λ : ℕ → Finset ℂ), 1 ≤ m →
        (∀ k, ∀ w ∈ Λ k, dist w (R k).centre ≤ B * massRadius ν (R k).centre) →
        Pairwise (Function.onFun Disjoint Λ) →
        (∀ k, ∀ j < m, ∫ ζ in (R k).toSet, ζ ^ j ∂μ = ∑ w ∈ Λ k, w ^ j) →
        IsBalancedCells ν a B (max s 0) E m (fun k ↦ (R k).centre)
          (fun k ↦ μ.restrict (R k).toSet) 0 Λ := sorry

end MMO
```

### 6.2 `MarcoMassanedaOrtega/Discretization.lean`

```lean
import MarcoMassanedaOrtega.CellPotentials
import OrtegaCerdaMultipliers.Quadrature

/-!
# M06 — Discretization: Lemma 15 (paper, pp. 876–877)

Blueprint: `blueprint/M06_CellPotentials.md`, §4.

* `exists_separated_psum`: in one cell (Euclidean, scale `r`), `N` points with prescribed centred
  power sums of order `1 ≤ t < m`, pairwise `c₀ r`-separated, within `B r` of the centre, and at
  distance `≥ c₀ r` from a given finite set of at most `P` points.  Built from
  `OC.exists_multiset_psum` (Newton–Vieta) and the roots-of-unity averaging
  `OC.sum_shift_rootsOfUnity_pow`, with a pigeonhole choice of rotations.
* **Lemma 15** (`lemma15`): the cells are processed one after the other; the points of each cell
  avoid the previously placed points and a given `ρ`-separated set `Γ`.  The signed form
  (prescribed atoms `Λ' k ⊆ Γ` subtracted from the cell measure) covers Theorem 41 (with
  `Λ' k = Λ ∩ R_k`, any integer mass; NOTEBOOK, B17), Theorem 44 (avoid `Λ`) and the prescribed zero
  `z₀` of Theorem 17 (`Γ = {z₀}`, `Λ' k₀ = {z₀}`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-- **One cell.**  Given `m` there is `N₀` (`= max m 1 ^ 2`), and given moreover `K` there is
`B`, such that for every bound `P` on the number of forbidden points and every bound `N₁` on the
number of points there is `c₀ > 0` with: for every centre `c`, scale `r > 0`, number of points
`N₀ ≤ N ≤ N₁`, centred power sums `q t` (`1 ≤ t < m`) with `‖q t‖ ≤ K N r^t`, and every finite
set `F` of at most `P` forbidden points, there are `N` distinct points `Z ⊆ D̄(c, B r)` with
`Σ_{w ∈ Z} (w - c)^t = q t` for `1 ≤ t < m`, pairwise at distance `≥ c₀ r` and at distance
`≥ c₀ r` from `F`.  (The order of the quantifiers matters: `N₀` depends only on `m` and `B` only
on `m, K`; this is what makes the greedy construction of `lemma15` possible.) -/
theorem exists_separated_psum (m : ℕ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ K : ℝ, ∃ B : ℝ, 1 ≤ B ∧ ∀ P N₁ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
      ∀ (c : ℂ) (r : ℝ), 0 < r → ∀ (N : ℕ) (q : ℕ → ℂ), N₀ ≤ N → N ≤ N₁ →
        (∀ t, 1 ≤ t → t < m → ‖q t‖ ≤ K * N * r ^ t) → ∀ F : Finset ℂ, F.card ≤ P →
        ∃ Z : Finset ℂ, Z.card = N ∧ (∀ w ∈ Z, dist w c ≤ B * r) ∧
          (∀ t, 1 ≤ t → t < m → ∑ w ∈ Z, (w - c) ^ t = q t) ∧
          (∀ w ∈ Z, ∀ w' ∈ Z, w ≠ w' → c₀ * r ≤ dist w w') ∧
          ∀ w ∈ Z, ∀ f ∈ F, c₀ * r ≤ dist w f := sorry

/-- **Lemma 15** (p. 876), signed and avoiding form.  Fix `m`.  There is `N₀ = N₀(m)`; given the
support radius `A` and the constant `K` there is `B = B(m, A, K)`; given moreover the separation
`δ` (of the centres and of `Γ`) and a bound `N₁` for the number of points per cell there is
`c₀ > 0`, such that: for cells with centres `c k`, measures `α k` carried by `D̄(c k, A ρ(c k))`,
prescribed atoms `Λ' k` in the same discs (in the applications `Λ' k ⊆ Γ`), and numbers of new
points `N k ∈ [N₀, N₁]` with `α k (ℂ) = N k + #Λ' k` and `#Λ' k ≤ K N k`, there are finite sets
`Z k` of `N k` points in `D̄(c k, B ρ(c k))` such that `α_k - Σ_{Λ' k} δ` and `Σ_{Z k} δ` have the
same moments of order `< m`, the `Z k` are pairwise disjoint and disjoint from `Γ`, and
`Γ ∪ ⋃_k Z k` is `c₀`-separated. -/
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
          IsRhoSeparatedWith μ c₀ (Γ ∪ ⋃ k, (Z k : Set ℂ)) := sorry

end MMO
```

---

## 7. Implementation notes

- **Files.** `CellPotentials.lean` (statements) with helpers `CellPotentials/Kernel.lean` (Taylor remainder, moment
  cancellation: copied from OC `Multiplier/Kernel.lean`, plane part, commit `0b811f4`, namespace `OC → MMO`, kernel
  `kerPlane z ζ = log‖z − ζ‖` unchanged), `CellPotentials/Tame.lean` (§3.1), `CellPotentials/Geometry.lean` (G1–G4),
  `CellPotentials/Fields.lean` (§3.4–3.7), `CellPotentials/Multiplier.lean` (§3.8); `Discretization/OneCell.lean` (§4.1).
- **What can be copied from OC and what must be redone.** OC's `Multiplier/*` works with *local* doubling and bounded
  `ρ` (`MeasClassPlane`), positive cells `ν|R_i` and node multisets, and a moment order fixed to `3` with an area-counting
  near-field lemma. Reusable verbatim: the kernel lemmas (`abs_log_sub_log_add_taylor_le`, `abs_kerPlane_sub_taylorPlane_le`,
  `exists_poly_taylorPlane`), `cellPot_eq_sub_poly` (generalize to `α − β − Σδ`), the node lemmas
  (`integrableOn_nodes_kerPlane`, `continuousAt_nodes_kerPlane`, `integral_nodes_kerPlane_mul_laplacian`), the tsum helpers
  (`tsum_eq_sum_add_tsum_ite`, `finsum_nodeCount_mul`) and the overall structure of `multPot_props_plane` (summability,
  continuity, `L¹_loc`, Laplacian, `IsWeakLogModulus`). To be redone: the near/far geometry (`Cells.lean`: OC uses bounded
  `ρ`; here G1–G4 with `massRadius_comparison`/`countRho_le`), the far-field sums (`NearField.lean`: here a single
  application of `lemma6` with moment order `m ≥ m₀`), the continuity of `∫ log|z−ζ| dμ|R` (`continuous_setIntegral_kerPlane`
  uses `MeasClassPlane`; here §3.1 with `lemma5a`), and the cell bounds (`CellBounds.lean`, not needed).
- **Junk values.** `cellPot k z` at an atom uses `log 0 = 0`; never needed. `∫ log‖z − ζ‖ ∂α` is a genuine integral for
  tame `α` (§3.0). `IsLogTame.logEnergy_le` uses `massRadius μ z / ‖z − ζ‖`, which is `0` at `ζ = z`; this is why the
  no-atom lemma (§3.0) is proved through nearby points.
- **Summability in `ℝ` from `lemma6` in `ℝ≥0∞`.** `ENNReal.ofReal` of a nonnegative real series with finite `tsum` is
  summable: `ENNReal.tsum_coe_ne_top_iff_summable` after `ENNReal.ofReal_eq_coe_nnreal`.
- **`lemma15` recursion.** Define `Z : ℕ → Finset ℂ` with `Nat.strongRec'` and `Classical.choose` of
  `exists_separated_psum`; prove the properties of `Z k` from `Classical.choose_spec` by strong induction. `F_k` as a
  `Finset`: `(hΓfin : (Γ ∩ closedBall _ _).Finite).toFinset ∪ (Finset.range k).biUnion (fun j ↦ (Z j).filter …)`.
- **Trigonometry** (§4.1): `‖exp(ia) − exp(ib)‖ = 2|sin((a−b)/2)|` (`Complex.norm_exp_I_mul_ofReal_sub_one`) and `Real.mul_le_sin`. Alternatively avoid trigonometry by choosing the candidates on the circles as
  a maximal separated subset (as in M04 §3.3), at the price of an unknown (but bounded) number of candidates: then the
  roots-of-unity structure is lost for the extra points only, which is harmless; the circle points must stay
  `k`-th roots of unity for the averaging identity.

## 8. Interface

**Needed from other modules.** The M02/M03 core API (as merged in `main`: `measure_ball_two_pow_le`,
`lemma5a_offCenter`, `IsDoublingMeasure.locallyIntegrable_log_norm_sub`, `encard_setOf_mem_rhoBall_le`, …), M05
(`IsQuasiSquarePartition`), the vendored OC files. No provisional statements are needed.

**Provided** (§6): `IsLogTame`, `isLogTame_zero`, `isLogTame_of_le_smul`, `isLogTame_of_le_smul_sigma`, `IsBalancedCells`,
`cellPot`, `cellSum`, `atomSet`, `abs_cellPot_le_of_far`, `balancedCells_farField`, `balancedCells_nearField`,
`balancedCells_atomSet_finite`, `balancedCells_continuousOn`, `balancedCells_locallyIntegrable`, `balancedCells_laplacian`,
`exists_multiplier_of_balancedCells`, `isBalancedCells_of_partition`, `exists_separated_psum`, `lemma15`.

## 9. NOTEBOOK items (summary)

| # | Page | Printed | Correct | Type |
|---|---|---|---|---|
| 1 | 876 | Lemma 15 proof: "degree less than `m − 1`" | "less than `m`" | T (= B27) |
| 2 | 877 | "`Γ₂ ∩ Γ₁` is `ρ`-separated" | `Γ₂ ∪ Γ₁` | T (= B28) |
| 3 | 876 | nodes `σ_j ∈ R_p` from [Or, Lemma 5] | false in general; nodes within `2m·r` of the centre (relaxed [Or, Lemma 5]); enough for `λ ∈ CR_p` | E (inherited) |
| 4 | 877 | choice of the `τ`'s ("it is easy…", Besicovitch splitting) | unproved; replaced by the one-cell lemma (distinct radii, pigeonhole rotations) and a greedy order | G |
| 5 | 907 | Thm 41: "`m_k ∈ ℕ`, since `μ(R_k) ∈ ℕ`" | does not follow; `lemma15` works for any integer number of points | G (= B17) |
| 6 | 880 | Thm 17: "`g` can be chosen to vanish at `z₀`" | unproved; `lemma15` with `Γ = Λ'_{k₀} = {z₀}` | G |
| 7 | 880 | Thm 17: `μ(R_p) = 2πmN`, `N` undefined | `2πmk`, `k` of Lemma 15 | T (= B35) |
| 8 | 878 | Thm 14: "moments of order `≤ M`", "`M`-th Taylor polynomial" | order `< M`, degree `< M` | T (= B31) |
| 9 | 878 | Thm 14, `I₁`: remainder `(ρ(z)/|z−ζ|)^M` | `(ρ(a_p)/|z−a_p|)^M` (expansion at the centre; harmonic Taylor polynomial `Re` of a holomorphic one); then Lemma 6 for the centres | G |
| 10 | 880, 908 | "there exists `g`/`h` entire with `log|g| = v` because `Δv` is a sum of Diracs" | needs convergence, continuity off the zeros, `L¹_loc`, `Δv = 2πΣδ` and the `LogModulus` theorem; all proved here | G |
| 11 | 907–908 | Thm 41: `v = (1−ε)φ − log|g| − w`, `f = gh` | `f` is directly the multiplier of the cells with atoms `Λ ∪ Σ` for `(1−ε)φ`; the discontinuous weight `(1−ε)φ − log|g|` is avoided | S |
| 12 | 879 | Thm 14, `I₂` | only the zeroth moment is used | S |
