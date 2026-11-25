# M06 — Cell potentials and discretization: Lemma 15 and the machinery of Theorems 17, 41

**Lean files:** `MarcoMassanedaOrtega/CellPotentials.lean` (balanced cells, potentials, multiplier),
`MarcoMassanedaOrtega/Discretization.lean` (Lemma 15). Namespace `MMO`.

**Paper:** pp. 876–877 (Lemma 15 and its proof), pp. 877–879 (proof of Theorem 14: the potential, `I₁`, `I₂`, the
model of the far/near-field estimates; Theorem 14 itself is proved differently in M08),
pp. 880–881 (proof of Theorem 17: `S₁`, `S₂`), pp. 906–908 (proof of Theorem 41: construction of `Σ` and `h`).
PDF pages 15–20, 45–47.

**Statements covered.**

| Paper | Lean | Remark |
|---|---|---|
| Lemma 15 (p. 876) | `lemma15` | signed, avoiding a separated set; any integer mass (NOTEBOOK B17) |
| one cell of Lemma 15 | `exists_separated_psum` | Newton–Vieta + roots of unity + pigeonhole |
| the potential `∫ log|z−ζ| dσ`, `σ = Σ_k σ_k` | `IsBalancedCells`, `cellPot`, `cellSum`, `atomSet` | |
| log-integrability of the cell measures | `IsLogTame`, `isLogTame_zero`, `isLogTame_of_le_smul` | |
| Taylor + moments, one cell | `abs_cellPot_le_of_far` | |
| `I₁`, `S₁` (far field) | `balancedCells_farField` | also absolute summability |
| `I₂`, `S₂` (near field) | `balancedCells_nearField` | two-sided, with the atoms |
| local finiteness, continuity, `L¹_loc` | `balancedCells_atomSet_finite`, `balancedCells_continuousOn`, `balancedCells_locallyIntegrable` | |
| `Δ ∫ log|z−ζ| dσ = 2πσ` | `balancedCells_laplacian` | |
| "there exists `h` entire with `log|h| = v`" (pp. 880, 908) | `exists_multiplier_of_balancedCells` | via vendored `LogModulus` |
| `|g| ≃ e^φ d(z, Λ)/ρ(z)` (pp. 881, 908) | `multiplier_of_balancedCells` | the last step of Theorems 17 and 41, shared |
| glue: partition → balanced cells | `isBalancedCells_of_partition` | Theorems 17, 41 |

**Depends on** (resolved; every name exists with the statement used).
- **M00** (`Basic.lean`, `Defs.lean`): `massRadius`, `qdist`, `countRho`, `IsDoublingMeasure`, `IsSubharmonicWeight`
  (fields `continuousOn`, `laplacian_eq`, §3.8).
- **M02** (`Doubling/Basic.lean`): `IsDoublingMeasure.massRadius_pos` (throughout), `.continuous_massRadius` (§3.0),
  `.lipschitzWith_massRadius` (§3.0 G4, §3.10, §4.2), `.measure_ball_massRadius`, `.measure_singleton` (§3.1);
  `massRadius_comparison` (§3.0 G1, G2, G4; §3.10; §4.2).
- **M03** (`Integrals.lean`): `IsRhoSeparatedWith` (§3.0, statements), `lemma5a` (§3.1), `lemma6` (second conjunct, §3.4),
  `countRho_le` (§3.0 G3, G4; §3.10; §4.2).
- **M05** (`Partition.lean`, for `isBalancedCells_of_partition`, §3.9): `Box`, `Box.toSet`, `Box.centre`,
  `IsQuasiSquarePartition` (fields `measure_eq`, `subset_closedBall`), `IsQuasiSquarePartition.separated`.
- **OC** (vendored, proved): `OC.exists_multiset_psum`, `OC.msPsum`, `OC.sum_shift_rootsOfUnity_pow` (§4.1),
  `OC.integrable_pow_sub` (§3.2), `OC.norm_integral_pow_sub_le`, `OC.integral_eval_eq_of_moments` (§4.2)
  (`Quadrature.lean`); `OC.integral_logPotential_mul_laplacian`, `OC.integral_log_norm_sub_mul_laplacian`,
  `OC.continuous_laplacian`, `OC.hasCompactSupport_laplacian` (§3.7), `OC.locallyIntegrable_log_norm_sub` (§3.6)
  (`Potential/Fundamental.lean`); `OC.IsWeakLogModulus` (`LogModulus.lean`),
  **`OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus`** (`LogModulusWeak.lean`, unconditional) (§3.8).
- Optional implementation helpers, to be copied from `../MR1949832` with a provenance line (not interface dependencies):
  see §7.
- Mathlib: `Complex.norm_log_sub_logTaylor_le`, `Complex.logTaylor`, `Complex.log_re`, `integral_re` (root namespace, `RCLike`),
  `integral_finsetSum`, `MeasureTheory.integral_tsum`, `continuousOn_tsum`, `Summable.of_norm_bounded`,
  `Summable.of_nonneg_of_le`, `norm_tsum_le_tsum_norm`, `tsum_range` (additive of `tprod_range`),
  `ENNReal.summable_toReal`, `MeasureTheory.lintegral_mono'`, `MeasureTheory.lintegral_smul_measure`,
  `MeasureTheory.integral_zero_measure`, `MeasureTheory.Measure.restrict_apply`, `AnalyticAt.analyticOrderAt_eq_zero`,
  `AnalyticAt.analyticOrderAt_eq_natCast`, `AnalyticOnNhd.differentiableOn`, `Real.log_exp`, `Complex.isPrimitiveRoot_exp`,
  `Real.mul_le_sin`, `Complex.norm_exp_ofReal_mul_I`, `Complex.norm_exp_I_mul_ofReal_sub_one`, `Set.Finite.subset`,
  `Nat.strongRec`, `finsum_mem_eq_finite_toFinset_sum`, `ENNReal.tsum_toReal_eq`, `ENNReal.tsum_coe_ne_top_iff_summable`,
  `summable_of_ne_finset_zero`, `Summable.add`, `Summable.sum_add_tsum_compl`, `Summable.tsum_sub`, `tsum_mul_left`,
  `MeasureTheory.integral_sum_measure`, `MeasureTheory.tendsto_measure_iInter_atTop`, `TendstoLocallyUniformly.continuous`,
  `MeasureTheory.continuous_of_dominated`, `measurable_of_tendsto_metrizable'`, `Metric.infDist_le_dist_of_mem`,
  `Metric.infDist_zero_of_mem`, `Finset.exists_min_image`, `Real.exp_log`, `Real.log_le_log`.

**Used by.**
- M09, Theorem 17 (`theorem17_strong`, M09 §4.1; Theorem 18 and Lemma 21 through it): `lemma15` (with `Γ = Λ₀`,
  `Λ'_k = ∅`, `K = 1`; `Λ₀ = {η}` for Theorem 18), `isBalancedCells_of_partition`, `exists_multiplier_of_balancedCells`,
  `balancedCells_nearField`, `balancedCells_atomSet_finite`, `IsBalancedCells`, `cellSum`, `atomSet`
  (`multiplier_of_balancedCells` packages the same final step, §3.10).
- M14, Lemma 37 (nets): only through M09 (`theorem17_strong`, whose counting bound uses that every cell has `N` atoms,
  all within `B'ρ(c_k)` of its centre).
- M17, Theorem 41 (M17 §4.6; here §5.3): `lemma15` with `Γ = Λ`, `Λ'_k = Λ ∩ R_k`; `isBalancedCells_of_partition` for
  `μ_p = ((1−ε)/2π)μ`; `multiplier_of_balancedCells` for the weight `(1−ε)φ`; `atomSet`.
- (M08 does not use this module: Theorem 14 is proved by smoothing `μ`. M18 uses M09's multipliers and its own sparse
  avoiding sequence, not `lemma15` directly.)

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

**Proof of Theorem 14, the potential (pp. 877–879).** (Our Theorem 14 is proved differently, by smoothing `μ` (M08);
the paper's estimates `I₁`, `I₂` below are the model of the far and near field of Theorems 17 and 41, which is why the
NOTEBOOK items on them are recorded here.) "`ψ(z) = φ(z) + (1/2π)∫ log|z−ζ| (ν̃ − Δφ)(ζ)`." Split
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
- *Signed measures* are differences of positive measures plus atoms. Both users fit (§5): Theorem 17
  (`α = (2π)⁻¹μ|R_k`, `β = 0`, atoms = Lemma 15 points), Theorem 41 (`α = (2π)⁻¹(1−ε)μ|R_k`, `β = 0`,
  atoms = `(Λ∩R_k) ∪ Σ_k`). The component `β` is no longer used (it served the bumps of the paper's proof of
  Theorem 14, which M08 replaces by smoothing); it is kept because it costs nothing in the proofs (every estimate for
  `α_k` applies verbatim to `β_k`) and keeps the structure symmetric. Mathlib's `SignedMeasure` would complicate the
  integrals and the Laplacian (vendored lemmas are for positive measures).
- *Atoms separate from the diffuse part*, because the near-field estimate is two-sided only for the diffuse part; the atoms
  produce the `log(|z−w|/ρ(z))` terms of Theorems 17/41.
- *Log-tameness instead of "`α ≤ Kμ`"*: it isolates the two properties of the cell measures that the potential theory
  uses (bounded logarithmic energy at scale `ρ`, continuous potential). The instance lemma `isLogTame_of_le_smul`
  (for `α ≤ Kμ` with bounded support) covers both current users. The energy bound excludes atoms (a doubling `μ` has continuous positive `ρ`), so the diffuse parts never see the junk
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
`atomSet Λ ∩ ball z (Lρ(z))`). With no atoms this is `|U| ≤ C`. For Theorem 17 it gives
`log|g(z)| − φ(z) = Σ_{near atoms} log(|z−w|/ρ(z)) + O(1)`, and the separation of the atoms turns the sum into
`log(d(z,Λ)/ρ(z)) + O(1)` (M09). For Theorem 41 the same with `(1−ε)φ` (M17).

### 2.3 The multiplier
`exists_multiplier_of_balancedCells`: hypotheses `IsSubharmonicWeight univ φ ν` and `ν = 2πΣ_k(α_k − β_k)` *tested on smooth
compactly supported functions*. In Theorem 17, `ν = Δφ`, `α_k = (2π)⁻¹ Δφ|R_k`, `β = 0`, and the identity is the partition
property `μ = Σ_k μ|R_k` (`IsQuasiSquarePartition.sum_restrict`). Conclusion: `g` entire, `g(w) = 0 ⟺ w ∈ atomSet Λ`,
`g'(w) ≠ 0` on the atoms, and `log|g| = φ − U` off the atoms. The reference measure `μ` of the cells (which fixes `ρ`) and
the Laplacian `ν` of `φ` are independent arguments.

`multiplier_of_balancedCells` packages the step that Theorems 17 and 41 share after the construction of the cells: from
`exists_multiplier_of_balancedCells` and `balancedCells_nearField`, the two-sided bound
`C⁻¹e^{φ(z)} d(z, atoms)/ρ(z) ≤ |g(z)| ≤ Ce^{φ(z)} d(z, atoms)/ρ(z)` and the density of the atoms. It needs three extra
hypotheses, all automatic for cells from a partition: the centres are `D`-dense (`∀ z, ∃ k, |z − c_k| ≤ Dρ(c_k)`; for a
quasi-square partition `D = A`, since `z ∈ R_k ⊆ D̄(c_k, Aρ(c_k))`), every cell has an atom, and the atoms are
`c₁`-separated. The density hypothesis is necessary: `IsBalancedCells` does not say that the cells cover `ℂ`, and far from
all cells `φ` may be harmonic, so that `|g| ≃ e^φ` without zeros nearby. The quantifier order is
`∃ m₀(Cd, δ), ∀ m ≥ m₀, ∀ A M E c₁ D, ∃ C R`: the moment threshold depends only on the doubling constant and the
separation of the centres, which for a partition from `remark3` is `a = a(Cd)` (§5).

### 2.4 Lemma 15
- **One cell** (`exists_separated_psum`, purely Euclidean at scale `r`): `N` distinct points within `Br` of `c` with
  prescribed centred power sums of order `1 ≤ t < m` (`‖q_t‖ ≤ KNr^t`), `c₀r`-separated and `c₀r`-away from at most `P`
  forbidden points. Quantifier order `∃ N₀, ∀ K, ∃ B, ∀ P N₁, ∃ c₀`: **`N₀` depends only on `m`, `B` only on `m, K`**;
  in particular `B` does not depend on `P`, which is what lets the greedy construction compute `P` from `B`.
- **Global** (`lemma15`), with the same alternation `∃ N₀(m), ∀ A K, ∃ B(m,A,K), ∀ δ N₁, ∃ c₀(Cd,m,A,K,δ,N₁)`: the
  users choose the number `N` of atoms per cell *after* `N₀`, and the separation `δ` may depend on that choice
  (Theorem 41: the separation of `Λ` at the scale `ρ_ν`, `ν = (2πN)⁻¹(1−ε)μ`, depends on `N`). Cells (separated centres `c_k`, measures `α_k` carried by `D̄(c_k, Aρ(c_k))`), prescribed atoms
  `Λ'_k` in the same discs, numbers `N_k ∈ [N₀, N₁]` with `α_k(ℂ) = N_k + #Λ'_k` and `#Λ'_k ≤ KN_k`, and a `δ`-separated
  set `Γ` to avoid. Output: `Z_k` with `#Z_k = N_k`, `Z_k ⊆ D̄(c_k, Bρ(c_k))`, `Σ_{Z_k} w^j = ∫ζ^j dα_k − Σ_{Λ'_k} w^j`
  (`j < m`), the `Z_k` pairwise disjoint and disjoint from `Γ`, and `Γ ∪ ⋃_k Z_k` `c₀`-separated. The cells are processed
  in the order `k = 0, 1, 2, …`; cell `k` avoids `Γ` and all points already placed.
- The bound `N_k ≤ N₁` is necessary (uniform separation of `N_k` points in a disc of radius `Bρ` forces `N_k ≲ (B/c₀)²`).
  In the applications `N_k ≤ N`.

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
  (`lemma5a` with `r = ρ(z)`, `IsDoublingMeasure.measure_ball_massRadius`).
  *Continuity* (truncation, as in `continuous_setIntegral_kerPlane` of `../MR1949832`, §7): for `0 < t ≤ 1` let
  `p_t(z) := ∫ log max(|z−ζ|, t) dα(ζ)`; the integrand is jointly continuous and bounded on compact sets
  (support bounded), so `p_t` is continuous (`continuous_of_dominated`). For `|z − z₀| < t`:
  `|p(z) − p_t(z)| = ∫_{D(z,t)} log(t/|z−ζ|) dα ≤ K∫_{D(z,t)} log(2t/|z−ζ|) dμ ≤ KC₅ μ(D(z,t)) ≤ KC₅ μ(D(z₀, 2t))`
  (`lemma5a`; `α{z} = 0`). Since `μ(D(z₀, 2t)) → μ{z₀} = 0` as `t → 0` (`tendsto_measure_iInter_atTop`, `measure_singleton`), `p` is
  a locally uniform limit of continuous functions, hence continuous (`TendstoLocallyUniformly.continuous`).

### 3.2 One cell far away (`abs_cellPot_le_of_far`)
Let `d := |z − c| ≥ 2r` (if `r < 0` everything is empty and both sides vanish; if `r = 0` the cell is carried by `{c}` and
`cellPot = (α(ℂ) − β(ℂ) − #Λ) log|z−c| = 0` by mass balance; so assume `r > 0`, whence `z ≠ c`). For `ζ ∈ D̄(c, r)` put
`u := (ζ − c)/(z − c)`, `|u| ≤ r/d ≤ 1/2`. Then `z − ζ = (z − c)(1 − u)` and
`log|z−ζ| = log|z−c| + Re log(1 − u)` (`Complex.log_re`). With
`T(ζ) := log|z − c| + Re(logTaylor m (−u))` (`logTaylor m x = Σ_{j<m} (−1)^{j+1} x^j/j`, so `logTaylor m (−u) = −Σ_{1≤j<m} u^j/j`),
`Complex.norm_log_sub_logTaylor_le (m−1)` gives `|log|z−ζ| − T(ζ)| ≤ |u|^m (1 − |u|)^{−1}/m ≤ 2(r/d)^m`.
`T = Re ∘ P` with `P` a polynomial in `ζ` of degree `< m` (`T` is `taylorPlane m z c`; helper `exists_poly_taylorPlane`, §7).
The moments give
`∫P dα_k − ∫P dβ_k − Σ_{Λ_k} P(w) = 0` (linear combination of `ζ^j`, `j < m`; `OC.integrable_pow_sub`), so (taking real parts,
`integral_re`)
`cellPot_k(z) = ∫(log|z−ζ| − T) dα_k − ∫(log|z−ζ| − T) dβ_k − Σ_{Λ_k}(log|z−w| − T(w))` (helper `cellPot_eq_sub_poly`, §7, adapted),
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
`k ↦ |cellPot_k(z)|` is the sum of a finitely supported function (`summable_of_ne_finset_zero`) and the dominated
indicator series, hence summable (`Summable.add`).

### 3.5 Near field (`balancedCells_nearField`)
Given `m ≥ m₀`, `A, M, E` and `L > 0`. Let `L' := max (max L₀ (2L)) 1`, `B := B_{L'}` (G2), `N' := N_{L'}` (G3), `C_far` from
§3.4, and
`C := C_far + N'·(2(M log⁺B + E) + M·max(|log L|, log⁺B)) + 1`.
Fix `z ∉ atomSet Λ`; `Near := {k : |z − c_k| < L'ρ(z)}` (finite, `#Near ≤ N'`).
1. *Split.* `U(z) = Σ_{k∈Near} cellPot_k(z) + Σ'_k 1_{k∉Near} cellPot_k(z)` (summability from §3.4;
   `Summable.sum_add_tsum_compl`, or the helper `tsum_eq_sum_add_tsum_ite`, §7). Since `L' ≥ L₀`, `|Σ'_{k∉Near}| ≤ C_far` (§3.4).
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
  integrands integrable) `= 2πΣ'_k(∫χdα_k − ∫χdβ_k) − 2πΣ'_k(…) = 2πΣ'_k Σ_{w∈Λ_k} χ(w)` (hypothesis on `ν`, `Summable.tsum_sub`;
  finitely many nonzero terms) `= 2π ∑ᶠ ζ, n(ζ)χ(ζ)` (disjoint `Λ_k`, finitely many atoms in `K`; cf. the helper `finsum_nodeCount_mul`, §7).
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

### 3.10 The two-sided bound (`multiplier_of_balancedCells`)

This is M09 §4.1 ("Near field and bounds"), done once for both users.

*Constants, in the order of the statement.* Given `Cd`, `δ > 0`: `m₀ :=` the maximum of the thresholds of
`exists_multiplier_of_balancedCells Cd δ hδ` and `balancedCells_nearField Cd δ hδ`. Given `m ≥ m₀`, `A, M, E, D` and
`c₁ > 0`:
- `(A₁, δ₁, η₁)` from `massRadius_comparison Cd`; `A₊ := max A 0`, `D₊ := max D 0`;
- `R := (D₊ + A₊) A₁ (1 + D₊)^{η₁} ≥ 0` and `L := R + 1 ≥ 1`;
- `C_nf :=` the constant of `balancedCells_nearField Cd δ hδ` at `m, A, M, E, L` (`0 < L`);
- `(C_c, s_c)` from `countRho_le Cd c₁ hc₁`, and `N_L := C_c L^{s_c}` (a bound for the number of atoms in `D̄(z, Lρ(z))`);
- `κ := min(c₁/2, 1)/2 ∈ (0, 1/2]`;
- `C := exp(C_nf + N_L (max (log L) 0 + |log κ|)) > 0`.
All depend only on `Cd, δ, m, A, M, E, c₁, D`. Now fix `μ`, `φ`, `ν`, `c`, `α`, `β`, `Λ` satisfying the hypotheses;
`ρ := ρ_μ > 0`, `Z := atomSet Λ`, `U := cellSum α β Λ`.

1. *Multiplier.* `exists_multiplier_of_balancedCells` (`m ≥ m₀`, same hypotheses) gives `g` entire with
   `g(w) = 0 ↔ w ∈ Z` (so `{w | g w = 0} = Z`, `Set.ext`) and `log|g(z)| = φ(z) − U(z)` for `z ∉ Z`.
2. *Density.* Fix `z`; take `k` with `|z − c_k| ≤ Dρ(c_k)` (hypothesis) and `w ∈ Λ_k` (nonempty), so
   `|w − c_k| ≤ Aρ(c_k)` (`atoms_mem`). As `ρ(c_k) > 0`, these force `D ≥ 0`, `A ≥ 0`, i.e. `D = D₊`, `A = A₊`. The second
   conjunct of `massRadius_comparison` at `(z, ζ) := (c_k, z)` gives
   `ρ(c_k) ≤ A₁ρ(z)(1 + qdist μ c_k z)^{η₁} ≤ A₁ρ(z)(1 + D)^{η₁}` (`qdist μ c_k z = |c_k − z|/ρ(c_k) ≤ D`, `dist_comm`,
   `Real.rpow_le_rpow`, `η₁ > 0`). Hence `|z − w| ≤ |z − c_k| + |c_k − w| ≤ (D + A)ρ(c_k) ≤ Rρ(z)`, and `w ∈ Z`.
3. *Nearest atom.* Fix `z ∉ Z`. `F := Z ∩ D̄(z, Rρ(z))` is finite (`balancedCells_atomSet_finite`, `δ > 0`, bounded set)
   and nonempty (step 2). Let `w* ∈ F` minimise `dist z ·` on `F` (`Finset.exists_min_image` on `F.toFinset`). Every
   `w ∈ Z` has `|z − w*| ≤ |z − w|` (if `w ∈ F` by minimality, otherwise `|z − w| > Rρ(z) ≥ |z − w*|`), so
   `d := infDist z Z = |z − w*|` (`Metric.infDist_le_dist_of_mem` and `Metric.le_infDist`), `0 < d` (`w* ≠ z`) and
   `d ≤ Rρ(z) < Lρ(z)`.
4. *Near field.* `balancedCells_nearField` gives `|U(z) + S(z)| ≤ C_nf` with
   `S(z) := Σ_{w ∈ Z_L} log(|z − w|/ρ(z))`, `Z_L := Z ∩ D(z, Lρ(z))` (a finite set; `∑ᶠ`). With step 1,
   `|log|g(z)| − φ(z) − S(z)| ≤ C_nf`. Now `w* ∈ Z_L`, and `#Z_L ≤ countRho μ Z z L ≤ N_L` (`D(z, Lρ(z)) ⊆ D̄(z, Lρ(z))`;
   `countRho_le` with `r = L ≥ 1`, `Z` is `c₁`-separated).
   - *Upper.* For `w ∈ Z_L`, `log(|z − w|/ρ(z)) ≤ log L ≤ max (log L) 0` (`Real.log_le_log`). So
     `S(z) ≤ log(d/ρ(z)) + N_L max (log L) 0`.
   - *Lower.* For `w ∈ Z_L ∖ {w*}`: `|z − w| ≥ d` (step 3), and `c₁ρ(w*) ≤ c₁ max(ρ(w), ρ(w*)) ≤ |w − w*| ≤ |z − w| + d ≤ 2|z − w|`
     (separation). Moreover `ρ(z) ≤ ρ(w*) + d` (`IsDoublingMeasure.lipschitzWith_massRadius`, constant `1`). Hence
     `|z − w| ≥ max(c₁ρ(w*)/2, d) ≥ (min(c₁/2,1)ρ(w*) + min(c₁/2,1)d)/2 = κ(ρ(w*) + d) ≥ κρ(z)`, so
     `log(|z − w|/ρ(z)) ≥ log κ = −|log κ|`. So `S(z) ≥ log(d/ρ(z)) − N_L|log κ|`.
   Together: `|log|g(z)| − φ(z) − log(d/ρ(z))| ≤ C_nf + N_L(max (log L) 0 + |log κ|) = log C`. Since `|g(z)| > 0` and
   `d/ρ(z) > 0`, exponentiating (`Real.exp_log`, `Real.exp_le_exp`, `Real.exp_add`, `Real.exp_neg`) gives
   `C⁻¹ e^{φ(z)} d/ρ(z) ≤ |g(z)| ≤ C e^{φ(z)} d/ρ(z)`.
5. *Atoms.* For `z ∈ Z`, `g(z) = 0` and `infDist z Z = 0` (`Metric.infDist_zero_of_mem`): both bounds read `0 ≤ 0`. ∎

*Necessity of the extra hypotheses.* Without the density of the centres the bound fails (`φ` harmonic far from all
cells: `|g| ≃ e^φ` with no zeros nearby). Without `(Λ k).Nonempty` the atoms need not be dense (all `Λ_k` may be
empty, and then `Z = ∅`). Without separation of the atoms the lower bound fails (two atoms at distance `≪ ρ`).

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

The instances are proved by the users (M09 §4.1, M17 §4.6, which are authoritative); this section records how the
statements of this module fit together there. Besides the statements of this module they use M02
`IsDoublingMeasure.smul`, `massRadius_antitone_measure`, `massRadius_smul_comparison`, `IsDoublingWeight.const_mul`;
M03 `IsRhoSeparatedWith.mono`; M04 `rhoRect`; M05 `remark3`, `IsQuasiSquarePartition.sum_restrict`,
`Box.toSet_eq_rhoRect`, `Box.IsRatioLE.height_div_width_mem`, `massRadius_inv_smul_ge`; M17 `encard_inter_rhoRect_le`
(none of these is a dependency of this module).

### 5.1 Order of the choices (both instances)
The moment threshold `m₀ = m₀(Cd, δ)` of §3 depends on the separation `δ` of the centres, and the number `N` of atoms per
cell (hence the cell mass) is chosen after `m`. So the separation of the centres must not depend on `N`: use the
*uniform* partition `remark3` (constants `L, a, A` depending only on `Cd`, scale `ρ_ν` with `ν = N⁻¹μ_part`, `μ_part` the
partitioned measure), not `remark3'`, and work with `ν` as the reference measure of the cells. Order:
`(L, a, A) := remark3 Cd` → `m ≥ m₀(Cd, a)` (thresholds of the theorems of §3 used, with `δ := a`) → `N₀ := N₀(m)`
(`lemma15 Cd m`) → `K` → `B := B(m, A, K)`, `B' := max A B` (`isBalancedCells_of_partition` needs `A ≤ B'`) → `N` (with
`N_k ≥ N₀`) → the partition for `s = N` and the reference `ν := N⁻¹μ_part` → `δ` (the separation of `Γ` at scale `ρ_ν`,
`min` with `a`) and `N₁ := N` → `c₀` → `E` (`isBalancedCells_of_partition Cd N`), `C`, `R`. The constants after `N`
depend on `N`; the users only need uniformity in the weight, not in `N`. Finally `ρ_ν ≃ ρ_μ` with constants depending on
`N` (`massRadius_smul_comparison`).

### 5.2 Theorem 17 (M09 §4.1, `theorem17_strong`)
`μ = Δφ` (doubling `Cd`), `μ' := ofReal (2π)⁻¹ • μ` (doubling `Cd`, `IsDoublingMeasure.smul`), and `Λ₀` a
`δ₀`-separated set to avoid.
1. `(L, a, A) := remark3 Cd`; `m :=` the maximum of the thresholds `m₀(Cd, a)` of `exists_multiplier_of_balancedCells`
   and `balancedCells_nearField` (`≥ 1`); `N := N₀(m)` (`lemma15 Cd m`); `K := 1`; `B := B(m, A, 1)`, `B' := max A B`.
2. `ν := ofReal N⁻¹ • μ' = ofReal (2πN)⁻¹ • μ`; `ρ_μ ≤ ρ_ν` (`massRadius_antitone_measure`, `ν ≤ μ`) and `ρ_ν ≤ A₀ρ_μ`
   with `A₀ ≥ 1` from `massRadius_smul_comparison Cd (2πN)⁻¹`, so `Λ₀` is `δ₀/A₀`-separated for `ν`. `δ := min a (δ₀/A₀)` (`IsRhoSeparatedWith.mono`),
   `N₁ := N`, `c₀` from `lemma15`.
3. `remark3` for `μ'`, `s = N`: `R` with `IsQuasiSquarePartition μ' ν N L a A R`.
4. `lemma15` (reference `ν`; centres `c_k`, `a`-hence-`δ`-separated by `IsQuasiSquarePartition.separated`;
   `α_k := μ'|R_k`, carried by `D̄(c_k, Aρ_ν(c_k))` by `subset_closedBall`, of mass `N` by `measure_eq`; `Λ'_k := ∅`,
   `N_k := N`, `Γ := Λ₀`) gives the atoms `Z_k`: `#Z_k = N`, in `D̄(c_k, Bρ_ν(c_k))`, with the moments of `μ'|R_k`,
   pairwise disjoint, disjoint from `Λ₀`, and `Λ₀ ∪ ⋃_k Z_k` `c₀`-separated for `ν`.
5. `isBalancedCells_of_partition Cd N` (`μ' ≤ ofReal N • ν`, `B'`) gives `IsBalancedCells ν a B' (max N 0) E m c (μ'|R) 0 Z`.
6. `exists_multiplier_of_balancedCells Cd a` with the weight `(φ, μ)` and the test-function identity
   `∫χ dμ = 2π∫χ dμ' = 2π Σ_k ∫_{R_k} χ dμ'` (`IsQuasiSquarePartition.sum_restrict`, `integral_sum_measure`,
   `integral_smul_measure`) gives `g` with zero set `atomSet Z` and `log|g| = φ − cellSum` off it;
   `balancedCells_nearField` and `balancedCells_atomSet_finite` give the two-sided bound as in §3.10. (Equivalently:
   `multiplier_of_balancedCells Cd a` with `A := B'`, `M := N`, `c₁ := c₀`, `D := A`; every `z` lies in some
   `R_k ⊆ D̄(c_k, Aρ_ν(c_k))`, and `#Z_k = N ≥ 1`.)
7. `ρ_μ ≤ ρ_ν ≤ A₀ρ_μ` converts separation, density and the bound to the scale `ρ_μ`.
A prescribed zero `z₀` could be built in with `Γ := {z₀}`, `Λ'_{k₀} := {z₀}` (`z₀ ∈ R_{k₀}`), `N_{k₀} := N − 1` (and
`N ≥ N₀ + 1`); M09 obtains it instead afterwards, by `IsMultiplierWith.replace_zero`.

### 5.3 Theorem 41 (M17 §4.6, `theorem41`)
Normalisation of M17: `μ = Δφ` (doubling `Cd`); `ε ∈ (0, 1/3]` and `θ < 1` with `D⁺_{μ_p}(Λ) < θ` (M17 Steps 1–2);
`μ₁ := ofReal (1−ε) • μ`, the Laplacian of the weight `φ₁ := (1−ε)φ`; `μ_p := ofReal ((1−ε)/(2π)) • μ`, the partitioned
measure (the paper's `μ = (1−ε)Δφ/2π`; `μ₁ = ofReal (2π) • μ_p`); `δ_Λ > 0` the separation of `Λ` for `μ`.
1. `(L, a, A) := remark3 Cd`; `s₀` from M17's `encard_inter_rhoRect_le` (for `μ_p`, level `ofReal θ`, ratio bound `L`);
   `m ≥ max(m₀(Cd, a), 1)`, `m₀` from `multiplier_of_balancedCells Cd a`; `N₀ := N₀(m)`; `K := θ/(1−θ)`;
   `B := B(m, A, K)`, `B' := max A B`; `(c₁', γ)` from `massRadius_inv_smul_ge Cd`. Choose `N ∈ ℕ`, `N ≥ 1`, with
   `(1−θ)N ≥ N₀` and `a c₁' N^γ ≥ s₀`.
2. `remark3` for `μ_p`, `s = N`: `R` with `IsQuasiSquarePartition μ_p ν N L a A R`,
   `ν := ofReal N⁻¹ • μ_p = ofReal ((1−ε)/(2πN)) • μ` (`smul_smul`, `ENNReal.ofReal_mul`). So `μ_p(R_k) = N`.
3. *The cells are quasi-squares* (`Box.toSet_eq_rhoRect` for `μ_p`): `R_k = rhoRect μ_p c_k α_k t_k` with
   `α_k := H_k/W_k ∈ [L⁻¹, L]` (`Box.IsRatioLE.height_div_width_mem`) and `t_k := W_k/(2ρ_{μ_p}(c_k))`. Since
   `ball c_k (aρ_ν(c_k)) ⊆ R_k` (`ball_subset`), `W_k ≥ 2aρ_ν(c_k)`, and `ρ_ν(c_k) ≥ c₁'N^γ ρ_{μ_p}(c_k)`
   (`massRadius_inv_smul_ge` for `μ_p`, `t = N`); so `t_k ≥ a c₁'N^γ ≥ s₀`, and `encard_inter_rhoRect_le` gives
   `#(Λ ∩ R_k) ≤ θ μ_p(R_k) = θN`.
4. `Λ'_k := (Λ ∩ R_k).toFinset` (finite by step 3), `N_k := N − #Λ'_k`: `N_k ≥ (1−θ)N ≥ N₀`, `N_k ≤ N`, and
   `#Λ'_k ≤ θN = K(1−θ)N ≤ K N_k`. `α_k := μ_p|R_k` has mass `N = N_k + #Λ'_k`, and `α_k`, `Λ'_k` are carried by
   `D̄(c_k, Aρ_ν(c_k))` (`subset_closedBall`).
5. Separation at scale `ρ_ν`: `massRadius_smul_comparison Cd ((1−ε)/(2πN))` gives `A_N ≥ 1` with `ρ_ν ≤ A_N ρ_μ`, so
   `Λ` is `δ_Λ/A_N`-separated for `ν`. `δ := min a (δ_Λ/A_N)` (the centres are `a`-, hence `δ`-separated), `N₁ := N`,
   `c₀` from `lemma15`.
6. `lemma15` (reference `ν`, `Γ := Λ`) gives `Z_k` (the paper's `Σ ∩ R_k`, up to position); atoms `Λ_k := Λ'_k ∪ Z_k`
   (disjoint union, `Z_k ∩ Λ = ∅`). Moments: `Σ_{Λ_k} w^j = Σ_{Λ'_k} w^j + Σ_{Z_k} w^j = ∫_{R_k} ζ^j dμ_p` (`j < m`).
   The `Λ_k` are pairwise disjoint (`R_k` disjoint, `Z_k` pairwise disjoint, `Z_k ∩ Λ = ∅`), contained in
   `D̄(c_k, B'ρ_ν(c_k))`, nonempty (`#Z_k = N_k ≥ 1`), and `atomSet Λ ⊆ Λ ∪ ⋃ Z_k` is `c₀`-separated for `ν`.
7. `isBalancedCells_of_partition Cd N` (`μ_p ≤ ofReal N • ν`, `B'`, `m`) gives
   `IsBalancedCells ν a B' (max N 0) E m c (μ_p|R) 0 Λ`.
8. `multiplier_of_balancedCells Cd a` with `A := B'`, `M := N`, `c₁ := c₀`, `D := A`, the weight `(φ₁, μ₁)`
   (`IsSubharmonicWeight univ φ₁ μ₁` is the field `weight` of M02's `IsDoublingWeight.const_mul`) and the test-function
   identity `∫χ dμ₁ = 2π∫χ dμ_p = 2π Σ_k ∫_{R_k} χ dμ_p` gives `g` entire with zero set exactly `atomSet Λ = Λ ∪ Σ`
   (`Λ = ⋃_k (Λ ∩ R_k)`), `R`-dense, `|g| ≃ e^{(1−ε)φ} d(z, Λ ∪ Σ)/ρ_ν(z)`; `massRadius_smul_comparison Cd (1/(2πN))`
   (`ν = ofReal (1/(2πN)) • μ₁`) converts to the scale `ρ_{μ₁}` of `theorem41`. (The paper's `g·h` is our `g`;
   NOTEBOOK below.)

### 5.4 Lemma 37 (M14)
Each cell of §5.2 has exactly `N` atoms (mass balance), all in `S_k := D̄(c_k, B'ρ_ν(c_k)) ⊇ R_k`; `corollary10` with
these `S_k` gives the counting bound of Theorem 17 (M09, `theorem17_strong`), from which M14 obtains Lemma 37.

---

## 6. Lean statements (verbatim copies of the scaffold files)

### 6.1 `MarcoMassanedaOrtega/CellPotentials.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Partition
import OrtegaCerdaMultipliers.LogModulusWeak
import MarcoMassanedaOrtega.CellPotentials.Geometry
import MarcoMassanedaOrtega.CellPotentials.Kernel
import MarcoMassanedaOrtega.CellPotentials.Tame

/-!
# M06 — Cell potentials (paper, pp. 877–881, 907–908)

Blueprint: `blueprint/M06_CellPotentials.md`.

The analytic machinery shared by Theorem 17 (the multiplier, M09) and Theorem 41 (sufficiency for
interpolation, M17).  A family of *balanced cells* consists of centres
`c k` (`δ`-separated at the scale `ρ = ρ_μ`) and, for each cell, two finite positive measures
`α k`, `β k` without atoms and a finite set of atoms `Λ k`, all within `A ρ(c k)` of `c k`, such
that the signed measure `σ_k = α_k - β_k - Σ_{w ∈ Λ_k} δ_w` has vanishing moments of order `< m`.
The potential is
`U(z) = Σ_k ∫ log|z - ζ| dσ_k(ζ)` (`cellSum`).

Instances (see the blueprint, §5; both have `β_k = 0`, the component `β` is kept for generality):
* Theorem 17: `α_k = (2π)⁻¹ μ|R_k`, `β_k = 0`, `Λ_k` the points of Lemma 15;
* Theorem 41: `α_k = (2π)⁻¹ (1-ε) μ|R_k`, `β_k = 0`, `Λ_k = (Λ ∩ R_k) ∪ Σ_k`.

Results: per-cell Taylor bound (`abs_cellPot_le_of_far`), absolute summability and far field
(`balancedCells_farField`), the near-field estimate (`balancedCells_nearField`: `U(z)` equals
`-Σ_{w ∈ atoms ∩ D(z, Lρ(z))} log(|z - w|/ρ(z))` up to a bounded error), continuity off the atoms,
local integrability, the distributional Laplacian `ΔU = 2π Σ_k σ_k`, the multiplier
(`exists_multiplier_of_balancedCells`, via the vendored
`OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus`)
and its two-sided bound `|g| ≃ e^φ d(z, atoms)/ρ(z)` (`multiplier_of_balancedCells`, the step shared
by Theorems 17 and 41).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal
open MMO.Cells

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

theorem isLogTame_zero (μ : Measure ℂ) (E : ℝ) : IsLogTame μ E 0 where
  logEnergy_le z := by simp
  continuous_logPot := by simpa using continuous_const

/-- Measures dominated by a doubling measure with bounded support are log-tame (by Lemma 5(a)). -/
theorem isLogTame_of_le_smul (Cd : ℝ≥0) (K : ℝ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ α : Measure ℂ,
      α ≤ ENNReal.ofReal K • μ → (∃ (c : ℂ) (r : ℝ), α (closedBall c r)ᶜ = 0) →
        IsLogTame μ E α := by
  …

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

/-- Degenerate case `r < 0` of `abs_cellPot_le_of_far`. -/
private theorem abs_cellPot_le_of_far_neg {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ}
    {k m : ℕ} {c z : ℂ} {r : ℝ} (hα : α k (closedBall c r)ᶜ = 0)
    (hβ : β k (closedBall c r)ᶜ = 0) (hΛ : ∀ w ∈ Λ k, dist w c ≤ r) (hr : r < 0) :
    |cellPot α β Λ k z| ≤
      2 * ((α k univ).toReal + (β k univ).toReal + (Λ k).card) * (r / dist z c) ^ m := by
  …

/-- Degenerate case `z = c` of `abs_cellPot_le_of_far`. -/
private theorem abs_cellPot_le_of_far_self {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ}
    {k m : ℕ} {c z : ℂ} {r : ℝ} (hα : α k (closedBall c r)ᶜ = 0)
    (hβ : β k (closedBall c r)ᶜ = 0) (hΛ : ∀ w ∈ Λ k, dist w c ≤ r)
    (hz : 2 * r ≤ dist z c) (hr : 0 ≤ r) (hzc : z = c) :
    |cellPot α β Λ k z| ≤
      2 * ((α k univ).toReal + (β k univ).toReal + (Λ k).card) * (r / dist z c) ^ m := by
  …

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
      2 * ((α k univ).toReal + (β k univ).toReal + (Λ k).card) * (r / dist z c) ^ m := by
  …

/-! ## Basic API of balanced cells -/

namespace IsBalancedCells

variable {μ : Measure ℂ} {δ A M E : ℝ} {m : ℕ} {c : ℕ → ℂ} {α β : ℕ → Measure ℂ}
  {Λ : ℕ → Finset ℂ}

private theorem M_nonneg (hC : IsBalancedCells μ δ A M E m c α β Λ) : 0 ≤ M :=
  (Nat.cast_nonneg _).trans (hC.card_le 0)

private theorem isFiniteMeasure_α (hC : IsBalancedCells μ δ A M E m c α β Λ) (k : ℕ) :
    IsFiniteMeasure (α k) :=
  ⟨(hC.measure_α_le k).trans_lt ENNReal.ofReal_lt_top⟩

private theorem isFiniteMeasure_β (hC : IsBalancedCells μ δ A M E m c α β Λ) (k : ℕ) :
    IsFiniteMeasure (β k) :=
  ⟨(hC.measure_β_le k).trans_lt ENNReal.ofReal_lt_top⟩

private theorem closedBall_subset (μ : Measure ℂ) (A : ℝ) (c : ℕ → ℂ) (k : ℕ) :
    closedBall (c k) (A * massRadius μ (c k)) ⊆
      closedBall (c k) (max A 0 * massRadius μ (c k)) :=
  closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (massRadius_nonneg _ _))

private theorem support_α' (hC : IsBalancedCells μ δ A M E m c α β Λ) (k : ℕ) :
    α k (closedBall (c k) (max A 0 * massRadius μ (c k)))ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.2 (closedBall_subset μ A c k)) (hC.support_α k)

private theorem support_β' (hC : IsBalancedCells μ δ A M E m c α β Λ) (k : ℕ) :
    β k (closedBall (c k) (max A 0 * massRadius μ (c k)))ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.2 (closedBall_subset μ A c k)) (hC.support_β k)

private theorem atoms_mem' (hC : IsBalancedCells μ δ A M E m c α β Λ) (k : ℕ) (w : ℂ)
    (hw : w ∈ Λ k) :
    dist w (c k) ≤ max A 0 * massRadius μ (c k) :=
  (hC.atoms_mem k w hw).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (massRadius_nonneg _ _))

private theorem toReal_α_le (hC : IsBalancedCells μ δ A M E m c α β Λ) (k : ℕ) :
    (α k univ).toReal ≤ M :=
  ENNReal.toReal_le_of_le_ofReal hC.M_nonneg (hC.measure_α_le k)

private theorem toReal_β_le (hC : IsBalancedCells μ δ A M E m c α β Λ) (k : ℕ) :
    (β k univ).toReal ≤ M :=
  ENNReal.toReal_le_of_le_ofReal hC.M_nonneg (hC.measure_β_le k)

/-- Mass balance (the moment of order `0`). -/
private theorem mass_balance (hC : IsBalancedCells μ δ A M E m c α β Λ) (hm : 1 ≤ m) (k : ℕ) :
    (α k univ).toReal = (β k univ).toReal + (Λ k).card := by
  …

/-- The cell bound far from the cell. -/
private theorem abs_cellPot_le (hC : IsBalancedCells μ δ A M E m c α β Λ) (hm : 1 ≤ m)
    {k : ℕ} {z : ℂ}
    (h : 2 * max A 0 * massRadius μ (c k) ≤ dist z (c k)) :
    |cellPot α β Λ k z| ≤ 6 * M * (max A 0 * massRadius μ (c k) / dist z (c k)) ^ m := by
  …

end IsBalancedCells

/-- `ρ/d ≤ 2 (1 + d/ρ)⁻¹` for `0 < ρ ≤ d`. -/
private theorem div_le_two_mul_inv_one_add {ρ d : ℝ} (hρ : 0 < ρ) (hd : ρ ≤ d) :
    ρ / d ≤ 2 * (1 + d / ρ)⁻¹ := by
  …

/-- The far-field cell bound in the summable form. -/
private theorem IsBalancedCells.abs_cellPot_le_series {μ : Measure ℂ} {δ A M E : ℝ} {m : ℕ}
    {c : ℕ → ℂ} {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) (hC : IsBalancedCells μ δ A M E m c α β Λ) (hm : 1 ≤ m)
    {k : ℕ} {z : ℂ} (h : max (2 * max A 0) 1 * massRadius μ (c k) ≤ dist z (c k)) :
    |cellPot α β Λ k z| ≤
      6 * M * max A 0 ^ m * 2 ^ m * ((1 + qdist μ (c k) z) ^ m)⁻¹ := by
  …

/-! ## Far field -/

/-- **Absolute summability and far field**: for `m` larger than a threshold depending only on
`Cd` and `δ`, `Σ_k |∫ log|z - ζ| dσ_k|` converges for every `z`, and the part over the cells with
`|z - c_k| ≥ L₀ ρ(z)` is bounded by a constant `C = C(Cd, δ, m, A, M)`. -/
theorem balancedCells_farField (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ A M E : ℝ, ∃ L₀ C : ℝ, 0 < L₀ ∧ 0 < C ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ)
        (Λ : ℕ → Finset ℂ), IsBalancedCells μ δ A M E m c α β Λ → ∀ z : ℂ,
        Summable (fun k ↦ |cellPot α β Λ k z|) ∧
          ∑' k, {k | L₀ * massRadius μ z ≤ dist z (c k)}.indicator
            (fun k ↦ |cellPot α β Λ k z|) k ≤ C := by
  …

/-- Near cells: the diffuse part plus the atoms, at the scale `ρ(z)`. -/
private theorem IsBalancedCells.abs_cellPot_add_sum_le {Cd : ℝ≥0} {μ : Measure ℂ} {δ A M E : ℝ}
    {m : ℕ}
    {c : ℕ → ℂ} {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ} (hμ : IsDoublingMeasure μ Cd)
    (hC : IsBalancedCells μ δ A M E m c α β Λ) (hm : 1 ≤ m) {k : ℕ} {z : ℂ} {B : ℝ}
    (hz : z ∉ Λ k)
    (hB : ∀ ζ ∈ closedBall (c k) (max A 0 * massRadius μ (c k)), ‖z - ζ‖ ≤ B * massRadius μ z) :
    |cellPot α β Λ k z + ∑ w ∈ Λ k, Real.log (‖z - w‖ / massRadius μ z)| ≤
      2 * (M * max (Real.log B) 0 + max E 0) := by
  …

/-- Tail estimate: if the terms off a finite set `Near` all lie in a set on which the
absolute values have tsum at most `C`, then so does the tail. -/
private theorem nearField_tail_bound {f : ℕ → ℝ} {Near : Finset ℕ} {P : ℕ → Prop} {C : ℝ}
    (hsumabs : Summable fun k ↦ |f k|) (hP : ∀ k, k ∉ Near → P k)
    (htail : ∑' k, {k | P k}.indicator (fun k ↦ |f k|) k ≤ C) :
    |∑' k, (if k ∈ Near then 0 else f k)| ≤ C := by
  …

open scoped Classical in
/-- The atoms of the near cells that lie outside `D(z, Lρ(z))` contribute a bounded amount. -/
private theorem nearField_rest_bound {μ : Measure ℂ} {δ A M E : ℝ} {m : ℕ} {c : ℕ → ℂ}
    {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ} (hC : IsBalancedCells μ δ A M E m c α β Λ)
    {z : ℂ} {L B N' : ℝ} (hL : 0 < L) (hρ : 0 < massRadius μ z) (Near : Finset ℕ)
    (hcardNear : (Near.card : ℝ) ≤ N')
    (hnearB : ∀ k, k ∈ Near → ∀ ζ ∈ closedBall (c k) (max A 0 * massRadius μ (c k)),
      ‖z - ζ‖ ≤ B * massRadius μ z) :
    |∑ w ∈ (Near.biUnion Λ).filter (fun w ↦ w ∉ ball z (L * massRadius μ z)),
        Real.log (‖z - w‖ / massRadius μ z)| ≤
      N' * max M 0 * max |Real.log L| |Real.log B| := by
  …

/-- The diffuse parts plus atoms of the near cells, summed. -/
private theorem nearField_near_bound {Cd : ℝ≥0} {μ : Measure ℂ} {δ A M E : ℝ} {m : ℕ}
    {c : ℕ → ℂ} {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ} (hμ : IsDoublingMeasure μ Cd)
    (hC : IsBalancedCells μ δ A M E m c α β Λ) (hm1 : 1 ≤ m) {z : ℂ} {B N' : ℝ}
    (hz : z ∉ atomSet Λ) (Near : Finset ℕ) (hcardNear : (Near.card : ℝ) ≤ N')
    (hnearB : ∀ k, k ∈ Near → ∀ ζ ∈ closedBall (c k) (max A 0 * massRadius μ (c k)),
      ‖z - ζ‖ ≤ B * massRadius μ z) :
    |∑ k ∈ Near, (cellPot α β Λ k z + ∑ w ∈ Λ k, Real.log (‖z - w‖ / massRadius μ z))| ≤
      N' * (2 * (M * max (Real.log B) 0 + max E 0)) := by
  …

open scoped Classical in
/-- The atoms in a ball are those of the near cells, when the other atoms are far away. -/
private theorem atomSet_inter_ball_eq {Λ : ℕ → Finset ℂ} {Near : Finset ℕ} {z : ℂ} {r : ℝ}
    (hfarw : ∀ k, k ∉ Near → ∀ w ∈ Λ k, r ≤ dist w z) :
    atomSet Λ ∩ ball z r = ↑((Near.biUnion Λ).filter fun w ↦ w ∈ ball z r) := by
  …

/-- Points of the carrier disc of a near cell lie in `D̄(z, Bρ(z))`. -/
private theorem nearField_mem_closedBall {μ : Measure ℂ} {z c ζ : ℂ} {A' L' : ℝ}
    (hA' : 0 ≤ A') (hk : dist z c ≤ L' * massRadius μ z)
    (hζ : ζ ∈ closedBall c (A' * massRadius μ c)) :
    ‖z - ζ‖ ≤ (L' + A' * (1 + L')) * massRadius μ z := by
  …

/-- **Near field** (the paper's `I₂`, `S₂`; pp. 879, 881, 908): off the atoms,
`U(z) = -Σ_{w ∈ atoms, |z - w| < Lρ(z)} log(|z - w|/ρ(z)) + O(1)`, with a bound depending only on
`Cd, δ, m, A, M, E, L`.  In particular `|U| ≤ C` when there are no atoms. -/
theorem balancedCells_nearField (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ A M E L : ℝ, 0 < L → ∃ C : ℝ, 0 < C ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ)
        (Λ : ℕ → Finset ℂ), IsBalancedCells μ δ A M E m c α β Λ → ∀ z : ℂ, z ∉ atomSet Λ →
        |cellSum α β Λ z + ∑ᶠ w ∈ atomSet Λ ∩ ball z (L * massRadius μ z),
            Real.log (‖z - w‖ / massRadius μ z)| ≤ C := by
  …

/-- The atoms are locally finite. -/
theorem balancedCells_atomSet_finite {Cd : ℝ≥0} {δ A M E : ℝ} {m : ℕ} {μ : Measure ℂ}
    {c : ℕ → ℂ} {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ} (hμ : IsDoublingMeasure μ Cd)
    (hδ : 0 < δ) (hcells : IsBalancedCells μ δ A M E m c α β Λ) (K : Set ℂ)
    (hK : Bornology.IsBounded K) : (K ∩ atomSet Λ).Finite := by
  …

/-! ## Continuity, local integrability, Laplacian -/

namespace IsBalancedCells

variable {μ : Measure ℂ} {δ A M E : ℝ} {m : ℕ} {c : ℕ → ℂ} {α β : ℕ → Measure ℂ}
  {Λ : ℕ → Finset ℂ}

/-- Each cell potential is continuous off its atoms. -/
private theorem continuousAt_cellPot (hC : IsBalancedCells μ δ A M E m c α β Λ) {k : ℕ} {z : ℂ}
    (hz : z ∉ Λ k) : ContinuousAt (cellPot α β Λ k) z := by
  …

private theorem continuousOn_cellPot (hC : IsBalancedCells μ δ A M E m c α β Λ) {k : ℕ} {s : Set ℂ}
    (hs : ∀ z ∈ s, z ∉ Λ k) : ContinuousOn (cellPot α β Λ k) s :=
  fun z hz ↦ (hC.continuousAt_cellPot (hs z hz)).continuousWithinAt

/-- Each cell potential is locally integrable. -/
private theorem locallyIntegrable_cellPot (hC : IsBalancedCells μ δ A M E m c α β Λ) (k : ℕ) :
    LocallyIntegrable (cellPot α β Λ k) := by
  …

end IsBalancedCells

/-- **Local control of the tail**: around every point, all but finitely many cells are
uniformly far, with a summable bound. -/
private theorem exists_local_bound (Cd : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ (A M E : ℝ) (μ : Measure ℂ),
      IsDoublingMeasure μ Cd → ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ),
      IsBalancedCells μ δ A M E m c α β Λ → ∀ (z₀ : ℂ) (R : ℝ), ∃ (F : Finset ℕ) (b : ℕ → ℝ),
        (∀ k, 0 ≤ b k) ∧ Summable b ∧ ∀ k, k ∉ F → ∀ z ∈ closedBall z₀ R,
          |cellPot α β Λ k z| ≤ b k ∧ max A 0 * massRadius μ (c k) < dist z (c k) := by
  …

/-- Local decomposition `U = Σ_{k ∈ F} cellPot k + tail` on a disc, with a continuous tail. -/
private theorem IsBalancedCells.local_decomposition {μ : Measure ℂ} {δ A M E : ℝ} {m : ℕ}
    {c : ℕ → ℂ} {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ}
    (hC : IsBalancedCells μ δ A M E m c α β Λ) {z₀ : ℂ} {R : ℝ} {F : Finset ℕ} {b : ℕ → ℝ}
    (hb0 : ∀ k, 0 ≤ b k) (hb : Summable b)
    (hF : ∀ k, k ∉ F → ∀ z ∈ closedBall z₀ R,
      |cellPot α β Λ k z| ≤ b k ∧ max A 0 * massRadius μ (c k) < dist z (c k)) :
    ContinuousOn (fun z ↦ ∑' k, if k ∈ F then 0 else cellPot α β Λ k z) (closedBall z₀ R) ∧
      ∀ z ∈ closedBall z₀ R, cellSum α β Λ z =
        ∑ k ∈ F, cellPot α β Λ k z + ∑' k, if k ∈ F then 0 else cellPot α β Λ k z := by
  …

/-- The distributional Laplacian of one cell potential. -/
private theorem IsBalancedCells.integral_cellPot_mul_laplacian {μ : Measure ℂ} {δ A M E : ℝ} {m : ℕ}
    {c : ℕ → ℂ} {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ}
    (hC : IsBalancedCells μ δ A M E m c α β Λ) (k : ℕ) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) :
    Integrable (fun z ↦ cellPot α β Λ k z * Laplacian.laplacian χ z) ∧
      ∫ z, cellPot α β Λ k z * Laplacian.laplacian χ z =
        2 * Real.pi * (∫ ζ, χ ζ ∂(α k) - ∫ ζ, χ ζ ∂(β k) - ∑ w ∈ Λ k, χ w) := by
  …

/-- `U` is continuous off the atoms. -/
theorem balancedCells_continuousOn (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (A M E : ℝ) (μ : Measure ℂ), IsDoublingMeasure μ Cd →
      ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ),
        IsBalancedCells μ δ A M E m c α β Λ → ContinuousOn (cellSum α β Λ) (atomSet Λ)ᶜ := by
  …

/-- `U` is locally integrable. -/
theorem balancedCells_locallyIntegrable (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (A M E : ℝ) (μ : Measure ℂ), IsDoublingMeasure μ Cd →
      ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ),
        IsBalancedCells μ δ A M E m c α β Λ → LocallyIntegrable (cellSum α β Λ) := by
  …

/-- A test function vanishing on the carrier disc of the `k`-th cell has zero cell term. -/
private theorem balancedCells_term_zero {μ : Measure ℂ} {δ A M E : ℝ} {m : ℕ} {c : ℕ → ℂ}
    {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ} (hC : IsBalancedCells μ δ A M E m c α β Λ)
    {χ : ℂ → ℝ} {k : ℕ}
    (hfarχ : ∀ ζ ∈ closedBall (c k) (max A 0 * massRadius μ (c k)), χ ζ = 0) :
    ∫ ζ, χ ζ ∂(α k) - ∫ ζ, χ ζ ∂(β k) - ∑ w ∈ Λ k, χ w = 0 := by
  …

/-- **The distributional Laplacian** `ΔU = 2π Σ_k σ_k`:
`∫ U Δχ = 2π Σ_k (∫ χ dα_k - ∫ χ dβ_k - Σ_{w ∈ Λ_k} χ(w))` for test functions `χ`. -/
theorem balancedCells_laplacian (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (A M E : ℝ) (μ : Measure ℂ), IsDoublingMeasure μ Cd →
      ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ),
        IsBalancedCells μ δ A M E m c α β Λ → ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ →
          HasCompactSupport χ →
          ∫ z, cellSum α β Λ z * Laplacian.laplacian χ z =
            2 * Real.pi * ∑' k, (∫ ζ, χ ζ ∂(α k) - ∫ ζ, χ ζ ∂(β k) - ∑ w ∈ Λ k, χ w) := by
  …

/-! ## The multiplier -/

/-- A test function supported in `D̄(z₀, R)` vanishes on the cells that are far from `D̄(z₀, R)`. -/
private theorem IsBalancedCells.eq_zero_of_far {μ : Measure ℂ} {δ A M E : ℝ} {m : ℕ}
    {c : ℕ → ℂ} {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ}
    (hC : IsBalancedCells μ δ A M E m c α β Λ) {z₀ : ℂ} {R : ℝ} {k : ℕ}
    (hk : ∀ z ∈ closedBall z₀ R, max A 0 * massRadius μ (c k) < dist z (c k))
    {χ : ℂ → ℝ} (hR : tsupport χ ⊆ closedBall z₀ R) :
    ∫ ζ, χ ζ ∂(α k) = 0 ∧ ∫ ζ, χ ζ ∂(β k) = 0 ∧ ∀ w ∈ Λ k, χ w = 0 := by
  …

/-- A simple zero: analytic order `1` gives a nonzero derivative. -/
private theorem deriv_ne_zero_of_analyticOrderAt_eq_one {g : ℂ → ℂ} {w : ℂ} (hg : AnalyticAt ℂ g w)
    (h : analyticOrderAt g w = 1) : deriv g w ≠ 0 := by
  …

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
          ∀ z, z ∉ atomSet Λ → Real.log ‖g z‖ = φ z - cellSum α β Λ z := by
  …

/-- The atoms of a balanced-cell system are `R`-dense when the cells are dense. -/
private theorem multiplier_of_balancedCells_dense {μ : Measure ℂ} {δ A M E D Kc : ℝ}
    {m : ℕ} {c : ℕ → ℂ} {α β : ℕ → Measure ℂ} {Λ : ℕ → Finset ℂ}
    (hC : IsBalancedCells μ δ A M E m c α β Λ)
    (hdense : ∀ z, ∃ k, dist z (c k) ≤ D * massRadius μ (c k)) (hne : ∀ k, (Λ k).Nonempty)
    (hKc : ∀ x y : ℂ, dist x y ≤ max D 0 * massRadius μ x → massRadius μ x ≤ Kc * massRadius μ y) :
    ∀ z, ∃ w ∈ atomSet Λ, dist z w ≤ (max D 0 + max A 0) * Kc * massRadius μ z := by
  …

/-- The nearest atom `ws` (inside a ball containing an atom) among a locally finite set. -/
private theorem exists_nearest_of_finite {Z : Set ℂ} {z : ℂ} {r : ℝ}
    (hfin : (closedBall z r ∩ Z).Finite) (hex : ∃ w ∈ Z, dist z w ≤ r) :
    ∃ ws ∈ Z, dist z ws ≤ r ∧ ∀ y ∈ Z, dist z ws ≤ dist z y := by
  …

/-- Lower bound for `log (|z - w| / ρ(z))` at the other atoms near `z`, from separation. -/
private theorem multiplier_of_balancedCells_low {{Cd : ℝ≥0}} {{μ : Measure ℂ}}
    (hμ : IsDoublingMeasure μ Cd) {{c₁ : ℝ}} (hc₁ : 0 < c₁) {{Z : Set ℂ}}
    (hsep : IsRhoSeparatedWith μ c₁ Z) {{z ws w : ℂ}} (hwZ : w ∈ Z) (hwsZ : ws ∈ Z) (hwne : w ≠ ws)
    (hmin : ∀ y ∈ Z, dist z ws ≤ dist z y) (hd0 : 0 < dist z ws) :
    -|Real.log (min (c₁ / 2) 1 / 2)| ≤ Real.log (‖z - w‖ / massRadius μ z) := by
  …

/-- Upper bound for a finite sum of which one term is singled out. -/
private theorem sum_le_of_erase {ι : Type*} [DecidableEq ι] {Tf : Finset ι} {ws : ι}
    (hws : ws ∈ Tf) (f : ι → ℝ) {N U : ℝ} (hcard : ((Tf.erase ws).card : ℝ) ≤ N)
    (hup : ∀ w ∈ Tf.erase ws, f w ≤ U) (hU : 0 ≤ U) : ∑ w ∈ Tf, f w ≤ f ws + N * U := by
  …

/-- Lower bound for a finite sum of which one term is singled out. -/
private theorem le_sum_of_erase {ι : Type*} [DecidableEq ι] {Tf : Finset ι} {ws : ι}
    (hws : ws ∈ Tf) (f : ι → ℝ) {N V : ℝ} (hcard : ((Tf.erase ws).card : ℝ) ≤ N)
    (hlow : ∀ w ∈ Tf.erase ws, -V ≤ f w) (hV : 0 ≤ V) : f ws - N * V ≤ ∑ w ∈ Tf, f w := by
  …

/-- Exponentiating two-sided logarithmic bounds. -/
private theorem exp_two_sided {y φ q X : ℝ} (hgpos : 0 < y) (hq : 0 < q)
    (hupper : Real.log y ≤ φ + Real.log q + X) (hlower : φ + Real.log q - X ≤ Real.log y) :
    (Real.exp X)⁻¹ * (Real.exp φ * q) ≤ y ∧ y ≤ Real.exp X * (Real.exp φ * q) := by
  …

/-- **The multiplier with its two-sided bound** (the last step of Theorems 17 and 41, pp. 881,
908): if moreover the centres are `D`-dense (every `z` is within `D ρ(c_k)` of some `c_k`), every
cell has at least one atom and the atoms are `c₁`-separated, then the multiplier `g` vanishes
exactly on the atoms, the atoms are `R`-dense, and
`C⁻¹ e^{φ(z)} d(z, atoms)/ρ(z) ≤ |g(z)| ≤ C e^{φ(z)} d(z, atoms)/ρ(z)` for all `z`.  The threshold
`m₀` depends only on `Cd` and the separation `δ` of the centres; `C, R` on
`Cd, δ, m, A, M, E, c₁, D`.
(Without the density hypothesis the bound fails: far from all cells `φ` may be harmonic.) -/
theorem multiplier_of_balancedCells (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (A M E c₁ D : ℝ), 0 < c₁ → ∃ C R : ℝ, 0 < C ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (φ : ℂ → ℝ) (ν : Measure ℂ),
      IsSubharmonicWeight univ φ ν → ∀ (c : ℕ → ℂ) (α β : ℕ → Measure ℂ) (Λ : ℕ → Finset ℂ),
      IsBalancedCells μ δ A M E m c α β Λ →
      (∀ z, ∃ k, dist z (c k) ≤ D * massRadius μ (c k)) → (∀ k, (Λ k).Nonempty) →
      IsRhoSeparatedWith μ c₁ (atomSet Λ) →
      (∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        ∫ ζ, χ ζ ∂ν = 2 * Real.pi * ∑' k, (∫ ζ, χ ζ ∂(α k) - ∫ ζ, χ ζ ∂(β k))) →
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ {w | g w = 0} = atomSet Λ ∧
        (∀ z, ∃ w ∈ atomSet Λ, dist z w ≤ R * massRadius μ z) ∧
        ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z (atomSet Λ) / massRadius μ z)) ≤ ‖g z‖ ∧
          ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z (atomSet Λ) / massRadius μ z)) := by
  …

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
          (fun k ↦ μ.restrict (R k).toSet) 0 Λ := by
  …

end MMO
```

### 6.2 `MarcoMassanedaOrtega/Discretization.lean`

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.CellPotentials
import OrtegaCerdaMultipliers.Quadrature
import MarcoMassanedaOrtega.Discretization.OneCell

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
  `Λ' k = Λ ∩ R_k`, any integer mass; NOTEBOOK, B17), the prescribed zero `z₀` of Theorem 17
  (`Γ = {z₀}`, `Λ' k₀ = {z₀}`), and the multipliers of M09 whose zeros avoid a separated set
  `Λ₀` (`Γ = Λ₀`; Theorem 18 uses `Λ₀ = {η}`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal
open MMO.Cells

noncomputable section

namespace MMO

/-- Norm bound for the base points of one cell: after removing the `e` extra points `E`
(of norm `≤ 1`), the prescribed power sums divided by `k` are bounded as in
`OC.exists_multiset_psum`. -/
private lemma unit_base_norm {m m' k e N : ℕ} {K' ρ₀ : ℝ} (hK'0 : 0 ≤ K') (hρ₀ : ρ₀ = 2 * K' + 1)
    (hm'1 : 1 ≤ m') (hk : m' ≤ k) (he : e < m') (hNk : m' * k + e = N) (q : ℕ → ℂ)
    (hq : ∀ t, 1 ≤ t → t < m → ‖q t‖ ≤ K' * N) (E : Finset ℂ) (hEcard : E.card = e)
    (hEnorm : ∀ x ∈ E, ‖x‖ ≤ 1) (j : ℕ) :
    ‖(if 1 ≤ j ∧ j < m then (q j - ∑ x ∈ E, x ^ j) / k else 0 : ℂ)‖ ≤ m' * ρ₀ ^ j := by
  …

/-- Turn the multiset of `OC.exists_multiset_psum` into a family indexed by `Fin m'`. -/
private lemma unit_fin_family {m m' : ℕ} (hmm' : m ≤ m') (p : ℕ → ℂ) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hpb : ∀ j, ‖p j‖ ≤ m' * ρ₀ ^ j) :
    ∃ w : Fin m' → ℂ, (∀ i, ‖w i‖ ≤ 2 * m' * ρ₀) ∧
      ∀ t, 1 ≤ t → t < m → ∑ i, w i ^ t = p t := by
  …

/-- The sum over a circle of `k` equally spaced points (a sub-lattice of the `k S`-th roots of
unity, shifted by `s`) of the `t`-th powers, `t < k`, is `k` times the `t`-th power of the
centre. -/
private lemma unit_circle_psum {k S s : ℕ} (hk0 : 0 < k) (hS : 0 < S) (w τ : ℂ) {t : ℕ}
    (ht : t < k) :
    ∑ l : Fin k, (w + τ * rootPt (k * S) (s + S * (l : ℕ))) ^ t = k * w ^ t := by
  …

/-- Points on different concentric circles (radii `2 + 3 D (i + 1)` around centres of norm
`≤ D`) are `D`-separated. -/
private lemma unit_circle_sep_of_ne {M k : ℕ} {D : ℝ} (hD : 0 < D) (w : Fin M → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ D) (Q : Fin M × Fin k → ℂ)
    (hQw : ∀ il, ‖Q il - w il.1‖ = 2 + 3 * D * ((il.1 : ℕ) + 1)) {il il' : Fin M × Fin k}
    (hi : il.1 ≠ il'.1) : D ≤ dist (Q il) (Q il') := by
  …

/-- Concentric circles around the points `w i`: for each `i` a set of `k` equally spaced points on
the circle of radius `2 + 3 D (i + 1)` around `w i`, rotated so as to avoid the finite set `F`;
the union of all circles is `c₀`-separated, far from the origin, and has the power sums
`k Σ w i ^ t` for `t < k`. -/
private lemma unit_circles {M k S₂ : ℕ} {D c₀ : ℝ} (hD2 : 2 ≤ D) (hk0 : 0 < k) (hS₂ : 0 < S₂)
    (hc₀0 : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hc₀ : c₀ ≤ 4 / ((k * S₂ : ℕ) : ℝ)) (w : Fin M → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ D) (F : Finset ℂ) (hF : F.card < S₂) :
    ∃ Zc : Finset ℂ, Zc.card = M * k ∧
      (∀ x ∈ Zc, 2 + 2 * D ≤ ‖x‖ ∧ ‖x‖ ≤ 2 + 3 * D * M + D) ∧
      (∀ t, 1 ≤ t → t < k → ∑ x ∈ Zc, x ^ t = k * ∑ i, w i ^ t) ∧
      (∀ x ∈ Zc, ∀ x' ∈ Zc, x ≠ x' → c₀ ≤ dist x x') ∧
      ∀ x ∈ Zc, ∀ f ∈ F, c₀ ≤ dist x f := by
  …

/-- Gluing the extra points `E` (inside the unit disc) with the far circles `Zc`. -/
private lemma unit_union {E Zc F : Finset ℂ} {B c₀ : ℝ} (hc₀ : c₀ ≤ 1)
    (hEn : ∀ x ∈ E, ‖x‖ ≤ 1) (hEsep : ∀ x ∈ E, ∀ x' ∈ E, x ≠ x' → c₀ ≤ dist x x')
    (hEF : ∀ x ∈ E, ∀ f ∈ F, c₀ ≤ dist x f) (hZn : ∀ x ∈ Zc, 2 ≤ ‖x‖ ∧ ‖x‖ ≤ B)
    (hB1 : 1 ≤ B) (hZsep : ∀ x ∈ Zc, ∀ x' ∈ Zc, x ≠ x' → c₀ ≤ dist x x')
    (hZF : ∀ x ∈ Zc, ∀ f ∈ F, c₀ ≤ dist x f) :
    Disjoint E Zc ∧ (∀ x ∈ E ∪ Zc, ‖x‖ ≤ B) ∧
      (∀ x ∈ E ∪ Zc, ∀ x' ∈ E ∪ Zc, x ≠ x' → c₀ ≤ dist x x') ∧
      ∀ x ∈ E ∪ Zc, ∀ f ∈ F, c₀ ≤ dist x f := by
  …

/-- The one-cell construction at the unit scale (`c = 0`, `r = 1`). -/
private theorem exists_separated_psum_unit (m : ℕ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ K : ℝ, ∃ B : ℝ, 1 ≤ B ∧ ∀ P N₁ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
      ∀ (N : ℕ) (q : ℕ → ℂ), N₀ ≤ N → N ≤ N₁ →
        (∀ t, 1 ≤ t → t < m → ‖q t‖ ≤ K * N) → ∀ F : Finset ℂ, F.card ≤ P →
        ∃ Z : Finset ℂ, Z.card = N ∧ (∀ w ∈ Z, ‖w‖ ≤ B) ∧
          (∀ t, 1 ≤ t → t < m → ∑ w ∈ Z, w ^ t = q t) ∧
          (∀ w ∈ Z, ∀ w' ∈ Z, w ≠ w' → c₀ ≤ dist w w') ∧
          ∀ w ∈ Z, ∀ f ∈ F, c₀ ≤ dist w f := by
  …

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
          ∀ w ∈ Z, ∀ f ∈ F, c₀ * r ≤ dist w f := by
  …

/-- Moment bound for the centred data of one cell of `lemma15`. -/
private lemma lemma15_qk_bound {α : Measure ℂ} [IsFiniteMeasure α] {c : ℂ} {r A' K' : ℝ}
    {Λ' : Finset ℂ} {N m t : ℕ} (hA'0 : 0 ≤ A') (hr : 0 < r)
    (hsupp' : α (closedBall c (A' * r))ᶜ = 0) (hreal : α.real univ = N + Λ'.card)
    (hΛA' : ∀ w ∈ Λ', dist w c ≤ A' * r) (hΛK : (Λ'.card : ℝ) ≤ K' * N) (ht : t < m) :
    ‖∫ ζ, (ζ - c) ^ t ∂α - ∑ w ∈ Λ', (w - c) ^ t‖ ≤ (1 + 2 * K') * max 1 A' ^ m * N * r ^ t := by
  …

/-- Fallback of the one-cell oracle when the forbidden set is too large: any `N` points in the
disc. -/
private lemma lemma15_fallback {c : ℂ} {r B : ℝ} {N : ℕ} (hr : 0 < r) (hB1 : 1 ≤ B) (hN : 0 < N) :
    ∃ Zk : Finset ℂ, Zk.card = N ∧ ∀ w ∈ Zk, dist w c ≤ B * r := by
  …

/-- Recursive construction: if `G k Z` only depends on `Z j` for `j < k`, there is a fixed point
`Z k = G k Z`. -/
private lemma lemma15_recursion (G : ℕ → (ℕ → Finset ℂ) → Finset ℂ)
    (hG : ∀ k Z Z', (∀ j < k, Z j = Z' j) → G k Z = G k Z') :
    ∃ Z : ℕ → Finset ℂ, ∀ k, Z k = G k Z := by
  …

/-- The number of earlier cells whose points come within `(B + 1) ρ` of the centre `c k`. -/
private lemma lemma15_centre_count {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    {δ B Kc Cc sc : ℝ} (hKc1 : 1 ≤ Kc) (hB1 : 1 ≤ B)
    (hKc : ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ c ζ : ℂ,
      dist c ζ ≤ B * massRadius μ c → massRadius μ c ≤ Kc * massRadius μ ζ)
    (hcount : ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ Λ : Set ℂ,
      IsRhoSeparatedWith μ δ Λ → ∀ (z : ℂ) (r : ℝ), 1 ≤ r → ∀ S : Finset ℂ,
        (S : Set ℂ) ⊆ Λ ∩ closedBall z (r * massRadius μ z) → (S.card : ℝ) ≤ Cc * r ^ sc)
    {c : ℕ → ℂ} (hinj : Function.Injective c)
    (hsep : ∀ k l, k ≠ l → δ * max (massRadius μ (c k)) (massRadius μ (c l)) ≤ dist (c k) (c l))
    {Z : ℕ → Finset ℂ} (hZB : ∀ k, ∀ w ∈ Z k, dist w (c k) ≤ B * massRadius μ (c k)) (k : ℕ) :
    (((Finset.range k).filter fun j ↦
      ∃ w ∈ Z j, dist w (c k) ≤ (B + 1) * massRadius μ (c k)).card : ℝ) ≤
        Cc * (B * (Kc * (B + 2)) + B + 1) ^ sc := by
  …

/-- The greedy construction of `lemma15`: the cells are processed one after the other, each time
avoiding `Γ` and the points already placed near the cell. -/
private lemma lemma15_construct {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    {δ B c₀' Kc Cc sc : ℝ} {N₁ m Q PΓ : ℕ} (hδ : 0 < δ) (hB1 : 1 ≤ B) (hKc1 : 1 ≤ Kc)
    (hKc : ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ c ζ : ℂ,
      dist c ζ ≤ B * massRadius μ c → massRadius μ c ≤ Kc * massRadius μ ζ)
    (hcount : ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ Λ : Set ℂ,
      IsRhoSeparatedWith μ δ Λ → ∀ (z : ℂ) (r : ℝ), 1 ≤ r → ∀ S : Finset ℂ,
        (S : Set ℂ) ⊆ Λ ∩ closedBall z (r * massRadius μ z) → (S.card : ℝ) ≤ Cc * r ^ sc)
    (hQ : Cc * (B * (Kc * (B + 2)) + B + 1) ^ sc ≤ Q) (hPΓ : Cc * (B + 1) ^ sc ≤ PΓ)
    {c : ℕ → ℂ} {Γ : Set ℂ} {N : ℕ → ℕ} {q : ℕ → ℕ → ℂ}
    (hsep : ∀ k l, k ≠ l → δ * max (massRadius μ (c k)) (massRadius μ (c l)) ≤ dist (c k) (c l))
    (hΓ : IsRhoSeparatedWith μ δ Γ) (hN : ∀ k, N k ≤ N₁)
    (hex : ∀ (k : ℕ) (F : Finset ℂ), ∃ Zk : Finset ℂ, Zk.card = N k ∧
      (∀ w ∈ Zk, dist w (c k) ≤ B * massRadius μ (c k)) ∧ (F.card ≤ Q * N₁ + PΓ →
        (∀ t, 1 ≤ t → t < m → ∑ w ∈ Zk, (w - c k) ^ t = q k t) ∧
        (∀ w ∈ Zk, ∀ w' ∈ Zk, w ≠ w' → c₀' * massRadius μ (c k) ≤ dist w w') ∧
        ∀ w ∈ Zk, ∀ f ∈ F, c₀' * massRadius μ (c k) ≤ dist w f)) :
    ∃ Z : ℕ → Finset ℂ, (∀ k, (Z k).card = N k) ∧
      (∀ k, ∀ w ∈ Z k, dist w (c k) ≤ B * massRadius μ (c k)) ∧
      (∀ k t, 1 ≤ t → t < m → ∑ w ∈ Z k, (w - c k) ^ t = q k t) ∧
      (∀ k, ∀ w ∈ Z k, ∀ w' ∈ Z k, w ≠ w' → c₀' * massRadius μ (c k) ≤ dist w w') ∧
      ∀ k, ∀ w ∈ Z k, ∀ w', dist w' (c k) ≤ (B + 1) * massRadius μ (c k) →
        (w' ∈ Γ ∨ ∃ j < k, w' ∈ Z j) → c₀' * massRadius μ (c k) ≤ dist w w' := by
  …

/-- Comparison of the scales: a point `w` of a cell, at distance `≥ c₀' ρ(x)` from `w'`, satisfies
the `c₀`-separation in the metric `ρ`. -/
private lemma lemma15_conv {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    {B c₀' c₀ : ℝ} (hB1 : 1 ≤ B) (hc₀'0 : 0 < c₀') (hc : c₀ ≤ c₀' / (1 + B + c₀'))
    {x w w' : ℂ} (h3 : dist w x ≤ B * massRadius μ x) (hd : c₀' * massRadius μ x ≤ dist w w') :
    c₀ * max (massRadius μ w) (massRadius μ w') ≤ dist w w' := by
  …

/-- The cells `Z k` are pairwise disjoint, disjoint from `Γ`, and `Γ ∪ ⋃ Z k` is `c₀`-separated. -/
private lemma lemma15_assemble {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    {δ B c₀' c₀ : ℝ} (hB1 : 1 ≤ B) (hc₀'0 : 0 < c₀') (hc₀'1 : c₀' ≤ 1) (hcδ : c₀ ≤ δ)
    (hc : c₀ ≤ c₀' / (1 + B + c₀')) {c : ℕ → ℂ} {Γ : Set ℂ} {Z : ℕ → Finset ℂ}
    (hΓ : IsRhoSeparatedWith μ δ Γ)
    (hZB : ∀ k, ∀ w ∈ Z k, dist w (c k) ≤ B * massRadius μ (c k))
    (hsepZ : ∀ k, ∀ w ∈ Z k, ∀ w' ∈ Z k, w ≠ w' → c₀' * massRadius μ (c k) ≤ dist w w')
    (havoid : ∀ k, ∀ w ∈ Z k, ∀ w', dist w' (c k) ≤ (B + 1) * massRadius μ (c k) →
      (w' ∈ Γ ∨ ∃ j < k, w' ∈ Z j) → c₀' * massRadius μ (c k) ≤ dist w w') :
    Pairwise (Function.onFun Disjoint Z) ∧ (∀ k, Disjoint (Z k : Set ℂ) Γ) ∧
      IsRhoSeparatedWith μ c₀ (Γ ∪ ⋃ k, (Z k : Set ℂ)) := by
  …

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
          IsRhoSeparatedWith μ c₀ (Γ ∪ ⋃ k, (Z k : Set ℂ)) := by
  …

end MMO
```

---

## 7. Implementation notes

- **Files.** `CellPotentials.lean` (statements) with helpers `CellPotentials/Kernel.lean` (Taylor remainder, moment
  cancellation), `CellPotentials/Tame.lean` (§3.1), `CellPotentials/Geometry.lean` (G1–G4),
  `CellPotentials/Fields.lean` (§3.4–3.7), `CellPotentials/Multiplier.lean` (§3.8, §3.10); `Discretization/OneCell.lean` (§4.1).
- **Helpers from the companion project (optional; not interface dependencies).** The proofs of §3–4 are self-contained
  and use only the statements listed in the header. The non-vendored part `OrtegaCerdaMultipliers/Multiplier/` of
  `../MR1949832` (commit `0b811f4`, namespace `OC`) contains plane lemmas that can be copied into the helper files above
  under README rule (b) (provenance line, namespace `OC → MMO`). They become implementation helpers of this module, not
  frozen statements, and no other module refers to them:
  - `Multiplier/Defs.lean`: `kerPlane` (`kerPlane z ζ = log‖z − ζ‖`), `taylorPlane` (the `T` of §3.2; OC's `cellPot`,
    `nodeCount` there have different conventions: OC's cell potential is `Σ_{Λ_i} − ∫_{R_i} dν`, the opposite sign);
  - `Multiplier/Kernel.lean`: `abs_log_sub_log_add_taylor_le`, `abs_kerPlane_sub_taylorPlane_le` (the bound
    `|kerPlane z ζ − taylorPlane m z c ζ| ≤ 2(|ζ−c|/|z−c|)^m` of §3.2, an alternative to `Complex.norm_log_sub_logTaylor_le`),
    `exists_poly_taylorPlane` (§3.2), `cellPot_eq_sub_poly` (§3.2; stated for OC's cells `Σδ − ν|R` with multisets, to be
    adapted to `α − β − Σδ` with finsets);
  - `Multiplier/Potential.lean`: `kerPlaneTrunc`, `abs_kerPlane_sub_trunc_le` and the structure of
    `continuous_setIntegral_kerPlane` (§3.1; OC's version assumes `MeasClassPlane`, here the error term is bounded with
    `lemma5a`), `integrableOn_nodes_kerPlane`, `continuousAt_nodes_kerPlane`, `integral_nodes_kerPlane_mul_laplacian`
    (atoms, §3.6–3.7; stated for multisets), `tsum_eq_sum_add_tsum_ite` (§3.5), `finsum_nodeCount_mul` (§3.8; for
    OC's `nodeCount`, here `n = (atomSet Λ).indicator 1` with disjoint `Λ_k`).
  OC's `multPot_props_plane` (`Multiplier/Potential.lean`) has the overall structure of §3.4–3.8 (summability,
  continuity, `L¹_loc`, Laplacian, `IsWeakLogModulus`) but works with *local* doubling and bounded `ρ`
  (`MeasClassPlane`), positive cells `ν|R_i` and node multisets, and a moment order fixed to `3`; to be redone here:
  the near/far geometry (OC `Multiplier/Cells.lean`; here G1–G4 with `massRadius_comparison`/`countRho_le`), the
  far-field sums (OC `Multiplier/NearField.lean`; here one application of `lemma6` with `m ≥ m₀`); OC's
  `Multiplier/CellBounds.lean` is not needed.
- **Junk values.** `cellPot k z` at an atom uses `log 0 = 0`; never needed. `∫ log‖z − ζ‖ ∂α` is a genuine integral for
  tame `α` (§3.0). `IsLogTame.logEnergy_le` uses `massRadius μ z / ‖z − ζ‖`, which is `0` at `ζ = z`; this is why the
  no-atom lemma (§3.0) is proved through nearby points.
- **Summability in `ℝ` from `lemma6` in `ℝ≥0∞`.** `ENNReal.ofReal` of a nonnegative real series with finite `tsum` is
  summable: `ENNReal.tsum_coe_ne_top_iff_summable` after `ENNReal.ofReal_eq_coe_nnreal`.
- **`lemma15` recursion.** Define `Z : ℕ → Finset ℂ` with `Nat.strongRec` and `Classical.choose` of
  `exists_separated_psum`; prove the properties of `Z k` from `Classical.choose_spec` by strong induction. `F_k` as a
  `Finset`: `(hΓfin : (Γ ∩ closedBall _ _).Finite).toFinset ∪ (Finset.range k).biUnion (fun j ↦ (Z j).filter …)`.
- **Trigonometry** (§4.1): `‖exp(ia) − exp(ib)‖ = 2|sin((a−b)/2)|` (`Complex.norm_exp_I_mul_ofReal_sub_one`) and `Real.mul_le_sin`. Alternatively avoid trigonometry by choosing the candidates on the circles as
  a maximal separated subset (as in M04 §3.3), at the price of an unknown (but bounded) number of candidates: then the
  roots-of-unity structure is lost for the extra points only, which is harmless; the circle points must stay
  `k`-th roots of unity for the averaging identity.

### 7.1 As implemented (branch `impl/im-cells`; all 14 frozen statements proved, no statement changed)

`#print axioms` of the 14 frozen theorems: only `propext`, `Classical.choice`, `Quot.sound` (checked on the tree
merged with `main`, where M02–M05 are proved). No unused hypotheses in the frozen statements.

**Files and names.** The frozen definitions (`IsLogTame`, `IsBalancedCells`, `cellPot`, `cellSum`, `atomSet`) cannot
move, so every auxiliary lemma that mentions them is a `private` lemma inside `CellPotentials.lean` (the planned
`CellPotentials/Fields.lean`, `CellPotentials/Multiplier.lean` do not exist). Name-free helpers are in new files, all in
the namespace `MMO.Cells` (opened by `CellPotentials.lean` and `Discretization.lean`, so no public name can collide
with other modules):
- `CellPotentials/Geometry.lean`: `exists_far_threshold` (G1, any `T`), `exists_massRadius_le_of_dist_le` (G4,
  reverse comparison `|c−ζ| ≤ Tρ(c) ⇒ ρ(c) ≤ Kρ(ζ)`), `exists_card_le_of_separated` (finset form of `countRho_le`),
  `finite_inter_closedBall_of_separated`, `injective_of_separated`, `isRhoSeparatedWith_range`, `finite_setOf_dist_le`,
  `exists_series_bound` (Lemma 6 for the centres, `m₀ := ⌈m₀'⌉₊ + 1`, nat powers).
- `CellPotentials/Kernel.lean`: `taylorPlane`, `abs_log_sub_log_add_taylor_le`, `abs_log_norm_sub_sub_taylorPlane_le`,
  `exists_poly_taylorPlane`, `tsum_eq_sum_add_tsum_ite` (copied from `../MR1949832`, commit `0b811f4`, with provenance
  lines); `integrable_poly_eval`, `integral_poly_eq_of_moments` (moment cancellation for `α − β − Σδ`).
- `CellPotentials/Tame.lean`: `measure_singleton_eq_zero_of_logEnergy_le` (no atoms, proved finitely with the point
  `z' = a + ε`, `ε = ρ(a)/(2e^T)`), `integrable_log_div_of_logEnergy_le` (integrability and
  `∫|log(|z−ζ|/ρ)| ≤ γ(ℂ) log⁺B + E₊`), `integral_log_norm_sub_eq` (subtracting `γ(ℂ) log ρ`; needs `γ{z} = 0`, junk
  value `log 0 = 0`), `exists_lintegral_log_le_of_le_smul`, `logEnergy_le_of_le_smul`, `abs_logPot_sub_trunc_le`,
  `continuous_logPot_trunc`, `continuous_logPot_of_le_smul` (§3.1).
- `Discretization/OneCell.lean`: `rootPt n j = e^{2πij/n}`, `four_div_le_norm_rootPt_sub` (chord `≥ 4/n`, via
  `Complex.norm_exp_I_mul_ofReal_sub_one` and `Real.mul_le_sin`), `rootPt_add_mul`, `exists_good_rotation` (pigeonhole),
  `exists_extra_points`.

**Deviations from §3.**
- (G2) is replaced by the Lipschitz bound `ρ(c_k) ≤ ρ(z) + |z − c_k|`, so near cells sit in `D̄(z, Bρ(z))` with
  `B = L' + A₊(1 + L')` (no comparison constants).
- §3.5: the near field uses the constant of `balancedCells_farField` as a black box; `L' := max(L₀, L₁, 2L, 1)` with `L₁`
  from (G1) at `T = 2A₊`.
- §3.6–3.7 are organised around one private lemma `exists_local_bound`: for every disc `D̄(z₀, R)` there are a finite
  `F` and a summable `b` with `|cellPot_k| ≤ b_k` on the disc and `|z − c_k| > A₊ρ(c_k)` for `k ∉ F` (threshold (G1) at
  `T = 2max(2A₊,1)`, `F := {k : |z₀ − c_k| ≤ max(L₀ρ(z₀), 2R)}`); then `local_decomposition` (`U = Σ_F + tail`, tail
  continuous by `continuousOn_tsum`). Continuity: `ContinuousAt` of the finite head at `z₀ ∉ atoms`. Local
  integrability: on `D̄(z₀, 1)`. Laplacian: `∫ tail·Δχ = 0` by `integral_tsum_of_summable_integral_norm`, each far term
  being `2π·0` (`χ` vanishes on far cells); the integrability of `tail·Δχ` comes from `U·Δχ − head·Δχ`.
- §3.8: `n := if z ∈ atomSet Λ then 1 else 0`; `deriv g w ≠ 0` from `analyticOrderAt g w = 1`
  (`AnalyticAt.analyticOrderAt_eq_natCast`).
- §3.10 as in the blueprint; `K_c` (G4 at `T = max D 0`) replaces `A₁(1+D₊)^{η₁}`.

**Deviations from §4.**
- §4.1 is proved at the unit scale (`c = 0`, `r = 1`) and transported by `w ↦ c + rw`. The `e` extra points are taken on
  the radial segment `[1/2, 1)` (candidates `(S₁ + s)/(2S₁)`, `s < S₁ = P + m'`) instead of the unit circle: no
  trigonometry there. Constants: `ρ₀ = 2K₊ + 1`, `D = 2m'ρ₀`, `τ_i = 2 + 3D(i+1)`, `B = 2 + 3Dm' + D`,
  `c₀ = min(1/(4S₁), 4/((N₁+1)S₂))`, `S₂ = P + 1`. The `m'` base points are an enumeration of the multiset of
  `OC.exists_multiset_psum` (`Multiset.toList`).
- §4.2: the one-cell lemma is wrapped in a *total* oracle (when the forbidden set has more than `P` points it returns
  `N_k` arbitrary distinct points within `ρ(c_k)` of `c_k`), so that `#Z_j = N_j` and `Z_j ⊆ D̄(c_j, Bρ(c_j))` hold for
  every `j` and `#F_k ≤ P` is proved for every `k` without strong induction. The recursion is an ordinary `Nat.rec`
  accumulator `acc (k+1) = Function.update (acc k) k (Z_k)`, with `acc n j = Z_j` for `j < n`. Constants:
  `L₂ = B·K_c(B+2) + B + 1` (`K_c` from (G4) at `T = B`), `Q = ⌈C_c L₂^{s_c}⌉₊`, `P_Γ = ⌈C_c (B+1)^{s_c}⌉₊`,
  `P = QN₁ + P_Γ`, final `c₀ = min(δ, c₀'/(1 + B + c₀'))`. The non-centred moments come from
  `OC.integral_eval_eq_of_moments` applied to the multiset `Λ'_k + Z_k`.

**NOTEBOOK.** No new item about the paper (the items of §9 stand). Blueprint-level simplifications only (S): G2 by the
Lipschitz bound; extra points of Lemma 15 on a segment; total oracle instead of strong induction in Lemma 15.

## 8. Interface

**Needed from other modules.** Exactly the resolved list in the header: M00, M02, M03 (core API), M05
(`IsQuasiSquarePartition` and `.separated`, for `isBalancedCells_of_partition`) and the vendored OC files
(`Quadrature.lean`, `Potential/Fundamental.lean`, `LogModulus.lean`, `LogModulusWeak.lean`).

**Provided** (§6): `IsLogTame`, `isLogTame_zero`, `isLogTame_of_le_smul`, `IsBalancedCells`,
`cellPot`, `cellSum`, `atomSet`, `abs_cellPot_le_of_far`, `balancedCells_farField`, `balancedCells_nearField`,
`balancedCells_atomSet_finite`, `balancedCells_continuousOn`, `balancedCells_locallyIntegrable`, `balancedCells_laplacian`,
`exists_multiplier_of_balancedCells`, `multiplier_of_balancedCells`, `isBalancedCells_of_partition`,
`exists_separated_psum`, `lemma15`.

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
