# M10 — Theorem C: weighted `L^p` estimates for `∂̄`

**Lean file:** `MarcoMassanedaOrtega/TheoremC.lean` (namespace `MMO`).

**Paper:** Theorem C (p. 867, stated in the introduction; proof pp. 884–885, §3.2).

**Statements:**

| Lean | Content |
|---|---|
| `exists_rhoBall_cover` | countable cover of `ℂ` by discs `D^r(c_n)` |
| `exists_dbar_kernel` | the kernel `H(z,ζ) = m_λ(z)/m_λ(ζ)` built from the peak functions |
| `rhoKernel` (def), `measurable_rhoKernel`, `lintegral_rhoKernel_le` | the Schur kernel and its row and column bounds |
| `dbar_kernel_operator` | kernel ⇒ weak solution plus the `L^p` bounds for every `p ∈ [1,∞]` |
| `theoremC`, `theoremC_uniform` | **main statements** (exact copies of `comparator/statements.lean`) |

**Depends on.**
- M00: `IsDoublingWeight`, `IsDoublingWith`, `massRadius`, `IsWeakDbarSol`, `rhoBall`, `sigmaMeasure`.
- M02: `IsDoublingWeight.isDoublingMeasure`, `IsDoublingMeasure.massRadius_pos`, `.lipschitzWith_massRadius`,
  `.continuous_massRadius`.
- M03: `lemma5b_sigma` (second conjunct: decay measured from the variable `ζ`).
- M09: `theorem18_strong` (with `ε = 1`: decay `(1 + |z−λ|/ρ(λ))^{−M}` and the lower bound on `D^{r}(λ)`).
- Vendored OC (`ModelKernels.lean`, `Foundations/Polar.lean`; signatures quoted in §7):
  - `OC.isWeakDbarSol_kernel`: weak `∂̄` for holomorphic perturbations of the Cauchy kernel, built on `OC.pompeiu`;
  - `OC.schur_test_le_max`;
  - `OC.lintegral_lt_top_of_eLpNorm_volume`;
  - `OC.lintegral_inv_norm_sub_le`.
- Mathlib:
  - covers and partitions: `isOpen_biUnion_countable`, `Set.Countable.exists_eq_range`, `Measurable.find`;
  - measurability: `Measurable.div`, `measurable_fst`, `measurable_snd`;
  - integrals: `enorm_integral_le_lintegral_enorm`, `lintegral_withDensity_eq_lintegral_mul`, `Measure.restrict_univ`;
  - `L^p` seminorms: `eLpNorm_mono_enorm`, `eLpNorm_const_mul`.

**Used by.**
- M13: Proposition 28 (solving `∂̄u_n = f_n ∂̄χ_n` with estimates in `F^p_{φ_n}` for translated weights:
  `theoremC_uniform`); Theorem 36 and Lemma 33 through Proposition 28.
- `dbar_kernel_operator` and `exists_dbar_kernel` are exported for any later user that needs the explicit operator
  (linearity, or the kernel bound).

---

## 1. The paper

**Theorem C** (p. 867 and p. 884). "Let `φ` be a subharmonic function such that `Δφ` is a doubling measure. There is a
solution `u` to the equation `∂̄u = f` such that `‖u e^{−φ}‖_{L^p(ℂ)} ≲ ‖f e^{−φ}ρ‖_{L^p(ℂ)}` for any `1 ≤ p ≤ ∞`."

**Proof (pp. 884–885).**
- Take `ε = 1` and the peak functions of Theorem 18. "By Lemma 19(b), there exists `r > 0` such that
  `|P_η(z)| ≳ e^{φ(z)−φ(η)}` on `D^r(η)`."
- Take `Λ` with `{D^r(λ)}` covering `ℂ` and the discs `D^{r/5}(λ)` pairwise disjoint, and a partition of unity
  `χ_λ ∈ C_0^∞` subordinate to `{D^r(λ)}`. Set `f_λ = fχ_λ` and `m_λ(z) = P_λ(z)e^{−φ(λ)}`, so that
  `|m_λ| ≲ e^{φ}/(d_φ^M + 1)`.
- Define `u_λ(z) = m_λ(z) (1/π) ∫_{D^r(λ)} (f_λ(ζ)/m_λ(ζ))/(ζ − z) dm(ζ)` and `u = Σ u_λ`.
- "As we have used a linear operator … we only need to check that `‖ue^{−φ}‖_{L^∞} ≲ ‖fe^{−φ}ρ‖_{L^∞}` and
  `‖ue^{−φ}‖_{L^1} ≲ ‖fe^{−φ}ρ‖_{L^1}`. The estimates for `1 < p < ∞` follow then by Marcinkiewicz interpolation."
- Local case `z ∈ D^r(λ)`: `|u_λ e^{−φ}(z)| ≲ ∫_{D^r(z)} |f|e^{−φ}ρ/(ρ(z)|ζ−z|) ≲ ∫_{D^K(λ)} …`.
- Far case `z ∉ D^r(λ)`: `|u_λ e^{−φ}(z)| ≲ d_φ^{−M}(z,λ)∫_{D^r(λ)} |f|e^{−φ}/|ζ−z| ≲ d_φ^{−M}ρ^{−2}(λ)∫ |f|e^{−φ}ρ`.
- Then Lemma 6 gives the `L^∞` bound, and Fubini gives the `L¹` bound.

### Issues found

- **[NOTEBOOK] p. 884 (T, B6).** `m_λ(z) = P_λ(z)e^{−φ(λ)}` should be `P_λ(z)e^{+φ(λ)}`. Both stated properties need it:
  `|m_λ| ≲ e^{φ}/(1 + d^M)` and `|m_λ| ≳ e^{φ}` on `D^r(λ)`. (Our kernel `m_λ(z)/m_λ(ζ)` does not depend on the
  normalisation.)
- **[NOTEBOOK] p. 885, sign of the Cauchy kernel (T, new).**
  - `u_λ(z) = m_λ(z)(1/π)∫ (f_λ/m_λ)(ζ)/(ζ − z) dm(ζ)` gives `∂̄u_λ = −f_λ`: the fundamental solution of `∂̄` is
    `1/(πz)`, i.e. `∂̄_z (1/(π(z − ζ))) = δ_ζ`.
  - The kernel must be `1/(z − ζ)`. Compare `OC.cauchyTransform f w = (1/π)∫ f(z)/(w − z)` and `OC.pompeiu`.
- **[NOTEBOOK] p. 884 (G).** The lower bound `|P_η| ≳ e^{φ−φ(η)}` on `D^r(η)` is derived from Lemma 19(b).
  - That lemma requires a regularised `φ` (it uses `Δφ ≃ ρ^{−2}`), and it lacks the factor `1/ρ(z)` (B4).
  - Theorem C is stated for every doubling weight. One could first regularise (Theorem 14 changes `φ` by a bounded
    amount, which changes the estimate by a constant), but the paper does not say so.
  - We take the lower bound from `theorem18_strong`, i.e. from the multiplier.
- **[NOTEBOOK] p. 885 (G, B19).** The case split `z ∈ D^r(λ)` / `z ∉ D^r(λ)` fails as written.
  - In the far case `|ζ − z| ≳ ρ(λ)` is used for `ζ ∈ D^r(λ)`. It is false for `z` just outside `D^r(λ)`.
  - The local case must be `z ∈ D^{2r}(λ)`, with `f_λ` supported in `D^r(λ)`.
  - In the local case the first integral should be over `D^r(λ) = supp f_λ`, not over `D^r(z)`.
- **[NOTEBOOK] p. 885 (G, minor).** The `L^∞` bound sums `|u_λ(z)|` over `λ`. In the local case this needs a bound on
  `#{λ : z ∈ D^{2r}(λ)}`, which follows from the disjointness of the `D^{r/5}(λ)` and doubling. The paper leaves it
  implicit.
- **[NOTEBOOK] p. 885 (S).**
  - Marcinkiewicz interpolation can be replaced by the Schur test. The operator `f ↦ ue^{−φ}` is dominated by a positive
    integral operator `F ↦ ∫ k(z,ζ)F(ζ) dm(ζ)`, with `F = |f|e^{−φ}ρ` and
    `k(z,ζ) = (1 + |z−ζ|/ρ(ζ))^{−M}/(|z−ζ|ρ(ζ))`, whose row and column integrals are bounded. Schur gives all
    `p ∈ [1,∞]` at once.
  - Marcinkiewicz would also need the operator to be defined on `L¹ + L^∞`, and gives only weak-type information without
    additional care.
  - The smooth partition of unity is unnecessary: a measurable partition subordinate to the cover suffices, because `f`
    is only `L^p` anyway.
- **[NOTEBOOK] implicit hypotheses (D).** The statement implicitly requires `‖fe^{−φ}ρ‖_{L^p} < ∞` for some `p`
  (admissibility). The solution is the same for all `p`, because the operator is. The comparator statement makes both
  explicit.

---

## 2. Design decisions

1. **One kernel instead of `Σ_λ u_λ`.**
   - Fix a countable cover `ℂ = ⋃_n D^{r₂}(c_n)` and let `n(ζ) := min{n : ζ ∈ D^{r₂}(c_n)}`
     (`Nat.find`, measurable by `Measurable.find`).
   - Define `H(z,ζ) := P_{n(ζ)}(z)/P_{n(ζ)}(ζ)`, with `P_n` the peak function at `c_n`, and
     `u(z) := ∫ H(z,ζ) f(ζ)/(π(z − ζ)) dm(ζ)`.
   - This is the paper's `Σ_λ u_λ` for the partition `χ_λ := 1_{E_λ}`, `E_λ := {ζ : n(ζ) = λ}`, with the sign corrected.
   - No overlap counting and no convergence of `Σ u_λ` are needed. For each `ζ` only one `λ` contributes, and the integral
     converges absolutely for a.e. `z`.
2. **Schur test.**
   - `|u(z)|e^{−φ(z)} ≤ (A/π)∫ k(z,ζ) F(ζ) dm(ζ)` pointwise, with `F := |f|e^{−φ}ρ`.
   - `OC.schur_test_le_max` on `(ℂ, volume)` gives `‖ue^{−φ}‖_p ≤ (A/π)B ‖F‖_p` for all `p ∈ [1,∞]`.
3. **The weak equation** comes from `OC.isWeakDbarSol_kernel`:
   - `H(·, ζ)` is entire and `H(ζ,ζ) = 1`;
   - `f ∈ L¹_loc`;
   - `∫_K∫|k||f| < ∞` on compacts.
4. **Uniform constants.**
   - The constant of `theoremC_uniform` depends only on `Cd`, through `theorem18_strong Cd 1 M` and the Schur bound
     `B(Cd, M)`.
   - `theoremC` follows by choosing `Cd` from `hφ.doubling`.
5. **Exported intermediate statements** (`exists_dbar_kernel`, `dbar_kernel_operator`) mirror OC's
   `exists_plane_solution_kernel` and `OC.plane_kernel_operator`. They make the operator, and hence its linearity,
   available to M13.

### What changes with respect to OC's Theorem 1 (bounded `ρ`; `../MR1949832/blueprint/M12_Theorem1.md`)

| | OC Theorem 1 (`Δφ(D(z,r)) ≥ 1`, i.e. `ρ ≤ r`) | Theorem C here (`ρ` unbounded) |
|---|---|---|
| Norm of the datum | `‖fe^{−φ}‖_p` | `‖fe^{−φ}ρ‖_p` |
| Holomorphic factor | `h_i(z)/h_i(ζ) · e^{2c(ζ̄z − |ζ|²)}`: finitely many multipliers `h_i` for the auxiliary weight `φ − c|z|²`, plus the Bargmann factor | `P_λ(z)/P_λ(ζ)`: peak functions of Theorem 18 (one per disc of a countable cover) |
| Kernel decay | `e^{φ(z)−φ(ζ)} e^{−c|z−ζ|²}/|z−ζ|` (Gaussian, scale 1) | `e^{φ(z)−φ(ζ)} (1 + |z−ζ|/ρ(ζ))^{−M}/|z−ζ|` (polynomial, at scale `ρ`) |
| Schur bounds | explicit Gaussian integrals (`OC.lintegral_planeModel_left/right`) | Lemma 5(b) for `σ` (rows) and a dyadic sum (columns), §4.4 |
| Partition | `OC.exists_measurable_partition` with closed "good sets" | `Nat.find` index over a countable cover |
| Reused verbatim | — | `OC.isWeakDbarSol_kernel`, `OC.schur_test_le_max`, `OC.lintegral_lt_top_of_eLpNorm_volume`, and the admissibility argument of `OC.plane_kernel_operator` |

The Gaussian factor cannot work here: there is no global auxiliary weight `φ − c|z|²` with doubling Laplacian when `ρ`
is unbounded, because `Δφ` may be much smaller than `c` somewhere. The decay must be measured at the local scale `ρ`.
The weight `ρ` on `f` is exactly what makes the row integrals converge. In the near region `|z−ζ| ≲ ρ`,
`∫ dm(ζ)/(|z−ζ|ρ(ζ)) ≃ 1`; without the factor `ρ(ζ)` this would be `≃ ρ(z)`, which is unbounded.

---

## 3. Notation and constants

- `ρ = massRadius μ`, `σ = sigmaMeasure μ`, `F := ‖f‖e^{−φ}ρ`.
- `M₀ := max(2, ⌈m₀^σ⌉₊)`, with `m₀^σ` from `lemma5b_sigma Cd`. `C_σ(M)` is the bound of the second conjunct of
  `lemma5b_sigma` at `m = M`: `∫ (1 + |ζ − z|/ρ(ζ))^{−M} dσ(ζ) ≤ C_σ(M)`.
- `B(Cd, M) := 4π + 3C_σ(M) + 12π`.

---

## 4. Detailed proofs

### 4.1 `exists_rhoBall_cover`

- For `r > 0`, each `D^r(z)` is open and contains `z`, since `rρ(z) > 0` by `massRadius_pos`.
- `isOpen_biUnion_countable univ (fun z ↦ rhoBall μ z r)` gives a countable `T ⊆ ℂ` with
  `⋃_{z∈T} D^r(z) = ⋃_z D^r(z) = ℂ`.
- `T` is nonempty, as `ℂ ≠ ∅`. `Set.Countable.exists_eq_range` gives `c : ℕ → ℂ` with `range c = T`.

### 4.2 `exists_dbar_kernel` (fix `M ∈ ℕ`)

**Constants.**
- `theorem18_strong Cd 1 one_pos M` gives `C_P, c_P, r_P`.
- `r₂ := min(r_P, 1)/2`, so `r₂ ≤ 1/2` and `D^{r₂}(λ) ⊆ D^{r_P}(λ)`.
- `A := 2^M C_P/c_P`.

**Construction.**
- Given `(φ, μ)`, let `c` be the cover of §4.1 with `r = r₂`, and `P_n` the peak function at `η = c_n`.
- `n(ζ) := Nat.find (∃ n, ζ ∈ D^{r₂}(c_n))` and `H(z,ζ) := P_{n(ζ)}(z)/P_{n(ζ)}(ζ)`.

**Properties.**
- **Measurability.** `Measurable.find` with `f n q := P_n q.1 / P_n q.2` on `ℂ × ℂ` and `p n q := q.2 ∈ D^{r₂}(c_n)`:
  - each `f n` is measurable (`P_n` continuous, `Measurable.div`);
  - each `{q | p n q}` is measurable (preimage of an open set under `snd`).
- **Holomorphy.** `z ↦ H(z,ζ) = P_{n(ζ)}(z)/const` is entire.
- **`H(ζ,ζ) = 1`.** `ζ ∈ D^{r₂}(λ) ⊆ D^{r_P}(λ)` with `λ := c_{n(ζ)}` (`Nat.find_spec`). The lower bound gives
  `|P_λ(ζ)| ≥ c_P e^{φ(ζ)−φ(λ)} > 0`, so the quotient is `1`.
- **Bound.** For every `z, ζ`, with `λ := c_{n(ζ)}`:
  - `|H(z,ζ)| ≤ C_P e^{φ(z) − φ(λ)}(1 + |z−λ|/ρ(λ))^{−M} / (c_P e^{φ(ζ)−φ(λ)})
    = (C_P/c_P) e^{φ(z)−φ(ζ)} (1+|z−λ|/ρ(λ))^{−M}`.
  - `|ζ − λ| < r₂ρ(λ) ≤ ρ(λ)/2`. Hence `ρ(ζ) ≥ ρ(λ)/2` (Lipschitz) and `|z − ζ| ≤ |z − λ| + ρ(λ)/2`.
  - So `|z−ζ|/ρ(ζ) ≤ 2|z−λ|/ρ(λ) + 1`, i.e. `1 + |z−ζ|/ρ(ζ) ≤ 2(1 + |z−λ|/ρ(λ))`, and
    `(1+|z−λ|/ρ(λ))^{−M} ≤ 2^M (1 + |z−ζ|/ρ(ζ))^{−M}`.
  - Therefore `|H(z,ζ)| ≤ A e^{φ(z)−φ(ζ)}/(1 + |z−ζ|/ρ(ζ))^M`.

### 4.3 `measurable_rhoKernel`

- `(z,ζ) ↦ ((1 + |z−ζ|/ρ(ζ))^M · (|z − ζ|ρ(ζ)))⁻¹` is measurable for every measure `μ`, with no doubling needed:
  - `dist` and `ρ` are continuous (`continuous_massRadius_any`, M07);
  - products and `Inv.inv` on `ℝ` are measurable (`Measurable.inv`).
- `ENNReal.ofReal` is measurable.
- On the diagonal the real inverse is `0⁻¹ = 0`, so `rhoKernel = 0` there; this is harmless.

### 4.4 `lintegral_rhoKernel_le`

Take `M ≥ M₀` and `B := B(Cd, M)`.

**Row bound (fixed `z`).** Let `D := D(z, ρ(z)/2)`.
- On `D`: `ρ(ζ) ≥ ρ(z)/2`, so `k(z,ζ) ≤ 2/(ρ(z)|z−ζ|)`, and
  `∫_D dm(ζ)/|z−ζ| ≤ 4π(ρ(z)/2)` (`OC.lintegral_inv_norm_sub_le` with `c = w = z`, `R = ρ(z)/2`).
  Hence `∫_D k ≤ 4π`.
- Off `D`: `|z − ζ| ≥ ρ(z)/2`, so `ρ(ζ) ≤ ρ(z) + |z−ζ| ≤ 3|z − ζ|`, so `1/(|z−ζ|ρ(ζ)) ≤ 3/ρ(ζ)²`. Then
  `∫_{Dᶜ} k dm ≤ 3∫ (1 + |ζ − z|/ρ(ζ))^{−M} ρ(ζ)^{−2} dm(ζ) = 3∫ (1 + qdist μ ζ z)^{−M} dσ(ζ) ≤ 3C_σ(M)`.
  This uses `lintegral_withDensity_eq_lintegral_mul` for `σ = volume.withDensity (ofReal ρ^{−2})` and the second
  conjunct of `lemma5b_sigma` (rpow `(−M : ℝ)` matches `((…)^M)⁻¹`, `Real.rpow_neg`, `Real.rpow_natCast`).
- Total: `≤ 4π + 3C_σ ≤ B`.

**Column bound (fixed `ζ`).** Let `s := ρ(ζ) > 0`.
- On `D(ζ, s)`: `k ≤ 1/(s|z−ζ|)`, and `∫ ≤ 4πs/s = 4π`.
- Off `D(ζ,s)`: `k ≤ (|z−ζ|/s)^{−M}/(|z−ζ|s) = s^{M−1}|z − ζ|^{−M−1}`. Split into the dyadic annuli
  `2^j s ≤ |z−ζ| < 2^{j+1}s`, of area `≤ π 4^{j+1}s²`:
  `∫ ≤ Σ_j s^{M−1}(2^js)^{−M−1}π4^{j+1}s² = 4π Σ_j 2^{j(1−M)} ≤ 8π` for `M ≥ 2`.
- Total: `≤ 12π ≤ B`.

### 4.5 `dbar_kernel_operator`

**Constants.** `M₀` is as in §4.4. For `M ≥ M₀` and `A : ℝ`, let `C := ((max A 1)/π · B(Cd,M)).toNNReal > 0` (note `A ≥ 1` is forced anyway: `1 = ‖H ζ ζ‖ ≤ A`).

**Setup.** Fix `(φ, μ)`, `H` with the stated properties, and `f` admissible with exponent `p₀`, i.e.
`‖fe^{−φ}ρ‖_{p₀} < ∞`.
- `Fₑ(ζ) := ‖f(ζ)(e^{−φ(ζ)}ρ(ζ))‖ₑ`, which is AEMeasurable (`hf.enorm` times continuous factors).
- `TF(z) := ∫⁻ k(z,ζ)Fₑ(ζ) dm(ζ)`.
- `u(z) := ∫ H(z,ζ)/(π(z−ζ)) · f(ζ) dm(ζ)`.

**Step 1 (pointwise domination).** For every `z`:
`‖u(z)‖ₑ e^{−φ(z)} ≤ ∫⁻ ‖H(z,ζ)‖/(π|z−ζ|) ‖f(ζ)‖ₑ e^{−φ(z)} ≤ (max A 1/π)·TF(z)`.
- The first inequality is `enorm_integral_le_lintegral_enorm`.
- For `ζ ≠ z`, `‖H‖e^{−φ(z)}/(π|z−ζ|) ≤ (A/π)(1+q)^{−M}e^{−φ(ζ)}/|z−ζ| = (A/π) k(z,ζ)ρ(ζ)e^{−φ(ζ)}`.
- `{ζ = z}` is Lebesgue-null.

**Step 2 (Schur).** `OC.schur_test_le_max` with `ν = volume` (`SFinite` automatic), `hk` from §4.3, and
`hA = hB = B` from §4.4 (`Eventually.of_forall`). It gives `eLpNorm TF p ≤ B · eLpNorm Fₑ p` for every `p ≥ 1`.

**Step 3 (bound).** By Step 1 and `eLpNorm_mono_enorm`,
`eLpNorm (u e^{−φ}) p ≤ (max A 1/π) · B · eLpNorm (fe^{−φ}ρ) p = C · eLpNorm (fe^{−φ}ρ) p`.
`eLpNorm` of `Fₑ` equals that of `fe^{−φ}ρ`, since `‖·‖ₑ` is the same.

**Step 4 (weak equation).** `OC.isWeakDbarSol_kernel isOpen_univ` (rewrite `∫ ζ in univ` as `∫ ζ`,
`Measure.restrict_univ`). Its hypotheses:
- `hHm`: measurability of `uncurry H`.
- `hHd`: `DifferentiableOn ℂ (H · ζ) univ`, from `Differentiable`.
- `hH1`: `H(ζ,ζ) = 1`.
- `hf`: `AEStronglyMeasurable f (volume.restrict univ)`.
- `hfl : LocallyIntegrableOn f univ`.
  - `f = F' · e^{φ}/ρ` with `F' := fe^{−φ}ρ`. The factor `e^{φ}/ρ` is continuous, since `φ` is continuous
    (`hφ.weight.continuousOn`) and `ρ` is continuous and positive. So it is bounded on compacts.
  - `∫_K ‖F'‖ₑ < ∞` by `OC.lintegral_lt_top_of_eLpNorm_volume` (exponent `p₀ ≥ 1`, `K` compact).
  - Hence `∫_K ‖f‖ₑ < ∞`, and `f` is integrable on compacts (`locallyIntegrableOn_iff`).
- `hloc : ∀ K compact, ∫⁻_K ∫⁻ ‖H(z,ζ)/(π(z−ζ))‖ₑ ‖f(ζ)‖ₑ < ∞`.
  - By Step 1, the inner integral is `≤ e^{φ(z)}(max A 1/π)TF(z)`.
  - `e^{φ}` is bounded on `K`.
  - `∫⁻_K TF < ∞` by `OC.lintegral_lt_top_of_eLpNorm_volume`, since `eLpNorm TF p₀ ≤ B·eLpNorm Fₑ p₀ < ∞` by Step 2.

### 4.6 `theoremC_uniform` and `theoremC`

**`theoremC_uniform`.**
- Take `M₀` from `dbar_kernel_operator Cd`, and set `M := M₀`.
- `exists_dbar_kernel Cd M` gives `A`; then `dbar_kernel_operator Cd M le_rfl A` gives `C`.
- For `(φ, μ)` get `H`, and set `u := fun z ↦ ∫ ζ, H z ζ/(π(z−ζ)) * f ζ`. Both conclusions follow.
- The uniform statement's `C` precedes `φ`; it depends only on `Cd`.

**`theoremC`.** `obtain ⟨Cd, hd⟩ := hφ.doubling` and apply `theoremC_uniform Cd` with `hφ hd`.

**The operator is independent of `p`.** `u` does not depend on `p`: the admissibility exponent `p₀` only enters the
local integrability check. So the bound holds for all `p ≥ 1` simultaneously, as the statement requires. If
`‖fe^{−φ}ρ‖_p = ∞` for some `p`, the bound is trivial (`C · ∞ = ∞` when `C > 0`; choose `C > 0`, e.g. `max … 1`).

---

## 5. Lean statements (verbatim from `MarcoMassanedaOrtega/TheoremC.lean`)

```lean
theorem exists_rhoBall_cover {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {r : ℝ}
    (hr : 0 < r) : ∃ c : ℕ → ℂ, (⋃ n, rhoBall μ (c n) r) = univ := sorry

theorem exists_dbar_kernel (Cd : ℝ≥0) (M : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∃ H : ℂ → ℂ → ℂ, Measurable (Function.uncurry H) ∧
        (∀ ζ, Differentiable ℂ (fun z ↦ H z ζ)) ∧ (∀ ζ, H ζ ζ = 1) ∧
        ∀ z ζ, ‖H z ζ‖ ≤
          A * Real.exp (φ z - φ ζ) / (1 + dist z ζ / massRadius μ ζ) ^ M := sorry

def rhoKernel (μ : Measure ℂ) (M : ℕ) (z ζ : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (((1 + dist z ζ / massRadius μ ζ) ^ M * (dist z ζ * massRadius μ ζ))⁻¹)

theorem measurable_rhoKernel (μ : Measure ℂ) (M : ℕ) :
    Measurable (Function.uncurry (rhoKernel μ M)) := sorry

theorem lintegral_rhoKernel_le (Cd : ℝ≥0) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ B : ℝ, 0 < B ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      (∀ z, ∫⁻ ζ, rhoKernel μ M z ζ ≤ ENNReal.ofReal B) ∧
        ∀ ζ, ∫⁻ z, rhoKernel μ M z ζ ≤ ENNReal.ofReal B := sorry

theorem dbar_kernel_operator (Cd : ℝ≥0) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ A : ℝ, ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ),
      IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ H : ℂ → ℂ → ℂ, Measurable (Function.uncurry H) →
        (∀ ζ, Differentiable ℂ (fun z ↦ H z ζ)) → (∀ ζ, H ζ ζ = 1) →
        (∀ z ζ, ‖H z ζ‖ ≤ A * Real.exp (φ z - φ ζ) / (1 + dist z ζ / massRadius μ ζ) ^ M) →
      ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
        (∃ p : ℝ≥0∞, 1 ≤ p ∧
          eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume < ∞) →
        IsWeakDbarSol univ (fun z ↦ ∫ ζ, H z ζ / ((Real.pi : ℂ) * (z - ζ)) * f ζ) f ∧
          ∀ p : ℝ≥0∞, 1 ≤ p →
            eLpNorm (fun z ↦ (∫ ζ, H z ζ / ((Real.pi : ℂ) * (z - ζ)) * f ζ) *
                (Real.exp (-φ z) : ℝ)) p volume ≤
              C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume :=
  sorry

theorem theoremC (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
      (∃ p : ℝ≥0∞, 1 ≤ p ∧
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume < ∞) →
      ∃ u : ℂ → ℂ, IsWeakDbarSol univ u f ∧ ∀ p : ℝ≥0∞, 1 ≤ p →
        eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℝ)) p volume ≤
          C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume := sorry

theorem theoremC_uniform (Cd : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
      (∃ p : ℝ≥0∞, 1 ≤ p ∧
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume < ∞) →
      ∃ u : ℂ → ℂ, IsWeakDbarSol univ u f ∧ ∀ p : ℝ≥0∞, 1 ≤ p →
        eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℝ)) p volume ≤
          C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume := sorry
```

---

## 6. Interface: needed from other modules

- From M09: `theorem18_strong` (same worktree; statement in `Peak.lean`).
- From M02/M03: core API only (exists on `main`).
- From vendored OC, all existing (`ModelKernels.lean`, `Foundations/Polar.lean`):

```lean
theorem OC.isWeakDbarSol_kernel {Ω : Set ℂ} (hΩ : IsOpen Ω) {H : ℂ → ℂ → ℂ} {f : ℂ → ℂ}
    (hHm : Measurable (Function.uncurry H))
    (hHd : ∀ ζ ∈ Ω, DifferentiableOn ℂ (fun z ↦ H z ζ) Ω) (hH1 : ∀ ζ ∈ Ω, H ζ ζ = 1)
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) (hfl : LocallyIntegrableOn f Ω)
    (hloc : ∀ K ⊆ Ω, IsCompact K →
      ∫⁻ z in K, ∫⁻ ζ in Ω, ‖H z ζ / ((Real.pi : ℂ) * (z - ζ))‖ₑ * ‖f ζ‖ₑ < ∞) :
    IsWeakDbarSol Ω (fun z ↦ ∫ ζ in Ω, H z ζ / ((Real.pi : ℂ) * (z - ζ)) * f ζ) f

theorem OC.schur_test_le_max {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {k : X → X → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) {A : ℝ≥0∞}
    (hA : ∀ᵐ x ∂ν, ∫⁻ y, k x y ∂ν ≤ A) (hB : ∀ᵐ y ∂ν, ∫⁻ x, k x y ∂ν ≤ A)
    {F : X → ℝ≥0∞} (hF : AEMeasurable F ν) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫⁻ y, k x y * F y ∂ν) p ν ≤ A * eLpNorm F p ν

theorem OC.lintegral_lt_top_of_eLpNorm_volume {g : ℂ → ℝ≥0∞}
    (hg : AEStronglyMeasurable g volume) {K : Set ℂ} (hK : IsCompact K)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hfin : eLpNorm g p volume < ∞) : ∫⁻ z in K, g z < ∞

theorem OC.lintegral_inv_norm_sub_le {c w : ℂ} {R : ℝ} (hw : w ∈ Metric.closedBall c R) :
    ∫⁻ z in Metric.closedBall c R, ENNReal.ofReal ‖z - w‖⁻¹ ≤ ENNReal.ofReal (4 * Real.pi * R)
```

(Signatures checked against the vendored files: `ModelKernels.lean:759`, `:144`, `:1071`, `Foundations/Polar.lean:291`.)

---

## 7. Implementation notes

- **Imports.** `TheoremC.lean` needs `MarcoMassanedaOrtega.Bridge` (vendored `OC`), which `Doubling/Basic.lean` on
  `main` already imports, and `MarcoMassanedaOrtega.Peak`.
- **`Measurable.find`.** It needs `DecidablePred`; use `Classical.decPred`.
  Signature: `Measurable.find {f : ℕ → α → β} {p : ℕ → α → Prop} [∀ n, DecidablePred (p n)] (hf : ∀ n, Measurable (f n))
  (hp : ∀ n, MeasurableSet {x | p n x}) (h : ∀ x, ∃ n, p n x) : Measurable fun x ↦ f (Nat.find (h x)) x`.
- **The diagonal.** `H(z,z) = 1` and `1/(π(z − z)) = 0` in Lean, so the integrand is `0` there. The pointwise bounds
  hold off the diagonal, and the diagonal is null for each fixed `z`.
- **Order of `rpow`.** `lemma5b_sigma` uses `((1 + qdist) ^ (-m))` with `m : ℝ`. Convert with `Real.rpow_neg`
  (base `≥ 0`) and `Real.rpow_natCast`.
- **Structure of the file.** §4.4 (Schur bounds) is pure measure theory on `(ℂ, volume)` plus Lemma 5(b). It can be
  proved before M09 is implemented. §4.5 is formal given §4.3–4.4 and the OC lemmas.
