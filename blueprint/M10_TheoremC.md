# M10 — Theorem C: weighted `L^p` estimates for `∂̄`

**Lean file:** `MarcoMassanedaOrtega/TheoremC.lean` (namespace `MMO`).

**Paper:** Theorem C (p. 867, stated in the introduction; proof pp. 884–885, §3.2).

**Statements:**

| Lean | Content |
|---|---|
| `exists_rhoBall_cover` | countable cover of `ℂ` by discs `D^r(c_n)` |
| `exists_dbar_kernel` | the kernel `H(z,ζ) = m_λ(z)/m_λ(ζ)` built from the peak functions |
| `rhoKernel` (def), `measurable_rhoKernel`, `lintegral_rhoKernel_le` | the Schur kernel and its row and column bounds on `(ℂ, dm)` |
| `lintegral_rhoKernel_sigma_le` | row and column bounds of `k(z,ζ)ρ(ζ)²` on `(ℂ, σ)` |
| `dbar_kernel_operator` | kernel ⇒ weak solution plus the `L^p(dm)` bounds for every `p ∈ [1,∞]` |
| `dbar_kernel_operator_sigma` | the same operator, admissibility and bounds in `L^p(σ)` |
| `theoremC`, `theoremC_uniform` | **main statements** (exact copies of `comparator/statements.lean`) |
| `theoremC_sigma_uniform` | Theorem C in `L^p(σ)`, uniform (the form Proposition 28 uses) |

**Depends on** (resolved list in §6).
- M00: `IsDoublingWeight`, `IsDoublingWith`, `massRadius`, `IsWeakDbarSol`, `rhoBall`, `sigmaMeasure`, `qdist`.
- M02: `IsDoublingWeight.isDoublingMeasure`, `IsDoublingMeasure.massRadius_pos`, `.lipschitzWith_massRadius`,
  `.continuous_massRadius`, `continuous_massRadius_any` (for every measure; measurability of `rhoKernel`),
  `massRadius_comparison` (second conjunct, for the `σ`-columns).
- M03: `lemma5b_sigma` (second conjunct: decay measured from the variable `ζ`).
- M09: `theorem18_strong` (with `ε = 1`: decay `(1 + |z−λ|/ρ(λ))^{−M}` and the lower bound on `D^{r}(λ)`).
- Vendored OC (`ModelKernels.lean`, `Foundations/Polar.lean`; statements quoted in §6):
  - `OC.isWeakDbarSol_kernel`: weak `∂̄` for holomorphic perturbations of the Cauchy kernel, built on `OC.pompeiu`;
  - `OC.schur_test_le_max`;
  - `OC.lintegral_lt_top_of_eLpNorm_volume`;
  - `OC.lintegral_inv_norm_sub_le`;
  - `OC.lintegral_comp_norm_sub` (radial integrals: `∫ F(|z−a|) dm(z) = 2π ∫₀^∞ s F(s) ds`).
- Mathlib:
  - covers and partitions: `TopologicalSpace.isOpen_biUnion_countable`, `Set.Countable.exists_eq_range`,
    `Measurable.find`;
  - measurability: `Measurable.div`, `measurable_fst`, `measurable_snd`, `AEStronglyMeasurable.mono_ac`,
    `withDensity_absolutelyContinuous`, `Measurable.lintegral_prod_right'`,
    `MeasureTheory.AEStronglyMeasurable.integral_prod_right'`;
  - integrals: `enorm_integral_le_lintegral_enorm`, `lintegral_withDensity_eq_lintegral_mul`, `Measure.restrict_univ`,
    `integral_Ioi_rpow_of_lt`, `integral_comp_mul_left_Ioi`, `ofReal_integral_eq_lintegral_ofReal`,
    `Measure.withDensity.instSFinite` (instance: `σ` is s-finite);
  - `L^p` seminorms: `eLpNorm_mono_enorm`, `eLpNorm_const_mul_ennreal`, `eLpNorm_const_mul_ennreal_of_pos` (constants
    out of the `eLpNorm` of an `ℝ≥0∞`-valued function), `eLpNorm_enorm`, `eLpNorm_mono_measure`, `eLpNorm_smul_measure_of_ne_zero`, `eLpNorm_indicator_eq_eLpNorm_restrict`;
  - local integrability: `locallyIntegrable_iff`, `isFiniteMeasure_restrict`, `IsCompact.exists_bound_of_continuousOn`.

**Used by.**
- M13: Proposition 28(a) (`exists_approx_of_tendstoWeak`: solving `∂̄u_i = f ∂̄X` with estimates in `F^p_{φ_i}`, i.e.
  in `L^p(σ_i)`, for translated weights) uses **`theoremC_sigma_uniform`**; Theorem 36(a), Lemma 33 and M18 through
  Proposition 28. The Lebesgue form `theoremC_uniform` does not suffice there (rv6 F1, rv7 F1): `L^p(dm)` does not
  dominate `L^p(σ)` globally, since `ρ` may decay like `|z|^{−η}`.
- `theoremC`, `theoremC_uniform`: main statements (comparator).
- `dbar_kernel_operator(_sigma)` and `exists_dbar_kernel` are exported for any later user that needs the explicit
  operator (linearity, or the kernel bound).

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
  - This is a simplification, not a repair: the paper's route is valid. The operator is linear and defined on
    `L¹ + L^∞` (its kernel integrals converge for either datum), and with strong-type endpoints Marcinkiewicz (or
    Riesz–Thorin) gives strong type `(p,p)`. (An earlier draft of this entry criticised the paper's use of
    Marcinkiewicz; that criticism was refuted by review rv6, F10, and is withdrawn.)
  - The smooth partition of unity is unnecessary: a measurable partition subordinate to the cover suffices, because `f`
    is only `L^p` anyway.
- **[NOTEBOOK] implicit hypotheses (D).** The statement implicitly requires `‖fe^{−φ}ρ‖_{L^p} < ∞` for some `p`
  (admissibility). The solution is the same for all `p`, because the operator is. The comparator statement makes both
  explicit.
- **[NOTEBOOK] the norms of Theorem C (S/G, S-6 of M13).** Theorem C is stated (pp. 867, 885) with `L^p(ℂ) = L^p(dm)`
  norms, but p. 883 announces "estimates with norms `‖·‖_{F^p_φ}` … (Theorem C)", and Proposition 28 applies it in
  `F^p_{φ_n}` norms, i.e. in `L^p(σ_n)`. The `σ`-version is not a formal corollary of the `dm`-version (changing
  `dm` to `dσ = ρ^{−2}dm` on both sides would replace `φ` by the `p`-dependent weight `φ + (2/p)log ρ`), but the same
  proof gives it: the Schur test on `(ℂ, σ)` with the kernel `k(z,ζ)ρ(ζ)²` (§4.7–4.9). Its column bound needs one extra
  ingredient, `ρ(z)^{−2} ≲ ρ(ζ)^{−2}(1 + |z−ζ|/ρ(ζ))^{2η}` (Lemma 2 / `massRadius_comparison`). We prove both versions.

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
5. **Exported intermediate statements** (`exists_dbar_kernel`, `dbar_kernel_operator`) mirror the kernel lemma of
   OC's Theorem 1 (`Theorem1.lean` of MR1949832, not vendored here) and the vendored `OC.plane_kernel_operator`. They
   make the operator, and hence its linearity, available to later users.
6. **The `σ`-version** (`theoremC_sigma_uniform`, used by M13 for Proposition 28) uses the *same* kernel `H` and
   the same operator. Only the measure of the Schur test changes:
   - `dm(ζ) = ρ(ζ)² dσ(ζ)`, so `∫ k(z,ζ)F(ζ) dm(ζ) = ∫ K(z,ζ)F(ζ) dσ(ζ)` with `K(z,ζ) := k(z,ζ)ρ(ζ)²`;
   - `OC.schur_test_le_max` on `(ℂ, σ)` with `K` (`lintegral_rhoKernel_sigma_le`: rows = the old rows, columns new);
   - admissibility and both norms in `L^p(σ)`; the weak equation needs `L^{p₀}(σ) ⊂ L¹_loc(dm)`, which holds because
     `σ` has a continuous positive density.

   We state a separate `dbar_kernel_operator_sigma` instead of parametrising `dbar_kernel_operator` by the measure: the
   existing statements stay unchanged (`theoremC`, `theoremC_uniform` are frozen comparator statements), and the two
   proofs share all steps except the Schur bounds and the local-integrability lemma.

### What changes with respect to OC's Theorem 1 (bounded `ρ`; `../MR1949832/blueprint/M12_Theorem1.md`)

| | OC Theorem 1 (`Δφ(D(z,r)) ≥ 1`, i.e. `ρ ≤ r`) | Theorem C here (`ρ` unbounded) |
|---|---|---|
| Norm of the datum | `‖fe^{−φ}‖_p` | `‖fe^{−φ}ρ‖_p` |
| Holomorphic factor | `h_i(z)/h_i(ζ) · e^{2c(ζ̄z − |ζ|²)}`: finitely many multipliers `h_i` for the auxiliary weight `φ − c|z|²`, plus the Bargmann factor | `P_λ(z)/P_λ(ζ)`: peak functions of Theorem 18 (one per disc of a countable cover) |
| Kernel decay | `e^{φ(z)−φ(ζ)} e^{−c|z−ζ|²}/|z−ζ|` (Gaussian, scale 1) | `e^{φ(z)−φ(ζ)} (1 + |z−ζ|/ρ(ζ))^{−M}/|z−ζ|` (polynomial, at scale `ρ`) |
| Schur bounds | explicit Gaussian integrals (`OC.lintegral_planeModel_left/right`) | Lemma 5(b) for `σ` (rows) and a radial integral (columns), §4.4 |
| Partition | a measurable partition with closed "good sets" (MR1949832, `SeveralMultipliers.lean`; not vendored) | `Nat.find` index over a countable cover |
| Reused verbatim | — | `OC.isWeakDbarSol_kernel`, `OC.schur_test_le_max`, `OC.lintegral_lt_top_of_eLpNorm_volume`, and the admissibility argument of `OC.plane_kernel_operator` |

The Gaussian factor cannot work here: there is no global auxiliary weight `φ − c|z|²` with doubling Laplacian when `ρ`
is unbounded, because `Δφ` may be much smaller than `c` somewhere. The decay must be measured at the local scale `ρ`.
The weight `ρ` on `f` is exactly what makes the row integrals converge. In the near region `|z−ζ| ≲ ρ`,
`∫ dm(ζ)/(|z−ζ|ρ(ζ)) ≃ 1`; without the factor `ρ(ζ)` this would be `≃ ρ(z)`, which is unbounded.

---

## 3. Notation and constants

- `ρ = massRadius μ`, `σ = sigmaMeasure μ = volume.withDensity d`, `d(ζ) := ofReal((ρ(ζ)²)⁻¹)`, `F := ‖f‖e^{−φ}ρ`.
- `k(z,ζ) := rhoKernel μ M z ζ = ofReal(((1+q)^M · |z−ζ|ρ(ζ))⁻¹)`, `q := |z−ζ|/ρ(ζ)`; `K(z,ζ) := k(z,ζ)·ofReal(ρ(ζ)²)`.
- `M₀ := max(2, ⌈m₀^σ⌉₊)`, with `m₀^σ` from `lemma5b_sigma Cd`. `C_σ(M)` is the bound of the second conjunct of
  `lemma5b_sigma` at `m = M`: `∫ (1 + |ζ − z|/ρ(ζ))^{−M} dσ(ζ) ≤ C_σ(M)`.
- `B(Cd, M) := 4π + 3C_σ(M) + 2π`.
- `A_c ≥ 1`, `η > 0` from `massRadius_comparison Cd` (second conjunct):
  `ρ(z) ≤ A_c ρ(ζ)(1 + qdist μ z ζ)^η` for all `z, ζ`.
- `M₀' := max(M₀, ⌊2η⌋₊ + 2)`, so that `M ≥ M₀'` implies `M ≥ 2` and `M − 2η − 1 > 0`
  (`⌊2η⌋₊ + 2 > 2η + 1`).
- `B'(Cd, M) := max(B(Cd, M), 2πA_c²/(M − 2η − 1))` for `M ≥ M₀'`.

---

## 4. Detailed proofs

### 4.1 `exists_rhoBall_cover`

- For `r > 0`, each `D^r(z)` is open and contains `z`, since `rρ(z) > 0` by `massRadius_pos`.
- `TopologicalSpace.isOpen_biUnion_countable univ (fun z ↦ rhoBall μ z r)` gives a countable `T ⊆ ℂ` with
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
  - `dist` and `ρ` are continuous (`continuous_massRadius_any`, M02 `Doubling/Basic.lean`);
  - products and `Inv.inv` on `ℝ` are measurable (`Measurable.inv`).
- `ENNReal.ofReal` is measurable.
- On the diagonal the real inverse is `0⁻¹ = 0`, so `rhoKernel = 0` there; this is harmless.

### 4.4 `lintegral_rhoKernel_le`

Take `M ≥ M₀` and `B := B(Cd, M)`.

**Row bound (fixed `z`).** Let `D := D(z, ρ(z)/2)`.
- On `D`: `ρ(ζ) ≥ ρ(z)/2`, so `k(z,ζ) ≤ 2/(ρ(z)|z−ζ|)`, and
  `∫_D dm(ζ)/|z−ζ| ≤ 4π(ρ(z)/2)` (`OC.lintegral_inv_norm_sub_le` with `c = w = z`, `R = ρ(z)/2`, over `closedBall z R ⊇ D`, `lintegral_mono_set`;
  `norm_sub_rev`).
  Hence `∫_D k ≤ 4π`.
- Off `D`: `|z − ζ| ≥ ρ(z)/2`, so `ρ(ζ) ≤ ρ(z) + |z−ζ| ≤ 3|z − ζ|`, so `1/(|z−ζ|ρ(ζ)) ≤ 3/ρ(ζ)²`. Then
  `∫_{Dᶜ} k dm ≤ 3∫ (1 + |ζ − z|/ρ(ζ))^{−M} ρ(ζ)^{−2} dm(ζ) = 3∫ (1 + qdist μ ζ z)^{−M} dσ(ζ) ≤ 3C_σ(M)`.
  This uses `lintegral_withDensity_eq_lintegral_mul` for `σ = volume.withDensity (ofReal ρ^{−2})` and the second
  conjunct of `lemma5b_sigma` (rpow `(−M : ℝ)` matches `((…)^M)⁻¹`, `Real.rpow_neg`, `Real.rpow_natCast`).
- Total: `≤ 4π + 3C_σ ≤ B`.

**Column bound (fixed `ζ`).** Let `s := ρ(ζ) > 0`. For fixed `ζ`, `k(·,ζ)` is a radial function of `t := |z − ζ|`:
`k(z,ζ) = G(|z−ζ|)` with `G(t) := ofReal(((1 + t/s)^M · ts)⁻¹)` (`G(0) = 0`), measurable in `t`. No dyadic sum is
needed (rv6, note 12):
- `OC.lintegral_comp_norm_sub ζ`: `∫⁻ k(z,ζ) dm(z) = ofReal(2π) ∫⁻_{t>0} ofReal(t) G(t) dt`.
- For `t > 0`: `ofReal(t)·G(t) = ofReal((1 + t/s)^{−M}/s)` (`ENNReal.ofReal_mul`, `t ≥ 0`).
- `∫_0^∞ (1 + t/s)^{−M}/s dt = ∫_0^∞ (1 + u)^{−M} du = 1/(M − 1)` for `M ≥ 2` (substitution `t = su`,
  `integral_comp_mul_left_Ioi`; then `u ↦ 1 + u` and `integral_Ioi_rpow_of_lt` with exponent `−M < −1`, `c = 1`;
  pass to `∫⁻` with `ofReal_integral_eq_lintegral_ofReal`, the integrand being nonnegative and integrable).
- Total: `∫⁻ k(z,ζ) dm(z) = ofReal(2π/(M − 1)) ≤ ofReal(2π) ≤ ofReal B`.

(The same computation with exponent `M − 2η` instead of `M` gives the `σ`-column bound, §4.7.)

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

**Step 3a (measurability of `u`).** In this Mathlib `eLpNorm g p ν := if AEStronglyMeasurable g ν then … else ∞`
(`LpSeminorm/Defs.lean`), so the bound below requires `z ↦ u(z)e^{−φ(z)}` to be AEStronglyMeasurable, and
`eLpNorm_mono_enorm` takes this as a hypothesis. The integrand `G(z,ζ) := H(z,ζ)/(π(z−ζ))·f(ζ)` is AEStronglyMeasurable
for `volume.prod volume` (`uncurry H` and the Cauchy factor are measurable; `f ∘ snd` by
`hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd`), hence `u = ∫ G(·,ζ) dζ` is AEStronglyMeasurable
(`MeasureTheory.AEStronglyMeasurable.integral_prod_right'`), and so is `u·e^{−φ}` (`φ` continuous).

**Step 3 (bound).** By Step 1, Step 3a and `eLpNorm_mono_enorm`,
`eLpNorm (u e^{−φ}) p ≤ eLpNorm (z ↦ c·TF(z)) p = c · eLpNorm TF p` with `c := ofReal(max A 1/π)`
(`eLpNorm_const_mul_ennreal_of_pos`, `0 < p`; no measurability needed), hence
`≤ (max A 1/π) · B · eLpNorm (fe^{−φ}ρ) p = C · eLpNorm (fe^{−φ}ρ) p`.
`eLpNorm` of `Fₑ` equals that of `fe^{−φ}ρ`, since `‖·‖ₑ` is the same (`eLpNorm_enorm`).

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

### 4.7 `lintegral_rhoKernel_sigma_le`

Take `M₀'` as in §3 and `M ≥ M₀'`, `B := B'(Cd, M)`. Fix `μ` with `IsDoublingMeasure μ Cd`; then `ρ > 0` everywhere
(`massRadius_pos`) and `ρ` is continuous, so `d = ofReal((ρ²)⁻¹)` is measurable with `0 < d < ∞`.

**Change of measure.** For every measurable `g : ℂ → ℝ≥0∞`,
`∫⁻ g dσ = ∫⁻ d·g dm` (`lintegral_withDensity_eq_lintegral_mul`, `σ = volume.withDensity d`, `d` measurable by
`continuous_massRadius_any`). The integrands below are measurable: `k` by `measurable_rhoKernel` (sections of a
measurable function of two variables), and `ofReal(ρ²)` by continuity.

**Row bound (fixed `z`).**
- `∫⁻ K(z,ζ) dσ(ζ) = ∫⁻ d(ζ)·k(z,ζ)·ofReal(ρ(ζ)²) dm(ζ) = ∫⁻ k(z,ζ) dm(ζ)`, because
  `d(ζ)·ofReal(ρ(ζ)²) = ofReal((ρ(ζ)²)⁻¹·ρ(ζ)²) = ofReal 1 = 1` (`ENNReal.ofReal_mul`, `ρ(ζ) > 0`).
- `≤ ofReal B(Cd,M) ≤ ofReal B` by the first conjunct of `lintegral_rhoKernel_le` (`M ≥ M₀`).

**Column bound (fixed `ζ`).** Let `s := ρ(ζ) > 0` and `t := |z − ζ|`, `q := t/s`.
1. `∫⁻ K(z,ζ) dσ(z) = ∫⁻ ofReal(s²) · d(z) · k(z,ζ) dm(z)` (change of measure in the variable `z`).
2. **Comparison of `ρ(z)` with `ρ(ζ)`.** The second conjunct of `massRadius_comparison Cd`, instantiated at the pair
   `(ζ, z)`, reads `ρ(ζ) ≤ A_c ρ(z)(1 + qdist μ ζ z)^η`, and `qdist μ ζ z = |ζ − z|/ρ(ζ) = q`. Hence
   `s²·ρ(z)^{−2} ≤ A_c²(1 + q)^{2η}`, i.e. `ofReal(s²)·d(z) ≤ ofReal(A_c²(1+q)^{2η})`.
3. Therefore, for `z ≠ ζ`, `ofReal(s²)·d(z)·k(z,ζ) ≤ ofReal(A_c² (1 + q)^{2η−M}/(ts))`, using
   `(1+q)^{2η}/(1+q)^M = (1+q)^{2η−M}` (`Real.rpow_natCast`, `Real.rpow_sub`, base `1 + q ≥ 1 > 0`). For `z = ζ` both
   sides are `0` (`k(ζ,ζ) = ofReal(0⁻¹) = 0`).
4. **Radial integral.** `z ↦ (1 + |z−ζ|/s)^{2η−M}/(|z−ζ|s)` is radial about `ζ`. By `OC.lintegral_comp_norm_sub ζ`,
   `∫⁻ ofReal(A_c²(1 + q)^{2η−M}/(ts)) dm(z) = ofReal(2π) ∫⁻_{t>0} ofReal(A_c²(1 + t/s)^{2η−M}/s) dt`.
   With `a := M − 2η > 1` (`M ≥ M₀'`), `∫_0^∞ (1 + t/s)^{−a}/s dt = ∫_0^∞ (1 + u)^{−a} du = 1/(a − 1)`
   (as in §4.4: `integral_comp_mul_left_Ioi`, then `integral_Ioi_rpow_of_lt` with exponent `−a < −1` and `c = 1`).
5. Total: `∫⁻ K(z,ζ) dσ(z) ≤ ofReal(2πA_c²/(M − 2η − 1)) ≤ ofReal B`.

`M₀'` and `B` depend only on `Cd` (and `M`). ∎

*Why the larger `M`.* Without step 2 the column integral would be `s²∫ k(z,ζ)ρ(z)^{−2} dm(z)`, and `ρ(z)` can be much
smaller than `ρ(ζ)` far from `ζ` (`ρ` may decay like `|z|^{−η}`, `remark1_five`); the polynomial loss `(1+q)^{2η}` is
absorbed by the decay `(1+q)^{−M}` of the peak functions, which is why `M` must exceed `2η + 1`.

### 4.8 `dbar_kernel_operator_sigma`

**Constants.** `M₀ := M₀'` (§3, from §4.7). For `M ≥ M₀` and `A : ℝ`, `C := ((max A 1)/π · B'(Cd,M)).toNNReal > 0`.

**Setup.** As in §4.5, but `p₀` is now the exponent with `‖F'‖_{L^{p₀}(σ)} < ∞`, `F' := fe^{−φ}ρ`, and
`Fₑ := ‖F'‖ₑ`. Facts about `σ` used below (`μ` doubling, so `ρ` continuous and `> 0`):
- (σ1) `σ ≪ volume` (`withDensity_absolutelyContinuous`), so `hf.mono_ac` gives `AEStronglyMeasurable f σ`, and
  `Fₑ` is AEMeasurable for `σ` (continuous factors).
- (σ2) `σ` is s-finite (`Measure.withDensity.instSFinite`), as `OC.schur_test_le_max` requires.
- (σ3) **Local comparison.** For compact `K`, `ρ ≤ R_K` on `K` (`IsCompact.exists_bound_of_continuousOn`), so
  `d ≥ c_K := ofReal(R_K^{−2}) > 0` on `K` and `volume.restrict K ≤ c_K⁻¹ • σ.restrict K` (for measurable `E`,
  `vol(E∩K) = ∫_{E∩K} 1 ≤ c_K⁻¹∫_{E∩K} d = c_K⁻¹σ(E∩K)`).
- (σ4) **`L^{p₀}(σ) ⊂ L¹_loc(dm)`.** For `g : ℂ → ℝ≥0∞` AEStronglyMeasurable for `volume` (hence for `σ ≪ volume`)
  with `eLpNorm g p₀ σ < ∞` (`p₀ ≥ 1`) and `K` compact: `eLpNorm (K.indicator g) p₀ volume = eLpNorm g p₀ (volume.restrict K)`
  (`eLpNorm_indicator_eq_eLpNorm_restrict`) `≤ c_K^{−1/p₀} eLpNorm g p₀ (σ.restrict K)` (σ3,
  `eLpNorm_mono_measure`, `eLpNorm_smul_measure_of_ne_zero`; for `p₀ = ∞` the factor is `1`)
  `≤ c_K^{−1/p₀} eLpNorm g p₀ σ < ∞`. Then `OC.lintegral_lt_top_of_eLpNorm_volume` applied to `K.indicator g` gives
  `∫⁻_K g dm < ∞`. (Worth stating once as a private auxiliary lemma, e.g. `lintegral_lt_top_of_eLpNorm_sigma`; not
  part of the frozen interface.)

**Step 1 (pointwise domination).** Exactly §4.5 Step 1: `‖u(z)‖ₑ e^{−φ(z)} ≤ ofReal(max A 1/π)·TF(z)` with
`TF(z) := ∫⁻ k(z,ζ)Fₑ(ζ) dm(ζ)`.

**Step 1' (the operator on `(ℂ, σ)`).** `TF(z) = ∫⁻ K(z,ζ)Fₑ(ζ) dσ(ζ)`: change of measure in `ζ`
(`lintegral_withDensity_eq_lintegral_mul`; for the AEMeasurable `Fₑ` use its measurable modification `Fₑ'`, equal
`volume`-a.e. hence `σ`-a.e., and `lintegral_congr_ae`), and `d(ζ)·ofReal(ρ(ζ)²) = 1`.

**Step 2 (Schur on `(ℂ, σ)`).** `OC.schur_test_le_max` with `ν := σ` (σ2), the kernel `K` (measurable:
`measurable_rhoKernel` times `ofReal ∘ (·^2) ∘ ρ ∘ snd`), `hA`, `hB` from `lintegral_rhoKernel_sigma_le`
(`Eventually.of_forall`), and `hF` from (σ1). It gives
`eLpNorm TF p σ ≤ B' · eLpNorm Fₑ p σ` for every `p ≥ 1`.

**Step 3 (bound).** As §4.5 Steps 3a and 3 with `σ` in place of `volume` (`u e^{−φ}` is AEStronglyMeasurable for
`volume`, hence for `σ ≪ volume` by `mono_ac`):
`eLpNorm (u e^{−φ}) p σ ≤ ofReal(max A 1/π) · eLpNorm TF p σ ≤ (max A 1/π)·B'·eLpNorm F' p σ = C·eLpNorm F' p σ`.

**Step 4 (weak equation).** `OC.isWeakDbarSol_kernel isOpen_univ`, hypotheses as in §4.5 Step 4, except:
- `hfl : LocallyIntegrableOn f univ`: `f = F'·(e^{φ}/ρ)`, the factor continuous, bounded by `E_K` on compact `K`;
  `∫⁻_K ‖F'‖ₑ dm < ∞` by (σ4) with `g = Fₑ`; hence `∫⁻_K ‖f‖ₑ dm ≤ E_K ∫⁻_K ‖F'‖ₑ dm < ∞` and `f` is integrable on
  every compact set (`locallyIntegrable_iff`, then `LocallyIntegrable.locallyIntegrableOn`).
- `hloc`: the inner integral is `≤ ofReal(e^{φ(z)})·ofReal(max A 1/π)·TF(z)` (Step 1 before multiplying by
  `e^{−φ(z)}`), `e^{φ}` is bounded on `K`, and `∫⁻_K TF dm < ∞` by (σ4) with `g = TF`: `TF` is measurable
  (`Measurable.lintegral_prod_right'` with `Fₑ'`) and `eLpNorm TF p₀ σ ≤ B'·eLpNorm F' p₀ σ < ∞` by Step 2. ∎

### 4.9 `theoremC_sigma_uniform`

Exactly §4.6 with `dbar_kernel_operator_sigma`:
- `M₀` from `dbar_kernel_operator_sigma Cd`, `M := M₀`;
- `exists_dbar_kernel Cd M` gives `A` (any `M` is allowed there); `dbar_kernel_operator_sigma Cd M le_rfl A` gives `C`;
- for `(φ, μ, hφ, hd)` take `H` from `exists_dbar_kernel`, and `u := fun z ↦ ∫ ζ, H z ζ/(π(z−ζ)) * f ζ`.

`C` depends only on `Cd`; `u` is the same operator as in `theoremC_uniform` (with the larger `M`). ∎

---

## 5. Lean statements (verbatim copy of `MarcoMassanedaOrtega/TheoremC.lean`, proofs omitted)

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Peak

/-!
# M10 — Theorem C: `L^p` estimates for `∂̄` (paper, pp. 867 and 884–885)

Blueprint: `blueprint/M10_TheoremC.md`.

The solution is a single integral operator
`u(z) = ∫ H(z, ζ) f(ζ) / (π (z - ζ)) dm(ζ)`, where `H(·, ζ) = m_λ/m_λ(ζ)` for the cell `λ` of a
measurable partition subordinate to a cover by discs `D^r(λ)`, and `m_λ` are the peak functions
of Theorem 18 (`ε = 1`).  The kernel satisfies
`|H(z, ζ)| ≤ A e^{φ(z) - φ(ζ)} (1 + |z - ζ|/ρ(ζ))^{-M}` (`exists_dbar_kernel`), so that
`|u| e^{-φ} ≤ ∫ k(z, ζ) |f(ζ)| e^{-φ(ζ)} ρ(ζ) dm(ζ)` with
`k(z, ζ) = (1 + |z - ζ|/ρ(ζ))^{-M} / (|z - ζ| ρ(ζ))` (`rhoKernel`), whose row and column integrals
are bounded (`lintegral_rhoKernel_le`).  The Schur test (`OC.schur_test_le_max`) gives the
`L^p` bound for all `p ∈ [1, ∞]` at once; this replaces the paper's Marcinkiewicz interpolation.

**The `σ`-version** (`theoremC_sigma_uniform`, used by Proposition 28): the same operator with
both norms taken in `L^p(σ)`, `σ = ρ⁻² dm`.  Since `dm(ζ) = ρ(ζ)² dσ(ζ)`, the Schur test is run on
`(ℂ, σ)` with the kernel `k(z, ζ) ρ(ζ)²` (`lintegral_rhoKernel_sigma_le`,
`dbar_kernel_operator_sigma`); the column bound needs `ρ(z)⁻² ≲ ρ(ζ)⁻² (1 + |z - ζ|/ρ(ζ))^{2η}`
(`massRadius_comparison`), hence a larger `M`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## The cover and the kernel `H` (§4.1–4.2) -/

/-- A countable cover of `ℂ` by discs `D^r(c_n)` (Lindelöf), for a doubling measure and `r > 0`. -/
theorem exists_rhoBall_cover {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {r : ℝ}
    (hr : 0 < r) : ∃ c : ℕ → ℂ, (⋃ n, rhoBall μ (c n) r) = univ := by
  …

/-- **The kernel of the solution operator** (proof of Theorem C, p. 884): for every `M ∈ ℕ` there is
`A = A(Cd, M)` and, for every doubling weight with constant `Cd`, a measurable
`H : ℂ → ℂ → ℂ`, holomorphic in the first variable, with `H(ζ, ζ) = 1` and
`|H(z, ζ)| ≤ A e^{φ(z) - φ(ζ)} (1 + |z - ζ|/ρ(ζ))^{-M}`. -/
theorem exists_dbar_kernel (Cd : ℝ≥0) (M : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∃ H : ℂ → ℂ → ℂ, Measurable (Function.uncurry H) ∧
        (∀ ζ, Differentiable ℂ (fun z ↦ H z ζ)) ∧ (∀ ζ, H ζ ζ = 1) ∧
        ∀ z ζ, ‖H z ζ‖ ≤
          A * Real.exp (φ z - φ ζ) / (1 + dist z ζ / massRadius μ ζ) ^ M := by
  …

/-! ## The Schur kernel `k(z, ζ)` and its row and column bounds on `(ℂ, dm)` (§4.3–4.4) -/

/-- The positive kernel `k(z, ζ) = (1 + |z - ζ|/ρ(ζ))^{-M} / (|z - ζ| ρ(ζ))` of the Schur test in
the proof of Theorem C (`0` on the diagonal). -/
def rhoKernel (μ : Measure ℂ) (M : ℕ) (z ζ : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (((1 + dist z ζ / massRadius μ ζ) ^ M * (dist z ζ * massRadius μ ζ))⁻¹)

theorem measurable_rhoKernel (μ : Measure ℂ) (M : ℕ) :
    Measurable (Function.uncurry (rhoKernel μ M)) := by
  …

/-- The one-dimensional integral `∫_0^∞ (1 + t/s)^{-a} / s dt = 1/(a - 1)` (`a > 1`). -/
private theorem lintegral_Ioi_one_add_div_rpow {s a : ℝ} (hs : 0 < s) (ha : 1 < a) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((1 + t / s) ^ (-a) / s) =
      ENNReal.ofReal (1 / (a - 1)) := by
  …

/-- **The radial integral** `∫ (1 + |z - ζ|/s)^{-a} / (|z - ζ| s) dm(z) = 2π/(a - 1)` for
`s > 0`, `a > 1`. -/
private theorem lintegral_radial_eq (ζ : ℂ) {s a : ℝ} (hs : 0 < s) (ha : 1 < a) :
    ∫⁻ z, ENNReal.ofReal ((1 + ‖z - ζ‖ / s) ^ (-a) / (‖z - ζ‖ * s)) =
      ENNReal.ofReal (2 * Real.pi / (a - 1)) := by
  …

/-- Integration against `σ = ρ⁻² dm`, for any (not necessarily measurable) integrand. -/
private theorem lintegral_sigmaMeasure (μ : Measure ℂ) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, g z ∂(sigmaMeasure μ) = ∫⁻ z, ENNReal.ofReal ((massRadius μ z ^ 2)⁻¹) * g z := by
  …

/-- `k(z, z) = 0` (in Lean `0⁻¹ = 0`). -/
private theorem rhoKernel_self (μ : Measure ℂ) (M : ℕ) (z : ℂ) : rhoKernel μ M z z = 0 := by
  …

/-- `k(z, ζ)` as an `rpow`: `(1 + |z - ζ|/ρ(ζ))^{-M} / (|z - ζ| ρ(ζ))`. -/
private theorem rhoKernel_eq (μ : Measure ℂ) (M : ℕ) (z : ℂ) {ζ : ℂ} (hs : 0 < massRadius μ ζ) :
    rhoKernel μ M z ζ = ENNReal.ofReal ((1 + ‖z - ζ‖ / massRadius μ ζ) ^ (-(M : ℝ)) /
      (‖z - ζ‖ * massRadius μ ζ)) := by
  …

/-- Pointwise bound behind the row integral of `rhoKernel`: near `z` the kernel is
`≤ 2/(ρ(z)|z - ζ|)`, far from `z` it is `≤ 3 (1 + |z - ζ|/ρ(ζ))^{-M} ρ(ζ)^{-2}`. -/
private theorem rhoKernel_le_row {μ : Measure ℂ} (hρ : ∀ z, 0 < massRadius μ z) (M : ℕ)
    (z ζ : ℂ) :
    rhoKernel μ M z ζ ≤
      (closedBall z (massRadius μ z / 2)).indicator
          (fun ζ ↦ ENNReal.ofReal (2 / massRadius μ z) * ENNReal.ofReal ‖ζ - z‖⁻¹) ζ +
        ENNReal.ofReal 3 * (ENNReal.ofReal ((massRadius μ ζ ^ 2)⁻¹) *
          ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-(M : ℝ)))) := by
  …

/-- **Row integral of `rhoKernel`**: `∫ k(z, ζ) dm(ζ) ≤ 4π + 3 ∫ (1 + |ζ - z|/ρ(ζ))^{-M} dσ(ζ)`. -/
private theorem lintegral_rhoKernel_row {μ : Measure ℂ} (hρ : ∀ z, 0 < massRadius μ z) (M : ℕ)
    (z : ℂ) :
    ∫⁻ ζ, rhoKernel μ M z ζ ≤ ENNReal.ofReal (4 * Real.pi) +
      ENNReal.ofReal 3 *
        ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-(M : ℝ))) ∂(sigmaMeasure μ) := by
  …

/-- **Column integral of `rhoKernel`**: `∫ k(z, ζ) dm(z) = 2π/(M - 1)`. -/
private theorem lintegral_rhoKernel_col {μ : Measure ℂ} (hρ : ∀ z, 0 < massRadius μ z) {M : ℕ}
    (hM : 2 ≤ M) (ζ : ℂ) :
    ∫⁻ z, rhoKernel μ M z ζ = ENNReal.ofReal (2 * Real.pi / (M - 1)) := by
  …

/-- **Schur bounds for `rhoKernel`**: for `M` large (depending only on `Cd`) the row and column
integrals of `k` are bounded by a constant `B = B(Cd, M)`. -/
theorem lintegral_rhoKernel_le (Cd : ℝ≥0) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ B : ℝ, 0 < B ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      (∀ z, ∫⁻ ζ, rhoKernel μ M z ζ ≤ ENNReal.ofReal B) ∧
        ∀ ζ, ∫⁻ z, rhoKernel μ M z ζ ≤ ENNReal.ofReal B := by
  …

/-! ## Row and column bounds on `(ℂ, σ)` (§4.7) -/

/-- Pointwise bound behind the column integral of `k(z, ζ) ρ(ζ)²` on `(ℂ, σ)`. -/
private theorem rhoKernel_sigma_le_col {μ : Measure ℂ} (hρ : ∀ z, 0 < massRadius μ z) {M : ℕ}
    {Ac η : ℝ}
    (hcomp : ∀ z ζ, massRadius μ z ≤ Ac * massRadius μ ζ * (1 + qdist μ z ζ) ^ η)
    (z ζ : ℂ) :
    ENNReal.ofReal ((massRadius μ z ^ 2)⁻¹) *
        (rhoKernel μ M z ζ * ENNReal.ofReal (massRadius μ ζ ^ 2)) ≤
      ENNReal.ofReal (Ac ^ 2 * ((1 + ‖z - ζ‖ / massRadius μ ζ) ^ (-((M : ℝ) - 2 * η)) /
        (‖z - ζ‖ * massRadius μ ζ))) := by
  …

/-- **Schur bounds on `(ℂ, σ)`** for the kernel `K(z, ζ) = k(z, ζ) ρ(ζ)²` (`k = rhoKernel`), which
satisfies `∫ k(z, ζ) F(ζ) dm(ζ) = ∫ K(z, ζ) F(ζ) dσ(ζ)`: for `M` large (depending only on `Cd`;
`M > 2η + 1` with `η` from `massRadius_comparison`) the row and column integrals of `K` with
respect to `σ` are bounded by a constant `B = B(Cd, M)`. -/
theorem lintegral_rhoKernel_sigma_le (Cd : ℝ≥0) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ B : ℝ, 0 < B ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      (∀ z, ∫⁻ ζ, rhoKernel μ M z ζ * ENNReal.ofReal (massRadius μ ζ ^ 2) ∂(sigmaMeasure μ) ≤
          ENNReal.ofReal B) ∧
        ∀ ζ, ∫⁻ z, rhoKernel μ M z ζ * ENNReal.ofReal (massRadius μ ζ ^ 2) ∂(sigmaMeasure μ) ≤
          ENNReal.ofReal B := by
  …

/-! ## Local integrability (§4.5 Step 4, §4.8 (σ4)) -/

/-- Hölder on a set of finite measure: `L^p(ν) ⊂ L¹(ν|K)` when `ν K < ∞`.  (Copied from the
proof of `OC.lintegral_lt_top_of_eLpNorm_volume`, `OrtegaCerdaMultipliers/ModelKernels.lean`, with
`volume` replaced by a general measure `ν`.) -/
private theorem lintegral_lt_top_of_eLpNorm {ν : Measure ℂ} {g : ℂ → ℝ≥0∞}
    (hg : AEStronglyMeasurable g ν) {K : Set ℂ} (hK : ν K < ∞)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hfin : eLpNorm g p ν < ∞) :
    ∫⁻ z in K, g z ∂ν < ∞ := by
  …

/-- `L^p(σ) ⊂ L¹_loc(dm)`: for `g` with `‖g‖_{L^p(σ)} < ∞` (`p ≥ 1`), `∫_K g dm < ∞` on compacts. -/
private theorem setLIntegral_lt_top_of_eLpNorm_sigma {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {g : ℂ → ℝ≥0∞} (hg : AEStronglyMeasurable g volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hfin : eLpNorm g p (sigmaMeasure μ) < ∞) {K : Set ℂ}
    (hK : IsCompact K) : ∫⁻ z in K, g z < ∞ := by
  …

/-! ## The kernel operator (§4.5, §4.8) -/

/-- Pointwise domination of the integrand of the solution operator:
`|H(z,ζ)/(π(z - ζ))| |f(ζ)| ≤ (A/π) e^{φ(z)} k(z, ζ) |f(ζ)| e^{-φ(ζ)} ρ(ζ)`. -/
private theorem kernel_enorm_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hρ : ∀ z, 0 < massRadius μ z)
    {M : ℕ} {A : ℝ} {H : ℂ → ℂ → ℂ}
    (hHb : ∀ z ζ, ‖H z ζ‖ ≤ A * Real.exp (φ z - φ ζ) / (1 + dist z ζ / massRadius μ ζ) ^ M)
    (hA : 0 ≤ A) (f : ℂ → ℂ) (z ζ : ℂ) :
    ‖H z ζ / ((Real.pi : ℂ) * (z - ζ))‖ₑ * ‖f ζ‖ₑ ≤
      ENNReal.ofReal (A / Real.pi * Real.exp (φ z)) *
        (rhoKernel μ M z ζ * ‖f ζ * ((Real.exp (-φ ζ) * massRadius μ ζ : ℝ) : ℂ)‖ₑ) := by
  …

/-- Local integrability of `f` from the finiteness of `∫⁻_K ‖f e^{-φ} ρ‖ₑ` on compact sets. -/
private theorem kernel_operator_core_locInt {φ : ℂ → ℝ} {μ : Measure ℂ} (hφc : Continuous φ)
    (hρ : ∀ z, 0 < massRadius μ z) {f : ℂ → ℂ} (hf : AEStronglyMeasurable f volume)
    (hFl : ∀ K : Set ℂ, IsCompact K →
      ∫⁻ z in K, ‖f z * (Real.exp (-φ z) * massRadius μ z : ℝ)‖ₑ < ∞) :
    LocallyIntegrableOn f univ := by
  …

/-- Integrability of the kernel integral over compact sets, from that of `TF`. -/
private theorem kernel_operator_core_loc {φ : ℂ → ℝ} (hφc : Continuous φ) {A : ℝ}
    (hAπ : 0 ≤ A / Real.pi) {H : ℂ → ℂ → ℂ} {f : ℂ → ℂ} {TF : ℂ → ℝ≥0∞}
    (hKP : ∀ z, ∫⁻ ζ, ‖H z ζ / ((Real.pi : ℂ) * (z - ζ))‖ₑ * ‖f ζ‖ₑ ≤
      ENNReal.ofReal (A / Real.pi * Real.exp (φ z)) * TF z)
    (hTF : ∀ K : Set ℂ, IsCompact K → ∫⁻ z in K, TF z < ∞) :
    ∀ K ⊆ (univ : Set ℂ), IsCompact K →
      ∫⁻ z in K, ∫⁻ ζ in univ, ‖H z ζ / ((Real.pi : ℂ) * (z - ζ))‖ₑ * ‖f ζ‖ₑ < ∞ := by
  …

/-- **The core of the kernel operator**, for a measure `ν ≪ dm` on which the positive operator
`G ↦ ∫ k(·, ζ) G(ζ) dm(ζ)` is bounded on every `L^p(ν)` (`hT`) and `L^p(ν) ⊂ L¹_loc(dm)` (`hL`). -/
private theorem kernel_operator_core {φ : ℂ → ℝ} {μ : Measure ℂ} (hφc : Continuous φ)
    (hρ : ∀ z, 0 < massRadius μ z) {M : ℕ} {A B : ℝ} {ν : Measure ℂ} (hν : ν ≪ volume)
    (hT : ∀ G : ℂ → ℝ≥0∞, AEMeasurable G volume → ∀ p : ℝ≥0∞, 1 ≤ p →
      eLpNorm (fun z ↦ ∫⁻ ζ, rhoKernel μ M z ζ * G ζ) p ν ≤ ENNReal.ofReal B * eLpNorm G p ν)
    (hL : ∀ g : ℂ → ℝ≥0∞, AEStronglyMeasurable g volume → ∀ p : ℝ≥0∞, 1 ≤ p →
      eLpNorm g p ν < ∞ → ∀ K : Set ℂ, IsCompact K → ∫⁻ z in K, g z < ∞)
    {H : ℂ → ℂ → ℂ} (hHm : Measurable (Function.uncurry H))
    (hHd : ∀ ζ, Differentiable ℂ (fun z ↦ H z ζ)) (hH1 : ∀ ζ, H ζ ζ = 1)
    (hHb : ∀ z ζ, ‖H z ζ‖ ≤ A * Real.exp (φ z - φ ζ) / (1 + dist z ζ / massRadius μ ζ) ^ M)
    {f : ℂ → ℂ} (hf : AEStronglyMeasurable f volume)
    (hadm : ∃ p : ℝ≥0∞, 1 ≤ p ∧
      eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p ν < ∞) :
    IsWeakDbarSol univ (fun z ↦ ∫ ζ, H z ζ / ((Real.pi : ℂ) * (z - ζ)) * f ζ) f ∧
      ∀ p : ℝ≥0∞, 1 ≤ p →
        eLpNorm (fun z ↦ (∫ ζ, H z ζ / ((Real.pi : ℂ) * (z - ζ)) * f ζ) *
            (Real.exp (-φ z) : ℝ)) p ν ≤
          ENNReal.ofReal (A / Real.pi * B) *
            eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p ν := by
  …

/-- **The kernel operator** (the analogue of `OC.plane_kernel_operator` with the weight
`e^{-φ} ρ`): a kernel `H` as in `exists_dbar_kernel`, with `M ≥ M₀(Cd)`, gives a solution of
`∂̄u = f` with `‖u e^{-φ}‖_p ≤ C ‖f e^{-φ} ρ‖_p` for every `p ∈ [1, ∞]`. -/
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
              C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume := by
  …

/-- **The kernel operator in `L^p(σ)`**: the same operator as in `dbar_kernel_operator`, with the
admissibility hypothesis and both norms taken with respect to `σ = sigmaMeasure μ` (Schur test on
`(ℂ, σ)` with the kernel `k(z, ζ) ρ(ζ)²`, `lintegral_rhoKernel_sigma_le`). -/
theorem dbar_kernel_operator_sigma (Cd : ℝ≥0) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ A : ℝ, ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ),
      IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ H : ℂ → ℂ → ℂ, Measurable (Function.uncurry H) →
        (∀ ζ, Differentiable ℂ (fun z ↦ H z ζ)) → (∀ ζ, H ζ ζ = 1) →
        (∀ z ζ, ‖H z ζ‖ ≤ A * Real.exp (φ z - φ ζ) / (1 + dist z ζ / massRadius μ ζ) ^ M) →
      ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
        (∃ p : ℝ≥0∞, 1 ≤ p ∧
          eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p
            (sigmaMeasure μ) < ∞) →
        IsWeakDbarSol univ (fun z ↦ ∫ ζ, H z ζ / ((Real.pi : ℂ) * (z - ζ)) * f ζ) f ∧
          ∀ p : ℝ≥0∞, 1 ≤ p →
            eLpNorm (fun z ↦ (∫ ζ, H z ζ / ((Real.pi : ℂ) * (z - ζ)) * f ζ) *
                (Real.exp (-φ z) : ℝ)) p (sigmaMeasure μ) ≤
              C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p
                (sigmaMeasure μ) := by
  …

/-! ## Theorem C (§4.6, §4.9) -/

/-- **Theorem C, uniform form**: the constant depends only on the doubling constant of `Δφ`.
(This is what the proof gives and what §4 uses, for the translated weights `φ_x`.) -/
theorem theoremC_uniform (Cd : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
      (∃ p : ℝ≥0∞, 1 ≤ p ∧
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume < ∞) →
      ∃ u : ℂ → ℂ, IsWeakDbarSol univ u f ∧ ∀ p : ℝ≥0∞, 1 ≤ p →
        eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℝ)) p volume ≤
          C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume := by
  …

/-- **Theorem C** (paper, pp. 867 and 885).  There is a solution `u` of `∂̄u = f` with
`‖u e^{-φ}‖_{L^p(ℂ)} ≲ ‖f e^{-φ} ρ‖_{L^p(ℂ)}` for every `1 ≤ p ≤ ∞`.  The solution is given by a
linear operator, so one `u` works for all `p` at once. -/
theorem theoremC (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
      (∃ p : ℝ≥0∞, 1 ≤ p ∧
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume < ∞) →
      ∃ u : ℂ → ℂ, IsWeakDbarSol univ u f ∧ ∀ p : ℝ≥0∞, 1 ≤ p →
        eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℝ)) p volume ≤
          C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume := by
  …

/-- **Theorem C in `L^p(σ)`, uniform form** (used by Proposition 28 for the translated weights):
`‖u e^{-φ}‖_{L^p(σ)} ≤ C ‖f e^{-φ} ρ‖_{L^p(σ)}` for every `p ∈ [1, ∞]`, one `u` for all `p`, with
`C` depending only on the doubling constant.  (Not a corollary of `theoremC_uniform`: passing
from `dm` to `dσ` would change the weight in a `p`-dependent way.) -/
theorem theoremC_sigma_uniform (Cd : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
      (∃ p : ℝ≥0∞, 1 ≤ p ∧ eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p
        (sigmaMeasure μ) < ∞) →
      ∃ u : ℂ → ℂ, IsWeakDbarSol univ u f ∧ ∀ p : ℝ≥0∞, 1 ≤ p →
        eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℝ)) p (sigmaMeasure μ) ≤
          C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p
            (sigmaMeasure μ) := by
  …

end MMO
```

---

## 6. Interface: needed from other modules

- **M00** (`Defs.lean`, `Basic.lean`): `IsDoublingWeight` (fields `weight`, `doubling`), `IsDoublingWith`,
  `massRadius`, `sigmaMeasure`, `rhoBall`, `qdist`, `IsWeakDbarSol`.
- **M02** (`Doubling/Basic.lean`): uses `IsDoublingWeight.isDoublingMeasure` (§4.2, §4.5), `IsDoublingMeasure.massRadius_pos`
  (§4.1, §4.4, §4.7), `.lipschitzWith_massRadius` (§4.2, §4.4), `.continuous_massRadius` (§4.5, §4.8),
  `continuous_massRadius_any` (§4.3, §4.7), `massRadius_comparison` (second conjunct at `(ζ, z)`, §4.7).
- **M03** (`Integrals.lean`): uses `lemma5b_sigma` (second conjunct, `qdist μ ζ z`, §4.4).
- **M09** (`Peak.lean`): uses `theorem18_strong Cd 1 one_pos M` (decay and lower bound, §4.2).
- **OC** (vendored, `ModelKernels.lean`, `Foundations/Polar.lean`): uses `OC.isWeakDbarSol_kernel` (§4.5, §4.8 Step 4),
  `OC.schur_test_le_max` (§4.5, §4.8 Step 2), `OC.lintegral_lt_top_of_eLpNorm_volume` (§4.5 Step 4, §4.8 σ4),
  `OC.lintegral_inv_norm_sub_le` (§4.4 rows), `OC.lintegral_comp_norm_sub` (§4.4 columns, §4.7). Their statements,
  identical to the vendored files:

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

theorem OC.lintegral_comp_norm_sub (a : ℂ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z : ℂ, F ‖z - a‖ =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * F s
```

(`ModelKernels.lean:759`, `:144`, `:1071`, `Foundations/Polar.lean:291`, `:193`.)

---

## 7. Implementation notes

- **Imports.** `TheoremC.lean` imports `MarcoMassanedaOrtega.Peak` (M09), which brings `Local`, `Integrals`,
  `Doubling/Basic` and `MarcoMassanedaOrtega.Bridge` (vendored `OC`); nothing else is needed.
- **`Measurable.find`.** It needs `DecidablePred`; use `Classical.decPred`.
  Signature: `Measurable.find {f : ℕ → α → β} {p : ℕ → α → Prop} [∀ n, DecidablePred (p n)] (hf : ∀ n, Measurable (f n))
  (hp : ∀ n, MeasurableSet {x | p n x}) (h : ∀ x, ∃ n, p n x) : Measurable fun x ↦ f (Nat.find (h x)) x`.
- **The diagonal.** `H(z,z) = 1` and `1/(π(z − z)) = 0` in Lean, so the integrand is `0` there. The pointwise bounds
  hold off the diagonal, and the diagonal is null for each fixed `z`.
- **Order of `rpow`.** `lemma5b_sigma` uses `((1 + qdist) ^ (-m))` with `m : ℝ`. Convert with `Real.rpow_neg`
  (base `≥ 0`) and `Real.rpow_natCast`.
- **Structure of the file.** §4.4 (Schur bounds) is pure measure theory on `(ℂ, volume)` plus Lemma 5(b). It can be
  proved before M09 is implemented. §4.5 is formal given §4.3–4.4 and the OC lemmas.
- **Sharing between the two operators.** Prove once, as private lemmas: (i) the pointwise domination of §4.5 Step 1
  (it does not involve the measure of the norms); (ii) the radial integral
  `∫⁻ ofReal((1 + |z−ζ|/s)^{−a}/(|z−ζ|s)) dm(z) = ofReal(2π/(a − 1))` for real `a > 1`, `s > 0` (used by §4.4 with
  `a = M` and by §4.7 with `a = M − 2η`); (iii) the private lemma `lintegral_lt_top_of_eLpNorm_sigma` (§4.8, σ4). Then
  `dbar_kernel_operator_sigma` differs from `dbar_kernel_operator` only in the Schur bounds and in the use of (iii)
  instead of `OC.lintegral_lt_top_of_eLpNorm_volume`.
- **`M₀` of the `σ`-version.** `lintegral_rhoKernel_sigma_le` returns `M₀' = max(M₀, ⌊2η⌋₊ + 2)`; the `M₀` of
  `lintegral_rhoKernel_le` must be obtained first (it is used for the rows).

### 7.1 Implementation record (worktree `im-thmc`, 2026-11-04)

`TheoremC.lean` is fully proved (no `sorry`, no warnings). `#print axioms`: `exists_rhoBall_cover`,
`measurable_rhoKernel`, `lintegral_rhoKernel_le`, `lintegral_rhoKernel_sigma_le`, `dbar_kernel_operator`
and `dbar_kernel_operator_sigma` depend only on `propext`, `Classical.choice`, `Quot.sound`;
`exists_dbar_kernel`, `theoremC`, `theoremC_uniform`, `theoremC_sigma_uniform` in addition on `sorryAx`,
coming only from the upstream `theorem18_strong` (M09, being proved in parallel). No frozen statement
was changed and none has unused hypotheses.

**Deviations from §4 and auxiliary lemmas** (all `private` in `TheoremC.lean`).
- **Order.** `theoremC_uniform` is placed before `theoremC` (which is now a two-line corollary);
  `exists_dbar_kernel` keeps its place after `exists_rhoBall_cover`.
- **§4.2.** As in the blueprint (`Measurable.find` under `classical` unifies directly with `uncurry H`;
  no `convert` needed). `ρ(ζ) ≥ ρ(λ)/2` uses `massRadius_le_add_dist` (valid for every measure)
  instead of `lipschitzWith_massRadius`. The normalisation `P(η) = 1` of `theorem18_strong` is not used.
- **Change of measure.** `lintegral_sigmaMeasure : ∫ g dσ = ∫ ρ⁻² g dm` for *every* `g`
  (`lintegral_withDensity_eq_lintegral_mul_non_measurable`, the density being finite and measurable,
  `measurable_sigmaDensity`). Hence no measurability of integrands is needed in §4.4 (rows), §4.7 and
  §4.8 Step 1' (no measurable modification of `Fₑ`).
- **§4.4 rows.** One pointwise bound `rhoKernel_le_row`:
  `k(z,ζ) ≤ 1_{D̄(z,ρ(z)/2)}(ζ)·(2/ρ(z))|ζ − z|⁻¹ + 3ρ(ζ)⁻²(1 + qdist μ ζ z)^{−M}` (both Lipschitz
  directions from `massRadius_le_add_dist`), then `lintegral_rhoKernel_row` integrates it
  (`lintegral_add_left`, `lintegral_indicator`, `OC.lintegral_inv_norm_sub_le` with `c = w = z`).
- **§4.4 columns and §4.7 columns: the radial integral without substitutions.**
  `lintegral_Ioi_one_add_div_rpow : ∫_{t>0} (1 + t/s)^{−a}/s dt = 1/(a − 1)` (`a > 1`) by the FTC on
  `(0, ∞)` with the antiderivative `−(1 + t/s)^{1−a}/(a − 1)` (`integral_Ioi_of_hasDerivAt_of_nonneg'`,
  integrability from `integrableOn_Ioi_deriv_of_nonneg'`, limit from `tendsto_rpow_neg_atTop`);
  `lintegral_radial_eq` (equality, real `a > 1`) then follows from `OC.lintegral_comp_norm_sub`. It is
  used with `a = M` (`lintegral_rhoKernel_col`, via `rhoKernel_eq`, the `rpow` form of `k`) and with
  `a = M − 2η` (`rhoKernel_sigma_le_col` is the pointwise bound of step 3 of §4.7). Constants exactly as
  in §3: `M₀ = max(2, ⌈m₀^σ⌉₊)`, `B = 4π + 3C_σ + 2π`; `M₀' = max(M₀, ⌊2η⌋₊ + 2)`,
  `B' = max(B, 2πA_c²/(M − 2η − 1))`.
- **(σ4) simplified.** `setLIntegral_lt_top_of_eLpNorm_sigma`: on a compact `K`, `ρ ≤ R` gives
  `∫_K g dm ≤ R² ∫_K g dσ` (pointwise `1 ≤ R²ρ⁻²`, `setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable`),
  and `∫_K g dσ < ∞` by Hölder on `(K, σ)` with `σ(K) < ∞` (`IsDoublingMeasure.sigmaMeasure_ball_lt_top`).
  The Hölder step is `lintegral_lt_top_of_eLpNorm`, a copy of the proof of
  `OC.lintegral_lt_top_of_eLpNorm_volume` for a general measure `ν` with `ν K < ∞`. No
  `eLpNorm_smul_measure_of_ne_zero` and no case `p₀ = ∞` are needed.
- **One core lemma for both operators.** `kernel_operator_core` is §4.5 for an arbitrary measure
  `ν ≪ dm`, with two abstract hypotheses: (i) `G ↦ ∫ k(·,ζ)G(ζ) dm(ζ)` maps `L^p(ν)` to `L^p(ν)` with
  norm `≤ B` for all `p ≥ 1` (for AEMeasurable `G`), and (ii) `L^p(ν) ⊂ L¹_loc(dm)`. Its proof is
  `OC.plane_kernel_operator` with `planeModel` replaced by `rhoKernel`; the pointwise domination of
  Step 1 is `kernel_enorm_le`. `dbar_kernel_operator` instantiates it with `ν = dm` (Schur on
  `(ℂ, dm)`, `OC.lintegral_lt_top_of_eLpNorm_volume`), `dbar_kernel_operator_sigma` with `ν = σ`
  (Schur on `(ℂ, σ)` with `k(z,ζ)ρ(ζ)²` after the change of measure, and (σ4)). The constant is
  `C = (A/π · B).toNNReal`; `max A 1` is unnecessary because `1 ≤ A` follows from the hypotheses
  (`‖H(ζ,ζ)‖ = 1`), and for `A < 1` the statement is vacuous.
- `SFinite (sigmaMeasure μ)` is not found by instance search (`sigmaMeasure` is a plain `def`):
  `have : SFinite (sigmaMeasure μ) := by unfold sigmaMeasure; infer_instance`.

No new [NOTEBOOK] entries about the paper were found beyond those of §1.
