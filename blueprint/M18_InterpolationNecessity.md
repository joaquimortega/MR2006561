# M18 — Necessary conditions for interpolation (§8: Theorem 44, Lemmas 45–46, the strict inequality)

**Lean file:** `MarcoMassanedaOrtega/InterpolationNecessity.lean` (all statements, proofs `sorry`). No provisional
definitions are needed. The paper's auxiliary sequence `Σ` is called `Γ` in Lean (`Σ` is a reserved token).

**Paper:** §8, pp. 908–910: "Let us start by proving the non-strict density inequality. By Theorem 35, it is enough
to consider the case p = 2", Theorem 44 and its proof, "Proof of the necessity part in Theorem B", Lemma 45,
Lemma 46, and the final density computation.

**Statements (Lean names):** `upperDensity_add_lowerDensity_le`, `encard_inter_rhoClosedBall_le_one`,
`exists_sparse_avoiding`, `corollary7_symm`, `theorem44`, `upperDensity_le_of_isInterpolating`, `lemma45`,
`lemma46`, `interpolation_necessity`.

**Depends on:**
- M00: `IsRegularWeight`, `densityMeasure`, `IsInterpolating`, `MemFock`, `fockNorm`, `seqNorm`, `densityQuot`,
  `upperDensity`, `lowerDensity`, `criticalDensity`, `rhoBall`, `rhoClosedBall`, `countRho`, `qdist`.
- M02 (final): `IsRegularWeight` fields `doublingWeight`, `doublingWith`; `IsDoublingWeight.isDoublingMeasure`;
  `IsDoublingMeasure.{massRadius_pos, measure_ball_pos, measure_ball_lt_top, lipschitzWith_massRadius,
  continuous_massRadius}`; `measure_rhoBall_bounds`, `massRadius_comparison`, `corollary3`.
- M03 (final): `isRhoSeparated_iff`, `IsRhoSeparatedWith.{mono, countable}`, `lemma6`, `corollary7`, `countRho_le`.
- Main statement: `theorem35` (M14, comparator).
- Other modules (exact statements in §3): M07 `fockNorm_top_le`, `norm_mul_exp_le_of_sphere`; M08 `upperDensity_smul`,
  `isRhoSeparated_smul_iff`; M11 `IsRegularWeight.const_mul`, `densityMeasure_const_mul`; M13 `lemma27a`,
  `IsInterpolating.exists_isInterpolatingWith`, `lemma33_uniform`; M14 `exists_net`; M16 `lemma40_density`.
- **Mathlib** (checked with `grep`): `Set.encard_union_eq`, `Set.encard_le_one_iff`, `ENNReal.add_div`,
  `ENNReal.iSup_add`, `ENNReal.lt_add_right`, `ENNReal.tsum_mono_subtype`, `ENNReal.tsum_set_const`,
  `ENNReal.summable_toReal`, `ENNReal.limsup_const_mul_of_ne_top`, `Filter.eventually_lt_of_lt_liminf`,
  `Filter.limsup_le_limsup`, `Filter.le_liminf_of_le`, `Monotone.map_limsup_of_continuousAt`, `zorn_subset`,
  `measure_biUnion_le`, `differentiableOn_tsum_of_summable_norm`, `differentiableOn_dslope`, `sub_smul_dslope`,
  `Complex.norm_le_of_forall_mem_frontier_norm_le` (maximum modulus; only inside M07's lemma), `smul_smul`,
  `ENNReal.ofReal_mul`.

**Used by:** M19 (`interpolation_necessity` and `upperDensity_le_of_isInterpolating` in `theoremB_regular`).

---

## 1. The paper

**p. 908.** "Let us start by proving the non-strict density inequality. By Theorem 35, it is enough to consider the
case `p = 2`."

**Theorem 44.** "If `Λ ∈ Int F²_φ` then `D⁺_{Δφ}(Λ) ≤ 1/2π`."
*Proof.* "Given `ε > 0`, take a net `S` associated to `(1+2ε)φ`, as described in Lemma 37. Lemma 38 implies that
`S ∈ Samp F²_{(1+ε)φ}`, and by Lemma 40, there exists `t₀ > 0` such that
`n_Λ(z, tρ(z)) ≤ (1+ε) n_S(z, (t+ε(t))ρ(z))`, `z ∈ ℂ, t ≥ t₀`. Since `S` is a net of density `(1+2ε)/2π`, the radius
`t₀` can be taken so that for `t ≥ t₀` `n_S(z, (t+ε(t))ρ(z)) ≤ ((1+3ε)/2π) μ(D^{t+ε(t)}(z))`. This and Corollary 10
give the result."

**Proof of the necessity part in Theorem B (pp. 908–910).** "Assume that `Λ ∈ Int F^p_φ`. We know that
`D⁺_{Δφ}(Λ) ≤ 1/2π`. In order to see that `D⁺_{Δφ}(Λ) < 1/2π` consider, given `ε > 0`, a net `Σ` associated to `2εφ`
such that `Z := Λ ∪ Σ` is `ρ`-separated."

**Lemma 45 (p. 909).** "Denote `Z = {z_k}_k`. For every `m ∈ ℕ` and `ε > 0` there exist `C > 0` and functions
`f_k ∈ F^∞_φ` such that (a) `f_k(z_k) = 1`. (b) `f_k(z_j) = 0` for all `z_j ∈ D^{1/ε}(z_k)`.
(c) `|f_k(z)| ≤ CM(Λ)e^{φ(z)−φ(z_k)} 1/(1+d^m_φ(z, z_k))`. (d) `‖f_k‖_{F^∞_φ} ≤ CM(Λ)e^{−φ(z_k)}`."
*Proof.* "Assume first that `z_k = λ_k ∈ Λ`. By hypothesis there exists `g_k ∈ F^p_φ ⊂ F^∞_φ` with `g_k(λ_k) = 1`,
`g(λ_j) = 0`, and `‖g_k‖_{F^∞_φ} ≤ M(Λ)e^{−φ(λ_k)}`. Since `Λ` plus a finite number of points is still in
`Int F^p_φ` (Lemma 33), we can take `g_k` so that moreover `g_k(σ_j) = 0` if `|λ_k − σ_j| ≤ (1/ε)ρ(λ_k)` and
`g_k(c_j) = 0`, `j = 1,…,M`, where `c_j = λ_k + 2δρ(λ_k)e^{j2πi/M}` and `δ > 0` is taken so that the balls
`{B(λ, 10δ)}_λ` are pairwise disjoint. By construction of the nets there exists `C` independent of `z` and `ε` such
that `#Σ ∩ D^{1/ε}(z) ≤ C` for any `Σ` net of density `ε/π`. Then define
`f_k(z) = (2δ)^{−M} g_k(z)/((z−c_1)⋯(z−c_M)) ρ^M(z_k)`. It is clear that `f_k ∈ F^∞_φ` satisfies (a) and (b). For
`z ∉ ⋃_{j=1}^M D^δ(c_j)`, `|f_k(z)| ≤ C|g_k(z)|(ρ(z_k)/|z−z_k|)^M ≤ CM(Λ)e^{φ(z)−φ(z_k)}(ρ(z_k)/|z−z_k|)^M`, and the
estimate follows from Lemma 4. For `z ∈ D^δ(c_j)` we have `|f_k(z)| ≤ C|g_k(z)/(z−c_j)|ρ(z_k)`. Estimating like in
(iii) in the proof of Theorem 18 we get `|f_k(z)| ≤ CM(Λ)e^{φ(z)−φ(z_n)}`, as desired. In case `z_k = σ_k ∈ Σ`, use
again that `Λ` plus one point is `F²_φ`-interpolating and start with `g_k ∈ F²_φ ⊂ F^∞_φ` such that `g_k(σ_k) = 1`,
`g_k(λ_j) = 0` for all `j`. Then proceed as before."

**Lemma 46 (pp. 909–910).** "`Z ∈ Int F^∞_φ`."
*Proof.* "Given `v = {v_k} ∈ ℓ^∞_φ(Z)` consider the pseudo-extension `E(v)(z) = Σ_k v_k f_k(z)`. … By (c) above and
Lemma 6 … `e^{−φ(z)}|E(v)(z)| ≲ Σ_k |v_k|e^{−φ(z_k)} 1/(1+d^M_φ(z,z_k)) ≲ ‖v‖_{ℓ^∞_φ(Z)}`. Let `R` denote the restriction
operator from `F^∞_φ` to `ℓ^∞_φ(Z)`. In order to see that `Z` is in `Int F^∞_{(1+ε)φ}` it will be enough to prove that
`‖RE − I‖_op < 1`, since then `(RE)^{−1} = I + Σ_{k≥1}(RE − I)^k` converges and `E(RE)^{−1}` defines an inverse to
`R`. By Lemma 45(b) and (c) `‖RE(v) − v‖ = ‖{Σ_{k≠j} v_k f_k(z_j)}_j‖ ≤ sup_j e^{−φ(z_j)} Σ_{k: z_j∉D^{1/ε}(z_k)}
|v_k||f_k(z_j)| ≤ CM(Λ)‖v‖ Σ_{k: z_j∉D^{1/ε}(z_k)} 1/d^m_φ(z_j, z_k)`. By Lemma 4 and Corollary 7, if `m` is large and
`ε` is small enough we have `‖RE(v) − v‖ ≤ 1/2‖v‖`, thus `‖RE − I‖_op < 1/2`, as desired."

**End of §8 (p. 910).** "By this lemma and the results above we have `D⁺_{Δφ}(Z) ≤ 1/2π`, i.e. for all `δ > 0` there
exists `s₀` such that for all `z` and `s > s₀`, `n_Λ(z, sρ(z)) + n_Σ(z, sρ(z)) ≤ (1/2π + δ)μ(D^s(z))`. By Lemma 37,
`D⁻_{Δφ}(Σ) = ε/π`, thus for all `δ > 0` there exists `t₀` such that for all `t > t₀`
`n_Σ(z, tρ(z)) ≥ (ε/π − δ)μ(D^t(z))`. This shows that for `δ > 0` and `s` large enough
`n_Λ(z, sρ(z)) ≤ ((1−2ε)/2π + 2δ)μ(D^s(z))`, hence `D⁺_{Δφ}(Λ) < 1/2π`."

### NOTEBOOK items found in §8

- **[NOTEBOOK N18-1, substantive (E)] Lemma 45: "`#Σ ∩ D^{1/ε}(z) ≤ C` independent of `z` and `ε`" is false, and the
  proof of Lemma 46 fails as written.** For `φ = |z|²` (`μ = 4 dm`, `ρ ≡ 1/(2√π)`), a net `Σ` for `2εφ` has density
  `2ε/2π = ε/π` w.r.t. `Δφ` and is separated at the scale `ρ_{2εμ} ≈ ε^{−1/2}ρ`; `D^{1/ε}(z)` has `μ`-mass `ε^{−2}`, so
  `#Σ ∩ D^{1/ε}(z) ≈ (ε/π)ε^{−2} = 1/(πε) → ∞`. Each point added by Lemma 33 multiplies the interpolation constant, so
  the constant `C` of Lemma 45(c) depends on `ε` (through `≈ 1/ε` added points), and in Lemma 46 the step "if `m` is
  large and `ε` small enough, `CM(Λ)Σ_{k: z_j ∉ D^{1/ε}(z_k)} d^{−m} ≤ 1/2`" is not justified: the tail decreases as
  `ε → 0` but the factor `C = C(ε)` may grow. **Fix (used here):** decouple the two roles of `ε`. Vanish only on
  `D̄^R(z_k)` for a radius `R` independent of the sparse sequence, and choose the sequence so sparse that each
  `D̄^R(z)` contains at most `N = 1` of its points. Then Lemma 45 adds at most `m + N + 1` points, its constant does
  not depend on `R` or on the sequence (`lemma45`: quantifiers `∀ Λ, ∃ C, ∀ Γ R`), and Lemma 46 chooses `R` from
  Corollary 7 *after* `C` (`lemma46`).
- **[NOTEBOOK N18-2 (G)] Existence and uniform separation of `Z = Λ ∪ Σ`.** "a net `Σ` associated to `2εφ` such that
  `Z := Λ ∪ Σ` is `ρ`-separated": Theorem 17 provides no avoidance of a given sequence, and Lemma 46 needs the
  separation constant of `Z` (in Lemma 33 and in Corollary 7) independent of `ε`, which a net for `2εφ` avoiding `Λ`
  at the scale `ρ_φ` would have to guarantee. Not proved in the paper.
- **[NOTEBOOK N18-3 (simplification)] The net is not needed.** Lemmas 45–46 use only: `Λ ∪ Σ` separated with a fixed
  constant, `Σ` sparse at scale `R`, and `D⁻_{Δφ}(Σ) > 0`. We take for `Σ` a maximal `3R'`-separated set, each point
  moved by `≤ ρ/2` to avoid `Λ` (pigeonhole), whose lower density is positive by a covering argument
  (`exists_sparse_avoiding`). The final inequality is then `D⁺(Λ) ≤ 1/2π − D⁻(Σ) < 1/2π` (superadditivity), with no
  `(1±ε)` bookkeeping.
- **[NOTEBOOK N18-4 (G)] Lemma 33 is used for varying sets.** In Lemma 45, Lemma 33 is applied to `Λ ∪ F_k` with the
  added points `F_k` depending on `k`; iterating Lemma 33 (whose constant is per set: "for all `ε > 0` there exists
  `C`" with `Λ` fixed) gives constants depending on the intermediate sets `Λ ∪ (part of F_k)`. One needs the uniform
  version (constant depending only on the class of the weight, the interpolation constant and the separation), which
  the same compactness proof gives. Interface `lemma33_uniform` (M13).
- **[NOTEBOOK N18-5 (G)] "By Theorem 35, it is enough to consider the case `p = 2`" (p. 908).** Theorem 35 gives
  `Int F^p_φ ⊆ Int F²_{(1+η)φ}`, not `Int F²_φ`; Theorem 44 for `(1+η)φ` yields `D⁺_{(1+η)Δφ}(Λ) ≤ 1/2π`, i.e.
  `D⁺_{Δφ}(Λ) ≤ (1+η)/2π` (density scaling), and then `η → 0`. Same in "By this lemma and the results above we have
  `D⁺_{Δφ}(Z) ≤ 1/2π`" (`Z ∈ Int F^∞_φ`).
- **[NOTEBOOK N18-6 (G)] Theorem 44: which `ρ`.** Lemma 40 is applied to the weight `(1+ε)φ`, so its `n(z, tρ(z))` and
  `D^t(z)` refer to `ρ_{(1+ε)φ}`, while "`S` is a net of density `(1+2ε)/2π`" refers to `Δφ` and `ρ_φ`. The comparison
  needs `D^±_{cμ} = c⁻¹D^±_μ`, which uses that densities do not change when `ρ` is replaced by a comparable radius
  function (coordinator's table §3c; M08 interface `upperDensity_smul`). Also `ε` appears in two roles in Lemma 40.
- **[NOTEBOOK N18-7 (T)] Theorem 44, last line.** "This and Corollary 10 give the result" should cite Lemma 11
  (`μ(D^{t+ε(t)}(z))/μ(D^t(z)) → 1` uniformly) (coordinator's B11).
- **[NOTEBOOK N18-8 (T)] Lemma 45.** (b) should exclude `j = k`; `g(λ_j) = 0` → `g_k(λ_j) = 0`; `B(λ, 10δ)` →
  `D^{10δ}(λ)`; `e^{φ(z)−φ(z_n)}` → `e^{φ(z)−φ(z_k)}`; "`Λ` plus one point is `F²_φ`-interpolating, start with
  `g_k ∈ F²_φ`" → `F^p_φ` (coordinator's B50); `M` denotes both the number of points `c_j` and the interpolation
  constant `M(Λ)`; the points `c_j` depend on `k` and must also avoid the points of `Σ` near `λ_k` (with the fix of
  N18-1, the circle of radius `(δ/2)ρ(z_k)` does, since `Z` is `δ`-separated).
- **[NOTEBOOK N18-9 (G)] Lemma 45, the estimate near `c_j`.** "Estimating like in (iii) in the proof of Theorem 18"
  does not apply verbatim (there the function is a multiplier with known modulus); for a general `g_k` one needs a
  local maximum principle with the weight: `|f(z)|e^{−φ(z)} ≤ C sup_{|w−z₀|=rρ(z₀)} |f(w)|e^{−φ(w)}` for `|z−z₀| ≤ rρ(z₀)`,
  `r ≤ 1` (from Lemma 13 and the maximum principle for `fe^{−H}`). Interface `norm_mul_exp_le_of_sphere` (M07).
- **[NOTEBOOK N18-10 (T)] Lemma 46.** `d^M_φ(z, z_k)` → `d^m_φ` and "`Z` is in `Int F^∞_{(1+ε)φ}`" → `Int F^∞_φ`
  (coordinator's B51). The Neumann series can be replaced by the elementary iteration `v_{n+1} = v_n − RE(v_n)`
  (no operator algebra).
- **[NOTEBOOK N18-11 (G)] End of §8.** "By Lemma 37, `D⁻_{Δφ}(Σ) = ε/π`": Lemma 37 gives `D⁻_{2εΔφ}(Σ) = 1/2π`; the
  conversion to `Δφ` is the density scaling of N18-6. With N18-3 this step disappears.
- **[NOTEBOOK N18-12] Lemma 45(c) with `d_φ`.** By the coordinator's B1 (Lemma 4(b) upper bound false), statements with
  `d_φ^m` should be read with `|z−z_k|/ρ(z_k)`; this is what we state (`qdist μ z_k z`), and only the lower bound
  `d_φ ≳ (|z−ζ|/ρ)^δ` is ever needed for decay.

## 2. Design decisions

1. **Weights.** All statements are for regular weights `IsRegularWeight φ w Cd K`, `μ = densityMeasure w`
   (README §2.7); the toolbox lemmas (Lemma 33, nets, Lemma 40) are only available in that class.
2. **Lemmas 45 and 46 are corrected** (N18-1): Lemma 45 has the quantifiers `∀ Λ δ m N, ∃ C, ∀ Γ R, ∀ z_k`, with the
   sparseness hypothesis `#(Γ ∩ D̄^R(z_k)) ≤ N` at the point considered; Lemma 46 has `∀ Λ δ N, ∃ R, ∀ Γ`. The decay
   in (c) is `(1 + |z − z_k|/ρ(z_k))^{−m}` (`qdist μ z_k z`; N18-12). Vanishing (b) is stated on all of `Λ ∖ {z_k}`
   (stronger than printed and true) and on `(Γ ∩ D̄^R(z_k)) ∖ {z_k}`. (d) is kept for faithfulness.
3. **The auxiliary sequence** (`exists_sparse_avoiding`) replaces the net (N18-3); its separation constant with `Λ` is
   independent of its sparseness (the order of choices is essential).
4. **Densities.** `upperDensity_add_lowerDensity_le` is the superadditivity used at the end; it holds for every
   measure. `upperDensity_le_of_isInterpolating` is Theorem 44 for all `p ∈ [1, ∞]` (via Theorem 35).
5. `corollary7_symm`: Corollary 7 with the decay measured at the summation point (`qdist μ a z`, the form produced by
   Lemma 45(c)); M03 only has the other form.

## 3. Interface: needed from other modules

Type-checked in a scratch file against the current scaffold.

```lean
/-- (M07, agent analytic) `F^p_φ ⊆ F^∞_φ` with a uniform constant (Lemma 19(a)). -/
theorem fockNorm_top_le (Cd : ℝ≥0) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ f : ℂ → ℂ, Differentiable ℂ f →
        fockNorm φ μ ∞ f ≤ ENNReal.ofReal C * fockNorm φ μ p f

/-- (M07, agent analytic) **Weighted local maximum principle** (Lemma 13 + maximum modulus for `f e^{-H}`). -/
theorem norm_mul_exp_le_of_sphere (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ (z₀ : ℂ) (r B : ℝ), 0 < r →
        r ≤ 1 → (∀ w ∈ sphere z₀ (r * massRadius μ z₀), ‖f w‖ * Real.exp (-φ w) ≤ B) →
        ∀ z ∈ closedBall z₀ (r * massRadius μ z₀), ‖f z‖ * Real.exp (-φ z) ≤ C * B

/-- (M08, agent regular) -/
theorem upperDensity_smul {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {c : ℝ}
    (hc : 0 < c) (Λ : Set ℂ) :
    upperDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * upperDensity μ Λ
theorem isRhoSeparated_smul_iff {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {c : ℝ} (hc : 0 < c) (Λ : Set ℂ) :
    IsRhoSeparated (ENNReal.ofReal c • μ) Λ ↔ IsRhoSeparated μ Λ

/-- (M11 or M08, agent regular) Scaling of regular weights. -/
theorem IsRegularWeight.const_mul {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) {c : ℝ} (hc : 0 < c) :
    ∃ K' : ℝ, IsRegularWeight (fun z ↦ c * φ z) (fun z ↦ c * w z) Cd K'
theorem densityMeasure_const_mul (w : ℂ → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    densityMeasure (fun z ↦ c * w z) = ENNReal.ofReal c • densityMeasure w

/-- (M13, agent weak) **Lemma 27(a).** -/
theorem lemma27a {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ} (hΛ : IsInterpolating φ (densityMeasure w) p Λ) :
    IsRhoSeparated (densityMeasure w) Λ

/-- (M13) Interpolation with constant `M` (a definition used only in the two statements below). -/
def IsInterpolatingWith (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (Λ : Set ℂ) (M : ℝ≥0) : Prop :=
  ∀ v : ℂ → ℂ, seqNorm φ p Λ v < ∞ → ∃ f : ℂ → ℂ, MemFock φ μ p f ∧ (∀ a ∈ Λ, f a = v a) ∧
    fockNorm φ μ p f ≤ M * seqNorm φ p Λ v

/-- (M13) The interpolation constant (closed graph / open mapping, p. 864). -/
theorem IsInterpolating.exists_isInterpolatingWith {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ}
    (hΛ : IsInterpolating φ (densityMeasure w) p Λ) :
    ∃ M : ℝ≥0, IsInterpolatingWith φ (densityMeasure w) p Λ M

/-- (M13) **Lemma 33, uniform form** (N18-4): adding one point at distance `≥ ηρ(z)` from a `δ`-separated `Λ` with
constant `M` gives constant `M' = M'(Cd, K, p, δ, η, M)`. -/
theorem lemma33_uniform (Cd : ℝ≥0) (K : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) {δ η : ℝ} (hδ : 0 < δ)
    (hη : 0 < η) (M : ℝ≥0) :
    ∃ M' : ℝ≥0, ∀ φ w : ℂ → ℝ, IsRegularWeight φ w Cd K → ∀ Λ : Set ℂ,
      IsRhoSeparatedWith (densityMeasure w) δ Λ → IsInterpolatingWith φ (densityMeasure w) p Λ M →
      ∀ z : ℂ, (∀ a ∈ Λ, η * massRadius (densityMeasure w) z ≤ dist z a) →
        IsInterpolatingWith φ (densityMeasure w) p (insert z Λ) M'

/-- (M14, agent incl) **Nets**: Theorem 17 + Lemma 37 + Lemma 38 (sampling part). -/
theorem exists_net {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K) :
    ∃ S : Set ℂ, IsRhoSeparated (densityMeasure w) S ∧
      upperDensity (densityMeasure w) S = criticalDensity ∧
      lowerDensity (densityMeasure w) S = criticalDensity ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ p : ℝ≥0∞, 1 ≤ p →
        IsSampling (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • densityMeasure w) p S

/-- (M16, agent incl) **Lemma 40 in density form** (Lemma 40 + Lemma 11; the form also used by Theorem 39). -/
theorem lemma40_density {ψ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hψ : IsRegularWeight ψ w Cd K)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {I S : Set ℂ}
    (hI : IsInterpolating (fun z ↦ (1 - ε) * ψ z) (ENNReal.ofReal (1 - ε) • densityMeasure w) 2 I)
    (hS : IsSampling ψ (densityMeasure w) 2 S) (hSsep : IsRhoSeparated (densityMeasure w) S) :
    upperDensity (densityMeasure w) I ≤ upperDensity (densityMeasure w) S ∧
      lowerDensity (densityMeasure w) I ≤ lowerDensity (densityMeasure w) S
```

**Notes for the providers.**
- `lemma40_density` from the printed Lemma 40: for `ε'' > 0` and `t ≥ t₀`,
  `(1−ε'')#(I ∩ D̄^t(z)) ≤ #(S ∩ D̄^{t+ε(t)}(z))`; divide by `μ(D^t(z))`, use
  `μ(D^{t+ε(t)}(z)) ≤ (1+η)μ(D^t(z))` (Lemma 11), take `sup_z`/`inf_z` and `limsup`/`liminf` (`t + ε(t) → ∞`,
  `Filter.Tendsto.limsup_comp_le_limsup`), then `ε'', η → 0`.
- `lemma33_uniform`: Beurling's `M(Λ ∪ {z}) ≤ (1 + 2M(Λ))/σ(z, Λ)` plus the uniform lower bound of `σ` by
  contradiction over sequences of weights in the class `(Cd, K)` and sets with constants `(δ, M)` (weak limits of
  M12, Proposition 28(b), Theorem 31 for the limit weight); `Λ = ∅` is allowed (peak functions).
- `norm_mul_exp_le_of_sphere`: Lemma 13 on `D^1(z₀)` gives a harmonic `h` with `|φ − φ(z₀) − h| ≤ A` there; with
  `Re H = h`, apply `Complex.norm_le_of_forall_mem_frontier_norm_le` to `f e^{−H}` on `ball z₀ (rρ(z₀))`; `C = e^{2A}`
  (independent of `r ≤ 1`).

## 4. Detailed proofs

Throughout, `(φ, w)` is regular with `(Cd, K)`, `μ := densityMeasure w`, `hμ : IsDoublingMeasure μ Cd`
(`hφ.doublingWeight.isDoublingMeasure hφ.doublingWith`), `ρ = massRadius μ`. Constants from M02 for `Cd`:
`A₂, δ₂ ∈ (0,1), η₂` (`massRadius_comparison`), `A₃, γ₃` (`corollary3`), `γ, A₁` (`measure_rhoBall_bounds`).

### 4.1 `upperDensity_add_lowerDensity_le` (any measure `μ`, `Λ ∩ Γ = ∅`)

Write `q_X(r, z) := densityQuot μ X r z`. For all `r, z`: `(Λ ∪ Γ) ∩ B = (Λ ∩ B) ∪ (Γ ∩ B)` is a disjoint union, so
`Set.encard_union_eq` and `ENNReal.add_div` give `q_{Λ∪Γ} = q_Λ + q_Γ`. Let `a(r) := ⨆_z q_Λ(r,z)`,
`b(r) := ⨅_z q_Γ(r,z)`, `u(r) := ⨆_z q_{Λ∪Γ}(r,z)`. Then `a(r) + b(r) = ⨆_z (q_Λ(r,z) + b(r))` (`ENNReal.iSup_add`)
`≤ ⨆_z (q_Λ(r,z) + q_Γ(r,z)) = u(r)`.
Let `L := liminf b`. For every `β < L` (so `β < ∞`), eventually `β < b(r)` (`Filter.eventually_lt_of_lt_liminf`),
hence eventually `a(r) + β ≤ u(r)`, and `limsup a + β = limsup (a + β) ≤ limsup u` (`Filter.limsup_le_limsup`; the
first equality by `Monotone.map_limsup_of_continuousAt` for `x ↦ x + β`, continuous as `β ≠ ∞`). Taking the
supremum over `β < L` (`ENNReal.add_iSup`-type argument; if `L = 0` use `β = 0`):
`limsup a + L ≤ limsup u`, i.e. `D⁺(Λ) + D⁻(Γ) ≤ D⁺(Λ ∪ Γ)`. ∎

### 4.2 `encard_inter_rhoClosedBall_le_one`

Given `Cd, R`, put `R₊ := max(R, 0)` and `R' := 2R₊A₂(1 + R₊)^{η₂} + 1 > 0`. Let `σ ≠ σ'` lie in
`Γ ∩ D̄^R(z)`, so `R ≥ 0` (else the disc is empty: `ρ > 0`). Then `|σ − σ'| ≤ 2Rρ(z)` and, by the second part of
`massRadius_comparison` (with `z`, `ζ := σ`, `qdist μ z σ ≤ R`), `ρ(z) ≤ A₂ρ(σ)(1+R)^{η₂}`. So
`|σ − σ'| ≤ 2RA₂(1+R)^{η₂}ρ(σ) < R' max(ρ(σ), ρ(σ'))`, contradicting `R'`-separation. Hence `Γ ∩ D̄^R(z)` is
a subsingleton and `encard ≤ 1` (`Set.encard_le_one_iff`). ∎

### 4.3 `exists_sparse_avoiding`

Let `Λ` be `δ`-separated.
1. **Counting.** `countRho_le Cd δ` gives `C₀`; put `N₀ := ⌊C₀⌋₊`, so `#(Λ ∩ D̄^1(z)) ≤ N₀` for all `z`.
2. **`δ'`.** `δ' := min(δ, 1/(12N₀ + 13))` (independent of `R`).
3. Fix `R`; `R₁ := max(R, 1)`.
4. **Maximal set.** By `zorn_subset` on `S := {A ⊆ ℂ : IsRhoSeparatedWith μ (3R₁) A}` (the condition is pairwise, so
   unions of chains stay in `S`; `∅ ∈ S`) there is a maximal `Σ₀ ∈ S`. *Covering:* for every `z` there is `σ ∈ Σ₀`
   with `|z − σ| < 3R₁ max(ρ(z), ρ(σ))` (if `z ∈ Σ₀` take `σ = z`; otherwise `insert z Σ₀ ∉ S` by maximality). Then
   `t := |z−σ|/ρ(z) < T₁ := (1 + 3R₁A₂)^{1/δ₂}`: if `ρ(σ) ≤ ρ(z)`, `t < 3R₁ ≤ T₁`; otherwise
   `ρ(σ) ≤ A₂ρ(z)(1+t)^{1−δ₂}` (`massRadius_comparison`), so `1 + t < (1 + 3R₁A₂)(1+t)^{1−δ₂}`, i.e.
   `(1+t)^{δ₂} < 1 + 3R₁A₂`.
5. **Moving the points.** For `σ ∈ Σ₀` consider the `N₀ + 1` candidates `σ + (j/(2(N₀+1)))ρ(σ)`, `j = 1, …, N₀+1`,
   mutually at distance `≥ ρ(σ)/(2(N₀+1))`, and `h_σ := ρ(σ)/(8(N₀+1))`. A point of `Λ` is within `h_σ` of at most one
   candidate; points of `Λ ∖ D^1(σ)` are at distance `≥ ρ(σ)/2 ≥ h_σ` from all candidates; `#(Λ ∩ D^1(σ)) ≤ N₀`.
   So some candidate `σ̃` has `|σ̃ − λ| ≥ h_σ` for all `λ ∈ Λ` (choice). Put `Γ := {σ̃ : σ ∈ Σ₀}`. Note
   `|σ̃ − σ| ≤ ρ(σ)/2` and `ρ(σ)/2 ≤ ρ(σ̃) ≤ (3/2)ρ(σ)` (Lipschitz).
6. **`Γ` is `R`-separated.** For `σ ≠ σ'` in `Σ₀`, with `M₀ := max(ρ(σ), ρ(σ'))`:
   `|σ̃ − σ̃'| ≥ 3R₁M₀ − M₀ = (3R₁ − 1)M₀ ≥ ((3R₁−1)/(3/2)) max(ρ(σ̃), ρ(σ̃')) ≥ R₁ max(ρ(σ̃),ρ(σ̃')) ≥ R max(…)`
   (`R₁ ≥ 1`). In particular `σ ↦ σ̃` is injective.
7. **`Λ ∩ Γ = ∅` and `Λ ∪ Γ` is `δ'`-separated.** `|σ̃ − λ| ≥ h_σ > 0`. Cross pairs:
   `|σ̃ − λ| ≥ ρ(σ)/(8(N₀+1)) ≥ ρ(σ̃)/(12(N₀+1))`, and `ρ(λ) ≤ ρ(σ̃) + |σ̃ − λ|`, so
   `max(ρ(σ̃), ρ(λ)) ≤ (12(N₀+1) + 1)|σ̃ − λ|`, i.e. `|σ̃ − λ| ≥ δ' max(ρ(σ̃), ρ(λ))`. Pairs in `Λ`: `δ ≥ δ'`; pairs in
   `Γ`: `R₁ ≥ 1 ≥ δ'`.
8. **Covering by `Γ`.** For every `w` there is `γ ∈ Γ` with `|w − γ| ≤ T₂ρ(w)`, `T₂ := T₁ + A₂(1+T₁)^{1−δ₂}/2`
   (steps 4–5 and `ρ(σ) ≤ A₂ρ(w)(1+T₁)^{1−δ₂}`). By `corollary3` with `r := T₃ := max(T₂, 1)`:
   `ρ(w) ≤ A₃T₃^{γ₃}ρ(γ)`, so `w ∈ D^{T₄}(γ)` with `T₄ := T₂A₃T₃^{γ₃} + 1`.
9. **Positive lower density.** Let `t ≥ t₀ := max(1, (2T₂A₂)^{1/δ₂})` and `w ∈ D^t(z)`, `γ` as in step 8. Then
   `ρ(w) ≤ A₂ρ(z)(1+t)^{1−δ₂} ≤ A₂2^{1−δ₂}t^{1−δ₂}ρ(z)`, so `|γ − z| ≤ tρ(z) + T₂ρ(w) ≤ 2tρ(z)`. Hence
   `D^t(z) ⊆ ⋃_{γ ∈ Γ ∩ D̄^{2t}(z)} D^{T₄}(γ)`, and with `K₄ := A₁ max(T₄^γ, T₄^{1/γ})` (`measure_rhoBall_bounds`) and
   `Γ` countable (`IsRhoSeparatedWith.countable`):
   `μ(D^t(z)) ≤ Σ_{γ∈Γ∩D̄^{2t}(z)} μ(D^{T₄}(γ)) ≤ #(Γ ∩ D̄^{2t}(z)) · ofReal K₄` (`measure_biUnion_le`,
   `ENNReal.tsum_set_const`). Doubling: `μ(D^{2t}(z)) ≤ Cd μ(D^t(z))`. Since `μ(D^t(z)) ∈ (0, ∞)`:
   `densityQuot μ Γ (2t) z ≥ ofReal(1/(Cd K₄))`. So `⨅_z densityQuot μ Γ r z ≥ ofReal(1/(Cd K₄))` for all `r ≥ 2t₀`,
   and `lowerDensity μ Γ ≥ ofReal(1/(Cd K₄)) > 0` (`Filter.le_liminf_of_le`). ∎

### 4.4 `corollary7_symm`

Let `m₀⁷` come from `corollary7 Cd δ`; put `m₀ := m₀⁷/δ₂`. Given `m ≥ m₀`, `ε > 0`: `m' := δ₂m ≥ m₀⁷`,
`ε' := ε/(2A₂)^m`, `R₇` from `corollary7` (`m'`, `ε'`), and `R := max(1, (2A₂ max(R₇, 1))^{1/δ₂})`.
Let `a ∈ Λ` with `Rρ(a) ≤ |z − a|`; `q := |z−a|/ρ(a) ≥ R ≥ 1`, `Q := qdist μ z a = |z−a|/ρ(z)`.
- `massRadius_comparison` at `(a, z)`: `ρ(z) ≤ A₂ρ(a)(1+q)^{1−δ₂}`, so `Q ≥ q/(A₂(1+q)^{1−δ₂}) ≥ (1+q)^{δ₂}/(2A₂)
  ≥ R₇` (as `q ≥ (1+q)/2`). Thus `a ∈ Λ ∖ D^{R₇}(z)`, and `Q ≥ 1`.
- `massRadius_comparison` at `(z, a)`: `ρ(a) ≤ A₂ρ(z)(1+Q)^{1−δ₂}`, so `q ≥ (1+Q)^{δ₂}/(2A₂)` and
  `(1+q)^{−m} ≤ q^{−m} ≤ (2A₂)^m(1+Q)^{−m'}`.
Hence (`ENNReal.tsum_mono_subtype` on `{a ∈ Λ | Rρ(a) ≤ |z−a|} ⊆ Λ ∖ D^{R₇}(z)`, and termwise)
`Σ ofReal((1 + qdist μ a z)^{−m}) ≤ (2A₂)^m Σ_{Λ∖D^{R₇}(z)} ofReal((1 + qdist μ z a)^{−m'}) ≤ (2A₂)^m ε' = ε`. ∎

### 4.5 Theorem 44

Fix `ε > 0`. Let `φ₂ := (1+2ε)φ`, `w₂ := (1+2ε)w` (regular, `IsRegularWeight.const_mul`),
`μ₂ := densityMeasure w₂ = ofReal(1+2ε) • μ`, and `φ₁ := (1+ε)φ`, `w₁ := (1+ε)w`, `μ₁ = ofReal(1+ε) • μ`
(`densityMeasure_const_mul`).
1. **The net.** `exists_net` for `(φ₂, w₂)`: `S`, `ρ_{μ₂}`-separated, `upperDensity μ₂ S = crit`, and for
   `ε' := ε/(1+2ε) ∈ (0,1)`: `IsSampling ((1−ε')φ₂) (ofReal(1−ε') • μ₂) 2 S`. Since `(1−ε')(1+2ε) = 1 + ε`, this is
   `IsSampling φ₁ μ₁ 2 S` (`funext`/`ring`; `smul_smul`, `ENNReal.ofReal_mul`).
2. **Separation.** `isRhoSeparated_smul_iff` (twice, `c = 1+2ε` and `c = 1+ε`): `S` is `ρ_{μ₁}`-separated.
3. **`Λ` for the weight `φ₁`.** With `ε'' := ε/(1+ε) ∈ (0,1)`, `(1−ε'')(1+ε) = 1`, so `hΛ` is
   `IsInterpolating ((1−ε'')φ₁) (ofReal(1−ε'') • μ₁) 2 Λ`.
4. **Lemma 40.** `lemma40_density` for `(φ₁, w₁)`, `ε''`: `upperDensity μ₁ Λ ≤ upperDensity μ₁ S`.
5. **Scaling.** `upperDensity_smul` (`c = 1+ε`, then `c = 1+2ε`):
   `D⁺_μ(Λ) = ofReal(1+ε) D⁺_{μ₁}(Λ) ≤ ofReal(1+ε) D⁺_{μ₁}(S) = D⁺_μ(S) = ofReal(1+2ε) D⁺_{μ₂}(S) = ofReal((1+2ε)/2π)`.
6. **`ε → 0`.** For every `η > 0` choose `ε := πη`; then `ofReal((1+2ε)/2π) = crit + ofReal(η)`, so
   `D⁺_μ(Λ) ≤ crit + η`, and `ENNReal.le_of_forall_pos_le_add` gives `D⁺_μ(Λ) ≤ crit`. ∎

### 4.6 `upperDensity_le_of_isInterpolating`

For `η > 0`: `theorem35` (`hφ.doublingWeight`, `η`, `p`, `p' = 2`) gives
`IsInterpolating ((1+η)φ) (ofReal(1+η) • μ) 2 Λ`; `((1+η)φ, (1+η)w)` is regular and its measure is
`ofReal(1+η) • μ`; `theorem44` gives `D⁺_{(1+η)μ}(Λ) ≤ crit`, hence (`upperDensity_smul`)
`D⁺_μ(Λ) ≤ ofReal(1+η) crit`; let `η → 0` as in 4.5(6). ∎

### 4.7 Lemma 45

Fix `Λ ∈ Int F^p_φ`, `δ > 0`, `m, N`. Constants (independent of `Γ`, `R`, `z_k`):
1. `δ₀ := min(δ, 1)`; circle radius `a := δ₀/2 ≤ 1/2`; for `m ≥ 2`, `b := a·min(1, 2 sin(π/m))`, for `m ≤ 1`,
   `b := a`; `η₀ := b/4`; `δ₁ := min(δ₀, η₀)`.
2. `M₀` from `IsInterpolating.exists_isInterpolatingWith`; `M_{i+1} := M'` from
   `lemma33_uniform Cd K hp (δ₁) (η₀) M_i`; `M* := max_{i ≤ N+m+1} M_i`.
3. `C_∞` from `fockNorm_top_le Cd hp` (for `p = ∞` take `C_∞ = 1`); `C_mp ≥ 1` from `norm_mul_exp_le_of_sphere Cd`.
4. `C := C_mp C_∞ M* (1+2a)^m` (and `≥ 1`).

Now let `Γ`, `R` with `Z := Λ ∪ Γ` `δ`-separated (hence `δ₀`-separated), `z_k ∈ Z`, `#(Γ ∩ D̄^R(z_k)) ≤ N`.
Write `ρ_k := ρ(z_k)`, `ω := e^{2πi/m}`, `c_j := z_k + aρ_k ω^j` (`0 ≤ j < m`).
- **Distances.** For `x ∈ Z ∖ {z_k}`: `|x − z_k| ≥ δ₀ρ_k`, so `|c_j − x| ≥ (δ₀/2)ρ_k ≥ bρ_k`; `|c_j − z_k| = aρ_k ≥ bρ_k`;
  `|c_j − c_l| = aρ_k|ω^j − ω^l| ≥ bρ_k` (`j ≠ l`). Also `ρ_k/2 ≤ ρ(c_j) ≤ 2ρ_k` (Lipschitz, `a ≤ 1/2`). Hence every
  `c_j` is at distance `≥ (b/2)ρ(c_j) ≥ η₀ρ(c_j)` from all other points of `Z ∪ {c_l}`, and pairs involving a `c_j`
  are `η₀`-separated in the `max` form (`max(ρ(c_j), ρ(x)) ≤ ρ(c_j) + |c_j − x|`, `b ≤ 1`).
- **The added set.** `F := (((Γ ∩ D̄^R(z_k)) ∪ {z_k}) ∖ Λ) ∪ {c_0, …, c_{m−1}}`; `#F ≤ N + 1 + m`. Adding the points of
  `F` to `Λ` one at a time, each intermediate set is `δ₁`-separated and the new point `x` satisfies
  `η₀ρ(x) ≤ |x − y|` for all `y` already present (points of `Γ`: `δ₀`-separation from `Z`; points `c_j`: above). By
  `lemma33_uniform` iterated, `Λ ∪ F` is interpolating with constant `≤ M*`.
- **`g_k`.** Interpolate `v := {z_k}.indicator 1` on `Λ ∪ F` (`z_k ∈ Λ ∪ F`): `seqNorm φ p (Λ ∪ F) v = e^{−φ(z_k)}`, so
  there is `g_k ∈ F^p_φ` with `g_k(z_k) = 1`, `g_k = 0` on `(Λ ∪ F) ∖ {z_k}` and `‖g_k‖_p ≤ M*e^{−φ(z_k)}`. By
  `fockNorm_top_le`, `|g_k(z)| ≤ C_∞M* e^{φ(z) − φ(z_k)}` for all `z`.
- **`f_k`.** `G_0 := g_k`, `G_{j+1} := dslope G_j c_j`. By induction `G_j` is entire (`differentiableOn_dslope` with
  `s = univ`), `G_j(c_j) = 0` and `g_k(z) = Π_{l<j}(z − c_l) G_j(z)` (`sub_smul_dslope`, using `g_k(c_j) = 0` and
  `c_j ≠ c_l`). Put `f_k := (Π_{j<m}(z_k − c_j)) · G_m`; so `f_k = g_k Π_j (z_k−c_j)/(z−c_j)` off `{c_j}`.
- **(a)** `f_k(z_k) = g_k(z_k) = 1`. **(b)** For `x ∈ (Λ ∪ (Γ ∩ D̄^R(z_k))) ∖ {z_k} ⊆ (Λ ∪ F) ∖ {z_k}`: `x ∉ {c_j}`
  and `g_k(x) = 0`, so `f_k(x) = 0`.
- **(c)** `|z_k − c_j| = aρ_k`. If `|z − z_k| ≥ 2aρ_k`: `|z − c_j| ≥ |z − z_k|/2`, so
  `|f_k(z)| ≤ |g_k(z)|(2aρ_k/|z−z_k|)^m ≤ C_∞M*e^{φ(z)−φ(z_k)}(1+2a)^m(1 + |z−z_k|/ρ_k)^{−m}` (because
  `1 + |z−z_k|/ρ_k ≤ (1 + 1/(2a))|z−z_k|/ρ_k`). If `|z − z_k| < 2aρ_k`: on the sphere `|w − z_k| = 2aρ_k` the previous
  bound gives `|f_k(w)|e^{−φ(w)} ≤ C_∞M*e^{−φ(z_k)}`, so `norm_mul_exp_le_of_sphere` (`r = 2a ≤ 1`) gives
  `|f_k(z)|e^{−φ(z)} ≤ C_mpC_∞M*e^{−φ(z_k)} ≤ C e^{−φ(z_k)}(1 + |z−z_k|/ρ_k)^{−m}` since `(1+|z−z_k|/ρ_k)^{−m} ≥ (1+2a)^{−m}`.
- **(d)** From (c) and `(1 + ·)^{−m} ≤ 1`: `fockNorm φ μ ∞ f_k ≤ ofReal(Ce^{−φ(z_k)})` (`iSup_le`); with (a)–(c),
  `MemFock φ μ ∞ f_k`. ∎

### 4.8 Lemma 46

Fix `Λ`, `δ`, `N`; `δ₀ := min(δ, 1)`.
1. `m ∈ ℕ` with `m ≥ max(m₀⁶, m₀^s)` (`lemma6 Cd δ₀`, `corollary7_symm Cd δ₀`); `C₆` from `lemma6` at `m`.
2. `C` from `lemma45 hφ hp hΛ (δ₀) m N`.
3. `R` from `corollary7_symm` at `m` and `ε := 1/(2C)`.
Let `Γ` with `Z := Λ ∪ Γ` `δ`-separated and `#(Γ ∩ D̄^R(z)) ≤ N` on `Z`. For `k ∈ Z` let `f_k` be given by
`lemma45` (with this `R`). For `v : ℂ → ℂ` write `‖v‖ := seqNorm φ ∞ Z v`.
- **The extension operator.** For `‖v‖ < ∞`: `|v(k)| ≤ ‖v‖e^{φ(k)}`, hence `|v(k)f_k(z)| ≤ C‖v‖e^{φ(z)}(1+qdist μ k z)^{−m}`.
  On a ball `U = ball z₀ 1`: for `|k − z₀| ≥ 2`, `|k − z| ≥ |k − z₀|/2`, so
  `(1 + qdist μ k z)^{−m} ≤ 2^m(1 + qdist μ k z₀)^{−m}`, summable over `k ∈ Z` by `lemma6` (second form; real
  summability from `ENNReal.summable_toReal`); the finitely many `k` with `|k − z₀| < 2` are bounded by `1`. With
  `sup_U e^{φ} < ∞`, `differentiableOn_tsum_of_summable_norm` shows that `E(v) := Σ_k v(k) f_k` is entire, and
  `|E(v)(z)|e^{−φ(z)} ≤ CC₆‖v‖` (`lemma6`): `E(v) ∈ F^∞_φ`, `‖E(v)‖_∞ ≤ CC₆‖v‖`. `E` is linear.
- **The error.** For `z_j ∈ Z`: `E(v)(z_j) − v(z_j) = Σ_{k ≠ j} v(k)f_k(z_j)` (`f_j(z_j) = 1`). If `k ≠ j` and
  `z_j ∈ D̄^R(z_k)` then `f_k(z_j) = 0` (Lemma 45(b): `z_j ∈ Λ ∖ {z_k}` or `z_j ∈ (Γ ∩ D̄^R(z_k)) ∖ {z_k}`). Otherwise
  `Rρ(z_k) ≤ |z_j − z_k|`. So `|E(v)(z_j) − v(z_j)|e^{−φ(z_j)} ≤ C‖v‖ Σ_{k: Rρ(k) ≤ |z_j − k|}(1+qdist μ k z_j)^{−m}
  ≤ C‖v‖/(2C) = ‖v‖/2` (`corollary7_symm`, `Z` is `δ₀`-separated). Hence `seqNorm φ ∞ Z (E(v) − v) ≤ ‖v‖/2`.
- **Iteration.** Given `v` with `‖v‖ < ∞`: `v_0 := v`, `v_{n+1} := v_n − E(v_n)`. Then `‖v_n‖ ≤ 2^{−n}‖v‖`,
  `|E(v_n)(z)| ≤ CC₆2^{−n}‖v‖e^{φ(z)}`, so `F := Σ_n E(v_n)` converges locally uniformly (`differentiableOn_tsum_of_summable_norm`
  again): `F` is entire, `‖F‖_∞ ≤ 2CC₆‖v‖ < ∞`. On `Z`, `Σ_{n<N'} E(v_n)(z_j) = v(z_j) − v_{N'}(z_j)` (telescoping) and
  `|v_{N'}(z_j)| ≤ 2^{−N'}‖v‖e^{φ(z_j)} → 0`, so `F(z_j) = v(z_j)`. Thus `Z ∈ Int F^∞_φ`. ∎

### 4.9 `interpolation_necessity`

1. `lemma27a`: `Λ` is `ρ`-separated; `isRhoSeparated_iff` gives `δ_Λ > 0`.
2. `exists_sparse_avoiding hμ δ_Λ`: `δ' > 0`.
3. `lemma46 hφ hp hΛ (δ') (N := 1)`: `R > 0`.
4. `encard_inter_rhoClosedBall_le_one Cd R`: `R'`.
5. `exists_sparse_avoiding` at `R'`: `Γ` with `Λ ∩ Γ = ∅`, `Λ ∪ Γ` `δ'`-separated, `Γ` `R'`-separated (hence
   `#(Γ ∩ D̄^R(z)) ≤ 1` for all `z`), `lowerDensity μ Γ > 0`.
6. `lemma46`: `Λ ∪ Γ ∈ Int F^∞_φ`; `upperDensity_le_of_isInterpolating` (`p = ∞`): `D⁺(Λ ∪ Γ) ≤ crit`.
7. `upperDensity_add_lowerDensity_le`: `D⁺(Λ) + D⁻(Γ) ≤ crit`. If `D⁺(Λ) ≥ crit`, then since `crit ≠ ∞` and
   `D⁻(Γ) ≠ 0`, `crit < crit + D⁻(Γ) ≤ D⁺(Λ) + D⁻(Γ) ≤ crit` (`ENNReal.lt_add_right`), a contradiction. So
   `D⁺(Λ) < crit`. ∎

## 5. Lean statements (verbatim from the scaffold)

```lean
theorem upperDensity_add_lowerDensity_le (μ : Measure ℂ) {Λ Γ : Set ℂ} (h : Disjoint Λ Γ) :
    upperDensity μ Λ + lowerDensity μ Γ ≤ upperDensity μ (Λ ∪ Γ) := sorry

theorem encard_inter_rhoClosedBall_le_one (Cd : ℝ≥0) (R : ℝ) :
    ∃ R' : ℝ, 0 < R' ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ Γ : Set ℂ,
      IsRhoSeparatedWith μ R' Γ → ∀ z : ℂ, (Γ ∩ rhoClosedBall μ z R).encard ≤ 1 := sorry

theorem exists_sparse_avoiding {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ) (hΛ : IsRhoSeparatedWith μ δ Λ) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ R : ℝ, ∃ Γ : Set ℂ, Disjoint Λ Γ ∧
      IsRhoSeparatedWith μ δ' (Λ ∪ Γ) ∧ IsRhoSeparatedWith μ R Γ ∧ 0 < lowerDensity μ Γ := sorry

theorem corollary7_symm (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ →
        ∀ z : ℂ, ∑' a : ↥{a ∈ Λ | R * massRadius μ a ≤ dist z a},
          ENNReal.ofReal ((1 + qdist μ a z) ^ (-m)) ≤ ENNReal.ofReal ε := sorry

theorem theorem44 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    {Λ : Set ℂ} (hΛ : IsInterpolating φ (densityMeasure w) 2 Λ) :
    upperDensity (densityMeasure w) Λ ≤ criticalDensity := sorry

theorem upperDensity_le_of_isInterpolating {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ}
    (hΛ : IsInterpolating φ (densityMeasure w) p Λ) :
    upperDensity (densityMeasure w) Λ ≤ criticalDensity := sorry

theorem lemma45 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {Λ : Set ℂ} (hΛ : IsInterpolating φ (densityMeasure w) p Λ) {δ : ℝ}
    (hδ : 0 < δ) (m N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Γ : Set ℂ) (R : ℝ), IsRhoSeparatedWith (densityMeasure w) δ (Λ ∪ Γ) →
      ∀ zk ∈ Λ ∪ Γ, (Γ ∩ rhoClosedBall (densityMeasure w) zk R).encard ≤ N →
        ∃ f : ℂ → ℂ, MemFock φ (densityMeasure w) ∞ f ∧ f zk = 1 ∧
          (∀ a ∈ Λ, a ≠ zk → f a = 0) ∧
          (∀ a ∈ Γ ∩ rhoClosedBall (densityMeasure w) zk R, a ≠ zk → f a = 0) ∧
          fockNorm φ (densityMeasure w) ∞ f ≤ ENNReal.ofReal (C * Real.exp (-φ zk)) ∧
          ∀ z, ‖f z‖ ≤
            C * Real.exp (φ z - φ zk) * (1 + qdist (densityMeasure w) zk z) ^ (-(m : ℝ)) := sorry

theorem lemma46 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {Λ : Set ℂ} (hΛ : IsInterpolating φ (densityMeasure w) p Λ) {δ : ℝ}
    (hδ : 0 < δ) (N : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ Γ : Set ℂ, IsRhoSeparatedWith (densityMeasure w) δ (Λ ∪ Γ) →
      (∀ z ∈ Λ ∪ Γ, (Γ ∩ rhoClosedBall (densityMeasure w) z R).encard ≤ N) →
      IsInterpolating φ (densityMeasure w) ∞ (Λ ∪ Γ) := sorry

theorem interpolation_necessity {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ}
    (hΛ : IsInterpolating φ (densityMeasure w) p Λ) :
    upperDensity (densityMeasure w) Λ < criticalDensity := sorry
```

## 6. Implementation notes

- **Order of the constants** is the whole point of the correction: in `lemma45`, `C` before `Γ, R`; in `lemma46`, `R`
  after `C`; in `interpolation_necessity`, `δ'` (from `Λ`) before `R` (from `δ'`), `R'` (from `R`) before `Γ`.
- `lemma45`, the functions `G_j`: use `Function.update`-free `dslope`; for `m = 0`, `f_k = g_k`. `IsPrimitiveRoot`
  facts for `|ω^j − ω^l| ≥ 2 sin(π/m)` can be avoided by any explicit choice of `m` distinct points on the circle with
  pairwise distance `≥ b ρ_k` (e.g. `ω = exp(2πi/m)` and `Complex.abs_exp_sub_exp`-type estimates, or simply `m` points
  on a segment of the circle — only distinctness and a fixed lower bound matter).
- `lemma46`, choice: `f : Z → ℂ → ℂ` by `Classical.choose` from `lemma45`; the iteration `v_n` is a `Nat.rec` on
  functions `ℂ → ℂ`.
- `exists_sparse_avoiding`: the moved point `σ̃` via `Classical.choose` on the pigeonhole; `Γ := (fun σ ↦ σ̃) '' Σ₀`.
- Hypotheses are minimal: `lemma45`'s `hδ` is used for the circle radius, `hp` for `fockNorm_top_le` and Lemma 33;
  `exists_sparse_avoiding`'s `hδ` for `countRho_le`; no `R ≥ 1` hypothesis (internally `R₁ = max(R, 1)`).
