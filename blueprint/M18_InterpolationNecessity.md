# M18 — Necessary conditions for interpolation (§8: Theorem 44, Lemmas 45–46, the strict inequality)

**Lean file:** `MarcoMassanedaOrtega/InterpolationNecessity.lean` (all statements, proofs `sorry`). The paper's
auxiliary sequence `Σ` is called `Γ` in Lean (`Σ` is a reserved token).

**Paper:** §8, pp. 908–910: "Let us start by proving the non-strict density inequality. By Theorem 35, it is enough
to consider the case p = 2", Theorem 44 and its proof, "Proof of the necessity part in Theorem B", Lemma 45,
Lemma 46, and the final density computation.

**Statements (Lean names):** `upperDensity_add_lowerDensity_le`, `encard_inter_rhoClosedBall_le_one`,
`exists_sparse_avoiding`, `theorem44`, `upperDensity_le_of_isInterpolating`, `lemma45`, `lemma46`,
`interpolation_necessity`.

**Revision after rv3 (2026-11-04).** (1) Lemma 45 does not need a set-uniform Lemma 33: M13's `lemma33_uniform` is
applied once, to the bounded cluster `{z_k} ∪ {c_j}`, and the at most `N` points of `Γ ∩ D̄^R(z_k)` are killed by
explicit linear factors (rv3 finding 1); the statements of Lemmas 45 and 46 are unchanged. (2) Corollary 7 with the
decay measured at the summation point is M03's `corollary7'`. (3) `theorem44` and
`upperDensity_le_of_isInterpolating` are stated for general doubling weights (rv3 finding 7); only Lemmas 45–46 and
`interpolation_necessity` stay in the regular class.

**Depends on** (exact statements in §3):
- **M00** (`Defs.lean`, `Basic.lean`): `IsRegularWeight` (fields `doublingWeight`, `doublingWith`), `densityMeasure`,
  `IsInterpolating`, `IsInterpolatingWith`, `MemFock`, `fockNorm`, `seqNorm`, `densityQuot`, `upperDensity`,
  `lowerDensity`, `criticalDensity`, `rhoBall`, `rhoClosedBall`, `countRho`, `qdist`.
- **M02** (`Doubling/Basic.lean`): uses `IsDoublingWeight.const_mul` (§4.5, §4.6),
  `IsDoublingWeight.exists_isDoublingMeasure` (§4.5), `IsDoublingWeight.isDoublingMeasure` (§4),
  `IsDoublingMeasure.smul` (§4.5), `IsDoublingMeasure.massRadius_pos` (§4.2, §4.7),
  `IsDoublingMeasure.measure_ball_pos` and the field `IsDoublingMeasure.measure_ball_lt_top` (§4.3 Step 9),
  `IsDoublingMeasure.lipschitzWith_massRadius` (§4.3, §4.7), `measure_rhoBall_bounds` (§4.3),
  `massRadius_comparison` (§4.2, §4.3), `corollary3` (§4.3).
- **M03** (`Integrals.lean`): uses `IsRhoSeparatedWith`, `isRhoSeparated_iff` (§4.9), `IsRhoSeparatedWith.mono`
  (§4.7, §4.8), `IsRhoSeparatedWith.countable` (§4.3), `countRho_le` (§4.3), `lemma6` (§4.8), `corollary7'` (§4.4,
  §4.8).
- **M07** (`Local.lean`): uses `fockNorm_top_le` (§4.7 Steps 3, 5), `norm_mul_exp_le_of_sphere` (§4.7 Step 5).
- **M08** (`Transfer.lean`): uses `upperDensity_smul` (§4.5, §4.6), `isRhoSeparated_smul_iff` (§4.5).
- **M09** (`Multiplier.lean`): uses `IsMultiplierWith.isRhoSeparated` (§4.5 Step 1).
- **M13** (`SampInt.lean`, `NoSampInt.lean`): uses `lemma27a` (§4.9), `IsInterpolating.exists_isInterpolatingWith`
  (§4.7), `lemma33_uniform` (§4.7).
- **M14** (`Inclusions.lean`, `Nets.lean`): uses `theorem35` (§4.6), `IsNet` (field `exists_multiplier`),
  `exists_isNet`, `lemma37`, `lemma38` (§4.5).
- **M16** (`SamplingNecessity.lean`): uses `lemma40_general`, `density_le_of_countRho_le` (§4.5).
- **Mathlib:** `Set.encard_union_eq`, `Set.encard_le_one_iff`, `Set.finite_of_encard_le_coe`,
  `Set.Finite.toFinset`, `ENNReal.add_div`, `ENNReal.iSup_add`, `ENNReal.lt_add_right`, `ENNReal.tsum_set_const`,
  `ENNReal.summable_toReal`, `ENNReal.le_of_forall_pos_le_add`, `ENNReal.ofReal_mul`, `ENNReal.mul_inv_cancel`,
  `ENNReal.ofReal_pos`, `ENNReal.ofReal_ne_top`, `Filter.eventually_lt_of_lt_liminf`, `Filter.limsup_le_limsup`,
  `Filter.le_liminf_of_le`, `Monotone.map_limsup_of_continuousAt`, `zorn_subset`, `measure_biUnion_le`,
  `Complex.differentiableOn_tsum_of_summable_norm`, `Complex.differentiableOn_dslope`, `sub_smul_dslope`,
  `norm_prod`, `Finset.prod_le_prod`, `Finset.prod_le_pow_card`, `Complex.isPrimitiveRoot_exp`,
  `Complex.norm_exp_ofReal_mul_I`, `Real.sin_pos_of_pos_of_lt_pi`, `Real.rpow_natCast`, `Real.rpow_add`, `smul_smul`.

**Used by:** M19 (`interpolation_necessity` in `theoremB`, through the transfer of M08).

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
  `D̄^R(z)` contains at most `N = 1` of its points. Lemma 45 then uses Lemma 33 only for the `m + N + 1` points
  `{z_k} ∪ {c_j}` within `ρ(z_k)/2` of `z_k`, and kills the (at most `N`) points `σ` of `Σ ∩ D̄^R(z_k)` by the explicit
  factors `(z − σ)/(z_k − σ)`, each of modulus `≤ δ⁻¹(1 + |z − z_k|/ρ(z_k))`, which `N` extra orders of decay absorb.
  Its constant depends neither on `R` nor on the sequence (`lemma45`: quantifiers `∀ Λ, ∃ C, ∀ Γ R`), and Lemma 46
  chooses `R` from Corollary 7 *after* `C` (`lemma46`).
- **[NOTEBOOK N18-2 (G)] Existence and uniform separation of `Z = Λ ∪ Σ`.** "a net `Σ` associated to `2εφ` such that
  `Z := Λ ∪ Σ` is `ρ`-separated": Theorem 17 provides no avoidance of a given sequence, and Lemma 46 needs the
  separation constant of `Z` (in Lemma 33 and in Corollary 7) independent of `ε`, which a net for `2εφ` avoiding `Λ`
  at the scale `ρ_φ` would have to guarantee. Not proved in the paper.
- **[NOTEBOOK N18-3 (simplification)] The net is not needed.** Lemmas 45–46 use only: `Λ ∪ Σ` separated with a fixed
  constant, `Σ` sparse at scale `R`, and `D⁻_{Δφ}(Σ) > 0`. We take for `Σ` a maximal `3R'`-separated set, each point
  moved by `≤ ρ/2` to avoid `Λ` (pigeonhole), whose lower density is positive by a covering argument
  (`exists_sparse_avoiding`). The final inequality is then `D⁺(Λ) ≤ 1/2π − D⁻(Σ) < 1/2π` (superadditivity), with no
  `(1±ε)` bookkeeping.
- **[NOTEBOOK N18-4 (G)] Lemma 33 is used for varying sets.** In Lemma 45, "`Λ` plus a finite number of points is
  still in `Int F^p_φ` (Lemma 33)" is applied to `Λ ∪ F_k` with added points `F_k` depending on `k`, and the constant
  must not depend on `k`. The paper's Lemma 33 has `Λ` fixed and adds one point, so iterating it gives constants that
  depend on the intermediate sets `Λ ∪ (part of F_k)`. What is needed is a version with `Λ` fixed: adding at most `n`
  points, `ε`-separated from each other and from `Λ`, multiplies the constant by at most `C(n, ε, Λ)`. This is M13's
  `lemma33_uniform` (no condition on where the points are), proved there by the compactness argument of Lemma 33. We
  apply it only to the cluster `{z_k} ∪ {c_j}`; the points of `Γ ∩ D̄^R(z_k)` (the paper's `σ_j`) are removed by linear
  factors instead (N18-1).
- **[NOTEBOOK N18-5 (G)] "By Theorem 35, it is enough to consider the case `p = 2`" (p. 908).** Theorem 35 gives
  `Int F^p_φ ⊆ Int F²_{(1+η)φ}`, not `Int F²_φ`; Theorem 44 for `(1+η)φ` yields `D⁺_{(1+η)Δφ}(Λ) ≤ 1/2π`, i.e.
  `D⁺_{Δφ}(Λ) ≤ (1+η)/2π` (density scaling), and then `η → 0`. Same in "By this lemma and the results above we have
  `D⁺_{Δφ}(Z) ≤ 1/2π`" (`Z ∈ Int F^∞_φ`).
- **[NOTEBOOK N18-6 (G)] Theorem 44: which `ρ`.** Lemma 40 is applied to the weight `(1+ε)φ`, so its `n(z, tρ(z))` and
  `D^t(z)` refer to `ρ_{(1+ε)φ}`, while "`S` is a net of density `(1+2ε)/2π`" refers to `Δφ` and `ρ_φ`. The comparison
  needs `D^±_{cμ} = c⁻¹D^±_μ`, which uses that densities do not change when `ρ` is replaced by a comparable radius
  function (M08 `density_smul`). Also `ε` appears in two roles in Lemma 40. (With M16's `lemma40_general`, which has no
  `(1−ε)` loss and gives the counting inequality for the radius function of either weight, Lemma 40 is applied directly
  to `ψ₁ = φ`, `ψ₂ = (1+ε)φ`, and only the density of the net needs scaling.)
- **[NOTEBOOK N18-7 (T)] Theorem 44, last line.** "This and Corollary 10 give the result" should cite Lemma 11
  (`μ(D^{t+ε(t)}(z))/μ(D^t(z)) → 1` uniformly) (coordinator's B11).
- **[NOTEBOOK N18-8 (T)] Lemma 45.** (b) should exclude `j = k`; `g(λ_j) = 0` → `g_k(λ_j) = 0`; `B(λ, 10δ)` →
  `D^{10δ}(λ)`; `e^{φ(z)−φ(z_n)}` → `e^{φ(z)−φ(z_k)}`; "`Λ` plus one point is `F²_φ`-interpolating, start with
  `g_k ∈ F²_φ`" → `F^p_φ` (coordinator's B50); `M` denotes both the number of points `c_j` and the interpolation
  constant `M(Λ)`; the points `c_j` depend on `k` and must also avoid the points of `Σ` near `λ_k` (with the fix of
  N18-1, the circle of radius `(δ/2)ρ(z_k)` does, since `Z` is `δ`-separated). **Normalisation (rv3 finding 9):** with
  `c_j = λ_k + 2δρ(λ_k)ω^j`, `ω = e^{2πi/M}`, one has `Π_{j=1}^M (z_k − c_j) = (−2δρ_k)^M Π_j ω^j = −(2δρ_k)^M`
  (`Π_{j=1}^M ω^j = ω^{M(M+1)/2} = (−1)^{M+1}`), so the printed `f_k = (2δ)^{−M} g_k ρ^M(z_k)/Π(z − c_j)` has
  `f_k(z_k) = −(2δ)^{−2M} ≠ 1`, contradicting (a). The intended normalisation is `f_k = g_k Π_j (z_k − c_j)/(z − c_j)`,
  which is the one used in §4.7.
- **[NOTEBOOK N18-9 (G)] Lemma 45, the estimate near `c_j`.** "Estimating like in (iii) in the proof of Theorem 18"
  does not apply verbatim (there the function is a multiplier with known modulus); for a general `g_k` one needs a
  local maximum principle with the weight: `|f(z)|e^{−φ(z)} ≤ C sup_{|w−z₀|=rρ(z₀)} |f(w)|e^{−φ(w)}` for
  `|z−z₀| ≤ rρ(z₀)`, `r ≤ 1`. It follows from Lemma 13 on `D^2(z₀)` (which contains the closed disc `D̄(z₀, ρ(z₀))`) and
  the maximum principle for `fe^{−H}`: M07 `norm_mul_exp_le_of_sphere`.
- **[NOTEBOOK N18-10 (T)] Lemma 46.** `d^M_φ(z, z_k)` → `d^m_φ` and "`Z` is in `Int F^∞_{(1+ε)φ}`" → `Int F^∞_φ`
  (coordinator's B51). The Neumann series can be replaced by the elementary iteration `v_{n+1} = v_n − RE(v_n)`
  (no operator algebra).
- **[NOTEBOOK N18-11 (G)] End of §8.** "By Lemma 37, `D⁻_{Δφ}(Σ) = ε/π`": Lemma 37 gives `D⁻_{2εΔφ}(Σ) = 1/2π`; the
  conversion to `Δφ` is the density scaling of N18-6. With N18-3 this step disappears.
- **[NOTEBOOK N18-12] Lemma 45(c) with `d_φ`.** By the coordinator's B1 (Lemma 4(b) upper bound false), statements with
  `d_φ^m` should be read with `|z−z_k|/ρ(z_k)`; this is what we state (`qdist μ z_k z`), and only the lower bound
  `d_φ ≳ (|z−ζ|/ρ)^δ` is ever needed for decay.

## 2. Design decisions

1. **Weights.** `theorem44` and `upperDensity_le_of_isInterpolating` are stated for general doubling weights
   `IsDoublingWeight φ μ`: every ingredient (nets, Lemmas 37, 38, 40, Theorem 35, density scaling) is available in that
   generality (M14, M16, M08), so no regular-weight wrapper is needed (rv3 finding 7). Lemmas 45, 46 and
   `interpolation_necessity` are stated for regular weights `IsRegularWeight φ w Cd K`, `μ = densityMeasure w`
   (README §2.7), because Lemma 33 (M13 `lemma33_uniform`) is only available in that class; M19 transfers.
2. **Lemmas 45 and 46 are corrected** (N18-1): Lemma 45 has the quantifiers `∀ Λ δ m N, ∃ C, ∀ Γ R, ∀ z_k`, with the
   sparseness hypothesis `#(Γ ∩ D̄^R(z_k)) ≤ N` at the point considered; Lemma 46 has `∀ Λ δ N, ∃ R, ∀ Γ`. The decay
   in (c) is `(1 + |z − z_k|/ρ(z_k))^{−m}` (`qdist μ z_k z`; N18-12). Vanishing (b) is stated on all of `Λ ∖ {z_k}`
   (stronger than printed and true) and on `(Γ ∩ D̄^R(z_k)) ∖ {z_k}`. (d) is kept for faithfulness. The proof of
   Lemma 45 uses Lemma 33 only for a cluster of `m + N + 1` points of diameter `≤ ρ(z_k)` (§4.7).
3. **The auxiliary sequence** (`exists_sparse_avoiding`) replaces the net (N18-3); its separation constant with `Λ` is
   independent of its sparseness (the order of choices is essential).
4. **Densities.** `upperDensity_add_lowerDensity_le` is the superadditivity used at the end; it holds for every
   measure. `upperDensity_le_of_isInterpolating` is Theorem 44 for all `p ∈ [1, ∞]` (via Theorem 35).
5. **Corollary 7 with the decay measured at the summation point** (`qdist μ a z`, the form produced by Lemma 45(c)) is
   M03's `corollary7'`.

## 3. Interface: needed from other modules

The resolved list (provider, file, sections of use) is in the header ("Depends on"). Exact statements of the main
cross-module results used, identical to the scaffold:

```lean
-- M07 `Local.lean`: F^p_φ ⊆ F^∞_φ with a uniform constant.
theorem fockNorm_top_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : ℂ → ℂ, Differentiable ℂ f →
        fockNorm φ μ ∞ f ≤ ENNReal.ofReal C * fockNorm φ μ p f

-- M07 `Local.lean`: weighted local maximum principle (Lemma 13 on D^2(z₀) + maximum modulus for f e^{-H}).
theorem norm_mul_exp_le_of_sphere (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ (z₀ : ℂ) (r B : ℝ), 0 < r →
        r ≤ 1 → (∀ w ∈ sphere z₀ (r * massRadius μ z₀), ‖f w‖ * Real.exp (-φ w) ≤ B) →
        ∀ z ∈ closedBall z₀ (r * massRadius μ z₀), ‖f z‖ * Real.exp (-φ z) ≤ C * B

-- M08 `Transfer.lean`.
theorem upperDensity_smul {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {c : ℝ}
    (hc : 0 < c) (Λ : Set ℂ) :
    upperDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * upperDensity μ Λ
theorem isRhoSeparated_smul_iff {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {c : ℝ} (hc : 0 < c) (Λ : Set ℂ) :
    IsRhoSeparated (ENNReal.ofReal c • μ) Λ ↔ IsRhoSeparated μ Λ

-- M13 `SampInt.lean`, `NoSampInt.lean`.
theorem lemma27a {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsInterpolating φ μ p Λ) :
    IsRhoSeparated μ Λ
theorem IsInterpolating.exists_isInterpolatingWith {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞}
    {Λ : Set ℂ} (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsInterpolating φ μ p Λ) :
    ∃ M : ℝ≥0, IsInterpolatingWith φ μ p Λ M
theorem lemma33_uniform {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsRegularWeight φ w Cd K) (hp : 1 ≤ p)
    (hI : IsInterpolating φ (densityMeasure w) p Λ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ M : ℝ≥0, IsInterpolatingWith φ (densityMeasure w) p Λ M →
      ∀ F : Finset ℂ, F.card ≤ N →
        (∀ b ∈ F, ∀ a ∈ Λ ∪ ↑F, a ≠ b → ε * massRadius (densityMeasure w) b ≤ dist a b) →
        IsInterpolatingWith φ (densityMeasure w) p (Λ ∪ ↑F) (C * (1 + M))

-- M09 `Multiplier.lean`: the zero set of a multiplier is separated (used with the field
-- `IsNet.exists_multiplier : ∃ g C R δ, 0 < C ∧ 0 < δ ∧ IsMultiplierWith φ μ C R δ g ∧ {w | g w = 0} = Λ`).
theorem IsMultiplierWith.isRhoSeparated {φ : ℂ → ℝ} {μ : Measure ℂ} {C R δ : ℝ} {g : ℂ → ℂ}
    (hg : IsMultiplierWith φ μ C R δ g) (hδ : 0 < δ) : IsRhoSeparated μ {w | g w = 0}

-- M14 `Inclusions.lean`, `Nets.lean`.
theorem theorem35 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (ε : ℝ) (hε : 0 < ε)
    (p p' : ℝ≥0∞) (hp : 1 ≤ p) (hp' : 1 ≤ p') (Λ : Set ℂ) (hΛ : IsInterpolating φ μ p Λ) :
    IsInterpolating (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p' Λ
theorem exists_isNet {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) :
    ∃ Λ : Set ℂ, IsNet φ μ Λ
theorem lemma37 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hΛ : IsNet φ μ Λ) :
    upperDensity μ Λ = criticalDensity ∧ lowerDensity μ Λ = criticalDensity
theorem lemma38 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hΛ : IsNet φ μ Λ) {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsInterpolating (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p Λ ∧
      (ε < 1 → IsSampling (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • μ) p Λ)

-- M16 `SamplingNecessity.lean`.
theorem lemma40_general {ψ₁ ψ₂ : ℂ → ℝ} {ν₁ ν₂ : Measure ℂ} (h₁ : IsDoublingWeight ψ₁ ν₁)
    {c : ℝ} (hc : 1 < c) (hψ : ∀ z, ψ₂ z = c * ψ₁ z) (hν : ν₂ = ENNReal.ofReal c • ν₁)
    {I S : Set ℂ} (hI : IsInterpolating ψ₁ ν₁ 2 I) (hS : IsSampling ψ₂ ν₂ 2 S)
    (hSsep : IsRhoSeparated ν₂ S) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ < 1 ∧ ∀ (z : ℂ) (t : ℝ), 0 ≤ t →
      countRho ν₁ I z t ≤ countRho ν₁ S z (t + A * (1 + t) ^ (1 - δ)) ∧
        countRho ν₂ I z t ≤ countRho ν₂ S z (t + A * (1 + t) ^ (1 - δ))
theorem density_le_of_countRho_le {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {I S : Set ℂ} {A δ : ℝ} (hδ : 0 < δ)
    (hcount : ∀ (z : ℂ) (t : ℝ), 0 ≤ t →
      countRho μ I z t ≤ countRho μ S z (t + A * (1 + t) ^ (1 - δ))) :
    lowerDensity μ I ≤ lowerDensity μ S ∧ upperDensity μ I ≤ upperDensity μ S
```

## 4. Detailed proofs

Throughout §§4.2–4.3 `μ` is a measure with `hμ : IsDoublingMeasure μ Cd`; in §§4.7–4.9 `(φ, w)` is regular with
`(Cd, K)`, `μ := densityMeasure w`, `hμ : IsDoublingMeasure μ Cd`
(`hφ.doublingWeight.isDoublingMeasure hφ.doublingWith`). `ρ = massRadius μ`. Constants from M02 for `Cd`:
`A₂ ≥ 1, δ₂ ∈ (0,1), η₂` (`massRadius_comparison`), `A₃, γ₃` (`corollary3`), `γ, A₁` (`measure_rhoBall_bounds`).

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
1. **Counting.** `countRho_le Cd δ hδ` gives `C₀` (its bound at `r = 1`); put `N₀ := ⌊C₀⌋₊`, so
   `#(Λ ∩ D̄^1(z)) ≤ N₀` for all `z`.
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

### 4.4 Corollary 7 at the summation point (M03 `corollary7'`)

No proof here: `corollary7' Cd δ hδ` (M03, `Integrals.lean`) gives, for `m ≥ m₀` and `ε > 0`, an `R` with
`Σ_{a ∈ Λ, Rρ(a) ≤ |z−a|} ofReal((1 + qdist μ a z)^{−m}) ≤ ofReal ε` for all `δ`-separated `Λ` and all `z`. It is used
in §4.8.

### 4.5 Theorem 44 (general doubling weights)

Let `(φ, μ)` be a doubling weight, `hμ : IsDoublingMeasure μ Cd` (`IsDoublingWeight.exists_isDoublingMeasure`), and
`Λ ∈ Int F²_φ`. Fix `ε > 0`.
1. **The net.** `φ₂ := (1+2ε)φ`, `μ₂ := ofReal(1+2ε) • μ`; `(φ₂, μ₂)` is a doubling weight
   (`IsDoublingWeight.const_mul hφ h₂`, `h₂ : 0 < 1 + 2ε`), and `hμ₂ : IsDoublingMeasure μ₂ Cd`
   (`IsDoublingMeasure.smul`, side conditions by `ENNReal.ofReal_pos`, `ENNReal.ofReal_ne_top`). `exists_isNet` gives
   `S` with `hS : IsNet φ₂ μ₂ S`; by `lemma37`, `upperDensity μ₂ S = crit`. The field `hS.exists_multiplier` gives
   `g, C, R, δ` with `0 < δ`, `hg : IsMultiplierWith φ₂ μ₂ C R δ g` and `{w | g w = 0} = S`; so
   `IsRhoSeparated μ₂ S` (`IsMultiplierWith.isRhoSeparated hg hδ`, M09, rewritten with the zero set).
2. **Sampling for `(1+ε)φ`.** Put `ε' := ε/(1+2ε) ∈ (0, 1)`. `lemma38` (second conjunct, `p = 2`) gives
   `IsSampling ψ₂ ν₂ 2 S` with `ψ₂ := fun z ↦ (1−ε')((1+2ε)φ z)` and `ν₂ := ofReal(1−ε') • μ₂`. Since
   `(1−ε')(1+2ε) = 1 + 2ε − ε = 1 + ε`: `ψ₂ z = (1+ε)·φ z` for all `z` (`ring`), and
   `ν₂ = ofReal(1+ε) • μ` (`smul_smul`, `← ENNReal.ofReal_mul` with `1 − ε' ≥ 0`). Separation: `IsRhoSeparated ν₂ S`
   by `(isRhoSeparated_smul_iff hμ₂ h' S).2` (`h' : 0 < 1 − ε'`).
3. **Lemma 40.** `lemma40_general` with `ψ₁ := φ`, `ν₁ := μ`, `c := 1 + ε > 1`, `ψ₂`, `ν₂` (hypotheses `hψ`, `hν` from
   step 2), `I := Λ` (`hΛ` as is: no `(1−ε)` loss), `S`: there are `A > 0`, `δ ∈ (0,1)` with
   `countRho μ Λ z t ≤ countRho μ S z (t + A(1+t)^{1−δ})` for all `z`, `t ≥ 0` (first conjunct).
4. **Densities.** `density_le_of_countRho_le hμ`: `upperDensity μ Λ ≤ upperDensity μ S`.
5. **Scaling.** `upperDensity_smul hμ h₂ S`: `upperDensity μ₂ S = ofReal(1+2ε)⁻¹ · upperDensity μ S`, so
   `upperDensity μ S = ofReal(1+2ε) · crit = ofReal((1+2ε)/(2π))` (`ENNReal.mul_inv_cancel`, `ENNReal.ofReal_mul`).
   Hence `D⁺_μ(Λ) ≤ ofReal((1+2ε)/(2π)) = crit + ofReal(ε/π)`.
6. **`ε → 0`.** For every `η > 0` take `ε := πη`: `D⁺_μ(Λ) ≤ crit + ofReal η`. `ENNReal.le_of_forall_pos_le_add`
   gives `D⁺_μ(Λ) ≤ crit`. ∎

(Compared with the printed proof: Lemma 40 is used in the form `lemma40_general`, whose counting inequality has no
`(1−ε)` factor and holds for the radius function `ρ_μ` of the *first* weight, so only the net's density is rescaled
(N18-6); Lemma 11 is inside `density_le_of_countRho_le` (N18-7).)

### 4.6 `upperDensity_le_of_isInterpolating` (general doubling weights)

Let `Λ ∈ Int F^p_φ`, `1 ≤ p ≤ ∞`, `hμ` as in 4.5. For `η > 0`: `theorem35 φ μ hφ η hη p 2 hp one_le_two Λ hΛ` gives
`IsInterpolating ((1+η)φ) (ofReal(1+η) • μ) 2 Λ`; `theorem44` for the doubling weight
`((1+η)φ, ofReal(1+η) • μ)` (`IsDoublingWeight.const_mul`) gives `D⁺_{(1+η)μ}(Λ) ≤ crit`, hence
(`upperDensity_smul hμ hη₁ Λ`, `hη₁ : 0 < 1 + η`) `D⁺_μ(Λ) = ofReal(1+η) · D⁺_{(1+η)μ}(Λ) ≤ ofReal(1+η) crit
= crit + ofReal(η/2π)`.
Let `η → 0` as in 4.5(6). ∎

### 4.7 Lemma 45

Fix the regular weight, `Λ ∈ Int F^p_φ`, `δ > 0`, `m, N ∈ ℕ`. Put `q := m + N` (the number of circle points).

**Constants** (independent of `Γ`, `R`, `z_k`), in this order:
1. `δ₀ := min(δ, 1) ∈ (0, 1]`; circle radius `a := δ₀/2 ∈ (0, 1/2]`; for `q ≥ 2`, `b := a·min(1, 2 sin(π/q))`, for
   `q ≤ 1`, `b := a`; so `0 < b ≤ a` (`Real.sin_pos_of_pos_of_lt_pi`). Separation parameter `ε₀ := b/2`.
2. `M₀ : ℝ≥0` with `IsInterpolatingWith φ μ p Λ M₀`
   (`IsInterpolating.exists_isInterpolatingWith hφ.doublingWeight hp hΛ`).
3. `C₃₃ : ℝ≥0` from `lemma33_uniform hφ hp hΛ (q + 1) hε₀` (`hε₀ : 0 < ε₀`); `M* := C₃₃(1 + M₀)`.
4. `C_∞ > 0` from `fockNorm_top_le Cd`; `C_mp > 0` from `norm_mul_exp_le_of_sphere Cd`; `C₁ := max(C_mp, 1)`.
5. `C := δ₀^{−N} · C₁ · C_∞ · (M* + 1) · (1 + 2a)^q > 0`.

Now let `Γ`, `R` with `Z := Λ ∪ Γ` `δ`-separated (hence `δ₀`-separated), `z_k ∈ Z`, `#(Γ ∩ D̄^R(z_k)) ≤ N`.
Write `ρ_k := ρ(z_k) > 0`, `t(z) := |z − z_k|/ρ_k = qdist μ z_k z`, `ω := exp(2πi/q)` (for `q ≥ 1`) and
`c_j := z_k + aρ_kω^j` for `0 ≤ j < q`.

**Step 1 (distances).**
- (D1) For `x ∈ Z ∖ {z_k}`: `|x − z_k| ≥ δ max(ρ(x), ρ_k) ≥ δ₀ρ_k = 2aρ_k`.
- (D2) `|c_j − z_k| = aρ_k` (`‖ω^j‖ = 1`, `Complex.norm_exp_ofReal_mul_I`).
- (D3) For `x ∈ Z ∖ {z_k}`: `|c_j − x| ≥ |x − z_k| − aρ_k ≥ aρ_k > 0`. In particular `c_j ∉ Z`.
- (D4) For `j ≠ l < q` (so `q ≥ 2`): `|c_j − c_l| = aρ_k|ω^j − ω^l| = 2aρ_k|sin(π(j−l)/q)| ≥ 2aρ_k sin(π/q) ≥ bρ_k`
  (`0 < |j − l| < q`; `ω` is a primitive `q`-th root of unity, `Complex.isPrimitiveRoot_exp`). So the `c_j` are
  distinct, and distinct from `z_k` by (D2).
- (D5) `ρ(c_j) ≤ ρ_k + aρ_k ≤ (3/2)ρ_k` (`lipschitzWith_massRadius`).

**Step 2 (the cluster and Lemma 33).** `F := insert z_k (image c (range q))`, a `Finset` with `#F ≤ q + 1`. Check the
hypothesis of `lemma33_uniform` (with `ε := ε₀`, `M := M₀`), the separation `ε₀ρ(b') ≤ |x − b'|` for `b' ∈ F`,
`x ∈ Λ ∪ F`, `x ≠ b'`:
- `b' = z_k`, `x ∈ Λ`: `x ∈ Z ∖ {z_k}`, so `|x − z_k| ≥ 2aρ_k ≥ ε₀ρ_k` by (D1) (this covers `z_k ∈ Γ ∖ Λ` as well);
- `b' = z_k`, `x = c_j`: `aρ_k ≥ ε₀ρ_k` (D2);
- `b' = c_j`, `x ∈ Λ ∖ {z_k}`: `|x − c_j| ≥ aρ_k` (D3) and `ε₀ρ(c_j) ≤ (3/2)(b/2)ρ_k ≤ aρ_k` (D5);
- `b' = c_j`, `x = z_k`: `aρ_k ≥ ε₀ρ(c_j)` as before;
- `b' = c_j`, `x = c_l`, `l ≠ j`: `bρ_k ≥ (3/4)bρ_k ≥ ε₀ρ(c_j)` (D4, D5).

So `IsInterpolatingWith φ μ p (Λ ∪ F) M*`.

**Step 3 (`g_k`).** Let `v := fun z ↦ if z = z_k then 1 else 0`. Since `z_k ∈ Λ ∪ F`,
`seqNorm φ p (Λ ∪ F) v = ofReal(e^{−φ(z_k)})` (one nonzero term; for `p < ∞`, `(x^{p'})^{1/p'} = x` with
`p' = p.toReal ≥ 1`; for `p = ∞` a supremum with one nonzero term) `< ∞`. Hence there is `g_k ∈ F^p_φ` with
`g_k(z_k) = 1`, `g_k = 0` on `(Λ ∪ F) ∖ {z_k}` (in particular `g_k(c_j) = 0`) and `‖g_k‖_{F^p} ≤ M* e^{−φ(z_k)}`. By
`fockNorm_top_le` (`hφ.doublingWeight`, `hφ.doublingWith`, `hp`): `|g_k(z)|e^{−φ(z)} ≤ C_∞M*e^{−φ(z_k)}` for every `z`.

**Step 4 (dividing out the `c_j`).** `G_0 := g_k`, `G_{j+1} := dslope G_j c_j` (`j < q`). By induction on `j ≤ q`:
`G_j` is entire (`Complex.differentiableOn_dslope` with `s = univ`) and `g_k(z) = Π_{l<j}(z − c_l) · G_j(z)` for all
`z`. Induction step: at `z = c_j`, `0 = g_k(c_j) = Π_{l<j}(c_j − c_l) G_j(c_j)` with all factors `≠ 0` (D4), so
`G_j(c_j) = 0`; then `sub_smul_dslope` gives `(z − c_j) G_{j+1}(z) = G_j(z) − G_j(c_j) = G_j(z)`. Put
`G := (Π_{j<q}(z_k − c_j)) · G_q`. For `z ∉ {c_j}`:
`G(z) = g_k(z) Π_{j<q} (z_k − c_j)/(z − c_j)`. In particular `G(z_k) = g_k(z_k) = 1` and `G(x) = 0` for
`x ∈ Λ ∖ {z_k}` (`g_k(x) = 0`, `x ∉ {c_j}` by D3).

**Step 5 (bound for `G`).** Claim: `|G(z)| ≤ C' e^{φ(z)−φ(z_k)} (1 + t(z))^{−q}` for all `z`, with
`C' := C₁C_∞(M*+1)(1 + 2a)^q`.
- *Far: `t(z) ≥ 2a`.* `|z − c_j| ≥ |z − z_k| − aρ_k ≥ |z − z_k|/2 > 0`, so
  `|(z_k − c_j)/(z − c_j)| ≤ 2aρ_k/|z − z_k| = 2a/t ≤ (1+2a)/(1+t)` (the last because `2a(1+t) ≤ (1+2a)t ⇔ 2a ≤ t`).
  Hence `|G(z)| ≤ |g_k(z)| ((1+2a)/(1+t))^q ≤ C_∞M*(1+2a)^q e^{φ(z)−φ(z_k)}(1+t)^{−q}` (`norm_prod`,
  `Finset.prod_le_prod`).
- *Near: `t(z) < 2a`.* On the sphere `|w − z_k| = 2aρ_k = δ₀ρ_k` the far bound gives
  `|G(w)|e^{−φ(w)} ≤ C_∞M*(1+2a)^q(1+2a)^{−q}e^{−φ(z_k)} = C_∞M*e^{−φ(z_k)} =: B`. `norm_mul_exp_le_of_sphere`
  (with `f := G`, `z₀ := z_k`, `r := δ₀ ∈ (0, 1]`, `B`) gives `|G(z)|e^{−φ(z)} ≤ C_mp B ≤ C₁B` on
  `closedBall z_k (δ₀ρ_k)`, which contains `z`. Since `(1+t)^{−q} ≥ (1+2a)^{−q}`, `|G(z)| ≤ C' e^{φ(z)−φ(z_k)}(1+t)^{−q}`.

**Step 6 (killing the far points of `Γ`).** `S_k := (Γ ∩ D̄^R(z_k)) ∖ {z_k}` has `encard ≤ N`, hence is finite
(`Set.finite_of_encard_le_coe`); let `T := S_k.toFinset`, `#T ≤ N`. Every `σ ∈ T` lies in `Z ∖ {z_k}`, so
`|z_k − σ| ≥ δ₀ρ_k > 0` (D1). Put `P(z) := Π_{σ∈T} (z − σ)/(z_k − σ)` (a polynomial, entire) and `f_k := G · P`.
For each factor: `|(z − σ)/(z_k − σ)| ≤ (|z − z_k| + |z_k − σ|)/|z_k − σ| = 1 + |z − z_k|/|z_k − σ| ≤ 1 + t/δ₀
≤ δ₀^{−1}(1 + t)` (`δ₀ ≤ 1`). Since `δ₀^{−1}(1+t) ≥ 1` and `#T ≤ N`: `|P(z)| ≤ (δ₀^{−1}(1+t))^{#T} ≤ δ₀^{−N}(1+t)^N`
(`Finset.prod_le_pow_card`, then monotonicity of `n ↦ x^n` for `x ≥ 1`).

**Step 7 (the four properties).**
- (a) `f_k(z_k) = G(z_k) · Π_{σ∈T} 1 = 1`.
- (b) For `x ∈ Λ`, `x ≠ z_k`: `G(x) = 0` (Step 4), so `f_k(x) = 0`. For `x ∈ Γ ∩ D̄^R(z_k)`, `x ≠ z_k`: `x ∈ T`, the
  factor `x − x` vanishes, `P(x) = 0`, so `f_k(x) = 0`.
- (c) `|f_k(z)| ≤ C'δ₀^{−N} e^{φ(z)−φ(z_k)} (1+t)^{N−q} = C e^{φ(z)−φ(z_k)} (1 + qdist μ z_k z)^{−m}` (with
  `q = m + N`; `Real.rpow_natCast`, `Real.rpow_add` with `1 + t > 0`).
- (d) From (c) and `(1+t)^{−m} ≤ 1`: `fockNorm φ μ ∞ f_k = ⨆_z ofReal(|f_k(z)|e^{−φ(z)}) ≤ ofReal(Ce^{−φ(z_k)})`
  (`iSup_le`). `f_k = G · P` is entire, so with (d) `MemFock φ μ ∞ f_k`. ∎

No relation between `m` and `N` is needed (`m = 0` is allowed): the `N` extra orders of decay of `G` absorb the at
most `N` linear factors. For `q = 0` there are no `c_j`, `G = g_k` and `P = 1` (`N = 0`); the claims are immediate.

### 4.8 Lemma 46

Fix `Λ`, `δ`, `N`; `δ₀ := min(δ, 1)`, `hδ₀ : 0 < δ₀`.
1. `m ∈ ℕ` with `(m : ℝ) ≥ max(m₀⁶, m₀⁷)`, where `m₀⁶` comes from `lemma6 Cd δ₀ hδ₀` and `m₀⁷` from
   `corollary7' Cd δ₀ hδ₀`; `C₆` from `lemma6` at `m`.
2. `C` from `lemma45 hφ hp hΛ hδ₀ m N`.
3. `R` from `corollary7' Cd δ₀ hδ₀` at `m` and `ε := 1/(2C)`.
Let `Γ` with `Z := Λ ∪ Γ` `δ`-separated and `#(Γ ∩ D̄^R(z)) ≤ N` on `Z`. For `k ∈ Z` let `f_k` be given by
`lemma45` (with this `R`). For `v : ℂ → ℂ` write `‖v‖ := seqNorm φ ∞ Z v`.
- **The extension operator.** For `‖v‖ < ∞`: `|v(k)| ≤ ‖v‖e^{φ(k)}`, hence `|v(k)f_k(z)| ≤ C‖v‖e^{φ(z)}(1+qdist μ k z)^{−m}`.
  On a ball `U = ball z₀ 1`: for `|k − z₀| ≥ 2`, `|k − z| ≥ |k − z₀|/2`, so
  `(1 + qdist μ k z)^{−m} ≤ 2^m(1 + qdist μ k z₀)^{−m}`, summable over `k ∈ Z` by `lemma6` (second form; real
  summability from `ENNReal.summable_toReal`); the finitely many `k` with `|k − z₀| < 2` are bounded by `1`. With
  `sup_U e^{φ} < ∞`, `Complex.differentiableOn_tsum_of_summable_norm` shows that `E(v) := Σ_k v(k) f_k` is entire, and
  `|E(v)(z)|e^{−φ(z)} ≤ CC₆‖v‖` (`lemma6`): `E(v) ∈ F^∞_φ`, `‖E(v)‖_∞ ≤ CC₆‖v‖`. `E` is linear.
- **The error.** For `z_j ∈ Z`: `E(v)(z_j) − v(z_j) = Σ_{k ≠ j} v(k)f_k(z_j)` (`f_j(z_j) = 1`). If `k ≠ j` and
  `z_j ∈ D̄^R(z_k)` then `f_k(z_j) = 0` (Lemma 45(b): `z_j ∈ Λ ∖ {z_k}` or `z_j ∈ (Γ ∩ D̄^R(z_k)) ∖ {z_k}`). Otherwise
  `Rρ(z_k) ≤ |z_j − z_k|`. So `|E(v)(z_j) − v(z_j)|e^{−φ(z_j)} ≤ C‖v‖ Σ_{k: Rρ(k) ≤ |z_j − k|}(1+qdist μ k z_j)^{−m}
  ≤ C‖v‖/(2C) = ‖v‖/2` (`corollary7'`, `Z` is `δ₀`-separated). Hence `seqNorm φ ∞ Z (E(v) − v) ≤ ‖v‖/2`.
- **Iteration.** Given `v` with `‖v‖ < ∞`: `v_0 := v`, `v_{n+1} := v_n − E(v_n)`. Then `‖v_n‖ ≤ 2^{−n}‖v‖`,
  `|E(v_n)(z)| ≤ CC₆2^{−n}‖v‖e^{φ(z)}`, so `F := Σ_n E(v_n)` converges locally uniformly
  (`Complex.differentiableOn_tsum_of_summable_norm` again): `F` is entire, `‖F‖_∞ ≤ 2CC₆‖v‖ < ∞`. On `Z`,
  `Σ_{n<N'} E(v_n)(z_j) = v(z_j) − v_{N'}(z_j)` (telescoping) and `|v_{N'}(z_j)| ≤ 2^{−N'}‖v‖e^{φ(z_j)} → 0`, so
  `F(z_j) = v(z_j)`. Thus `Z ∈ Int F^∞_φ`. ∎

### 4.9 `interpolation_necessity`

1. `lemma27a hφ.doublingWeight hp hΛ`: `Λ` is `ρ`-separated; `isRhoSeparated_iff` gives `δ_Λ > 0`.
2. `exists_sparse_avoiding hμ hδ_Λ hΛ_sep` (`hΛ_sep : IsRhoSeparatedWith μ δ_Λ Λ`): `δ' > 0`.
3. `lemma46 hφ hp hΛ hδ' 1` (`N := 1`): `R > 0`.
4. `encard_inter_rhoClosedBall_le_one Cd R`: `R'`.
5. `exists_sparse_avoiding` at `R'`: `Γ` with `Λ ∩ Γ = ∅`, `Λ ∪ Γ` `δ'`-separated, `Γ` `R'`-separated (hence
   `#(Γ ∩ D̄^R(z)) ≤ 1` for all `z`), `lowerDensity μ Γ > 0`.
6. `lemma46`: `Λ ∪ Γ ∈ Int F^∞_φ`; `upperDensity_le_of_isInterpolating hφ.doublingWeight` (`p = ∞`):
   `D⁺(Λ ∪ Γ) ≤ crit`.
7. `upperDensity_add_lowerDensity_le`: `D⁺(Λ) + D⁻(Γ) ≤ crit`. If `D⁺(Λ) ≥ crit`, then since `crit ≠ ∞` and
   `D⁻(Γ) ≠ 0`, `crit < crit + D⁻(Γ) ≤ D⁺(Λ) + D⁻(Γ) ≤ crit` (`ENNReal.lt_add_right`), a contradiction. So
   `D⁺(Λ) < crit`. ∎

## 5. Lean statements (verbatim copy of `MarcoMassanedaOrtega/InterpolationNecessity.lean`, proofs omitted)

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.NoSampInt
import MarcoMassanedaOrtega.SamplingNecessity
import MarcoMassanedaOrtega.Transfer
import MarcoMassanedaOrtega.Local

/-!
# M18 — Necessary conditions for interpolation (paper, §8, pp. 908–910)

Blueprint: `blueprint/M18_InterpolationNecessity.md`.

* Theorem 44 (`theorem44`) and its extension to all `p` (`upperDensity_le_of_isInterpolating`):
  `Λ ∈ Int F^p_φ ⇒ D⁺(Λ) ≤ 1/2π`, for general doubling weights.
* Lemmas 45 and 46 (`lemma45`, `lemma46`), **corrected** (NOTEBOOK): the paper vanishes on
  `D^{1/ε}(z_k)` and claims `#Σ ∩ D^{1/ε}(z) ≤ C` uniformly in `ε` for a net `Σ` of density
  `ε/π`, which is false (`≈ 1/(πε)` points for `φ = |z|²`).  Here the vanishing radius `R` is
  fixed and the auxiliary sequence `Γ` (the paper's `Σ`) is sparse at scale `R`; the constant of
  Lemma 45 does not depend on `Γ` or `R`.  Lemma 33 (M13, cluster form) is used only for the
  bounded cluster `{z_k} ∪ {c_j}`; the at most `N` points of `Γ ∩ D̄^R(z_k)` are killed by
  explicit linear factors.
* `exists_sparse_avoiding`: the auxiliary sequence (a net is not needed).
* `interpolation_necessity`: the strict inequality `D⁺(Λ) < 1/2π` (necessity in Theorem B), for
  regular weights (Lemma 33 is only available in that class).

All statements are proved here (the blueprint gives the detailed proofs; deviations are listed
in its Implementation notes).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Densities and sparse sets -/

/-- Superadditivity of the densities on a disjoint union:
`D⁺(Λ) + D⁻(Γ) ≤ D⁺(Λ ∪ Γ)`. -/
theorem upperDensity_add_lowerDensity_le (μ : Measure ℂ) {Λ Γ : Set ℂ} (h : Disjoint Λ Γ) :
    upperDensity μ Λ + lowerDensity μ Γ ≤ upperDensity μ (Λ ∪ Γ) := by
  …

/-- A sufficiently separated set has at most one point in each disc `D̄^R(z)`. -/
theorem encard_inter_rhoClosedBall_le_one (Cd : ℝ≥0) (R : ℝ) :
    ∃ R' : ℝ, 0 < R' ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ Γ : Set ℂ,
      IsRhoSeparatedWith μ R' Γ → ∀ z : ℂ, (Γ ∩ rhoClosedBall μ z R).encard ≤ 1 := by
  …

/-- Near every point `z` there is a point `z'`, `|z' - z| ≤ (c/2) ρ(z)`, at distance
`≥ (c/4) ρ(z)` from a `δ`-separated `Λ`, if `4c ≤ δ` and `c ≤ 1` (two candidates, `z` and
`z + (c/2) ρ(z)`, and a disc `D(z, c ρ(z))` contains at most one point of `Λ`). -/
private theorem exists_far_point {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} {δ c : ℝ} (hc : 0 < c) (hcδ : 4 * c ≤ δ) (hc1 : c ≤ 1)
    (hΛ : IsRhoSeparatedWith μ δ Λ) (z : ℂ) :
    ∃ z', dist z' z ≤ c / 2 * massRadius μ z ∧
      ∀ a ∈ Λ, c / 4 * massRadius μ z ≤ dist z' a := by
  …

/-- Separation with respect to `max ρ` at scale `R` gives a bound at the scale of the first
point: `|x - y| < R max(ρ(x), ρ(y)) ⇒ |x - y| ≤ T ρ(x)` (sublinear growth of `ρ`). -/
private theorem dist_le_of_lt_mul_max (Cd : ℝ≥0) {R : ℝ} (hR : 0 ≤ R) :
    ∃ T : ℝ, 0 < T ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ x y : ℂ,
      dist x y < R * max (massRadius μ x) (massRadius μ y) → dist x y ≤ T * massRadius μ x := by
  …

/-- A countable set `Γ` with a point within `T ρ(w)` of every `w` has positive lower density
(each `D^t(z)` is covered by the discs `D^{T'}(γ)`, `γ ∈ Γ ∩ D̄^{Lt}(z)`, of bounded mass). -/
private theorem lowerDensity_pos_of_covering {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {Γ : Set ℂ} (hΓ : Γ.Countable) {T : ℝ} (hT : 0 ≤ T)
    (hcov : ∀ w, ∃ γ ∈ Γ, dist w γ ≤ T * massRadius μ w) : 0 < lowerDensity μ Γ := by
  …

/-- **The auxiliary sequence of §8.**  Given a `δ`-separated `Λ`, there is `δ' > 0` such that for
every `R` there is a sequence `Γ`, disjoint from `Λ`, `R`-separated, of positive lower density,
with `Λ ∪ Γ` `δ'`-separated; `δ'` does not depend on `R`.  (The paper uses a net for `2εφ`.)
The proof takes for `Γ` a maximal `max(R, 1)`-separated subset of the points `x` with
`|x - λ| ≥ h ρ(x)` for all `λ ∈ Λ`, `h = min(δ, 1)/32`, and gives `δ' = min(δ, h/(1+h))`
(blueprint M18 §4.3 and Implementation notes). -/
theorem exists_sparse_avoiding {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ) (hΛ : IsRhoSeparatedWith μ δ Λ) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ R : ℝ, ∃ Γ : Set ℂ, Disjoint Λ Γ ∧
      IsRhoSeparatedWith μ δ' (Λ ∪ Γ) ∧ IsRhoSeparatedWith μ R Γ ∧ 0 < lowerDensity μ Γ := by
  …

/-! ## The non-strict inequality -/

/-- `(1 + c) · (1/2π) = 1/2π + c/2π`. -/
private theorem ofReal_one_add_mul_criticalDensity {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal (1 + c) * criticalDensity =
      criticalDensity + ENNReal.ofReal (c / (2 * Real.pi)) := by
  …

/-- **Theorem 44** (p. 908): if `Λ ∈ Int F²_φ` then `D⁺_{Δφ}(Λ) ≤ 1/2π` (general doubling
weights). -/
theorem theorem44 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hΛ : IsInterpolating φ μ 2 Λ) : upperDensity μ Λ ≤ criticalDensity := by
  …

/-- **Theorem 44 for every `p`** (p. 908, "by Theorem 35 it is enough to consider `p = 2`"):
`Λ ∈ Int F^p_φ ⇒ D⁺_{Δφ}(Λ) ≤ 1/2π`, `1 ≤ p ≤ ∞` (general doubling weights). -/
theorem upperDensity_le_of_isInterpolating {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ}
    (hΛ : IsInterpolating φ μ p Λ) : upperDensity μ Λ ≤ criticalDensity := by
  …

/-! ## Lemmas 45 and 46 (corrected) -/

/-- `q` points on the segment from `z + r` to `z + 2r`, pairwise at distance `≥ r/(q+1)` (they
replace the paper's points `c_j` on a circle: only distinctness and separation matter). -/
private theorem exists_cluster (q : ℕ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset ℂ, S.card = q ∧ (∀ c ∈ S, r ≤ dist c z ∧ dist c z ≤ 2 * r) ∧
      ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → r / (q + 1) ≤ dist c c' := by
  …

/-- `g · Π_{c ∈ S} (z_k - c)/(z - c)` as an entire function, for `g` vanishing on `S`. -/
private theorem exists_divided {g : ℂ → ℂ} (hg : Differentiable ℂ g) (S : Finset ℂ)
    (hS : ∀ c ∈ S, g c = 0) (zk : ℂ) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      ∀ z, G z * ∏ c ∈ S, (z - c) = g z * ∏ c ∈ S, (zk - c) := by
  …

/-- Far from the cluster `S ⊆ D̄(z_k, 2sρ)`, i.e. for `|z - z_k| ≥ 4sρ`, the factor
`Π_{c ∈ S} (z_k - c)/(z - c)` is `≤ ((1 + 4s)/(1 + |z - z_k|/ρ))^{#S}`. -/
private theorem norm_mul_pow_le_of_far {G g : ℂ → ℂ} {S : Finset ℂ} {zk z : ℂ} {ρ s : ℝ}
    (hρ : 0 < ρ) (hs : 0 < s) (hS : ∀ c ∈ S, dist c zk ≤ 2 * s * ρ)
    (hz : 4 * s * ρ ≤ dist zk z)
    (hG : G z * ∏ c ∈ S, (z - c) = g z * ∏ c ∈ S, (zk - c)) :
    ‖G z‖ * (1 + dist zk z / ρ) ^ S.card ≤ ‖g z‖ * (1 + 4 * s) ^ S.card := by
  …

/-- The factors killing the points `σ` of `Γ` near `z_k`:
`|Π_σ (z - σ)/(z_k - σ)| ≤ (δ₀⁻¹ (1 + |z - z_k|/ρ))^{#T}` if `|σ - z_k| ≥ δ₀ ρ`, `δ₀ ≤ 1`. -/
private theorem norm_prod_div_le {T : Finset ℂ} {zk z : ℂ} {ρ δ₀ : ℝ} (hρ : 0 < ρ)
    (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1) (hT : ∀ σ ∈ T, δ₀ * ρ ≤ dist zk σ) :
    ‖∏ σ ∈ T, (z - σ) / (zk - σ)‖ ≤ (δ₀⁻¹ * (1 + dist zk z / ρ)) ^ T.card := by
  …

/-- The `ℓ^p_φ` norm of the datum `δ_{a}` is `≤ e^{-φ(a)}`. -/
private theorem seqNorm_ite_le {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (Λ : Set ℂ) (a : ℂ) :
    seqNorm φ p Λ (fun z ↦ if z = a then 1 else 0) ≤ ENNReal.ofReal (Real.exp (-φ a)) := by
  …

/-- The points of the cluster `S` around `z_k` and the point `z_k` itself form a set `F` that is
`ε₀`-separated from `Λ ∪ F` at the scale `ρ` (Lemma 45, first step). -/
private lemma lemma45_cluster {μ : Measure ℂ} {Λ Γ : Set ℂ} {zk : ℂ} {δ₀ s ε₀ : ℝ} {q : ℕ}
    (hs : 0 < s) (hρk : 0 < massRadius μ zk) (hδ₀1 : δ₀ ≤ 1) (hsdef : s = δ₀ / 4)
    (hε₀def : ε₀ = s / (2 * (q + 1)))
    (hD1 : ∀ x ∈ Λ ∪ Γ, x ≠ zk → δ₀ * massRadius μ zk ≤ dist x zk) :
    ∃ S : Finset ℂ, S.card = q ∧ zk ∉ S ∧ (∀ c ∈ S, dist c zk ≤ 2 * s * massRadius μ zk) ∧
      (∀ x ∈ Λ ∪ Γ, x ≠ zk → x ∉ S) ∧
      ∀ b ∈ insert zk S, ∀ a ∈ Λ ∪ ((insert zk S : Finset ℂ) : Set ℂ), a ≠ b →
        ε₀ * massRadius μ b ≤ dist a b := by
  …

/-- The function `g_k ∈ F^p_φ`, interpolating the datum `δ_{z_k}` on `Λ ∪ F` (Lemma 33 applied
to `F ∋ z_k`), with the pointwise bound `|g_k| e^{-φ} ≤ C_i M_s e^{-φ(z_k)}`. -/
private lemma lemma45_g {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ}
    {F : Finset ℂ} {zk : ℂ} (hzk : zk ∈ F) {Ms : ℝ≥0} {Ci : ℝ} (hCi : 0 < Ci)
    (hCi' : ∀ g : ℂ → ℂ, Differentiable ℂ g → ∀ z,
      ENNReal.ofReal (‖g z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal Ci * fockNorm φ μ p g)
    (hIF : IsInterpolatingWith φ μ p (Λ ∪ ↑F) Ms) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g zk = 1 ∧ (∀ a ∈ Λ, a ≠ zk → g a = 0) ∧
      (∀ c ∈ F, c ≠ zk → g c = 0) ∧
      ∀ z, ‖g z‖ * Real.exp (-φ z) ≤ Ci * Ms * Real.exp (-φ zk) := by
  …

/-- The divided function `G = g Π (z_k - c)/(z - c)` satisfies the weighted bound
`|G| e^{-φ} (1 + |z - z_k|/ρ)^q ≤ C₁ B (1 + 4s)^q` (far from `z_k` by the cluster estimate, near
`z_k` by the weighted maximum principle). -/
private lemma lemma45_G_bound {φ : ℂ → ℝ} {μ : Measure ℂ} {zk : ℂ} {δ₀ s B C₁ Cm : ℝ} {q : ℕ}
    {S : Finset ℂ} {g G : ℂ → ℂ} (hρk : 0 < massRadius μ zk) (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1)
    (hsdef : s = δ₀ / 4) (hs : 0 < s) (hB : 0 ≤ B) (hC₁ : 1 ≤ C₁) (hCm : Cm ≤ C₁)
    (hmp : ∀ G : ℂ → ℂ, Differentiable ℂ G → ∀ r B : ℝ, 0 < r → r ≤ 1 →
      (∀ w ∈ sphere zk (r * massRadius μ zk), ‖G w‖ * Real.exp (-φ w) ≤ B) →
        ∀ z ∈ closedBall zk (r * massRadius μ zk), ‖G z‖ * Real.exp (-φ z) ≤ Cm * B)
    (hG : Differentiable ℂ G) (hScard : S.card = q)
    (hS2 : ∀ c ∈ S, dist c zk ≤ 2 * s * massRadius μ zk)
    (hGeq : ∀ z, G z * ∏ c ∈ S, (z - c) = g z * ∏ c ∈ S, (zk - c))
    (hgbound : ∀ z, ‖g z‖ * Real.exp (-φ z) ≤ B) (z : ℂ) :
    ‖G z‖ * Real.exp (-φ z) * (1 + qdist μ zk z) ^ q ≤ C₁ * B * (1 + 4 * s) ^ q := by
  …

/-- The polynomial factor `P = Π_{σ ∈ Γ ∩ D̄^R(z_k) ∖ {z_k}} (z - σ)/(z_k - σ)` killing the
points of `Γ` near `z_k`. -/
private lemma lemma45_P {μ : Measure ℂ} {Γ : Set ℂ} {zk : ℂ} {δ₀ R : ℝ} {N : ℕ}
    (hρk : 0 < massRadius μ zk) (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1)
    (hcard : (Γ ∩ rhoClosedBall μ zk R).encard ≤ N)
    (hD1 : ∀ x ∈ Γ, x ≠ zk → δ₀ * massRadius μ zk ≤ dist x zk) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P zk = 1 ∧
      (∀ a ∈ Γ ∩ rhoClosedBall μ zk R, a ≠ zk → P a = 0) ∧
      ∀ z, ‖P z‖ ≤ δ₀⁻¹ ^ N * (1 + qdist μ zk z) ^ N := by
  …

/-- The product `f = G P` satisfies the pointwise and `F^∞_φ` bounds of Lemma 45. -/
private lemma lemma45_combine {φ : ℂ → ℝ} {μ : Measure ℂ} {zk : ℂ} {G P : ℂ → ℂ}
    {C D Cg : ℝ} {m N q : ℕ} (hq : q = m + N) (hρk : 0 < massRadius μ zk) (hD : 0 ≤ D)
    (hG : Differentiable ℂ G) (hP : Differentiable ℂ P)
    (hGb : ∀ z, ‖G z‖ * Real.exp (-φ z) * (1 + qdist μ zk z) ^ q ≤ Cg)
    (hPb : ∀ z, ‖P z‖ ≤ D * (1 + qdist μ zk z) ^ N)
    (hDC : D * Cg ≤ C * Real.exp (-φ zk)) :
    Differentiable ℂ (fun z ↦ G z * P z) ∧
      fockNorm φ μ ∞ (fun z ↦ G z * P z) ≤ ENNReal.ofReal (C * Real.exp (-φ zk)) ∧
      ∀ z, ‖G z * P z‖ ≤
        C * Real.exp (φ z - φ zk) * (1 + qdist μ zk z) ^ (-(m : ℝ)) := by
  …

/-- **Lemma 45** (p. 909), corrected.  Let `Λ ∈ Int F^p_φ`, `δ > 0` and `m, N ∈ ℕ`.  There is `C`
such that for every `Γ` and `R` with `Z = Λ ∪ Γ` `δ`-separated, and every `z_k ∈ Z` with
`#(Γ ∩ D̄^R(z_k)) ≤ N`, there is `f_k ∈ F^∞_φ` with
(a) `f_k(z_k) = 1`; (b) `f_k = 0` on `Λ ∖ {z_k}` and on `(Γ ∩ D̄^R(z_k)) ∖ {z_k}`;
(c) `|f_k(z)| ≤ C e^{φ(z) - φ(z_k)} (1 + |z - z_k|/ρ(z_k))^{-m}`; (d) `‖f_k‖_{F^∞} ≤ C e^{-φ(z_k)}`.
The constant does not depend on `Γ`, `R` or `z_k`. -/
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
            C * Real.exp (φ z - φ zk) * (1 + qdist (densityMeasure w) zk z) ^ (-(m : ℝ)) := by
  …

/-- A nonnegative family whose `ofReal`-sum is `≤ ofReal c` is summable with sum `≤ c`. -/
private theorem summable_of_tsum_ofReal_le {ι : Type*} {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) {c : ℝ}
    (hc : 0 ≤ c) (h : ∑' i, ENNReal.ofReal (g i) ≤ ENNReal.ofReal c) :
    Summable g ∧ ∑' i, g i ≤ c := by
  …

/-- The kernel weights `((1 + |a - z|/ρ(a))^m)⁻¹` are comparable at nearby points. -/
private lemma iTF_hcomp {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) (m : ℕ)
    (a z₀ w : ℂ) (hw : w ∈ ball z₀ (massRadius μ z₀ / 2)) :
    ((1 + qdist μ a w) ^ m)⁻¹ ≤ 2 ^ m * ((1 + qdist μ a z₀) ^ m)⁻¹ := by
  …

/-- The terms of the pseudo-extension `E(v) = Σ_k v(k) f_k` are dominated, and the sum is
summable and bounded by `C C₆ B e^{φ(z)}`. -/
private lemma iTF_Esum {φ : ℂ → ℝ} {Z : Set ℂ} {ω : ℂ → ℂ → ℝ} {C C₆ : ℝ} (hC : 0 < C)
    (hωs : ∀ z, Summable (fun a : Z ↦ ω a z) ∧ ∑' a : Z, ω a z ≤ C₆) {f : ℂ → ℂ → ℂ}
    (hfb : ∀ k ∈ Z, ∀ z, ‖f k z‖ ≤ C * Real.exp (φ z - φ k) * ω k z) (v : ℂ → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ k ∈ Z, ‖v k‖ * Real.exp (-φ k) ≤ B) :
    (∀ (k : Z) (z : ℂ), ‖v k * f k z‖ ≤ C * B * Real.exp (φ z) * ω k z) ∧ ∀ z,
      Summable (fun k : Z ↦ ‖v k * f k z‖) ∧
        ‖∑' k : Z, v k * f k z‖ ≤ C * C₆ * B * Real.exp (φ z) := by
  …

/-- `E v` is entire: locally uniform domination on `D(z₀, ρ(z₀)/2)`. -/
private lemma iTF_Ediff {φ : ℂ → ℝ} {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    (hφc : Continuous φ) {Z : Set ℂ} {m : ℕ} {ω : ℂ → ℂ → ℝ} {C : ℝ} (hC : 0 < C)
    (hωs : ∀ z, Summable (fun a : Z ↦ ω a z)) (hω0 : ∀ a z, 0 ≤ ω a z)
    (hcomp : ∀ a z₀ w, w ∈ ball z₀ (massRadius μ z₀ / 2) → ω a w ≤ 2 ^ m * ω a z₀)
    {f : ℂ → ℂ → ℂ} (hfd : ∀ k ∈ Z, Differentiable ℂ (f k)) {v : ℂ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hterm : ∀ (k : Z) (z : ℂ), ‖v k * f k z‖ ≤ C * B * Real.exp (φ z) * ω k z) :
    Differentiable ℂ (fun z ↦ ∑' k : Z, v k * f k z) := by
  …

/-- The error `v - E(v)` on `Z` is at most `B/2` (weighted). -/
private lemma iTF_Eerr {φ : ℂ → ℝ} {Z : Set ℂ} {f : ℂ → ℂ → ℂ} (hf1 : ∀ k ∈ Z, f k k = 1)
    (herr : ∀ j ∈ Z, ∑' k : Z, ENNReal.ofReal
        (if (k : ℂ) = j then 0 else ‖f k j‖ * Real.exp (φ k - φ j)) ≤ ENNReal.ofReal (1 / 2))
    (v : ℂ → ℂ) {B : ℝ} (hB : 0 ≤ B) (hv : ∀ k ∈ Z, ‖v k‖ * Real.exp (-φ k) ≤ B) {j : ℂ}
    (hj : j ∈ Z) (hs : Summable (fun k : Z ↦ ‖v k * f k j‖)) :
    ‖v j - ∑' k : Z, v k * f k j‖ * Real.exp (-φ j) ≤ B / 2 := by
  …

/-- A series of entire functions dominated by `K e^{φ} 2⁻ⁿ` is entire. -/
private lemma iTF_diff_tsum {φ : ℂ → ℝ} (hφc : Continuous φ) {e : ℕ → ℂ → ℂ} {K : ℝ}
    (hK : 0 ≤ K) (hd : ∀ n, Differentiable ℂ (e n))
    (hb : ∀ n z, ‖e n z‖ ≤ K * Real.exp (φ z) * (1 / 2) ^ n) :
    Differentiable ℂ (fun z ↦ ∑' n, e n z) := by
  …

/-- The iteration `v_{n+1} = v_n - E(v_n)`: if `E` maps weighted-bounded data to entire functions
with `|E v| ≤ K B e^φ` and `‖v - E v‖ ≤ B/2` on `Z`, then every datum is interpolated by
`Σ_n E(v_n)`. -/
private lemma iTF_iterate {φ : ℂ → ℝ} (hφc : Continuous φ) {Z : Set ℂ} {K : ℝ} (hK : 0 ≤ K)
    (E : (ℂ → ℂ) → ℂ → ℂ)
    (hEd : ∀ (v : ℂ → ℂ) (B : ℝ), 0 ≤ B → (∀ k ∈ Z, ‖v k‖ * Real.exp (-φ k) ≤ B) →
      Differentiable ℂ (E v))
    (hEb : ∀ (v : ℂ → ℂ) (B : ℝ), 0 ≤ B → (∀ k ∈ Z, ‖v k‖ * Real.exp (-φ k) ≤ B) → ∀ z,
      ‖E v z‖ ≤ K * B * Real.exp (φ z))
    (hEe : ∀ (v : ℂ → ℂ) (B : ℝ), 0 ≤ B → (∀ k ∈ Z, ‖v k‖ * Real.exp (-φ k) ≤ B) →
      ∀ j ∈ Z, ‖v j - E v j‖ * Real.exp (-φ j) ≤ B / 2)
    (v : ℂ → ℂ) (hv : seqNorm φ ∞ Z v < ∞) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ z, ‖F z‖ * Real.exp (-φ z) ≤ 2 * K * (seqNorm φ ∞ Z v).toReal) ∧ ∀ j ∈ Z, F j = v j := by
  …

/-- **The proof of Lemma 46** (pp. 909–910), abstractly: if the functions `f_k`, `k ∈ Z`, are
entire, `f_k(k) = 1`, `|f_k(z)| ≤ C e^{φ(z) - φ(k)} (1 + |z - k|/ρ(k))^{-m}` with
`sup_z Σ_k (1 + |z - k|/ρ(k))^{-m} ≤ C₆`, and the error `Σ_{k ≠ j} |f_k(j)| e^{φ(k) - φ(j)}` is
`≤ 1/2` at every `j ∈ Z`, then `Z ∈ Int F^∞_φ`.  The pseudo-extension
`E(v) = Σ_k v(k) f_k` satisfies `‖v - E(v)|_Z‖ ≤ ‖v‖/2`, and `Σ_n E(v_n)`, `v_{n+1} = v_n - E(v_n)`,
interpolates `v` (no operator algebra). -/
private theorem isInterpolating_top_of_family {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφc : Continuous φ) {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {Z : Set ℂ} {m : ℕ}
    {C C₆ : ℝ} (hC : 0 < C) (hC₆ : 0 ≤ C₆)
    (h6 : ∀ z, ∑' a : Z, ENNReal.ofReal (((1 + qdist μ a z) ^ m)⁻¹) ≤ ENNReal.ofReal C₆)
    (f : ℂ → ℂ → ℂ) (hfd : ∀ k ∈ Z, Differentiable ℂ (f k)) (hf1 : ∀ k ∈ Z, f k k = 1)
    (hfb : ∀ k ∈ Z, ∀ z, ‖f k z‖ ≤ C * Real.exp (φ z - φ k) * ((1 + qdist μ k z) ^ m)⁻¹)
    (herr : ∀ j ∈ Z, ∑' k : Z, ENNReal.ofReal
        (if (k : ℂ) = j then 0 else ‖f k j‖ * Real.exp (φ k - φ j)) ≤ ENNReal.ofReal (1 / 2)) :
    IsInterpolating φ μ ∞ Z := by
  …

/-- **Lemma 46** (p. 909), corrected: `Z = Λ ∪ Γ ∈ Int F^∞_φ` (same `φ`, NOTEBOOK) as soon as
`Z` is `δ`-separated and `Γ` is sparse at a scale `R` that depends only on `Λ`, `δ`, `N`. -/
theorem lemma46 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {Λ : Set ℂ} (hΛ : IsInterpolating φ (densityMeasure w) p Λ) {δ : ℝ}
    (hδ : 0 < δ) (N : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ Γ : Set ℂ, IsRhoSeparatedWith (densityMeasure w) δ (Λ ∪ Γ) →
      (∀ z ∈ Λ ∪ Γ, (Γ ∩ rhoClosedBall (densityMeasure w) z R).encard ≤ N) →
      IsInterpolating φ (densityMeasure w) ∞ (Λ ∪ Γ) := by
  …

/-! ## The strict inequality -/

/-- **Necessity in Theorem B** for regular weights (pp. 908–910): if `Λ ∈ Int F^p_φ`,
`1 ≤ p ≤ ∞`, then `D⁺_{Δφ}(Λ) < 1/2π`. -/
theorem interpolation_necessity {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ}
    (hΛ : IsInterpolating φ (densityMeasure w) p Λ) :
    upperDensity (densityMeasure w) Λ < criticalDensity := by
  …

end MMO
```

## 6. Implementation notes

- **Order of the constants** is the whole point of the correction: in `lemma45`, `C` before `Γ, R`; in `lemma46`, `R`
  after `C`; in `interpolation_necessity`, `δ'` (from `Λ`) before `R` (from `δ'`), `R'` (from `R`) before `Γ`.
- `lemma45`, the functions `G_j`: iterate `dslope` (no `Function.update`); for `q = 0`, `G = g_k`. The circle points:
  `c j := zk + (a * ρ_k : ℂ) * Complex.exp (2 * π * I * j / q)`; for the separation (D4) one can avoid trigonometry by
  any explicit choice of `q` distinct points on the circle with pairwise distance `≥ bρ_k` (only distinctness and a
  lower bound depending on `q`, `δ₀` matter). The set `T` is `(Set.finite_of_encard_le_coe h).toFinset` for
  `S_k ⊆ Γ ∩ D̄^R(z_k)` (`Set.encard_mono`). `P` is a `Finset.prod` of entire functions (`Differentiable.finset_prod`).
- `lemma45` uses `hφ` through `hφ.doublingWeight`, `hφ.doublingWith` and M13's `lemma33_uniform` (which needs the
  regular class); `hδ` for the circle radius; `hp` for `fockNorm_top_le` and Lemma 33.
- `lemma46`, choice: `f : Z → ℂ → ℂ` by `Classical.choose` from `lemma45`; the iteration `v_n` is a `Nat.rec` on
  functions `ℂ → ℂ`.
- `exists_sparse_avoiding`: (planned) the moved point `σ̃` via `Classical.choose` on the pigeonhole;
  `Γ := (fun σ ↦ σ̃) '' Σ₀`. *Superseded:* the formal proof uses a simpler construction, see below.
- `theorem44`: the rewriting of `lemma38`'s weight and measure into `(1+ε)φ`, `ofReal(1+ε) • μ` goes through
  `lemma40_general`'s hypotheses `hψ : ∀ z, ψ₂ z = c * ψ₁ z` and `hν : ν₂ = ofReal c • ν₁` (no `funext` needed).
- Hypotheses are minimal: `exists_sparse_avoiding`'s `hδ` for `countRho_le` (formal proof: for `c = min(δ,1)/4 > 0`);
  no `R ≥ 1` hypothesis (internally `R₁ = max(R, 1)`).

### Formal proof (2026-11-04, branch `impl/im-intnec`)

All eight statements are proved in `InterpolationNecessity.lean` (no new file; every auxiliary lemma is `private`).
`#print axioms`: `upperDensity_add_lowerDensity_le`, `encard_inter_rhoClosedBall_le_one`, `exists_sparse_avoiding`
use only `propext, Classical.choice, Quot.sound`; the other five also `sorryAx`, coming only from the upstream
statements still being proved (`exists_isNet`, `lemma37`, `lemma38`, `lemma40_general`, `theorem35`,
`IsInterpolating.exists_isInterpolatingWith`, `lemma27a`, and `lemma33_uniform` through them). No unused hypothesis in
any frozen statement. Deviations from §4:

- **§4.1** (superadditivity). Mathlib's `le_limsup_add` needs an `AddCommGroup`, so the inequality is proved directly
  with `le_limsup_iff`: for `y < D⁺(Λ) + D⁻(Γ)` either one of the two densities is `0`, or
  `ENNReal.exists_lt_add_of_lt_add` splits `y < y₁ + y₂`, and `frequently_lt_of_lt_limsup` /
  `eventually_lt_of_lt_liminf` combine with `a(r) + b(r) ≤ u(r)`. No `Monotone.map_limsup_of_continuousAt`.
- **§4.3 replaced by a simpler construction** (`exists_sparse_avoiding`): no counting (`countRho_le` is not used) and
  no moving of points. Put `c := min(δ, 1)/4`, `h := c/8`.
  1. `exists_far_point`: for every `z` there is `z'` with `|z' − z| ≤ (c/2)ρ(z)` and `|z' − λ| ≥ (c/4)ρ(z)` for all
     `λ ∈ Λ`. Two candidates `z` and `z + (c/2)ρ(z)` suffice: if each had a point `λ₁`, `λ₂` of `Λ` within
     `(c/4)ρ(z)`, then `λ₁ ≠ λ₂`, `|λ₁ − λ₂| < cρ(z)`, while `ρ(λ₁) ≥ (3/4)ρ(z)` gives
     `|λ₁ − λ₂| ≥ δρ(λ₁) ≥ 3cρ(z)`.
  2. `Ω := {x : |x − λ| ≥ hρ(x) ∀ λ ∈ Λ}` (the point `z'` of 1 lies in `Ω` since `ρ(z') ≤ 2ρ(z)`), and `Γ` a maximal
     `R₁`-separated subset of `Ω`, `R₁ = max(R, 1)` (`exists_maximal_rhoSeparated`, Zorn as in
     `../MR1682065`, `Sampling/Lemma5.lean`). Then `Λ ∩ Γ = ∅`, `Γ` is `R`-separated, and `Λ ∪ Γ` is
     `δ'`-separated with `δ' = min(δ, h/(1+h))` (cross pairs: `max(ρ(λ), ρ(σ)) ≤ ρ(σ) + |λ − σ| ≤ (1/h + 1)|λ − σ|`).
  3. Covering: for every `w`, take `x ∈ Ω` as in 1 and, by maximality, `γ ∈ Γ` with `|x − γ| < R₁ max(ρ(x), ρ(γ))`;
     `dist_le_of_lt_mul_max` (the blueprint's `T₁ = (1 + R₁A₂)^{1/δ₂}`, from `massRadius_comparison`) gives
     `|w − γ| ≤ (c/2 + 2T₁)ρ(w)`.
  4. `lowerDensity_pos_of_covering` (any countable `Γ` with a point within `Tρ(w)` of every `w`): with `2^k > 2T + 1`
     and `t ≥ 1`, `D^t(z) ⊆ ⋃_{γ ∈ Γ ∩ D̄^{2^k t}(z)} D^{T₄}(γ)`, using only `ρ(w) ≤ (1 + t)ρ(z) ≤ 2tρ(z)` (Lipschitz)
     and then `μ(D^{2^k t}(z)) ≤ Cd^k μ(D^t(z))` (`measure_ball_two_pow_le`), instead of the sublinear growth and the
     threshold `t₀` of step 9. Result: `D⁻(Γ) ≥ (Cd^k K₄)⁻¹`.
  The docstring of `exists_sparse_avoiding` was updated accordingly (it described the planned `δ'`).
- **§4.5–4.6.** `ε := πη` (resp. `2πη`), so that the excess `ofReal(1 + c)·crit = crit + ofReal(c/2π)`
  (`ofReal_one_add_mul_criticalDensity`) is exactly `η`; `ENNReal.le_of_forall_pos_le_add`. `lemma38`'s conclusion is
  passed to `lemma40_general` unchanged, `hψ`/`hν` by `(1 − ε')(1 + 2ε) = 1 + ε`.
- **§4.7 (Lemma 45).** The `q = m + N` points are on a **segment**, not on a circle: `c_j = z_k + sρ_k(1 + j/(q+1))`,
  `j < q`, `s = δ₀/4` (`exists_cluster`: `sρ_k ≤ |c_j − z_k| ≤ 2sρ_k`, pairwise `≥ sρ_k/(q+1)`), so no roots of unity.
  Distances: other points of `Z` are at `≥ 4sρ_k` from `z_k`, hence `≥ 2sρ_k` from the `c_j`; on the cluster
  `ρ ≤ 2ρ_k`, so Lemma 33 applies with `ε₀ = s/(2(q+1))`. Far region `|z − z_k| ≥ 4sρ_k = δ₀ρ_k`, with the factor
  bound `|z_k − c|(1 + t) ≤ (1 + 4s)|z − c|` (`norm_mul_pow_le_of_far`, `(t − 4s)(1 + 2s) ≥ 0`); maximum principle on
  the circle of radius `δ₀ρ_k`. `G` is obtained from `exists_eq_prod_mul_of_eq_zero` (copied, private, from
  `Peak.lean`) through the identity `G(z) Π(z − c) = g(z) Π(z_k − c)` (`exists_divided`), which avoids division.
  The pointwise bound for `g_k` uses `norm_le_fockNorm` directly; `‖δ_{z_k}‖_{ℓ^p} ≤ e^{−φ(z_k)}` is
  `seqNorm_ite_le` (with a private copy of `NoSampInt`'s `seqNorm_le_of_eq_zero`). `P` is bounded by
  `norm_prod_div_le`. Constant: `C = C₁ C_∞ (M* + 1)(1 + 4s)^q δ₀^{−N}`.
- **§4.8 (Lemma 46).** Split into an abstract lemma `isInterpolating_top_of_family` (hypotheses: `f_k` entire,
  `f_k(k) = 1`, the decay bound, `sup_z Σ_k (1 + |z − k|/ρ(k))^{−m} ≤ C₆`, and error `Σ_{k≠j}|f_k(j)|e^{φ(k)−φ(j)} ≤ 1/2`)
  and the combinatorics in `lemma46` (vanishing of `f_k(j)` for `j ∈ D̄^R(k)`, transfer to `corollary7'` by
  indicators on `ℂ` and `tsum_subtype`). All bounds are real, with `B = ‖v‖_{ℓ^∞}.toReal`. Local uniform bound on
  `D(z₀, ρ(z₀)/2)`: `1 + |k − z₀|/ρ(k) ≤ 2(1 + |k − w|/ρ(k))` from `ρ(z₀) ≤ ρ(k) + |k − z₀|` (no case split).
  Lemmas 6 and Corollary 7' are applied with `δ` itself (no `δ₀`). The error splits off the diagonal term with
  `Summable.tsum_eq_add_tsum_ite`; the series `Σ_n E(v_n)` is entire by `differentiableOn_tsum_of_summable_norm`, and
  `F(z_j) = v(z_j)` by telescoping (`Finset.sum_range_sub'`) and `tendsto_nhds_unique`.
- **NOTEBOOK.** No new item about the paper (N18-1 … N18-12 stand). The construction of `Γ` above is a further
  simplification of N18-3 (S): the auxiliary sequence needs neither a net nor the counting bound — a maximal separated
  subset of the points at distance `≳ ρ` from `Λ` works, and its positive lower density follows from the covering
  property and doubling alone.
