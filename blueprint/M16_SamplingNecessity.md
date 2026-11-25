# M16 — Necessary conditions for sampling (Lemma 40 by a dimension argument; Theorem 39)

**Lean file:** `MarcoMassanedaOrtega/SamplingNecessity.lean`.

**Paper:** §6 "Necessary Conditions for Sampling", journal pp. 903–905 (PDF pp. 42–44), TeX l. 3235–3369.

**Statements covered:** Lemma 40 in general form (`lemma40_general`, used in §6 and §8) and as printed (`lemma40`); the
density comparison (`density_le_of_countRho_le`); Lemma 40 in density form (`lemma40_density`); Theorem 39
(`theorem39`), for every doubling weight.

**Depends on** (resolved list, grouped by provider; details in §7):
- **M00** (`Defs.lean`, `Basic.lean`): `IsDoublingWeight`, `IsRegularWeight` (fields `doublingWeight`, `doublingWith`),
  `IsDoublingMeasure` (field `measure_ball_lt_top`), `IsInterpolating`, `IsSampling`, `IsRhoSeparated`, `fockNorm`,
  `seqNorm`, `MemFock`, `countRho`, `rhoClosedBall`, `qdist`, `densityQuot`, `lowerDensity`, `upperDensity`,
  `criticalDensity`, `densityMeasure`.
- **M02** (`Doubling/Basic.lean`): `IsDoublingWeight.exists_isDoublingMeasure`, `IsDoublingWeight.isDoublingMeasure`,
  `IsDoublingWeight.const_mul`, `IsDoublingMeasure.smul`, `IsDoublingMeasure.measure_ball_pos`,
  `massRadius_comparison`, `massRadius_smul_comparison`.
- **M03** (`Integrals.lean`): `lemma6`, `isRhoSeparated_iff`, `IsRhoSeparatedWith.mono`, `countRho_le`.
- **M04** (`Corona.lean`): `lemma11` (limit form, §4.3).
- **M07** (`Local.lean`): `bessel_inequality` (§4.1).
- **M08** (`Transfer.lean`): `lowerDensity_smul` (§4.4).
- **M13** (`SampInt.lean`): `lemma27a` (§4.1).
- **M14** (`Inclusions.lean`, `Nets.lean`): `lemma34` (§4.1), `exists_isNet`, `lemma37`, `lemma38` (§4.4).
- Mathlib (checked): `LinearMap.finrank_le_finrank_of_injective` (`LinearAlgebra/Dimension/StrongRankCondition.lean`),
  `Module.finrank_fintype_fun_eq_card` (`LinearAlgebra/Dimension/Constructions.lean`), `Finset.sum_mul_sq_le_sq_mul_sq`
  (Cauchy–Schwarz for finite sums), `ENNReal.tsum_le_tsum`, `Set.Finite.encard_eq_coe_toFinset_card`,
  `Filter.Tendsto.limsup_comp_le_limsup`, `Filter.Tendsto.liminf_le_liminf_comp` (the `to_dual` of the former;
  `Tendsto v f g → liminf u g ≤ liminf (u ∘ v) f`), `Filter.limsup_le_limsup`, `Filter.liminf_le_liminf`,
  `ENNReal.limsup_const_mul_of_ne_top`, `ENNReal.liminf_const_mul_of_ne_top`, `Real.rpow_le_rpow_of_exponent_le`,
  `ENNReal.le_of_forall_pos_le_add`, `ENNReal.div_le_of_le_mul`, `smul_smul`, `ENNReal.ofReal_mul`.

**Used by:** M18 (Theorem 44: `lemma40_general` with `ψ₁ = φ`, `ψ₂ = (1+ε)φ`, and `density_le_of_countRho_le`), M19
(Theorem A, necessity: `theorem39` with Theorem 36). `lemma40` and `lemma40_density` have no consumer at present.

---

## 1. The paper

**Theorem 39** (p. 903). "Let `Λ` be `ρ`-separated. If `Λ ∈ Samp F²_φ` then `D⁻_{Δφ}(Λ) ≥ 1/2π`."

**Lemma 40** (p. 903). "Let `ε > 0`. Assume `I ∈ Int F²_{(1−ε)φ}` and `S ∈ Samp F²_φ` is `ρ`-separated. There exists a
positive function `ϵ(t)` such that `lim_{t→∞} ϵ(t)/t = 0` and for every `ϵ > 0` there is `t₀ > 0` with
`(1 − ϵ) n_I(z, tρ(z)) ≤ n_S(z, (t + ϵ(t))ρ(z))`, `z ∈ ℂ`, `∀ t ≥ t₀`."

*Proof (printed, pp. 903–905):* frames `k(z,s) = K_φ(z,s) e^{−φ(s)}` and the dual frame `k̃`; the normalised functions
`κ(i,z) = g_i(z) e^{φ(i)}` (Lemma 34 for `(1−ε)φ`) form a Riesz basis of their span; `W_S = ⟨k̃(·,s) : s ∈ S ∩ D^{t+r}(z)⟩`,
`W_I = ⟨κ(·,i) : i ∈ I ∩ D^t(z)⟩`, `T = P_I P_S`; `tr T ≤ #(S ∩ D^{t+r}(z))` and
`tr T ≥ #(I ∩ D^t(z)) (1 − sup_i |⟨P_S κ_i − κ_i, κ_i*⟩|)`; `‖P_S κ_i − κ_i‖² ≲ Σ_{s ∉ D^{t+r}(z)} |κ(s,i) e^{−φ(s)}|²`;
"Applying Lemma 9 with `r^k = t^τ` and `τ` so that `0 < (ε − τ)γ < 1`, we see that there exist `δ ∈ (0,1)`, `c > 0` and a
function `ϵ(t) = ct^{1−δ}` such that `∪_{s ∉ D^{t+cϵ(t)}(z)} D^η(s) ⊂ ℂ ∖ D^{εϵ(t)}(i)`"; then Lemma 34(e).

*Proof of Theorem 39 (printed, p. 905):* "Given `ε > 0` consider a net `I` associated to `(1−2ε)φ`. By Lemma 37,
`I ∈ Int F²_{(1−ε)φ}`, and by Lemma 38, `D⁺_{Δφ}(I) = D⁺_{Δφ}(I) = (1−2ε)/2π`. Now apply Lemma 40: there exist `t₀`
and `ϵ(t)` such that for `t > t₀`
`n_Λ(z, tρ(z)) ≥ (1−ε) n_I(z, (t − ϵ(t))ρ(z)) ≥ ((1−ε)³/2π) μ(D^{t−δ(t)}(z))`, where
`δ(t) = t − ϵ(t) − ϵ(t − ϵ(t))`. This estimate together with Lemma 11 finish the proof."

### 1.1 [NOTEBOOK] items for M16

1. **[NOTEBOOK] p. 905, proof of Theorem 39 (= SOURCE_DIFFERENCES B9).** Lemmas 37 and 38 are cited with roles swapped:
   `I ∈ Int F²_{(1−ε)φ}` is Lemma 38 (with `(1+ε')(1−2ε) = 1−ε`), the density of `I` is Lemma 37. "`D⁺_{Δφ}(I) =
   D⁺_{Δφ}(I)`" should be "`D⁻_{Δφ}(I) = D⁺_{Δφ}(I)`"; the lower density is the one needed.
2. **[NOTEBOOK] p. 905, last display (= B10).** As printed, `D^{t−δ(t)}` with `δ(t) = t − ϵ(t) − ϵ(t−ϵ(t))` is a disc of
   radius `ϵ(t) + ϵ(t−ϵ(t)) = o(t)`, useless for Lemma 11; the intended disc is `D^{δ(t)}`, i.e. radius
   `t − ϵ(t) − ϵ(t−ϵ(t))`. The constant should be `(1−ε)(1−2ε)` (the net has density `(1−2ε)/2π` and Lemma 40 loses
   `(1−ε)`, as B10 says) rather than `(1−ε)³` (since `(1−2ε) < (1−ε)²`); harmless.
3. **[NOTEBOOK] p. 905 (minor gaps in the bookkeeping).** (i) Applying Lemma 40 at `t' = t − ϵ(t)` gives
   `n_S(z, t' + ϵ(t'))`, and `t' + ϵ(t') ≤ t` needs `ϵ(t − ϵ(t)) ≤ ϵ(t)` (true if `ϵ` is nondecreasing, e.g. `ct^{1−δ}`).
   (ii) The net `I` is for `(1−2ε)φ`, so its counting bound is in terms of `ρ_{(1−2ε)φ}` and `Δ((1−2ε)φ) = (1−2ε)μ`;
   passing to `ρ_φ`, `μ` needs the invariance of densities under comparable radius functions (M08) and the scaling
   `D^±_{cμ} = c⁻¹ D^±_μ`. (iii) "Given `ε > 0`": `ε < 1/2` is needed for `(1−2ε)φ` to be a weight.
4. **[NOTEBOOK] p. 903, Lemma 40 (imprecisions).** "Let `ε > 0`": `0 < ε < 1` is needed. The same letter is used for
   the weight `(1−ε)φ` (`\varepsilon`) and the loss `(1−ϵ)` (`\epsilon`), and the proof ends with "`≤ ε`" and "`≲ ϵ`".
5. **[NOTEBOOK] p. 904, proof of Lemma 40 (uncertain, = SOURCE_DIFFERENCES §3c).** "Applying Lemma 9 with `r^k = t^τ`
   and `τ` so that `0 < (ε−τ)γ < 1`": `r^k` does not occur in Lemma 9 and the condition on `τ` is unclear. With the
   corrected Lemma 9 (B3, `ϵ(s) = c r s^{1−γ²}`) and `r = t^τ`, `τ < γ²`, one gets `ϵ(t) = c t^{1−(γ²−τ)}`. **This step is
   not needed in our proof**: the only geometric input is `ρ(i) ≲ (1+t)^{1−δ} ρ(z)` for `i ∈ D̄^t(z)` (Lemma 2, in the
   form `massRadius_comparison`).
6. **[NOTEBOOK] pp. 903–905, Lemma 40 (simplification).** The trace argument (frames, dual frame, Riesz basis, orthogonal
   projections, `tr(P_I P_S)`) can be replaced by a **dimension argument**, which gives the stronger statement
   `n_I(z, tρ(z)) ≤ n_S(z, (t + A(1+t)^{1−δ})ρ(z))` for **all** `z` and **all** `t ≥ 0`, with **no** `(1−ϵ)` loss:
   the map `(a_i)_{i ∈ I∩D̄^t(z)} ↦ (Σ_i a_i κ_i(s))_{s ∈ S ∩ D̄^{t+r}(z)}` is linear and injective once `r ≳ (1+t)^{1−δ}`
   (sampling inequality + Schur test on the tail + Bessel at the points of `I`). Only the decay (Lemma 34(c)) of the
   `g_i` and the Bessel inequality are used; neither the upper Riesz bound nor Lemma 34(e) is needed.
7. **[NOTEBOOK] (§3c of SOURCE_DIFFERENCES: which `ρ`).** Lemma 40 is applied in §6 with the weights `(1−ε)φ, φ` and in
   §8 with `φ, (1+ε)φ`; the discs of the conclusion are those of `ρ_φ` in both cases. `lemma40_general` gives the
   counting inequality for the discs of **both** weights, so both uses are covered without a further comparison.

---

## 2. Design decisions

1. **General form of Lemma 40.** `lemma40_general`: `(ψ₁, ν₁)` a doubling weight, `c > 1`, `ψ₂ = cψ₁` (pointwise
   hypothesis `hψ`), `ν₂ = ENNReal.ofReal c • ν₁` (`hν`), `I ∈ Int F²_{ψ₁}`, `S ∈ Samp F²_{ψ₂}` `ρ_{ν₂}`-separated;
   conclusion for `countRho ν₁` and for `countRho ν₂`, all `z`, all `t ≥ 0`, with an explicit loss
   `A(1+t)^{1−δ}`. Uses: §6 (`ψ₁ = (1−ε)φ`, `ψ₂ = φ`, `c = 1/(1−ε)`, discs of `ν₂ = μ`) and §8 (`ψ₁ = φ`,
   `ψ₂ = (1+ε)φ`, `c = 1+ε`, discs of `ν₁ = μ`). `IsDoublingWeight ψ₂ ν₂` is not a hypothesis: it follows from `h₁` by
   scaling.
2. **The printed Lemma 40** (`lemma40`) is derived from it, with `E(t) = A(1+|t|)^{1−δ}` and `t₀ = 0`.
3. **Densities from counting** (`density_le_of_countRho_le`): one lemma for both §6 and §8, with the explicit loss
   `A(1+t)^{1−δ}`, `δ > 0` (any `A ∈ ℝ`, any `δ > 0`; the proof first reduces to `A ≥ 0`, `δ ≤ 1/2`); it needs only
   M04's limit form `lemma11` with `ε(r) = A'(1+r)^{1−δ'}`. The combination Lemma 40 + Lemma 11 is also stated as
   `lemma40_density` (regular weights).
4. **Theorem 39 for doubling weights** (no regularity: Lemma 34, 37, 38 and Lemma 40 are proved for doubling weights),
   with `criticalDensity ≤ lowerDensity μ Λ` in `ℝ≥0∞`.

---

## 3. Notation

`ρ₁ = ρ_{ν₁}`, `ρ₂ = ρ_{ν₂}`; by `massRadius_smul_comparison Cd₁ c`, `A_c⁻¹ ρ₁ ≤ ρ₂ ≤ A_c ρ₁`, `A_c ≥ 1`.
`n_E(z,t) := countRho ν E z t = #(E ∩ D̄(z, tρ_ν(z)))` (with `ν = ν₁` or `ν₂`). `crit = 1/2π`.
(E') `1/(1 + x^m) ≤ 2^m (1+x)^{-m}` and (E''') `(1+x)^{-m} ≤ (1+R)^{-(m−m₀)} (1+x)^{-m₀}` for `x ≥ R ≥ 0`, `m ≥ m₀`
(M14 §3).

---

## 4. Detailed proofs

### 4.1 Lemma 40, general form (`lemma40_general`)

**Set-up and constants.**
1. `ε₁ := c − 1 > 0`. By `hψ`, `fun z ↦ (1 + ε₁) * ψ₁ z = ψ₂` (`funext`, `ring`), and by `hν`,
   `ENNReal.ofReal (1 + ε₁) • ν₁ = ν₂`. `(ψ₂, ν₂)` is a doubling weight (`IsDoublingWeight.const_mul`, M02).
2. `Cd₁` a doubling constant of `ν₁` (`exists_isDoublingMeasure`); `Cd₁` is also one of `ν₂` (`IsDoublingMeasure.smul`).
3. **Separation.** `I` is `ρ₁`-separated (`lemma27a h₁ (p := 2) _ hI`, M13). `S` is `ρ₂`-separated
   (`hSsep`), hence `ρ₁`-separated (§3). Let `δ₀ > 0` with `IsRhoSeparatedWith ν₁ δ₀` for both `I` and `S`
   (`isRhoSeparated_iff`, `IsRhoSeparatedWith.mono` to the minimum). Likewise `I` is `ρ₂`-separated.
4. **Lemma 6.** `lemma6 Cd₁ δ₀` gives `m₆ > 0`; let `C₆ := C₆(m₆)` (exponent exactly `m₆`) and `m := ⌈m₆⌉₊ + 1`, so
   `m − m₆ ≥ 1`.
5. **Peak functions.** `lemma34 ψ₁ ν₁ h₁ 2 _ I hI ε₁ _ m` gives `C₃₄` and `g_i`, `i ∈ I`, with (rewriting by step 1)
   `g_i ∈ F²_{ψ₂}`, (a) `g_i(i') = δ_{ii'}`, (c) `|g_i(z)| ≤ C₃₄ e^{ψ₂(z) − ψ₂(i)}/(1 + (|z − i|/ρ₁(i))^m)`.
   Put `κ_i := e^{ψ₂(i)} g_i`: then `κ_i(i') = δ_{ii'} e^{ψ₂(i)}` and, by (E'),
   `|κ_i(s)| e^{−ψ₂(s)} ≤ K(s,i) := C₃₄ 2^m (1 + qdist ν₁ i s)^{-m}` (`qdist ν₁ i s = |i − s|/ρ₁(i)`).
6. **Bessel** for `(ψ₂, ν₂)`, `p = 2`, `I`: `bessel_inequality (p := 2) h₂ (by norm_num) hI₂` (M07), with `h₂ : IsDoublingWeight ψ₂ ν₂`
   (step 1) and `hI₂ : IsRhoSeparated ν₂ I` (step 3), gives `C_B : ℝ≥0` (possibly `0`; no positivity is needed below)
   with `Σ_{i∈I} |F(i)|² e^{−2ψ₂(i)} ≤ C_B² ‖F‖²_{F²_{ψ₂}}` for `F ∈ F²_{ψ₂}` (`MemFock ψ₂ ν₂ 2 F`).
7. **Sampling** of `S`: `L > 0` with `‖F‖_{F²_{ψ₂}} ≤ L ‖F|S‖_{ℓ²_{ψ₂}}` for `F ∈ F²_{ψ₂}`.
8. **Radius comparison.** `massRadius_comparison Cd₁` gives `A₁, δ₁ ∈ (0,1)` with
   `ρ₁(ζ) ≤ A₁ ρ₁(z) (1 + qdist ν₁ z ζ)^{1−δ₁}`; the same for `ν₂` (constant `Cd₁`) gives `A₂, δ₂`. Put
   `δ := min(δ₁, δ₂) ∈ (0,1)` and `A' := max(A₁, A_c A₂, 1)`. For `ν ∈ {ν₁, ν₂}`, `t ≥ 0` and `i ∈ D̄(z, tρ_ν(z))`:
   **`ρ₁(i) ≤ A' ρ_ν(z) (1+t)^{1−δ}`** (for `ν₂`: `ρ₁(i) ≤ A_c ρ₂(i) ≤ A_c A₂ ρ₂(z)(1+t)^{1−δ₂}`; and
   `(1+t)^{1−δ'} ≤ (1+t)^{1−δ}` for `δ ≤ δ'`).
9. **Choice of the loss.** Let `κ₀ := L² C_B² (C₃₄ 2^m C₆)²` and choose `R' ≥ 0` with
   `κ₀ (1+R')^{−2(m − m₆)} ≤ 1/2` (possible since `m − m₆ ≥ 1`). Put `A := A' R' + 1 > 0` and `r(t) := A (1+t)^{1−δ}`.
   (`A`, `δ` depend on `ψ₁, ν₁, c, I, S` only.)

**The injectivity claim.** Fix `ν ∈ {ν₁, ν₂}`, `z`, `t ≥ 0`; `I_t := I ∩ D̄(z, tρ_ν(z))` and
`S' := S ∩ D̄(z, (t + r(t))ρ_ν(z))` are finite (`ρ`-separated sets meet bounded sets in finite sets; e.g. `countRho_le`).
Let `T : (I_t → ℂ) →ₗ[ℂ] (S' → ℂ)`, `T a := fun s ↦ Σ_{i∈I_t} a_i κ_i(s)`. Suppose `T a = 0`, and let
`F := Σ_{i∈I_t} a_i κ_i`. Then:
- `F ∈ F²_{ψ₂}` (finite linear combination; `eLpNorm_add_le`, `eLpNorm_const_smul`), `F = 0` on `S'`, and
  `F(i) = a_i e^{ψ₂(i)}` for `i ∈ I_t` (by (a)).
- **Geometry.** For `i ∈ I_t`, `s ∈ S ∖ S'`: `|s − i| ≥ |s − z| − |z − i| > (t + r(t))ρ_ν(z) − tρ_ν(z) = r(t)ρ_ν(z)`,
  so by step 8 `qdist ν₁ i s = |s − i|/ρ₁(i) > A/A' ≥ R'`.
- **Tail (Schur test).** For `s ∈ S ∖ S'`, Cauchy–Schwarz: `(|F(s)| e^{−ψ₂(s)})² ≤ (Σ_{i∈I_t} |a_i| K(s,i))²
  ≤ (Σ_{i∈I_t} K(s,i)) (Σ_{i∈I_t} |a_i|² K(s,i))`. By (E''') and the second conjunct of `lemma6` (sum over `i ∈ I`, centre
  `s`): **row** `Σ_{i∈I_t} K(s,i) ≤ C₃₄ 2^m (1+R')^{−(m−m₆)} Σ_{i∈I} (1 + qdist ν₁ i s)^{−m₆} ≤ C₃₄ 2^m C₆ (1+R')^{−(m−m₆)}`.
  For each `i ∈ I_t`, by (E''') and the first conjunct of `lemma6` (sum over `s ∈ S`, centre `i`): **column**
  `Σ_{s∈S∖S'} K(s,i) ≤ C₃₄ 2^m C₆ (1+R')^{−(m−m₆)}`. Summing over `s ∈ S ∖ S'` and exchanging the (finite × countable,
  nonnegative) sums: `Σ_{s∈S∖S'} |F(s)|² e^{−2ψ₂(s)} ≤ (C₃₄ 2^m C₆)² (1+R')^{−2(m−m₆)} Σ_{i∈I_t} |a_i|²`.
- **Bessel at `I`.** `Σ_{i∈I_t} |a_i|² = Σ_{i∈I_t} |F(i)|² e^{−2ψ₂(i)} ≤ Σ_{i∈I} |F(i)|² e^{−2ψ₂(i)} ≤ C_B² ‖F‖²`.
- **Sampling.** `‖F‖² ≤ L² Σ_{s∈S} |F(s)|² e^{−2ψ₂(s)} = L² Σ_{s∈S∖S'} … ≤ κ₀ (1+R')^{−2(m−m₆)} ‖F‖² ≤ ‖F‖²/2`.
  As `‖F‖ < ∞`, `‖F‖ = 0`; then `Σ |a_i|² ≤ C_B² · 0`, so `a = 0`.
Hence `T` is injective and `#I_t = finrank (I_t → ℂ) ≤ finrank (S' → ℂ) = #S'`
(`LinearMap.finrank_le_finrank_of_injective`, `Module.finrank_fintype_fun_eq_card`). Finally
`countRho ν I z t = #I_t` and `countRho ν S z (t + r(t)) = #S'` (`Set.Finite.encard_eq_coe_toFinset_card`). ∎

*Remark.* The paper's trace argument loses a factor `(1−ϵ)` because `tr(P_I P_S)` is compared with `#I_t` up to the
error `sup_i ‖P_S κ_i − κ_i‖`; the injectivity argument has no such loss.

### 4.2 Lemma 40, printed form (`lemma40`)

Apply `lemma40_general` with `ψ₁ := fun z ↦ (1 − ε) * φ z`, `ν₁ := ENNReal.ofReal (1−ε) • μ` (a doubling weight by
`const_mul`, `1 − ε > 0`), `c := 1/(1−ε) > 1`, `ψ₂ := φ`, `ν₂ := μ`: `hψ` is `φ z = (1/(1−ε))((1−ε) φ z)` and `hν` is
`μ = ofReal(1/(1−ε)) • ofReal(1−ε) • μ` (`smul_smul`, `← ENNReal.ofReal_mul`, `ofReal 1 = 1`, `one_smul`). Take
`E(t) := A (1 + |t|)^{1−δ} > 0`; `E(t)/t → 0` as `t → ∞` (`1 − δ < 1`); `t₀ := 0`; for `t ≥ 0`,
`ofReal(1−η) n_I(z,t) ≤ n_I(z,t) ≤ n_S(z, t + E(t))` (second conjunct; `ofReal(1−η) ≤ 1`). ∎

### 4.3 Densities from counting (`density_le_of_countRho_le`)

**Step 0 (reduction to `A ≥ 0`, `δ ≤ 1/2`; review rv2 F14).** The statement has only `0 < δ` (and any real `A`); no
hypothesis `δ < 1` is added. Put `δ' := min(δ, 1/2) ∈ (0, 1/2]` and `A' := max(A, 0) ≥ 0`. For `t ≥ 0`:
`A(1+t)^{1−δ} ≤ A'(1+t)^{1−δ'}` — if `A ≤ 0` the left side is `≤ 0 = ` the right side; if `A > 0`, `A' = A` and
`(1+t)^{1−δ} ≤ (1+t)^{1−δ'}` because `1 + t ≥ 1` and `1−δ ≤ 1−δ'` (`Real.rpow_le_rpow_of_exponent_le`). Since
`r ↦ countRho μ S z r` is monotone (`rhoClosedBall μ z r ⊆ rhoClosedBall μ z r'` for `r ≤ r'`, as `ρ(z) > 0`;
`Set.encard_le_encard`), `hcount` holds with `(A', δ')`:
`n_I(z,t) ≤ n_S(z, t + E(t))` for `t ≥ 0`, where `E(r) := A'(1+r)^{1−δ'}`. Now `E ≥ 0` and `E` is nondecreasing on
`[0, ∞)` (`A' ≥ 0`, `1 − δ' ≥ 1/2 > 0`), and `E(r)/r → 0` (`1 − δ' < 1`). (The first version used
`A(1+t(s))^{1−δ} ≤ A⁺(1+s)^{1−δ}` for `t(s) ≤ s`, which fails for `δ > 1`, where the exponent is negative.)

**Lemma 11.** Let `η > 0`. `lemma11 Cd E hE η hη` (M04, limit form) gives `R₀ > 0` with, for all `z` and
`r ≥ R₀`, (L1) `μ(D^{r+E(r)}(z)) ≤ (1+η) μ(D^r(z))` and (L2) `μ(D^r(z)) ≤ (1+η) μ(D^{r−E(r)}(z))`. Write
`Q_X(t,z) := densityQuot μ X t z = n_X(z,t)/μ(D^t(z))` (`0 < μ(D^t(z)) < ∞` for `t > 0`).
- **Upper density.** For `t ≥ R₀` and all `z`, with `s(t) := t + E(t) ≥ t > 0`:
  `Q_I(t,z) ≤ n_S(z, s(t))/μ(D^t(z)) ≤ (1+η) n_S(z,s(t))/μ(D^{s(t)}(z)) = (1+η) Q_S(s(t), z)` (by (L1)). Hence
  `sup_z Q_I(t) ≤ (1+η) sup_z Q_S(s(t))` eventually, and since `s(t) → ∞`,
  `D⁺(I) ≤ (1+η) limsup_t sup_z Q_S(s(t)) ≤ (1+η) D⁺(S)` (`Filter.limsup_le_limsup`,
  `ENNReal.limsup_const_mul_of_ne_top`, `Filter.Tendsto.limsup_comp_le_limsup`).
- **Lower density.** Let `t(s) := s − E(s)`; since `E(s)/s → 0`, `t(s) > 0` for `s ≥ s₀` (take `s₀ ≥ R₀`) and
  `t(s) → ∞`. For such `s`: `t(s) ≤ s` and `E` nondecreasing give `s(t(s)) = t(s) + E(t(s)) ≤ t(s) + E(s) = s`, so
  `n_S(z,s) ≥ n_S(z, s(t(s))) ≥ n_I(z, t(s))`; by (L2) at `r = s`, `μ(D^s(z)) ≤ (1+η) μ(D^{t(s)}(z))`. Hence
  `Q_S(s,z) ≥ n_I(z,t(s))/μ(D^s(z)) ≥ (1+η)⁻¹ Q_I(t(s), z)`, `inf_z Q_S(s) ≥ (1+η)⁻¹ inf_z Q_I(t(s))` eventually, and,
  as `t(s) → ∞`, `D⁻(S) ≥ (1+η)⁻¹ liminf_s inf_z Q_I(t(s)) ≥ (1+η)⁻¹ D⁻(I)` (`Filter.liminf_le_liminf`,
  `ENNReal.liminf_const_mul_of_ne_top`, `Filter.Tendsto.liminf_le_liminf_comp`).
- Let `η → 0`: `D⁺(I) ≤ (1+η)D⁺(S)` and `D⁻(I) ≤ (1+η)D⁻(S)` for every `η > 0` give the claim (trivial if the right
  side is `∞`; otherwise `ENNReal.le_of_forall_pos_le_add`). ∎

### 4.4 Theorem 39 (`theorem39`)

Let `0 < ε < 1/2`. Put `ψ₀ := (1−2ε)φ`, `ν₀ := ofReal(1−2ε) • μ` (doubling weight, `const_mul`).
1. `exists_isNet` gives a net `I` for `(ψ₀, ν₀)`.
2. `lemma38` with `ε' := ε/(1−2ε)`: `I ∈ Int F²_{(1+ε')ψ₀}` (Laplacian `ofReal(1+ε') • ν₀`); note
   `(1+ε')(1−2ε) = 1−ε`.
3. `lemma40_general` with `ψ₁ := fun z ↦ (1+ε') * ((1−2ε) * φ z)`, `ν₁ := ofReal(1+ε') • ν₀` (a doubling weight),
   `c := 1/(1−ε)`, `ψ₂ := φ`, `ν₂ := μ`, `S := Λ`: `hψ`: `φ z = (1/(1−ε)) ((1+ε')((1−2ε)φ z))`; `hν`:
   `μ = ofReal(1/(1−ε)) • ofReal(1+ε') • ofReal(1−2ε) • μ` (product of the scalars `= 1`). The second conjunct gives
   `n_I(z,t) ≤ n_Λ(z, t + A(1+t)^{1−δ})` for the discs of `μ`.
4. `density_le_of_countRho_le` (μ doubling): `lowerDensity μ I ≤ lowerDensity μ Λ`.
5. `lemma37` for `(ψ₀, ν₀)`: `lowerDensity ν₀ I = crit`; `lowerDensity_smul hμ (1−2ε > 0) I` (M08):
   `lowerDensity ν₀ I = (ofReal(1−2ε))⁻¹ · lowerDensity μ I`, so
   `lowerDensity μ I = ofReal(1−2ε) · crit`.
6. Hence `ofReal(1−2ε) · crit ≤ lowerDensity μ Λ` for every `ε ∈ (0, 1/2)`; letting `ε → 0⁺`
   (`ofReal(1−2ε)·crit → crit`, `le_of_tendsto` along `𝓝[>] 0`), `crit ≤ lowerDensity μ Λ`. ∎

### 4.5 Lemma 40 in density form (`lemma40_density`)

Statement: `(ψ, w)` regular, `0 < ε < 1`, `I ∈ Int F²_{(1−ε)ψ}` (Laplacian
`ofReal(1−ε) • μ`, `μ := densityMeasure w`), `S ∈ Samp F²_ψ` `ρ`-separated ⇒ `D⁺_μ(I) ≤ D⁺_μ(S) ∧ D⁻_μ(I) ≤ D⁻_μ(S)`.
It follows from §4.1 and §4.3:
1. `1 − ε > 0` (`hε1`) and `c := 1/(1−ε) > 1` (`hε`). `h₁ := hψ.doublingWeight.const_mul (1−ε > 0)` is
   `IsDoublingWeight ((1−ε)ψ) (ofReal(1−ε) • μ)`; `hψ'`: `ψ z = (1/(1−ε)) · ((1−ε) ψ z)` (`field_simp`); `hν`:
   `μ = ofReal(1/(1−ε)) • ofReal(1−ε) • μ` (`smul_smul`, `← ENNReal.ofReal_mul`, `one_div`, `inv_mul_cancel₀`,
   `ENNReal.ofReal_one`, `one_smul`).
2. `lemma40_general h₁ hc hψ' hν hI hS hSsep` gives `A, δ > 0` and, by its second conjunct (discs of `ν₂ = μ`),
   `countRho μ I z t ≤ countRho μ S z (t + A(1+t)^{1−δ})` for `t ≥ 0`.
3. `density_le_of_countRho_le (hψ.doublingWeight.isDoublingMeasure hψ.doublingWith) hδ` gives
   `D⁻_μ(I) ≤ D⁻_μ(S) ∧ D⁺_μ(I) ≤ D⁺_μ(S)`; swap the conjuncts. ∎
Only `hψ.doublingWeight`, `hψ.doublingWith` are used: the statement holds for every doubling weight. There is no
`(1−ε)` loss in the conclusion (unlike the printed Lemma 40).

**Theorem 44 (M18), for the record.** M18 takes a net `S` for `(1+2ε)φ` (`exists_isNet`, `lemma37`, `lemma38`, M14),
so `S ∈ Samp F²_{(1+ε)φ}`, and applies `lemma40_general` with `ψ₁ = φ`, `ν₁ = μ`, `c = 1+ε` (first conjunct: discs of
`μ`) and `density_le_of_countRho_le`: `upperDensity μ Λ ≤ upperDensity μ S = (1+2ε) crit` (`upperDensity_smul`), hence
`D⁺(Λ) ≤ crit`.

---

## 5. Lean statements (verbatim copy of `MarcoMassanedaOrtega/SamplingNecessity.lean`, proofs omitted)

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Nets

/-!
# M16 — Necessary conditions for sampling (paper, §6, pp. 903–905)

Blueprint: `blueprint/M16_SamplingNecessity.md`.

* **Lemma 40** by a dimension argument instead of the trace argument of [OS, Lemma 4]
  (`lemma40_general`): if `I ∈ Int F²_{ψ₁}` and `S ∈ Samp F²_{ψ₂}` is `ρ`-separated, with
  `ψ₂ = c ψ₁`, `c > 1`, then `#(I ∩ D̄^t(z)) ≤ #(S ∩ D̄^{t + A(1+t)^{1-δ}}(z))` for all `z` and
  `t ≥ 0`, with discs measured with the `ρ` of either weight.  The printed form is `lemma40`.
* Comparison of densities from a counting inequality with an `o(t)` loss in the radius
  (`density_le_of_countRho_le`, Lemma 11; used by M18), and Lemma 40 in density form for regular
  weights (`lemma40_density`).
* **Theorem 39** (`theorem39`): `D⁻_{Δφ}(Λ) ≥ 1/2π` for `ρ`-separated `Λ ∈ Samp F²_φ`, general
  doubling weights.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Auxiliary lemmas for Lemma 40 -/

/-- `‖v|Λ‖²_{ℓ²_φ} = ∑_{a ∈ Λ} (|v(a)| e^{-φ(a)})²`. -/
private theorem seqNorm_two_sq (φ : ℂ → ℝ) (Λ : Set ℂ) (v : ℂ → ℂ) :
    seqNorm φ 2 Λ v ^ 2 = ∑' a : Λ, ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ^ 2 := by
  …

/-- `‖∑ f_i‖_{F^p_φ} ≤ ∑ ‖f_i‖_{F^p_φ}` for finite sums (`1 ≤ p`). -/
private theorem fockNorm_finset_sum_le {ψ : ℂ → ℝ} {ν : Measure ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) :
    fockNorm ψ ν p (fun z ↦ ∑ i ∈ s, f i z) ≤ ∑ i ∈ s, fockNorm ψ ν p (f i) := by
  …

/-- A set all of whose finite subsets have at most `n` elements has at most `n` elements. -/
private theorem encard_le_of_forall_finset {s : Set ℂ} {n : ℕ}
    (h : ∀ u : Finset ℂ, ↑u ⊆ s → u.card ≤ n) : s.encard ≤ n := by
  …

/-- The tail estimate in the dimension argument: the `ℓ²` norm of `F` on `S` is at most
`R` times its norm on `I₀`, if `F` vanishes on `S₀` and the pointwise bound `hsq` holds. -/
private theorem card_le_card_of_tail_tail {ψ : ℂ → ℝ} {S : Set ℂ} {K : ℂ → ℂ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) {I₀ S₀ : Finset ℂ} {F : ℂ → ℂ}
    (hK0 : ∀ i ∈ I₀, ∀ z, 0 ≤ K i z) (hFS : ∀ s ∈ S₀, F s = 0)
    (hsq : ∀ s ∈ S, s ∉ S₀ → (‖F s‖ * Real.exp (-ψ s)) ^ 2 ≤
      R * ∑ i ∈ I₀, (‖F i‖ * Real.exp (-ψ i)) ^ 2 * K i s)
    (hcol : ∀ i ∈ I₀, ∑' s : S, (if (s : ℂ) ∈ S₀ then 0 else ENNReal.ofReal (K i s)) ≤
      ENNReal.ofReal R) :
    seqNorm ψ 2 S F ^ 2 ≤ ENNReal.ofReal R ^ 2 * seqNorm ψ 2 (↑I₀) F ^ 2 := by
  …

/-- The contraction argument of the dimension argument: if `‖F|S‖² ≤ R² ‖F|I₀‖²`, `B L R < 1`,
`‖F|I₀‖ ≤ B ‖F‖` and `‖F‖ ≤ L ‖F|S‖`, then `F` vanishes on `I₀`. -/
private theorem card_le_card_of_tail_contract {ψ : ℂ → ℝ} {ν : Measure ℂ} {S : Set ℂ} {T : Set ℂ}
    {B L : ℝ≥0} {R : ℝ} {F : ℂ → ℂ} (hsmall : (B : ℝ) * L * R < 1)
    (hFmem : MemFock ψ ν 2 F) (hI₀I : seqNorm ψ 2 T F ≤ B * fockNorm ψ ν 2 F)
    (hSam : fockNorm ψ ν 2 F ≤ L * seqNorm ψ 2 S F)
    (htail : seqNorm ψ 2 S F ^ 2 ≤ ENNReal.ofReal R ^ 2 * seqNorm ψ 2 T F ^ 2) :
    seqNorm ψ 2 T F = 0 := by
  …

/-- **The dimension argument** (core of Lemma 40).  Let `g_a ∈ F²_ψ`, `a ∈ I`, satisfy
`g_a(b) = δ_{ab}` on `I` and `|g_a(z)| e^{-ψ(z)} ≤ e^{-ψ(a)} K(a, z)`, let `I` satisfy the Bessel
inequality with constant `B` and `S` the sampling inequality with constant `L`.  If, for finite
`I₀ ⊆ I` and `S₀`, the kernel `K` restricted to `I₀ × (S ∖ S₀)` has row and column sums at most
`R` with `B L R < 1`, then `#I₀ ≤ #S₀`: the map `(a_i)_{i ∈ I₀} ↦ (∑ a_i g_i(s))_{s ∈ S₀}` is
injective. -/
private theorem card_le_card_of_tail {ψ : ℂ → ℝ} {ν : Measure ℂ} {I S : Set ℂ}
    {g : ℂ → ℂ → ℂ} {K : ℂ → ℂ → ℝ} {B L : ℝ≥0} {R : ℝ}
    (hmem : ∀ a ∈ I, MemFock ψ ν 2 (g a))
    (hdelta : ∀ a ∈ I, ∀ b ∈ I, g a b = if a = b then 1 else 0)
    (hbound : ∀ a ∈ I, ∀ z, ‖g a z‖ * Real.exp (-ψ z) ≤ Real.exp (-ψ a) * K a z)
    (hBes : ∀ f, MemFock ψ ν 2 f → seqNorm ψ 2 I f ≤ B * fockNorm ψ ν 2 f)
    (hSam : ∀ f, MemFock ψ ν 2 f → fockNorm ψ ν 2 f ≤ L * seqNorm ψ 2 S f)
    (hR : 0 ≤ R) (hsmall : (B : ℝ) * L * R < 1)
    (I₀ S₀ : Finset ℂ) (hI₀ : ↑I₀ ⊆ I)
    (hrow : ∀ s ∈ S, s ∉ S₀ → ∑ i ∈ I₀, K i s ≤ R)
    (hcol : ∀ i ∈ I₀, ∑' s : S, (if (s : ℂ) ∈ S₀ then 0 else ENNReal.ofReal (K i s)) ≤
      ENNReal.ofReal R) :
    I₀.card ≤ S₀.card := by
  …

/-- (E''') `(1+q)^{-m} ≤ (1+R)^{-1} (1+q)^{-(m-1)}` for `q ≥ R ≥ 0`. -/
private theorem rpow_neg_le_inv_mul {q R : ℝ} (hR : 0 ≤ R) (hq : R ≤ q) (m : ℝ) :
    (1 + q) ^ (-m) ≤ (1 + R)⁻¹ * (1 + q) ^ (-(m - 1)) := by
  …

/-- The geometry of Lemma 40: if `|i - z| ≤ tρ_z`, `|s - z| > (t + A₀(R+1)e)ρ_z` and
`ρ_i ≤ A₀ ρ_z e`, then `|i - s|/ρ_i ≥ R`. -/
private theorem le_dist_div_of_far {z i s : ℂ} {ρz ρi t A₀ R e : ℝ} (hρi : 0 < ρi)
    (hR : 0 ≤ R) (hi : dist i z ≤ t * ρz) (hs : (t + A₀ * (R + 1) * e) * ρz < dist s z)
    (hρ : ρi ≤ A₀ * ρz * e) : R ≤ dist i s / ρi := by
  …

/-- The pointwise bound for the peak functions of Lemma 34, with the kernel
`K(a, z) = C₃₄ 2^m (1 + |z - a|/ρ(a))^{-m}`. -/
private theorem lemma40_bound {ψ₁ : ℂ → ℝ} {ν₁ : Measure ℂ} {I : Set ℂ} {g : ℂ → ℂ → ℂ}
    {c C₃₄ : ℝ} {m : ℕ} (hC₃₄ : 0 ≤ C₃₄)
    (hgbound : ∀ a ∈ I, ∀ z, ‖g a z‖ ≤
      C₃₄ * Real.exp (c * (ψ₁ z - ψ₁ a)) / (1 + (dist z a / massRadius ν₁ a) ^ m)) :
    ∀ a ∈ I, ∀ z, ‖g a z‖ * Real.exp (-(c * ψ₁ z)) ≤
      Real.exp (-(c * ψ₁ a)) * (C₃₄ * 2 ^ m * (1 + qdist ν₁ a z) ^ (-(m : ℝ))) := by
  …

/-- From the cardinality inequality for finite subsets to the counting functions, for the discs
of any `ν` whose radius function is comparable to that of `ν₁`. -/
private theorem lemma40_count {ν₁ : Measure ℂ} {Cd : ℝ≥0} (hμ₁ : IsDoublingMeasure ν₁ Cd)
    {I S : Set ℂ} {R' Ac A₁ δ₁ : ℝ} (hR'0 : 0 ≤ R') (hAc : 0 ≤ Ac) (hA₁ : 0 ≤ A₁)
    (hδ₁1 : δ₁ < 1)
    (hcard : ∀ I₀ S₀ : Finset ℂ, ↑I₀ ⊆ I →
      (∀ i ∈ I₀, ∀ s ∈ S, s ∉ S₀ → R' ≤ qdist ν₁ i s) → I₀.card ≤ S₀.card)
    (ν : Measure ℂ) (hρ : ∀ z, 0 < massRadius ν z)
    (hcmpν : ∀ z i, massRadius ν₁ i ≤
      Ac * A₁ * massRadius ν z * (1 + dist z i / massRadius ν z) ^ (1 - δ₁))
    (z : ℂ) (t : ℝ) :
    countRho ν I z t ≤ countRho ν S z (t + Ac * A₁ * (R' + 1) * (1 + t) ^ (1 - δ₁)) := by
  …

/-- The kernel `K(a, z) = C₃₄ 2^m (1 + q)^{-m}` is bounded by `C' (1 + q)^{-(m-1)}` for
`q ≥ R'`, with `C' = C₃₄ 2^m (1 + R')⁻¹`. -/
private theorem lemma40_Kfar {C₃₄ R' q : ℝ} {m : ℕ} (hC₃₄ : 0 ≤ C₃₄) (hR'0 : 0 ≤ R')
    (haz : R' ≤ q) :
    C₃₄ * 2 ^ m * (1 + q) ^ (-(m : ℝ)) ≤
      C₃₄ * 2 ^ m * (1 + R')⁻¹ * (1 + q) ^ (-((m : ℝ) - 1)) := by
  …

/-- A finite partial sum of the kernel `(1 + q)^{-(m-1)}` is bounded by the constant of
Lemma 6. -/
private theorem lemma40_sum_le {ν₁ : Measure ℂ} {I : Set ℂ} {I₀ : Finset ℂ} {s : ℂ} {C₆ : ℝ}
    {m : ℕ} (hC₆ : 0 < C₆) (hq0 : ∀ i, 0 ≤ qdist ν₁ i s) (hI₀ : ↑I₀ ⊆ I)
    (h6 : ∑' i : I, ENNReal.ofReal ((1 + qdist ν₁ i s) ^ (-((m : ℝ) - 1))) ≤
      ENNReal.ofReal C₆) :
    ∑ i ∈ I₀, (1 + qdist ν₁ i s) ^ (-((m : ℝ) - 1)) ≤ C₆ := by
  …

/-- The column sums of the kernel `K` outside `S₀`, from the sum bound of Lemma 6. -/
private theorem lemma40_col {ν₁ : Measure ℂ} {S : Set ℂ} {S₀ : Finset ℂ} {i : ℂ} {C' C₆ R' : ℝ}
    {m : ℕ} {K : ℂ → ℂ → ℝ} (hC'0 : 0 ≤ C')
    (hKfar : ∀ a z, R' ≤ qdist ν₁ a z → K a z ≤ C' * (1 + qdist ν₁ a z) ^ (-((m : ℝ) - 1)))
    (hfar : ∀ s ∈ S, s ∉ S₀ → R' ≤ qdist ν₁ i s)
    (h6 : ∑' s : S, ENNReal.ofReal ((1 + qdist ν₁ i s) ^ (-((m : ℝ) - 1))) ≤
      ENNReal.ofReal C₆) :
    ∑' s : S, (if (s : ℂ) ∈ S₀ then 0 else ENNReal.ofReal (K i s)) ≤
      ENNReal.ofReal (C' * C₆) := by
  …

/-- **Lemma 40, general form, by a dimension argument** (paper, p. 903; used in §6 with
`ψ₁ = (1-ε)φ`, `ψ₂ = φ`, and in §8 with `ψ₁ = φ`, `ψ₂ = (1+ε)φ`).  Let `ψ₁` be a doubling weight
with Laplacian `ν₁`, `c > 1`, `ψ₂ = c ψ₁` with Laplacian `ν₂ = c ν₁`.  If `I ∈ Int F²_{ψ₁}` and
`S ∈ Samp F²_{ψ₂}` is `ρ`-separated, there are `A > 0` and `δ ∈ (0, 1)` with
`#(I ∩ D̄^t(z)) ≤ #(S ∩ D̄^{t + A(1+t)^{1-δ}}(z))` for all `z` and `t ≥ 0`, both for the discs of
`ρ_{ν₁}` and for those of `ρ_{ν₂}`.  There is no `(1 - ε)` loss. -/
theorem lemma40_general {ψ₁ ψ₂ : ℂ → ℝ} {ν₁ ν₂ : Measure ℂ} (h₁ : IsDoublingWeight ψ₁ ν₁)
    {c : ℝ} (hc : 1 < c) (hψ : ∀ z, ψ₂ z = c * ψ₁ z) (hν : ν₂ = ENNReal.ofReal c • ν₁)
    {I S : Set ℂ} (hI : IsInterpolating ψ₁ ν₁ 2 I) (hS : IsSampling ψ₂ ν₂ 2 S)
    (hSsep : IsRhoSeparated ν₂ S) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ < 1 ∧ ∀ (z : ℂ) (t : ℝ), 0 ≤ t →
      countRho ν₁ I z t ≤ countRho ν₁ S z (t + A * (1 + t) ^ (1 - δ)) ∧
        countRho ν₂ I z t ≤ countRho ν₂ S z (t + A * (1 + t) ^ (1 - δ)) := by
  …

/-- `A (1 + |t|)^{1-δ} / t → 0` for `δ > 0`. -/
private theorem tendsto_mul_rpow_div {A δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℝ ↦ A * (1 + |t|) ^ (1 - δ) / t) atTop (𝓝 0) := by
  …

/-- **Lemma 40** (paper, p. 903), as printed: let `0 < ε < 1`, `I ∈ Int F²_{(1-ε)φ}` and
`S ∈ Samp F²_φ` `ρ`-separated.  There is a positive function `E(t)` with `E(t)/t → 0` such that
for every `η > 0` there is `t₀` with `(1 - η) #(I ∩ D̄^t(z)) ≤ #(S ∩ D̄^{t + E(t)}(z))` for all
`z ∈ ℂ` and `t ≥ t₀`.  (The paper says "`ε > 0`"; `ε < 1` is needed for `(1-ε)φ` to be a
weight.) -/
theorem lemma40 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) {I S : Set ℂ}
    (hI : IsInterpolating (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • μ) 2 I)
    (hS : IsSampling φ μ 2 S) (hSsep : IsRhoSeparated μ S) :
    ∃ E : ℝ → ℝ, (∀ t, 0 < E t) ∧ Tendsto (fun t ↦ E t / t) atTop (𝓝 0) ∧
      ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, ∀ (z : ℂ) (t : ℝ), t₀ ≤ t →
        ENNReal.ofReal (1 - η) * (countRho μ I z t : ℝ≥0∞) ≤ countRho μ S z (t + E t) := by
  …

/-! ## Densities from counting (Lemma 11) -/

/-- `n_Λ(z, r)` is monotone in `r`. -/
private theorem countRho_mono_radius (μ : Measure ℂ) (Λ : Set ℂ) (z : ℂ) {r r' : ℝ}
    (h : r ≤ r') : countRho μ Λ z r ≤ countRho μ Λ z r' :=
  Set.encard_le_encard (inter_subset_inter_right _
    (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right h (massRadius_nonneg μ z))))

/-- `a / b ≤ k (a / c)` when `c ≤ k b` (`c ≠ 0, ∞`). -/
private theorem div_le_mul_div_of_le {a b c k : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞)
    (hcb : c ≤ k * b) : a / b ≤ k * (a / c) := by
  …

/-- If `a ≤ (1 + η) b` for every `η > 0` then `a ≤ b`. -/
private theorem le_of_forall_ofReal_one_add_mul_le {a b : ℝ≥0∞}
    (h : ∀ η : ℝ, 0 < η → a ≤ ENNReal.ofReal (1 + η) * b) : a ≤ b := by
  …

/-- **Densities from a counting inequality** (end of the proofs of Theorems 39 and 44): if
`#(I ∩ D̄^t(z)) ≤ #(S ∩ D̄^{t + A(1+t)^{1-δ}}(z))` for all `z` and `t ≥ 0`, with `δ > 0`, then
`D⁻(I) ≤ D⁻(S)` and `D⁺(I) ≤ D⁺(S)` (Lemma 11). -/
theorem density_le_of_countRho_le {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {I S : Set ℂ} {A δ : ℝ} (hδ : 0 < δ)
    (hcount : ∀ (z : ℂ) (t : ℝ), 0 ≤ t →
      countRho μ I z t ≤ countRho μ S z (t + A * (1 + t) ^ (1 - δ))) :
    lowerDensity μ I ≤ lowerDensity μ S ∧ upperDensity μ I ≤ upperDensity μ S := by
  …

/-- **Lemma 40 in density form** (Lemma 40 + Lemma 11): for
`0 < ε < 1`, if `I ∈ Int F²_{(1-ε)ψ}` and `S ∈ Samp F²_ψ` is `ρ`-separated, then
`D⁺_{Δψ}(I) ≤ D⁺_{Δψ}(S)` and `D⁻_{Δψ}(I) ≤ D⁻_{Δψ}(S)`.  (Only the doubling-weight part of
`IsRegularWeight` is used.) -/
theorem lemma40_density {ψ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hψ : IsRegularWeight ψ w Cd K)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {I S : Set ℂ}
    (hI : IsInterpolating (fun z ↦ (1 - ε) * ψ z) (ENNReal.ofReal (1 - ε) • densityMeasure w) 2 I)
    (hS : IsSampling ψ (densityMeasure w) 2 S) (hSsep : IsRhoSeparated (densityMeasure w) S) :
    upperDensity (densityMeasure w) I ≤ upperDensity (densityMeasure w) S ∧
      lowerDensity (densityMeasure w) I ≤ lowerDensity (densityMeasure w) S := by
  …

/-- **Theorem 39** (paper, p. 903): if `Λ` is `ρ`-separated and `Λ ∈ Samp F²_φ`, then
`D⁻_{Δφ}(Λ) ≥ 1/2π`. -/
theorem theorem39 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hsep : IsRhoSeparated μ Λ) (hΛ : IsSampling φ μ 2 Λ) : criticalDensity ≤ lowerDensity μ Λ := by
  …

end MMO
```

---

## 6. Implementation notes

- **Imports.** `Nets.lean` only: through it (M14 `Inclusions.lean`, `Nets.lean`) `Corona.lean` (`lemma11`, M04),
  `Local.lean` (Bessel, M07), `Transfer.lean` (`lowerDensity_smul`, M08) and `SampInt.lean` (Lemma 27(a), M13) are
  available.
- **The linear map** `T` in §4.1 is between function spaces on finite types (`↥I_t`, `↥S'` with `Fintype` from
  `Set.Finite.fintype`); building it with `LinearMap.pi` / `Finset.sum` is easier than working with `Submodule.span`.
- **Exchanging sums** in the Schur step: do it in `ℝ≥0∞` (`ENNReal.tsum_comm`, `ENNReal.tsum_mul_left`), with
  `seqNorm ψ₂ 2 S F ^ 2 = Σ' s : S, ofReal(|F s| e^{−ψ₂ s})^2`.
- **Weights.** The weight in `lemma34`'s conclusion is `fun z ↦ (1 + ε₁) * ψ₁ z`; rewrite to `ψ₂` with
  `have : (fun z ↦ (1 + (c - 1)) * ψ₁ z) = ψ₂ := funext fun z ↦ by rw [hψ]; ring`, and the measure with `hν`.
- **Lemma 11.** `density_le_of_countRho_le` is the only place where Lemma 11 is used in M16; M04's limit form `lemma11`
  is applied with `ε(r) = A'(1+r)^{1−δ'}` (§4.3).

### 6.1 The formal proof (implementation, 2026-11-04)

**Status.** All five statements are proved; the file has no `sorry`. `#print axioms`: `density_le_of_countRho_le`
uses only `propext, Classical.choice, Quot.sound`; `lemma40_general`, `lemma40`, `lemma40_density` and `theorem39`
also use `sorryAx`, which comes only from the upstream statements still being proved (`lemma27a` of M13, `lemma34` of
M14, and for `theorem39` also `exists_isNet`, `lemma37`, `lemma38` of M14). Every other dependency (M02–M04, M07,
M08) is sorry-free. No unused hypotheses in the frozen statements.

**Auxiliary lemmas** (all `private`, in `SamplingNecessity.lean`): `seqNorm_two_sq` (`‖v|Λ‖²_{ℓ²_φ} = Σ (|v|e^{−φ})²`),
`fockNorm_finset_sum_le` (triangle inequality for finite sums), `encard_le_of_forall_finset` (a set whose finite subsets
have `≤ n` elements has `encard ≤ n`), `card_le_card_of_tail` (the dimension argument, abstract form),
`one_div_one_add_pow_le` ((E')), `rpow_neg_le_inv_mul` ((E''') with `m₀ = m − 1`), `le_dist_div_of_far` (the geometry
of §4.1), `tendsto_mul_rpow_div` (`A(1+|t|)^{1−δ}/t → 0`), `countRho_mono_radius`, `div_le_mul_div_of_le`
(`a/b ≤ k(a/c)` if `c ≤ kb`), `le_of_forall_ofReal_one_add_mul_le` (`a ≤ (1+η)b ∀η>0 ⇒ a ≤ b`).

**Deviations from §4.**
- §4.1, structure. The analytic part is the abstract lemma `card_le_card_of_tail`: data `g_a ∈ F²_ψ` (`a ∈ I`) with
  `g_a(b) = δ_{ab}` on `I` and `|g_a(z)|e^{−ψ(z)} ≤ e^{−ψ(a)}K(a,z)`, Bessel constant `B` on `I`, sampling constant `L`
  on `S`, finite `I₀ ⊆ I`, `S₀`, row sums `Σ_{i∈I₀} K(i,s) ≤ R` (`s ∈ S∖S₀`) and column sums
  `Σ_{s∈S∖S₀} K(i,s) ≤ R` (`i ∈ I₀`) with `BLR < 1` ⇒ `#I₀ ≤ #S₀`. The linear map is `Matrix.mulVecLin` of
  `M s i = g_i(s)` on `↥I₀ → ℂ`, `↥S₀ → ℂ` (Finset coercions). `F = Σ b_i g_i` (no normalisation `κ_i = e^{ψ₂(i)}g_i`;
  the weights are absorbed in `x_i = |F(i)|e^{−ψ₂(i)}`). The contradiction is run on `X := ‖F|I₀‖²_{ℓ²}` rather than on
  `‖F‖`: `X ≤ B²‖F‖² ≤ B²L²‖F|S‖² ≤ (BLR)² X`, and `X ≤ B‖F‖ < ∞`, so `X = 0` and `b = 0`.
- §4.1, exponents and constants. `m := ⌈m₆⌉₊ + 1` and `lemma6` is applied with the exponent `m − 1 ≥ m₆` (not with
  `m₆` itself); the kernel is `K(a,z) = C₃₄ 2^m (1 + qdist ν₁ a z)^{−m}` ((E') is used once, in `|g_a|e^{−ψ₂} ≤ e^{−ψ₂(a)}K`),
  and for `qdist ≥ R'`, `K ≤ C₃₄ 2^m (1+R')^{−1}(1+qdist)^{−(m−1)}`. `R' := 2BLκ`, `κ = C₃₄2^mC₆`, so that
  `BLR = BLκ/(1+2BLκ) < 1` with `R = C₃₄2^m(1+R')^{−1}C₆` (instead of choosing `R'` with `κ₀(1+R')^{−2(m−m₆)} ≤ 1/2`).
- §4.1, radius comparison. `massRadius_comparison Cd` is uniform in the measure, and `ν₂ = cν₁` has the same doubling
  constant (`IsDoublingMeasure.smul`), so one pair `(A₁, δ₁)` serves both `ν₁` and `ν₂`: `δ := δ₁`,
  `A := A_c A₁ (R' + 1)` (no `min(δ₁, δ₂)`). The separation transfers `ρ₂ ↔ ρ₁` use `isRhoSeparated_smul_iff` (M08).
- §4.1, finiteness. `countRho_le` is not needed: `I ∩ D̄` is handled by `encard_le_of_forall_finset` (every finite
  subset is bounded by `#S'`), and if `S'` is infinite its `encard` is `⊤`.
- §4.3. As in the blueprint, with `E(r) = A'(1+|r|)^{1−δ'}` (the absolute value makes `E` a function on `ℝ` with the
  properties needed by `lemma11`; it equals `A'(1+r)^{1−δ'}` for `r ≥ 0`). In the lower-density half, `t(s) = s − E(s) ≥ s/2`
  eventually (from `E(s)/s → 0`), which gives `t(s) → ∞`. The step `η → 0` is `ge_of_tendsto` along `𝓝[>] 0`.
- §4.4 step 6. Instead of a limit `ε → 0⁺`: `ENNReal.le_of_forall_lt_one_mul_le`; for `a < 1` take
  `ε := (1 − a)/4 ∈ (0, 1/2)`, so `a ≤ ofReal(1−2ε)`.

**Upstream/Mathlib names used, besides §7.** M02: `IsDoublingMeasure.massRadius_pos`, `massRadius_nonneg`;
M07: `seqNorm_mono`, `seqNorm_eq_zero_iff`, `fockNorm_add_le`, `fockNorm_const_mul`; M08: `isRhoSeparated_smul_iff`.
Not used: `countRho_le`. Mathlib: `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul` (weighted Cauchy–Schwarz;
`_of_sq_eq_mul` is deprecated, `Finset.sum_mul_sq_le_sq_mul_sq` is not used), `Matrix.mulVecLin`,
`LinearMap.finrank_le_finrank_of_injective`, `Module.finrank_fintype_fun_eq_card`, `Set.exists_subset_encard_eq`,
`Set.Finite.encard_eq_coe_toFinset_card`, `Set.Infinite.encard_eq`, `Finset.tsum_subtype'`, `ENNReal.tsum_mono_subtype`,
`Summable.tsum_finsetSum`, `ENNReal.le_of_forall_lt_one_mul_le`, `Filter.Tendsto.limsup_comp_le_limsup`,
`Filter.Tendsto.liminf_le_liminf_comp`, `ENNReal.limsup_const_mul_of_ne_top`, `ENNReal.liminf_const_mul_of_ne_top`,
`ENNReal.mul_iInf_of_ne`, `ENNReal.mul_iSup`, `tendsto_rpow_neg_atTop`.

**[NOTEBOOK] candidates.** No new mistakes in the paper. The formal proof confirms §1.1 item 6 (the dimension argument
gives Lemma 40 for all `z` and `t ≥ 0` with no `(1−ϵ)` loss, using only Lemma 34 (a), (c) and the membership
`g_i ∈ F²_{ψ₂}`, the Bessel inequality and the sampling upper bound; Lemma 34 (b), (d), (e), the upper Riesz bound
and the lower sampling inequality are not needed) and item 5 (Lemma 9 is not used; only Lemma 2 via
`massRadius_comparison`).

---

## 7. Interface: needed from other modules

Resolved: every name below exists in the scaffold with the statement used here. No upstream object is used in an M16
*statement* beyond M00/`Basic.lean`.
- **M02** (`Doubling/Basic.lean`): uses `IsDoublingWeight.exists_isDoublingMeasure` (§4.1 step 2, §4.4),
  `IsDoublingWeight.const_mul hφ hc` (§4.1 step 1, §4.2, §4.4, §4.5), `IsDoublingWeight.isDoublingMeasure hφ hd`
  (§4.5), `IsDoublingMeasure.smul` (§4.1 step 2), `IsDoublingMeasure.measure_ball_pos` (§4.3),
  `massRadius_comparison Cd` (first conjunct, §4.1 step 8), `massRadius_smul_comparison Cd c hc` (§3).
- **M03** (`Integrals.lean`): uses `isRhoSeparated_iff`, `IsRhoSeparatedWith.mono` (§4.1 step 3), `lemma6 Cd δ hδ`
  (both conjuncts, §4.1), `countRho_le` (finiteness in §4.1).
- **M04** (`Corona.lean`): uses `lemma11 Cd E hE η hη` (both conjuncts, §4.3).
- **M07** (`Local.lean`): uses `bessel_inequality hφ hp hsep` (`∃ B : ℝ≥0`, §4.1 step 6).
- **M08** (`Transfer.lean`): uses `lowerDensity_smul hμ hc Λ` (§4.4 step 5).
- **M13** (`SampInt.lean`): uses `lemma27a hφ hp hI` (§4.1 step 3).
- **M14** (`Inclusions.lean`, `Nets.lean`): uses `lemma34 ψ₁ ν₁ h₁ 2 _ I hI ε₁ _ m` (conjuncts (a), (c) and membership,
  §4.1 step 5), `exists_isNet`, `lemma38` (interpolation half), `lemma37` (lower density) (§4.4).
- **Mathlib**: the names listed in the header.
