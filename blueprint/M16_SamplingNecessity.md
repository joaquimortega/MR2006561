# M16 — Necessary conditions for sampling (Lemma 40 by a dimension argument; Theorem 39)

**Lean file:** `MarcoMassanedaOrtega/SamplingNecessity.lean`.

**Paper:** §6 "Necessary Conditions for Sampling", journal pp. 903–905 (PDF pp. 42–44), TeX l. 3235–3369.

**Statements covered:** Lemma 40 in general form (`lemma40_general`, used in §6 and §8) and as printed (`lemma40`); the
density comparison (`density_le_of_countRho_le`); Theorem 39 (`theorem39`), for every doubling weight.

**Depends on** († = proposal for another module, see §7):
- M00: `IsDoublingWeight`, `IsInterpolating`, `IsSampling`, `IsRhoSeparated`, `fockNorm`, `seqNorm`, `MemFock`,
  `countRho`, `rhoClosedBall`, `qdist`, `densityQuot`, `lowerDensity`, `upperDensity`, `criticalDensity`.
- M02: `IsDoublingWeight.exists_isDoublingMeasure`, `IsDoublingMeasure.measure_ball_pos`,
  `IsDoublingMeasure.measure_ball_lt_top`, `massRadius_comparison`, `massRadius_smul_comparison`,
  † `IsDoublingWeight.const_mul`.
- M03: `lemma6`, `isRhoSeparated_iff`, `IsRhoSeparatedWith.mono`, `countRho_le`.
- M04: † `lemma11_ratio`.
- M07: † `seqNorm_le_fockNorm_of_isRhoSeparated` (Bessel).
- M08: † `lowerDensity_smul` (and `upperDensity_smul`, for M18).
- M13: † `IsInterpolating.isRhoSeparated` (Lemma 27(a)).
- M14: `lemma34`, `exists_isNet`, `lemma37`, `lemma38`.
- Mathlib (checked): `LinearMap.finrank_le_finrank_of_injective` (`LinearAlgebra/Dimension/StrongRankCondition.lean`),
  `Module.finrank_fintype_fun_eq_card` (`LinearAlgebra/Dimension/Constructions.lean`), `Finset.sum_mul_sq_le_sq_mul_sq`
  (Cauchy–Schwarz for finite sums), `ENNReal.tsum_le_tsum`, `Set.Finite.encard_eq_coe_toFinset_card`,
  `Filter.Tendsto.limsup_comp_le_limsup`, `Filter.liminf_le_liminf_comp`, `Filter.limsup_le_of_le`,
  `Filter.le_liminf_of_le`, `ENNReal.le_of_forall_pos_le_add`, `ENNReal.div_le_of_le_mul`, `smul_smul`,
  `ENNReal.ofReal_mul`.

**Used by:** M18 (Theorem 44: `lemma40_general` with `ψ₁ = φ`, `ψ₂ = (1+ε)φ`, `density_le_of_countRho_le`), M19
(Theorem A, necessity: `theorem39` with Theorem 36).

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
   `t − ϵ(t) − ϵ(t−ϵ(t))`. The constant should be e.g. `(1−ε)(1−3ε)` rather than `(1−ε)³` (since
   `(1−2ε) < (1−ε)²`); harmless.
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
   `A(1+t)^{1−δ}`, `δ > 0`; it needs Lemma 11 in the quantitative form `lemma11_ratio`† (M04).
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
   `ENNReal.ofReal (1 + ε₁) • ν₁ = ν₂`. `(ψ₂, ν₂)` is a doubling weight (`IsDoublingWeight.const_mul`†).
2. `Cd₁` a doubling constant of `ν₁` (`exists_isDoublingMeasure`); `Cd₁` is also one of `ν₂` (`IsDoublingMeasure.smul`).
3. **Separation.** `I` is `ρ₁`-separated (`IsInterpolating.isRhoSeparated`† with `h₁`, `p = 2`). `S` is `ρ₂`-separated
   (`hSsep`), hence `ρ₁`-separated (§3). Let `δ₀ > 0` with `IsRhoSeparatedWith ν₁ δ₀` for both `I` and `S`
   (`isRhoSeparated_iff`, `IsRhoSeparatedWith.mono` to the minimum). Likewise `I` is `ρ₂`-separated.
4. **Lemma 6.** `lemma6 Cd₁ δ₀` gives `m₆ > 0`; let `C₆ := C₆(m₆)` (exponent exactly `m₆`) and `m := ⌈m₆⌉₊ + 1`, so
   `m − m₆ ≥ 1`.
5. **Peak functions.** `lemma34 ψ₁ ν₁ h₁ 2 _ I hI ε₁ _ m` gives `C₃₄` and `g_i`, `i ∈ I`, with (rewriting by step 1)
   `g_i ∈ F²_{ψ₂}`, (a) `g_i(i') = δ_{ii'}`, (c) `|g_i(z)| ≤ C₃₄ e^{ψ₂(z) − ψ₂(i)}/(1 + (|z − i|/ρ₁(i))^m)`.
   Put `κ_i := e^{ψ₂(i)} g_i`: then `κ_i(i') = δ_{ii'} e^{ψ₂(i)}` and, by (E'),
   `|κ_i(s)| e^{−ψ₂(s)} ≤ K(s,i) := C₃₄ 2^m (1 + qdist ν₁ i s)^{-m}` (`qdist ν₁ i s = |i − s|/ρ₁(i)`).
6. **Bessel** (`seqNorm_le_fockNorm_of_isRhoSeparated`† for `(ψ₂, ν₂)`, `p = 2`, `I`): `C_B` with
   `Σ_{i∈I} |F(i)|² e^{−2ψ₂(i)} ≤ C_B² ‖F‖²_{F²_{ψ₂}}` for `F ∈ F²_{ψ₂}`.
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

Let `η > 0` and `θ` from `lemma11_ratio Cd η`†: `μ(D^s(z)) ≤ (1+η) μ(D^r(z))` for `0 < r`, `s ≤ (1+θ) r`. Write
`Q_E(t,z) := densityQuot μ E t z = n_E(z,t)/μ(D^t(z))` (`0 < μ(D^t(z)) < ∞` for `t > 0`), `A⁺ := max(A, 0)`,
`s(t) := t + A(1+t)^{1−δ}`.
- **Upper density.** There is `t₁` with `s(t) ≤ (1+θ) t` and `s(t) > 0` for `t ≥ t₁` (as `(1+t)^{1−δ}/t → 0`). For such
  `t` and all `z`: `Q_I(t,z) ≤ n_S(z, s(t))/μ(D^t(z)) ≤ (1+η) n_S(z,s(t))/μ(D^{s(t)}(z)) = (1+η) Q_S(s(t), z)`. Hence
  `sup_z Q_I(t) ≤ (1+η) sup_z Q_S(s(t))`, and since `s(t) → ∞`,
  `D⁺(I) ≤ (1+η) limsup_t sup_z Q_S(s(t)) ≤ (1+η) D⁺(S)` (`Filter.limsup_le_limsup`, `Filter.Tendsto.limsup_comp_le_limsup`,
  `ENNReal` constant multiplication).
- **Lower density.** Let `t(s) := s − A⁺(1+s)^{1−δ}`. For `s` large, `t(s) > 0`, `s ≤ (1+θ) t(s)`, and
  `s(t(s)) ≤ s` (`A(1+t(s))^{1−δ} ≤ A⁺(1+s)^{1−δ}`). Monotonicity of `countRho` in the radius gives
  `n_S(z,s) ≥ n_S(z, s(t(s))) ≥ n_I(z, t(s))`, so `Q_S(s,z) ≥ n_I(z,t(s))/μ(D^s(z)) ≥ (1+η)⁻¹ Q_I(t(s), z)`; hence
  `inf_z Q_S(s) ≥ (1+η)⁻¹ inf_z Q_I(t(s))` and, as `t(s) → ∞`, `D⁻(S) ≥ (1+η)⁻¹ D⁻(I)`
  (`Filter.liminf_le_liminf_comp`).
- Let `η → 0` (`ENNReal.le_of_forall_pos_le_add`, or `le_of_tendsto` in `ℝ≥0∞`). ∎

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
5. `lemma37` for `(ψ₀, ν₀)`: `lowerDensity ν₀ I = crit`; `lowerDensity_smul`†: `lowerDensity ν₀ I =
   (ofReal(1−2ε))⁻¹ · lowerDensity μ I`, so `lowerDensity μ I = ofReal(1−2ε) · crit`.
6. Hence `ofReal(1−2ε) · crit ≤ lowerDensity μ Λ` for every `ε ∈ (0, 1/2)`; letting `ε → 0⁺`
   (`ofReal(1−2ε)·crit → crit`, `le_of_tendsto` along `𝓝[>] 0`), `crit ≤ lowerDensity μ Λ`. ∎

**Theorem 44 (M18), for the record.** Given `Λ ∈ Int F²_φ`, take a net `S` for `(1+2ε)φ`; `lemma38` gives
`S ∈ Samp F²_{(1+ε)φ}` (`(1−ε'')(1+2ε) = 1+ε`), `S` is separated (`IsMultiplier.isRhoSeparated`); `lemma40_general`
with `ψ₁ = φ`, `ν₁ = μ`, `c = 1+ε`, first conjunct, and `density_le_of_countRho_le` give
`upperDensity μ Λ ≤ upperDensity μ S = (1+2ε) crit` (`lemma37`, `upperDensity_smul`†), hence `D⁺(Λ) ≤ crit`.

---

## 5. Lean statements

Verbatim copy of the scaffold (compiles; proofs `sorry`).

### `MarcoMassanedaOrtega/SamplingNecessity.lean`

```lean
import MarcoMassanedaOrtega.Nets

/-!
# M16 — Necessary conditions for sampling (paper, §6, pp. 903–905)

Blueprint: `blueprint/M16_SamplingNecessity.md`.

* **Lemma 40** by a dimension argument instead of the trace argument of [OS, Lemma 4]
  (`lemma40_general`): if `I ∈ Int F²_{ψ₁}` and `S ∈ Samp F²_{ψ₂}` is `ρ`-separated, with
  `ψ₂ = c ψ₁`, `c > 1`, then `#(I ∩ D̄^t(z)) ≤ #(S ∩ D̄^{t + A(1+t)^{1-δ}}(z))` for all `z` and
  `t ≥ 0`, with discs measured with the `ρ` of either weight.  The printed form is `lemma40`.
* Comparison of densities from a counting inequality with an `o(t)` loss in the radius
  (`density_le_of_countRho_le`, Lemma 11).
* **Theorem 39** (`theorem39`): `D⁻_{Δφ}(Λ) ≥ 1/2π` for `ρ`-separated `Λ ∈ Samp F²_φ`, general
  doubling weights.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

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
        countRho ν₂ I z t ≤ countRho ν₂ S z (t + A * (1 + t) ^ (1 - δ)) := sorry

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
        ENNReal.ofReal (1 - η) * (countRho μ I z t : ℝ≥0∞) ≤ countRho μ S z (t + E t) := sorry

/-- **Densities from a counting inequality** (end of the proofs of Theorems 39 and 44): if
`#(I ∩ D̄^t(z)) ≤ #(S ∩ D̄^{t + A(1+t)^{1-δ}}(z))` for all `z` and `t ≥ 0`, with `δ > 0`, then
`D⁻(I) ≤ D⁻(S)` and `D⁺(I) ≤ D⁺(S)` (Lemma 11). -/
theorem density_le_of_countRho_le {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {I S : Set ℂ} {A δ : ℝ} (hδ : 0 < δ)
    (hcount : ∀ (z : ℂ) (t : ℝ), 0 ≤ t →
      countRho μ I z t ≤ countRho μ S z (t + A * (1 + t) ^ (1 - δ))) :
    lowerDensity μ I ≤ lowerDensity μ S ∧ upperDensity μ I ≤ upperDensity μ S := sorry

/-- **Theorem 39** (paper, p. 903): if `Λ` is `ρ`-separated and `Λ ∈ Samp F²_φ`, then
`D⁻_{Δφ}(Λ) ≥ 1/2π`. -/
theorem theorem39 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hsep : IsRhoSeparated μ Λ) (hΛ : IsSampling φ μ 2 Λ) : criticalDensity ≤ lowerDensity μ Λ :=
  sorry

end MMO
```


---

## 6. Implementation notes

- **Imports.** `Nets.lean` (M14), `Local.lean` (Bessel, M07), `Corona.lean` (`lemma11_ratio`, M04), `Transfer.lean`
  (`lowerDensity_smul`, M08), `SampInt.lean` (Lemma 27(a), M13).
- **The linear map** `T` in §4.1 is between function spaces on finite types (`↥I_t`, `↥S'` with `Fintype` from
  `Set.Finite.fintype`); building it with `LinearMap.pi` / `Finset.sum` is easier than working with `Submodule.span`.
- **Exchanging sums** in the Schur step: do it in `ℝ≥0∞` (`ENNReal.tsum_comm`, `ENNReal.tsum_mul_left`), with
  `seqNorm ψ₂ 2 S F ^ 2 = Σ' s : S, ofReal(|F s| e^{−ψ₂ s})^2`.
- **Weights.** The weight in `lemma34`'s conclusion is `fun z ↦ (1 + ε₁) * ψ₁ z`; rewrite to `ψ₂` with
  `have : (fun z ↦ (1 + (c - 1)) * ψ₁ z) = ψ₂ := funext fun z ↦ by rw [hψ]; ring`, and the measure with `hν`.
- **Lemma 11.** `density_le_of_countRho_le` is the only place where Lemma 11 is used; if M04 provides only the paper's
  limit form (`lim_{r→∞} μ(D^{r+ϵ(r)})/μ(D^r) = 1` uniformly), apply it with `ϵ(r) = A⁺(1+r)^{1−δ}`.

---

## 7. Interface: needed from other modules

**M08** (invariance of densities under comparable radius functions; scaling):
```lean
theorem lowerDensity_smul {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {c : ℝ} (hc : 0 < c)
    (Λ : Set ℂ) : lowerDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * lowerDensity μ Λ
theorem upperDensity_smul {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {c : ℝ} (hc : 0 < c)
    (Λ : Set ℂ) : upperDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * upperDensity μ Λ
```
(Proof: `densityQuot (cμ) Λ r z = c⁻¹ · #(Λ ∩ D̄(z, r a(z) ρ(z)))/μ(D(z, r a(z) ρ(z)))` with
`a = ρ_{cμ}/ρ_μ ∈ [A⁻¹, A]` (`massRadius_smul_comparison`); `inf_z Q(r a(z), z) ≥ inf_{s ∈ [r/A, rA]} inf_z Q(s, z)`, whose
`liminf` in `r` is `≥ liminf_s inf_z Q(s,z)`; and symmetrically. The same for `sup`/`limsup`.)

**M04:** `lemma11_ratio`; **M07:** `seqNorm_le_fockNorm_of_isRhoSeparated`; **M13:** `IsInterpolating.isRhoSeparated`;
**M02:** `IsDoublingWeight.const_mul` (statements in M14 §7). **M14:** `lemma34`, `exists_isNet`, `lemma37`, `lemma38`.
