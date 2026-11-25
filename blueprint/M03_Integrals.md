# M03 — Integrability of doubling measures; sums over separated sequences (paper §2.1, pp. 870–871)

**Lean file:** `MarcoMassanedaOrtega/Integrals.lean` (imports `Doubling/Basic.lean`).

**Paper:** p. 870 (Lemma 5, Remark 2, Lemma 6), p. 871 (proof of Lemma 6, Corollary 7).

**Statements covered:** `lemma5a`, `lemma5a_offCenter`, `IsDoublingMeasure.locallyIntegrable_log_norm_sub`,
`one_add_qdist_rpow_le`, `lemma5b`, `lemma5b'`, `lemma5b_sigma`, `sigma_rhoBall_bounds`,
`IsDoublingMeasure.sigmaMeasure_ball_lt_top`, `remark2`, `remark2'`, `IsRhoSeparatedWith` (def), `isRhoSeparated_iff`,
`IsRhoSeparatedWith.mono`, `IsRhoSeparatedWith.pairwiseDisjoint`, `IsRhoSeparatedWith.countable`, `lemma6`,
`corollary7`, `corollary7'`, `countRho_le`, `encard_setOf_mem_rhoBall_le`.

**Depends on:**
- **M00** (`Defs.lean`, `Basic.lean`): uses `massRadius`, `sigmaMeasure`, `IsRhoSeparated`, `rhoBall`, `rhoClosedBall`,
  `countRho`, `qdist`, `IsDoublingMeasure` (fields `doublingWith`, `measure_ball_lt_top`: `hloc`, `hfin` of M02 §2.4).
- **M02** (`Doubling/Basic.lean`): uses `IsDoublingMeasure.one_le_const` (§4.1, `Cd³ ≠ 0`),
  `IsDoublingMeasure.reverse_doubling_pow` (§4.1 `lemma5a`), `IsDoublingMeasure.measure_ball_two_pow_le`
  (§4.1 `lemma5a_offCenter`), `IsDoublingMeasure.measure_rhoBall_one` (§4.2 `lemma5b`),
  `IsDoublingMeasure.massRadius_pos` (§4.2, §4.3), `IsDoublingMeasure.continuous_massRadius` (§4.2
  `sigmaMeasure_ball_lt_top`), `IsDoublingMeasure.lipschitzWith_massRadius` (§4.4, (E3)), `massRadius_nonneg` (§4.3
  `mono`), `measure_rhoBall_bounds` (§4.2, §4.4), `massRadius_comparison` (§4.2, §4.4), `corollary3` (§4.2
  `sigma_rhoBall_bounds`).
- **OC** (vendored, `Doubling/Abstract.lean`): uses `OC.ofReal_log_le_tsum_indicator (x y : X) {R : ℝ} (hR : 0 < R) :
  ENNReal.ofReal (Real.log (R / dist x y)) ≤ ∑' k : ℕ, (ball x (R / 2 ^ k)).indicator (fun _ ↦ ENNReal.ofReal (Real.log 2)) y`
  (any metric space, no hypotheses; §4.1 `lemma5a`);
  `OC.IsLocDoublingM.integrableOn_log_dist [BallGeometry X] (hd : IsLocDoublingM μ) (hfin : ∀ x r, μ (ball x r) < ∞)
  (x : X) (R : ℝ) : IntegrableOn (fun y ↦ Real.log (dist x y)) (ball x R) μ` (§4.1, with `X = ℂ`).
- **Mathlib** (checked): `lintegral_mono`, `setLIntegral_mono`, `setLIntegral_const`, `lintegral_tsum`,
  `lintegral_indicator`, `lintegral_add_left`, `lintegral_biUnion_finset`, `MeasureTheory.Measure.restrict_apply`,
  `MeasureTheory.withDensity_apply`, `Complex.volume_ball`, `ENNReal.tsum_geometric`, `ENNReal.tsum_eq_iSup_sum`,
  `ENNReal.tsum_mul_left`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `Set.PairwiseDisjoint.countable_of_isOpen`,
  `Set.exists_subset_encard_eq`, `Metric.ball_disjoint_ball`, `Metric.isOpen_ball`, `Real.rpow_le_rpow_of_nonpos`,
  `Real.rpow_le_rpow`, `Real.rpow_natCast`, `Real.rpow_neg`, `Real.mul_rpow`, `Real.rpow_mul`, `Real.rpow_inv_rpow`,
  `Real.log_nonpos`, `Real.log_le_log`, `MeasureTheory.lintegral_mono_set`, `MeasureTheory.Measure.restrict_restrict`,
  `MeasureTheory.lintegral_const_mul'`, `ENNReal.tsum_mono_subtype`, `ENNReal.tsum_mul_left`,
  `IsCompact.exists_isMinOn`, `MeasureTheory.LocallyIntegrable`, `MeasureTheory.IntegrableOn.mono_set`.

**Used by:** M06–M09 (`lemma5a`; M06, M07 also `lemma5a_offCenter`, `IsDoublingMeasure.locallyIntegrable_log_norm_sub`
for the cellwise log-potentials), M08 (`lemma5b'`), M09, M10, M13, M14 (`lemma5b_sigma`), M07, M14
(`IsDoublingMeasure.sigmaMeasure_ball_lt_top`), M06–M09, M11–M14, M16–M18 (`IsRhoSeparatedWith`, `isRhoSeparated_iff`,
`IsRhoSeparatedWith.mono`), M07, M13 (`IsRhoSeparatedWith.pairwiseDisjoint`), M18 (`IsRhoSeparatedWith.countable`),
M06, M14, M16, M18 (`lemma6`), M13 (`corollary7`), M18 (`corollary7'`), M06, M08, M09, M16, M18 (`countRho_le`), M06,
M13 (`encard_setOf_mem_rhoBall_le`). `sigma_rhoBall_bounds`, `remark2`, `remark2'` and `one_add_qdist_rpow_le` are not
cited by other module docs (`remark2` and `one_add_qdist_rpow_le` are used here, §4.2 and §4.4).

---

## 1. The paper

- **Lemma 5** (p. 870). "Let μ be a doubling measure. There exist C > 0 and m ∈ ℕ depending on C_μ such that for any
  r > 0 (a) `∫_{D(z,r)} log(2r/|z−ζ|) dμ(ζ) ≤ C μ(D(z,r))`, z ∈ ℂ. (b) `sup_{z∈ℂ} ∫_ℂ dμ(ζ)/(1 + d_φ^m(z,ζ)) < ∞`."
  *Proof.* "(a) is [C, Lemma 2.3]. (b) According to Lemma 4 it is enough to consider the integral on |z−ζ| ≥ rρ(z).
  Applying Fubini's theorem … `≤ m ∫_0^{1/r} t^{m−1} μ(D^{1/t}(z)) dt`. Then by (4) `μ(D^{1/t}(z)) ≲ 1/t^k` for some
  k > 0. Hence the integral is bounded if m > k. This and Lemma 4(b) show that the result holds for m large enough."
- **Remark 2** (p. 870). "(b′) `lim_{r→∞} sup_z ∫_{ζ∉B(z,r)} dμ(ζ)/d_φ^m(z,ζ) = 0`."
- **Lemma 6** (p. 870). "Let Λ be a ρ-separated sequence. There exists m ∈ ℕ such that
  `sup_z Σ_{λ∈Λ} 1/(1 + d_φ^m(z,λ)) < ∞`." *Proof* (p. 871): "By the separation and Lemma 4, it is enough to see that
  for m large enough `sup_z Σ_{λ∉B(z,r)} (ρ(λ)/|z−λ|)^m < ∞`. Take δ > 0 such that the balls `{B(λ,δ)}` are pairwise
  disjoint. By Corollary 3 `Σ_{λ∉B(z,r)} (ρ(λ)/|z−λ|)^m ≲ Σ_{λ∉B(z,r)} ∫_{B(λ,δ)} (ρ(ζ)/|z−ζ|)^m dμ(ζ) ≲
  ∫_{λ∉B(z,r)} (ρ(ζ)/|z−ζ|)^m dμ(ζ)`. Lemma 5(b) implies that the integral is bounded."
- **Corollary 7** (p. 871). "Let Λ be a ρ-separated sequence. There exists m ∈ ℕ such that
  `lim_{r→∞} sup_z Σ_{λ∉B(z,r)} 1/d_φ^m(z,λ) = 0`."

Here `B(z,r)` is the `d_φ`-ball (p. 870), which this project does not use (README §2.5).

### Issues found

- **[NOTEBOOK] (G) Lemma 6, proof.** Three implicit steps, none affecting the result:
  1. The comparison `(ρ(λ)/|z−λ|)^m ≲ (ρ(ζ)/|z−ζ|)^m` for `ζ ∈ B(λ,δ)` needs `|z − λ| ≫ δρ(λ)`, i.e. `r` large
     compared with `δ` (then `|z−ζ| ≃ |z−λ|` and `ρ(ζ) ≃ ρ(λ)` by Lemma 4(a) and Corollary 3), and
     `μ(B(λ,δ)) ≳ c(δ, C_μ) > 0` (Lemma 4(a) and (4): `B(λ,δ)` contains `D^{δ/C}(λ)`, of mass `≳ (δ/C)^{1/γ}`; not
     bounded below by an absolute constant).
  2. The last integral is over `⋃_{λ∉B(z,r)} B(λ,δ) ⊆ {ζ ∉ B(z, r−δ)}`, not over "λ ∉ B(z,r)" (the integration variable
     is ζ). *Confirmed independently: `fixed/SOURCE_DIFFERENCES.md` B23.*
  3. The integrand `(ρ(ζ)/|z−ζ|)^m` measures the decay from the variable ζ, whereas Lemma 5(b) (and its proof) is
     about `ρ(z)/|z−ζ|`, the decay measured from the fixed point. Passing from one to the other needs the symmetry of
     `d_φ` together with Lemma 4(b) at ζ, or Lemma 2; either way the exponent changes (`m ↦ mδ`). We state both forms
     (`lemma5b`, `lemma5b'`).
  Our proof (§4.4) uses the Euclidean discs `D^{δ/2}(λ)`, which are disjoint by the definition of ρ-separation, and
  `qdist μ z ·` with `ρ(z)` fixed, so step 1 reduces to the Lipschitz property (6) and step 3 disappears for the first
  sum (the second sum uses `lemma5b'`).
- **[NOTEBOOK] (S) Lemma 5(a).** The paper cites [Chr91, Lemma 2.3]; we give a two-line proof by dyadic annuli and
  reverse doubling, valid at all scales with `C = log 2 · (2 + C_μ³)` (§4.1). The phrase "for any r > 0" refers to (a)
  only. The exponent `m` in (b) can be any `m > 1/γ` (in Lemma 6, any `m` larger than a threshold depending only on
  `C_μ`), and the bound in Lemma 6 depends only on `C_μ`, the separation constant and `m` — this uniformity is used in §4.
- **[NOTEBOOK] (S) Lemma 5(b), proof.** Fubini can be replaced by the dyadic decomposition
  `ℂ = D^1(z) ∪ ⋃_k (D^{2^{k+1}}(z) \ D^{2^k}(z))`; the reference "(4)" is used for `μ(D^{1/t}(z))` with `1/t > r`, i.e.
  only the large-radius half of (4).

## 2. Design decisions

1. **`d_φ` replaced by `qdist`** (README §2.5). The paper's `1/(1 + d_φ^m(z,ζ))` becomes
   `(1 + |z − ζ|/ρ(z))^{−m}` (`qdist μ z ζ = dist z ζ / massRadius μ z`); by Lemma 4 (M21) these are comparable up to
   changing `m`, and every use in the paper is "for m large enough". Since `d_φ` is symmetric but `qdist` is not, each
   estimate is stated in both orientations when it is used both ways (`lemma5b`/`lemma5b'`, the two sums of `lemma6`,
   the two parts of `lemma5b_sigma`, `remark2`/`remark2'`, `corollary7`/`corollary7'`), and the comparison (C′)
   between the two orientations is exported (`one_add_qdist_rpow_le`). The quasi-triangle inequality for `qdist` is
   M02's `qdist_triangle`.
2. **Exponents `m : ℝ`** with `m ≥ m₀`, and integrands `ENNReal.ofReal ((1 + q)^(-m))` (real `rpow`; the base is
   `≥ 1`, so no junk). Sums over Λ are `∑' a : Λ` in `ℝ≥0∞` (no summability side conditions).
3. **Uniform constants**: `∀ Cd (δ) , ∃ m₀ > 0, ∀ m ≥ m₀, ∃ C > 0, ∀ μ, IsDoublingMeasure μ Cd → …`.
4. **`IsRhoSeparatedWith μ δ Λ`** records the separation constant (needed for uniformity); `isRhoSeparated_iff` links
   it to the statement-level `IsRhoSeparated`.
5. **`σ = ρ⁻² dm`.** For a general doubling weight `σ` and `μ` are not comparable; the paper only uses `σ ≃ Δφ` for
   regularised weights (Theorem 14). We prove the `σ`-versions directly (`lemma5b_sigma`, `sigma_rhoBall_bounds`,
   `sigmaMeasure_ball_lt_top`) so that M07–M10 need no regularity.
6. **Additions** (not pre-agreed): `lemma5a_offCenter`, `IsDoublingMeasure.locallyIntegrable_log_norm_sub`,
   `IsDoublingMeasure.sigmaMeasure_ball_lt_top`, `IsRhoSeparatedWith.{mono, pairwiseDisjoint, countable}`,
   `encard_setOf_mem_rhoBall_le`; after review rv1 (finding 3): `one_add_qdist_rpow_le`, `remark2'`, `corollary7'`.
   No pre-agreed statement was changed.
7. **Changes after review rv1.** `lemma5a_offCenter` no longer assumes `w ∈ D̄(z, r)` (finding 2: the bound holds for
   every `w`, with constant `C_{5a} max(Cd,1)³` instead of `C_{5a} max(Cd,1)²`), and `sigma_rhoBall_bounds` no longer
   assumes `1 ≤ R₀` (finding 1). Both are strictly stronger; no downstream statement depends on the old signatures.
   M02's `massRadius_comparison` and `corollary3` now export `1 ≤ A` (M02 §2.8).

## 3. Constants

From M02 (all depending on `Cd` only): `γ, A₄` of `measure_rhoBall_bounds` (`μ(D^R(z)) ≤ A₄ R^{1/γ}` for `R ≥ 1`,
`μ(D^r(z)) ≥ A₄⁻¹ r^{1/γ}` for `r ≤ 1`); `A_c, δ_c, η_c` of `massRadius_comparison`; `A₃, γ₃` of `corollary3`;
`η₀ = Cd⁻³`. Write `s₄ := 1/γ ≥ 1`.

| statement | `m₀` | `C` |
|---|---|---|
| `lemma5a` | — | `log 2 · (2 + max(Cd,1)³)` |
| `lemma5a_offCenter` | — | `C_{5a} · max(Cd,1)³` |
| `one_add_qdist_rpow_le` | — | `A = A_c`, `δ = δ_c` |
| `lemma5b` | `s₄ + 1` | `1 + 2 A₄ 2^{s₄}` |
| `lemma5b'` | `(s₄ + 1)/δ_c` | `A_c^m · C_{5b}(m δ_c)` |
| `lemma5b_sigma` | `(3 + 2η_c)/δ_c` | `max(C_σ(m), A_c^m C_σ(m δ_c))`, `C_σ(m) = π A_c² 2^{2η_c}(1 + 2·2^{2+2η_c})` |
| `remark2` | `s₄ + 1` | — (`R = 2^K`, `A₄ 2^{s₄} 2^{1−K} ≤ ε`) |
| `remark2'` | `(s₄ + 1)/δ_c` | — (`R = (A_c(1 + R₂))^{1/δ_c}`, `R₂` from `remark2` at `(mδ_c, ε A_c^{−m})`) |
| `sigma_rhoBall_bounds` | — | `A = max(π A₃² R'^{2γ₃}, A₃² R'^{2γ₃}/π)`, `R' = max(R₀, 1)` |
| `lemma6` | `max(m₀(5b), m₀(5b'))` | `max((3/2)^m C_{5b}(m), 2^m C_{5b'}(m)) / c_δ` |
| `corollary7` | `m₀(5b)` | — (`R = 2R' + 1`, `R'` from `remark2` with `ε c_δ (3/2)^{−m}`) |
| `corollary7'` | `m₀(5b)/δ_c` | — (`R = (A_c(1 + R₇))^{1/δ_c}`, `R₇` from `corollary7` at `(mδ_c, ε A_c^{−m})`) |
| `countRho_le` | — | `C = A₄ 2^{s₄}/c_δ`, `s = s₄` |

with `δ' := min δ 1` and `c_δ := A₄⁻¹ (δ'/2)^{s₄}` (a lower bound for `μ(D^{δ'/2}(λ))`).

## 4. Detailed proofs

Notation as in M02 (`B`, `ρ`, `d`, `t = qdist μ z ζ`); `f_z(ζ) := ENNReal.ofReal ((1 + qdist μ z ζ)^(-m))`.

### 4.1 Lemma 5(a)

**`lemma5a`.** Fix `μ`, `z`, `r > 0`; `η := (Cd³)⁻¹`, `q := (1+η)⁻¹ < 1` in `ℝ≥0∞`.
1. Pointwise, for every `ζ`: `ENNReal.ofReal (log (2r/dist z ζ)) ≤ ∑' k, (B(z, 2r/2^k)).indicator (fun _ ↦ ofReal (log 2)) ζ`
   (`OC.ofReal_log_le_tsum_indicator z ζ (by positivity : 0 < 2 * r)`). (At `ζ = z` the left side is `ofReal (log 0) = 0`.)
2. Integrate over `B(z,r)` (`lintegral_mono`, `lintegral_tsum` — each indicator is measurable — and
   `lintegral_indicator`, `Measure.restrict_apply`): the integral is `≤ ∑_k log 2 · μ(B(z,r) ∩ B(z, 2r/2^k))`.
3. `k = 0`: `μ(B(z,r) ∩ B(z,2r)) = μ(B(z,r))`. `k = j + 1`: `B(z, 2r/2^{j+1}) = B(z, 2^{-j} r)` and, by
   `reverse_doubling_pow` at `t = 2^{-j} r` (`2^j · 2^{-j} r = r`), `(1+η)^j μ(B(z,2^{-j}r)) ≤ μ(B(z,r))`, i.e.
   `μ(B(z, 2^{-j} r)) ≤ q^j μ(B(z,r))`.
4. Sum: `≤ log 2 · (1 + ∑_j q^j) μ(B(z,r)) = log 2 · (1 + (1 − q)⁻¹) μ(B(z,r))` (`ENNReal.tsum_geometric`), and
   `(1 − q)⁻¹ = (1+η)/η = 1 + Cd³` (`Cd³ ≠ 0, ∞` since `1 ≤ Cd`, `one_le_const`). So `C = log 2 · (2 + Cd³)`;
   uniformly `log 2 · (2 + max(Cd,1)³)`.

The hypothesis `0 < r` is used in step 1. No finiteness of μ is needed.

**`lemma5a_offCenter`** (every `w ∈ ℂ`; constant `C_{5a} max(Cd,1)³`). Write `g(ζ) := ofReal(log(2r/dist w ζ))`. If
`r ≤ 0` the ball `B(z,r)` is empty and the integral is `0`. Let `r > 0`.
1. `g(ζ) = 0` unless `0 < dist w ζ < 2r`: at `dist w ζ = 0`, `2r/0 = 0` and `log 0 = 0`; if `dist w ζ ≥ 2r` then
   `0 ≤ 2r/dist w ζ ≤ 1` and `log(2r/dist w ζ) ≤ 0` (`Real.log_nonpos`). Hence `g = 1_{B(w,2r)} g` and
   `∫_{B(z,r)} g dμ = ∫_{B(z,r) ∩ B(w,2r)} g dμ` (`lintegral_indicator`, `Measure.restrict_restrict`).
2. If `B(z,r) ∩ B(w,2r) = ∅` the integral is `0`. Otherwise a common point gives `dist z w < r + 2r = 3r`, so
   `B(w,2r) ⊆ B(z,5r) ⊆ B(z,8r)`.
3. For `ζ` with `dist w ζ > 0`: `log(2r/dist w ζ) ≤ log(2·(2r)/dist w ζ)` (`Real.log_le_log`); at `dist w ζ = 0` both
   sides are `log 0 = 0`.
4. Hence the integral is `≤ ∫_{B(w,2r)} ofReal(log(2(2r)/dist w ζ)) dμ ≤ C_{5a} μ(B(w,2r))` (`lintegral_mono_set`,
   `lintegral_mono`, `lemma5a` at `(w, 2r)`) `≤ C_{5a} μ(B(z,8r)) ≤ C_{5a} Cd³ μ(B(z,r))` (`measure_ball_two_pow_le` with
   `k = 3`, `2³ r = 8r`), and `Cd ≤ max(Cd,1)`.
(The former hypothesis `w ∈ D̄(z,r)` gave `B(z,r) ⊆ B(w,2r) ⊆ B(z,4r)` and the constant `C_{5a} max(Cd,1)²`; it was
superfluous, review rv1 finding 2.)

**`IsDoublingMeasure.locallyIntegrable_log_norm_sub`.** For `x : ℂ` let `R := ‖x − w‖ + 1`; `ball x 1 ⊆ ball w R`.
`OC.IsLocDoublingM.integrableOn_log_dist hloc hfin w R` gives integrability of `ζ ↦ log (dist w ζ) = log ‖w − ζ‖`
(`dist_eq_norm`) on `ball w R`, hence on `ball x 1` (`IntegrableOn.mono_set`), a neighbourhood of `x`.
(`hloc`, `hfin` as in M02 §2.4.)

### 4.2 Lemma 5(b), its variants, Remark 2

**Pointwise dyadic bound (D).** For `m ≥ 0`, all `z, ζ`:
`f_z(ζ) ≤ 1_{D^1(z)}(ζ) + ∑_{k≥0} ofReal(2^{−km}) 1_{D^{2^{k+1}}(z)}(ζ)`.
Proof: if `t < 1` then `ζ ∈ D^1(z)` and `f_z(ζ) ≤ 1`. If `t ≥ 1`, let `k := ⌊logb 2 t⌋₊`, so `2^k ≤ t < 2^{k+1}`,
`ζ ∈ D^{2^{k+1}}(z)` (`dist ζ z = t ρ(z) < 2^{k+1}ρ(z)`), and `(1+t)^{−m} ≤ t^{−m} ≤ 2^{−km}`
(`Real.rpow_le_rpow_of_nonpos`). The same argument restricted to `t ≥ 2^K` gives (D_K):
`f_z(ζ) 1_{t ≥ 2^K} ≤ ∑_{k≥K} ofReal(2^{−km}) 1_{D^{2^{k+1}}(z)}(ζ)`.

**`lemma5b`** (`m₀ = s₄ + 1`, `C = 1 + 2A₄2^{s₄}`). Integrate (D): `μ(D^1(z)) = 1` (`measure_rhoBall_one`) and
`μ(D^{2^{k+1}}(z)) ≤ A₄ 2^{(k+1)s₄}` (`measure_rhoBall_bounds`, `R = 2^{k+1} ≥ 1`). So
`∫ f_z dμ ≤ 1 + A₄ 2^{s₄} ∑_k 2^{k(s₄ − m)} ≤ 1 + A₄ 2^{s₄} ∑_k 2^{−k} = 1 + 2A₄2^{s₄}` for `m ≥ s₄ + 1`.
(`lintegral_add_left`, `lintegral_tsum`, `lintegral_indicator`, `ENNReal.tsum_geometric` with ratio `1/2`.)

**`remark2`** (`m₀ = s₄ + 1`). `(rhoBall μ z R)ᶜ = {ζ | R ρ(z) ≤ dist ζ z} = {t ≥ R}` (`dist_comm`). With `R = 2^K`
and (D_K): `∫_{(D^R(z))ᶜ} f_z dμ ≤ A₄ 2^{s₄} ∑_{k≥K} 2^{−k} = A₄ 2^{s₄} 2^{1−K}`. Given `ε > 0` choose `K` with
`A₄ 2^{s₄} 2^{1−K} ≤ ε`; `R = 2^K > 0`.

**`one_add_qdist_rpow_le` — the comparison (C′)** (`A := A_c ≥ 1`, `δ := δ_c ∈ (0,1)`, so `δ ≤ 1`; both from
`massRadius_comparison`). For all `z, ζ`: `(1 + t)^{δ_c} ≤ A_c (1 + qdist μ ζ z)`. Proof (`ρ(z), ρ(ζ) > 0` by
`massRadius_pos`): `ρ(ζ) ≤ A_c ρ(z)(1+t)^{1−δ_c}` (first inequality of `massRadius_comparison`), so
`qdist μ ζ z = d/ρ(ζ) ≥ t/(A_c(1+t)^{1−δ_c})`, and `t/(1+t)^{1−δ_c} = (1+t)^{δ_c} − (1+t)^{δ_c−1} ≥ (1+t)^{δ_c} − 1`;
hence `1 + qdist μ ζ z ≥ 1 + ((1+t)^{δ_c} − 1)/A_c ≥ (1+t)^{δ_c}/A_c` (as `A_c ≥ 1`). Consequently, for `m ≥ 0`,
`(1 + qdist μ ζ z)^{−m} ≤ A_c^m (1 + t)^{−m δ_c}` (`Real.rpow_le_rpow_of_nonpos`, `Real.mul_rpow`).

**`lemma5b'`** (`m₀' = m₀/δ_c`). For `m ≥ m₀'`, `mδ_c ≥ m₀`; by (C′) and `lemma5b` with exponent `mδ_c`:
`∫ ofReal((1 + qdist μ ζ z)^{−m}) dμ(ζ) ≤ A_c^m C_{5b}(mδ_c)`.

**`remark2'`** (decay measured at `ζ`; `m₀' := (s₄ + 1)/δ_c`). Let `A_c, δ_c` be the constants of
`one_add_qdist_rpow_le` (C′). Given `m ≥ m₀'` and `ε > 0`, put `m' := mδ_c ≥ s₄ + 1`, `ε' := ε A_c^{−m}`, let `R₂ > 0` be
given by `remark2` at `(m', ε')`, and `R := (A_c(1 + R₂))^{1/δ_c} > 0`, so `R^{δ_c} = A_c(1 + R₂)`
(`Real.rpow_inv_rpow`). Fix `μ`, `z` and `ζ` with `Rρ(ζ) ≤ dist z ζ`, i.e. `q := qdist μ ζ z ≥ R` (`dist_comm`,
`ρ(ζ) > 0`).
- (C′) at `(ζ, z)`: `A_c(1 + R₂) = R^{δ_c} ≤ (1+q)^{δ_c} ≤ A_c(1 + qdist μ z ζ)`, so `qdist μ z ζ ≥ R₂`, i.e.
  `dist ζ z ≥ R₂ ρ(z)` and `ζ ∉ D^{R₂}(z)`. Thus `{ζ | Rρ(ζ) ≤ dist z ζ} ⊆ (D^{R₂}(z))ᶜ`.
- (C′) at `(z, ζ)`: `(1 + qdist μ z ζ)^{δ_c} ≤ A_c(1+q)`; raising to the power `−m ≤ 0` (`Real.rpow_le_rpow_of_nonpos`,
  `Real.mul_rpow`, `Real.rpow_mul`): `(1+q)^{−m} ≤ A_c^m (1 + qdist μ z ζ)^{−m'}`.
- Hence (`lintegral_mono_set`, `lintegral_mono`, `lintegral_const_mul'`)
  `∫_{Rρ(ζ) ≤ |z−ζ|} ofReal((1 + qdist μ ζ z)^{−m}) dμ ≤ ofReal(A_c^m) ∫_{(D^{R₂}(z))ᶜ} ofReal((1 + qdist μ z ζ)^{−m'}) dμ
  ≤ A_c^m ε' = ε`.

**`sigma_rhoBall_bounds`** (every `R₀`; put `R' := max R₀ 1 ≥ 1`). If `R₀ ≤ 0` there is no `r` with `0 < r ≤ R₀` and the
statement is vacuous. Let `0 < r ≤ R₀` (so `r ≤ R'`) and `ζ ∈ D^r(z)`, so `dist z ζ < rρ(z) ≤ R' ρ(z)` (`ρ(z) ≥ 0`);
`corollary3` with `r := R'` (its hypothesis `1 ≤ R'` is `le_max_right`) gives `A₃⁻¹ R'^{−γ₃} ≤ ρ(z)/ρ(ζ) ≤ A₃ R'^{γ₃}`,
hence `ρ(z)^{−2} A₃^{−2} R'^{−2γ₃} ≤ ρ(ζ)^{−2} ≤ ρ(z)^{−2} A₃² R'^{2γ₃}`. By `withDensity_apply` (`measurableSet_ball`)
`σ(D^r(z)) = ∫_{B(z, rρ(z))} ofReal(ρ⁻²) dm`, and `vol(B(z, rρ(z))) = π r² ρ(z)²` (`Complex.volume_ball`). So
`π A₃^{−2}R'^{−2γ₃} r² ≤ σ(D^r(z)) ≤ π A₃² R'^{2γ₃} r²`; `A := max(π A₃² R'^{2γ₃}, A₃² R'^{2γ₃}/π)`. (The former
hypothesis `1 ≤ R₀` was superfluous, review rv1 finding 1.)

**`sigmaMeasure_ball_lt_top`.** If `r ≤ 0` the ball is empty. Otherwise `ρ` is continuous and positive
(`continuous_massRadius`, `massRadius_pos`), so it attains a minimum `ρ_min > 0` on the compact `closedBall z r`
(`IsCompact.exists_isMinOn`); the density is `≤ ρ_min^{−2}` on `ball z r`, so `σ(ball z r) ≤ ρ_min^{−2} vol(ball z r) < ∞`.

**`lemma5b_sigma`.** *First part.* On `D^{R}(z)`, `R ≥ 1`: the second inequality of `massRadius_comparison` gives
`ρ(ζ) ≥ ρ(z)/(A_c (1+R)^{η_c}) ≥ ρ(z)/(A_c 2^{η_c} R^{η_c})`, so, as above,
`σ(D^R(z)) ≤ π R² ρ(z)² · A_c² 2^{2η_c} R^{2η_c}/ρ(z)² = π A_c² 2^{2η_c} R^{2+2η_c}`. Integrate (D) against `σ`:
`∫ f_z dσ ≤ π A_c² 2^{2η_c} (1 + 2^{2+2η_c} ∑_k 2^{k(2+2η_c−m)})`, which is `≤ C_σ(m)` for `m ≥ 3 + 2η_c`.
*Second part.* (C′) and the first part with exponent `mδ_c`. With `m₀ := (3+2η_c)/δ_c` (`≥ 3 + 2η_c`), both
parts hold for `m ≥ m₀` with `C := max(C_σ(m), A_c^m C_σ(mδ_c))`.

### 4.3 Separation

**`isRhoSeparated_iff`.** Both sides unfold to the same formula (`Iff.rfl` after unfolding `IsRhoSeparated`,
`IsRhoSeparatedWith`).

**`IsRhoSeparatedWith.mono`.** For `a ≠ b` in `Λ' ⊆ Λ`: `δ' M ≤ δ M ≤ dist a b` where `M = max(ρ(a), ρ(b)) ≥ 0`
(`massRadius_nonneg`, M02 §4.0.1) — no doubling needed.

**`IsRhoSeparatedWith.pairwiseDisjoint`.** For `a ≠ b` in `Λ`: if `δ ≥ 0`,
`(δ/2)ρ(a) + (δ/2)ρ(b) ≤ δ max(ρ(a),ρ(b)) ≤ dist a b`; if `δ < 0` the left side is `≤ 0 ≤ dist a b`. Conclude with
`Metric.ball_disjoint_ball`.

**`IsRhoSeparatedWith.countable`.** The discs `D^{δ/2}(a)` are open, pairwise disjoint and nonempty (radius
`(δ/2)ρ(a) > 0` by `hδ` and `massRadius_pos`), so `Set.PairwiseDisjoint.countable_of_isOpen` (ℂ separable).

### 4.4 Lemma 6, Corollary 7, counting

Fix `μ`, `Λ` with `IsRhoSeparatedWith μ δ Λ`, `δ > 0`; let `δ' := min δ 1` (so Λ is `δ'`-separated by `mono`) and
`E_a := D^{δ'/2}(a)` for `a ∈ Λ`. Facts:
- (E1) the `E_a` are pairwise disjoint (`pairwiseDisjoint`);
- (E2) `μ(E_a) ≥ c_δ := A₄⁻¹(δ'/2)^{s₄} > 0` (`measure_rhoBall_bounds` with `r = δ'/2 ≤ 1/2`: `min(r^γ, r^{1/γ}) = r^{1/γ}`);
- (E3) for `ζ ∈ E_a`: `|ζ − a| < (δ'/2)ρ(a) ≤ ρ(a)/2`, `ρ(ζ) ≥ ρ(a)/2` and `ρ(a) ≤ ρ(z) + dist z a` (6).
- (E4) *finite-sum principle:* for `g ≥ 0` measurable-free, `∑' a : Λ, ∫_{E_a} g dμ ≤ ∫ g dμ`: for every finite
  `F ⊆ Λ`, `∑_{a∈F} ∫_{E_a} g = ∫_{⋃_{a∈F} E_a} g ≤ ∫ g` (`lintegral_biUnion_finset`, the `E_a` are measurable and
  disjoint), and the `ℝ≥0∞`-sum is the supremum of the finite sums (`ENNReal.tsum_eq_iSup_sum`). No countability or
  measurability of `g` is needed beyond what `lintegral_biUnion_finset` requires (it needs only measurable sets).
  (Alternatively use `IsRhoSeparatedWith.countable` and `lintegral_iUnion`.)

**`lemma6`, first sum.** For `ζ ∈ E_a`: `dist z ζ ≤ dist z a + ρ(a)/2 ≤ dist z a + (ρ(z) + dist z a)/2`, so
`1 + qdist μ z ζ ≤ (3/2)(1 + qdist μ z a)` and `f_z(a) ≤ (3/2)^m f_z(ζ)`. Averaging over `E_a` with (E2):
`f_z(a) ≤ (3/2)^m c_δ⁻¹ ∫_{E_a} f_z dμ` (`setLIntegral_const`, `setLIntegral_mono`). Sum with (E4) and `lemma5b`:
`∑' a : Λ, f_z(a) ≤ (3/2)^m c_δ⁻¹ C_{5b}(m)`.

**`lemma6`, second sum.** For `ζ ∈ E_a`: `dist ζ z ≤ dist a z + ρ(a)/2` and `ρ(ζ) ≥ ρ(a)/2`, so
`qdist μ ζ z ≤ 2 qdist μ a z + 1` and `(1 + qdist μ a z)^{−m} ≤ 2^m (1 + qdist μ ζ z)^{−m}`. Average, sum (E4), and
`lemma5b'`: `∑' a, ofReal((1 + qdist μ a z)^{−m}) ≤ 2^m c_δ⁻¹ C_{5b'}(m)`.

`hδ` is used for `c_δ > 0`; it is necessary: if `δ ≤ 0` every set is `δ`-separated, e.g. `Λ = ℂ`, and the sums are `∞`.

**`corollary7`** (`m₀ = m₀(5b)`). Given `ε > 0`, apply `remark2` with `ε' := ε c_δ (3/2)^{−m}` to get `R' > 0`; put
`R := 2R' + 1`. For `a ∈ Λ \ D^R(z)`: `dist z a ≥ R ρ(z)`; for `ζ ∈ E_a`,
`dist z ζ ≥ dist z a − (ρ(z) + dist z a)/2 = (dist z a − ρ(z))/2 ≥ R' ρ(z)`, so `E_a ⊆ (D^{R'}(z))ᶜ`. As in the
first sum, `∑' a : Λ \ D^R(z), f_z(a) ≤ (3/2)^m c_δ⁻¹ ∫_{(D^{R'}(z))ᶜ} f_z dμ ≤ (3/2)^m c_δ⁻¹ ε' = ε`.

**`corollary7'`** (decay measured at `a`; `m₀' := m₀(5b)/δ_c`). As for `remark2'`, with sums: given `m ≥ m₀'` and
`ε > 0`, put `m' := mδ_c ≥ m₀(5b)`, `ε' := ε A_c^{−m}`, let `R₇ > 0` be given by `corollary7` at `(m', ε')` (this uses
`hδ`), and `R := (A_c(1 + R₇))^{1/δ_c}`. For `a ∈ Λ` with `Rρ(a) ≤ dist z a`: (C′) at `(a, z)` gives
`a ∈ Λ \ D^{R₇}(z)`, and (C′) at `(z, a)` gives `ofReal((1 + qdist μ a z)^{−m}) ≤ ofReal(A_c^m) ofReal((1 + qdist μ z a)^{−m'})`.
Hence, bounding termwise and then enlarging the index set (`ENNReal.tsum_mono_subtype` for
`{a ∈ Λ | Rρ(a) ≤ dist z a} ⊆ Λ \ D^{R₇}(z)`, `ENNReal.tsum_mul_left`), the sum is `≤ A_c^m ε' = ε`. (Used by M18.)

**`countRho_le`** (`s = s₄`, `C = A₄ 2^{s₄}/c_δ`). Let `r ≥ 1`. For `a ∈ Λ ∩ D̄^r(z)` and `ζ ∈ E_a`:
`dist ζ z < r ρ(z) + (ρ(z) + rρ(z))/2 ≤ 2rρ(z)`, so `E_a ⊆ D^{2r}(z)`. For a finite `F ⊆ Λ ∩ D̄^r(z)`,
`#F · c_δ ≤ ∑_{a∈F} μ(E_a) = μ(⋃_{a∈F} E_a) ≤ μ(D^{2r}(z)) ≤ A₄ (2r)^{s₄}` (`measure_biUnion_finset`), so
`#F ≤ C r^{s₄}`. If `countRho μ Λ z r > C r^{s₄}`, `Set.exists_subset_encard_eq` gives a finite subset of cardinality
`⌊C r^{s₄}⌋₊ + 1`, a contradiction. Cast: `(countRho … : ℝ≥0∞) ≤ ENNReal.ofReal (C r^{s₄})`.

**`encard_setOf_mem_rhoBall_le`** (`N := ⌈C_{cnt} R'^{s₄}⌉₊`, `R' := max 1 ((1 + max r 0 · A_c)^{1/δ_c})`). If
`z ∈ D^r(a)` then `r > 0` and `dist z a < r ρ(a) ≤ r A_c ρ(z)(1 + t_a)^{1−δ_c}` (`massRadius_comparison`, first
inequality for the pair `(z, a)`), `t_a := qdist μ z a`. Hence `1 + t_a < (1 + rA_c)(1+t_a)^{1−δ_c}`, i.e.
`(1+t_a)^{δ_c} < 1 + rA_c`, so `t_a < R'` and `a ∈ Λ ∩ D̄^{R'}(z)`. Conclude with `countRho_le` at radius `R' ≥ 1`.

## 5. Lean statements (verbatim copy of `MarcoMassanedaOrtega/Integrals.lean`, proofs omitted)

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Doubling.Basic

/-!
# M03 — Integrability of doubling measures and sums over separated sequences
(paper, §2.1, pp. 870–871): core API

Pre-agreed interface (blueprint `M00_Defs.md` §4, `M03_Integrals.md`).  The paper's
`1/(1 + d_φ(z, ζ)^m)` is replaced by `(1 + |z - ζ|/ρ(z))^{-m}` (blueprint §2.5).  All constants
depend only on the doubling constant `Cd` and the explicit parameters.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Auxiliary estimates

Dyadic decompositions for an arbitrary measure with polynomial growth (they serve `μ` and
`σ = ρ⁻² dm` alike), the elementary power comparison, and the area of discs. -/

/-- If `u ≤ L v` with `u, v > 0`, `L > 0` and `m ≥ 0`, then `v^{-m} ≤ L^m u^{-m}`. -/
theorem rpow_neg_le_mul_rpow_neg {u v L m : ℝ} (hu : 0 < u) (hv : 0 < v) (hL : 0 < L)
    (h : u ≤ L * v) (hm : 0 ≤ m) : v ^ (-m) ≤ L ^ m * u ^ (-m) := by
  …

/-- **Dyadic tail bound** for an arbitrary measure `ν` with polynomial growth on the discs
`D(z, 2^k ρ₀)`: `∫_{|ζ - z| ≥ 2^K ρ₀} (1 + |z-ζ|/ρ₀)^{-m} dν ≤ 2 B 2^s 2^{-K}` for `m ≥ s + 1`. -/
theorem lintegral_compl_ball_rpow_le (ν : Measure ℂ) (z : ℂ) {ρ₀ B s m : ℝ} (hρ₀ : 0 < ρ₀)
    (hB : 0 ≤ B) (hs : 0 ≤ s) (hm : s + 1 ≤ m)
    (hν : ∀ k : ℕ, ν (ball z (2 ^ k * ρ₀)) ≤ ENNReal.ofReal (B * ((2 : ℝ) ^ k) ^ s)) (K : ℕ) :
    ∫⁻ ζ in (ball z (2 ^ K * ρ₀))ᶜ, ENNReal.ofReal ((1 + dist z ζ / ρ₀) ^ (-m)) ∂ν ≤
      ENNReal.ofReal (2 * B * 2 ^ s * (1 / 2) ^ K) := by
  …

/-- **Dyadic bound for the whole integral**: `∫ (1 + |z-ζ|/ρ₀)^{-m} dν ≤ B + 2 B 2^s` for
`m ≥ s + 1`, when `ν(D(z, 2^k ρ₀)) ≤ B 2^{ks}`. -/
theorem lintegral_rpow_le (ν : Measure ℂ) (z : ℂ) {ρ₀ B s m : ℝ} (hρ₀ : 0 < ρ₀)
    (hB : 0 ≤ B) (hs : 0 ≤ s) (hm : s + 1 ≤ m)
    (hν : ∀ k : ℕ, ν (ball z (2 ^ k * ρ₀)) ≤ ENNReal.ofReal (B * ((2 : ℝ) ^ k) ^ s)) :
    ∫⁻ ζ, ENNReal.ofReal ((1 + dist z ζ / ρ₀) ^ (-m)) ∂ν ≤ ENNReal.ofReal (B + 2 * B * 2 ^ s) := by
  …

/-- Growth of `μ(D^R(z))` for `R ≥ 1` with a single exponent `s ≥ 1` (from
`measure_rhoBall_bounds`). -/
theorem exists_measure_rhoBall_le (Cd : ℝ≥0) :
    ∃ B s : ℝ, 0 < B ∧ 1 ≤ s ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (R : ℝ),
      1 ≤ R → μ (rhoBall μ z R) ≤ ENNReal.ofReal (B * R ^ s) := by
  …

/-- A uniform lower bound for `μ(D^r(z))` at a fixed radius `r > 0`. -/
theorem exists_measure_rhoBall_ge (Cd : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ,
      ENNReal.ofReal c ≤ μ (rhoBall μ z r) := by
  …

theorem qdist_nonneg (μ : Measure ℂ) (z ζ : ℂ) : 0 ≤ qdist μ z ζ :=
  div_nonneg dist_nonneg (massRadius_nonneg μ z)

/-- The area of a disc: `vol(D(a, r)) = π r²`. -/
theorem volume_ball_eq_ofReal (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball a r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  …

/-- `σ` of a disc centred at `z` whose density is bounded by `c (ρ(z)^2)⁻¹` on it. -/
theorem sigmaMeasure_ball_le {μ : Measure ℂ} {z : ℂ} {R c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hρz : 0 < massRadius μ z)
    (h : ∀ ζ ∈ ball z (R * massRadius μ z), (massRadius μ ζ ^ 2)⁻¹ ≤ c * (massRadius μ z ^ 2)⁻¹) :
    sigmaMeasure μ (ball z (R * massRadius μ z)) ≤ ENNReal.ofReal (c * Real.pi * R ^ 2) := by
  …

/-- Lower bound version of `sigmaMeasure_ball_le`. -/
theorem le_sigmaMeasure_ball {μ : Measure ℂ} {z : ℂ} {R c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hρz : 0 < massRadius μ z)
    (h : ∀ ζ ∈ ball z (R * massRadius μ z), c * (massRadius μ z ^ 2)⁻¹ ≤ (massRadius μ ζ ^ 2)⁻¹) :
    ENNReal.ofReal (c * Real.pi * R ^ 2) ≤ sigmaMeasure μ (ball z (R * massRadius μ z)) := by
  …

/-! ## Lemma 5 (a): the logarithmic integral -/

/-- **Lemma 5(a)** (p. 870; [Chr91, Lemma 2.3]), at every scale:
`∫_{D(z,r)} log(2r/|z - ζ|) dμ(ζ) ≤ C μ(D(z, r))`. -/
theorem lemma5a (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (r : ℝ), 0 < r →
      ∫⁻ ζ in ball z r, ENNReal.ofReal (Real.log (2 * r / dist z ζ)) ∂μ ≤
        ENNReal.ofReal C * μ (ball z r) := by
  …

/-- **Lemma 5(a), off-centre**: for every `w ∈ ℂ`,
`∫_{D(z,r)} log(2r/|w - ζ|) dμ(ζ) ≤ C μ(D(z, r))` (used for Green functions and log-potentials
of pieces of `μ`, M06; the integrand vanishes off `D(w, 2r)`). -/
theorem lemma5a_offCenter (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z w : ℂ) (r : ℝ),
      ∫⁻ ζ in ball z r, ENNReal.ofReal (Real.log (2 * r / dist w ζ)) ∂μ ≤
        ENNReal.ofReal C * μ (ball z r) := by
  …

/-- `ζ ↦ log |w - ζ|` is locally integrable for a doubling measure (log-potentials of compactly
supported pieces of `μ` are well defined). -/
theorem IsDoublingMeasure.locallyIntegrable_log_norm_sub {μ : Measure ℂ} {Cd : ℝ≥0}
    (h : IsDoublingMeasure μ Cd) (w : ℂ) :
    LocallyIntegrable (fun ζ ↦ Real.log ‖w - ζ‖) μ := by
  …

/-! ## Lemma 5 (b) and Remark 2 -/

/-- **Comparison of the two orientations of `qdist`**:
`(1 + |z-ζ|/ρ(z))^δ ≤ A (1 + |z-ζ|/ρ(ζ))`, with `A, δ` depending only on `Cd`.  (Applied to
`(ζ, z)` it gives the reverse comparison; it converts every decay estimate `(1 + qdist μ z ζ)^{-m}`
into one for `(1 + qdist μ ζ z)^{-m/δ}` and back.) -/
theorem one_add_qdist_rpow_le (Cd : ℝ≥0) :
    ∃ A δ : ℝ, 1 ≤ A ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ z ζ : ℂ, (1 + qdist μ z ζ) ^ δ ≤ A * (1 + qdist μ ζ z) := by
  …

/-- **(C′) pointwise**: `(1 + qdist μ ζ z)^{-m} ≤ A^m (1 + qdist μ z ζ)^{-mδ}`, with `A, δ` from
`one_add_qdist_rpow_le`. -/
theorem ofReal_one_add_qdist_rpow_neg_le {μ : Measure ℂ} {A δ m : ℝ} (hA : 1 ≤ A) (hm : 0 ≤ m)
    (hC : ∀ z ζ : ℂ, (1 + qdist μ z ζ) ^ δ ≤ A * (1 + qdist μ ζ z)) (z ζ : ℂ) :
    ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-m)) ≤
      ENNReal.ofReal (A ^ m) * ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-(m * δ))) := by
  …

/-- **Lemma 5(b)** (p. 870): for `m` large, `sup_z ∫ (1 + |z-ζ|/ρ(z))^{-m} dμ(ζ) < ∞`. -/
theorem lemma5b (Cd : ℝ≥0) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ,
      IsDoublingMeasure μ Cd → ∀ z : ℂ,
        ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-m)) ∂μ ≤ ENNReal.ofReal C := by
  …

/-- **Lemma 5(b)** with the decay measured from the variable of integration:
`sup_z ∫ (1 + |z-ζ|/ρ(ζ))^{-m} dμ(ζ) < ∞`. -/
theorem lemma5b' (Cd : ℝ≥0) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ,
      IsDoublingMeasure μ Cd → ∀ z : ℂ,
        ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-m)) ∂μ ≤ ENNReal.ofReal C := by
  …

/-- Polynomial growth of `σ` on the discs `D^R(z)`, `R ≥ 1`. -/
theorem exists_sigmaMeasure_rhoBall_le (Cd : ℝ≥0) :
    ∃ B s : ℝ, 0 < B ∧ 1 ≤ s ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (R : ℝ),
      1 ≤ R → sigmaMeasure μ (rhoBall μ z R) ≤ ENNReal.ofReal (B * R ^ s) := by
  …

/-- **Lemma 5(b) for `dσ = ρ⁻² dm`**: `sup_z ∫ (1 + |z-ζ|/ρ(z))^{-m} dσ(ζ) < ∞`, and the same with
`ρ(ζ)`.  (The paper uses `σ ≃ Δφ` for regularised weights; this form holds for every doubling
weight.) -/
theorem lemma5b_sigma (Cd : ℝ≥0) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ,
      IsDoublingMeasure μ Cd → ∀ z : ℂ,
        ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-m)) ∂(sigmaMeasure μ) ≤ ENNReal.ofReal C ∧
          ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-m)) ∂(sigmaMeasure μ) ≤
            ENNReal.ofReal C := by
  …

/-- `σ(D^r(z)) ≃ r²` for `r ≤ R₀` (bounded scales): `ρ` is comparable to `ρ(z)` on `D^r(z)`. -/
theorem sigma_rhoBall_bounds (Cd : ℝ≥0) (R₀ : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (r : ℝ), 0 < r →
      r ≤ R₀ → ENNReal.ofReal (A⁻¹ * r ^ 2) ≤ sigmaMeasure μ (rhoBall μ z r) ∧
        sigmaMeasure μ (rhoBall μ z r) ≤ ENNReal.ofReal (A * r ^ 2) := by
  …

/-- `σ = ρ⁻² dm` is finite on discs (so it is locally finite and σ-finite). -/
theorem IsDoublingMeasure.sigmaMeasure_ball_lt_top {μ : Measure ℂ} {Cd : ℝ≥0}
    (h : IsDoublingMeasure μ Cd) (z : ℂ) (r : ℝ) : sigmaMeasure μ (ball z r) < ∞ := by
  …

/-- **Remark 2, (b')** (p. 870): `lim_{r → ∞} sup_z ∫_{|ζ - z| ≥ rρ(z)} dμ(ζ)/d_φ^m(z,ζ) = 0`,
with `1/d_φ^m` replaced by `(1 + |z-ζ|/ρ(z))^{-m}` (comparable to `(ρ(z)/|z-ζ|)^m` on the domain
of integration), in the form: for every `ε > 0` there is `R` with the tail integral `≤ ε` for all
`z` and all `μ`. -/
theorem remark2 (Cd : ℝ≥0) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ,
        ∫⁻ ζ in (rhoBall μ z R)ᶜ, ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-m)) ∂μ ≤
          ENNReal.ofReal ε := by
  …

/-- **Remark 2, decay measured at the variable of integration**: the tails
`∫_{|z-ζ| ≥ Rρ(ζ)} (1 + |z-ζ|/ρ(ζ))^{-m} dμ(ζ)` tend to `0` as `R → ∞`, uniformly in `z` and
`μ`. -/
theorem remark2' (Cd : ℝ≥0) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ,
        ∫⁻ ζ in {ζ | R * massRadius μ ζ ≤ dist z ζ}, ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-m)) ∂μ ≤
          ENNReal.ofReal ε := by
  …

/-! ## Separated sequences: Lemma 6, Corollary 7, counting -/

/-- Separation with an explicit constant `δ`. -/
def IsRhoSeparatedWith (μ : Measure ℂ) (δ : ℝ) (Λ : Set ℂ) : Prop :=
  ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ * max (massRadius μ a) (massRadius μ b) ≤ dist a b

theorem isRhoSeparated_iff (μ : Measure ℂ) (Λ : Set ℂ) :
    IsRhoSeparated μ Λ ↔ ∃ δ : ℝ, 0 < δ ∧ IsRhoSeparatedWith μ δ Λ := Iff.rfl

theorem IsRhoSeparatedWith.mono {μ : Measure ℂ} {δ δ' : ℝ} {Λ Λ' : Set ℂ}
    (h : IsRhoSeparatedWith μ δ Λ) (hδ : δ' ≤ δ) (hΛ : Λ' ⊆ Λ) : IsRhoSeparatedWith μ δ' Λ' := by
  …

/-- The discs `D^{δ/2}(λ)`, `λ ∈ Λ`, are pairwise disjoint. -/
theorem IsRhoSeparatedWith.pairwiseDisjoint {μ : Measure ℂ} {δ : ℝ} {Λ : Set ℂ}
    (h : IsRhoSeparatedWith μ δ Λ) : Λ.PairwiseDisjoint fun a ↦ rhoBall μ a (δ / 2) := by
  …

/-- A `ρ`-separated sequence is countable. -/
theorem IsRhoSeparatedWith.countable {μ : Measure ℂ} {Cd : ℝ≥0} {δ : ℝ} {Λ : Set ℂ}
    (hμ : IsDoublingMeasure μ Cd) (hδ : 0 < δ) (h : IsRhoSeparatedWith μ δ Λ) : Λ.Countable :=
  h.pairwiseDisjoint.countable_of_isOpen (fun _ _ ↦ isOpen_ball) fun a _ ↦
    nonempty_ball.2 (mul_pos (half_pos hδ) (hμ.massRadius_pos a))

/-- **Disjoint discs (E4)**: for a `δ`-separated `S` and discs `D^{δ/2}(a) ⊆ T`,
`∑_{a ∈ S} ∫_{D^{δ/2}(a)} g dν ≤ ∫_T g dν`. -/
theorem IsRhoSeparatedWith.tsum_setLIntegral_le {μ : Measure ℂ} {Cd : ℝ≥0} {δ : ℝ} {S T : Set ℂ}
    (hμ : IsDoublingMeasure μ Cd) (hδ : 0 < δ) (hS : IsRhoSeparatedWith μ δ S)
    (hST : ∀ a ∈ S, rhoBall μ a (δ / 2) ⊆ T) (ν : Measure ℂ) (g : ℂ → ℝ≥0∞) :
    ∑' a : S, ∫⁻ ζ in rhoBall μ a (δ / 2), g ζ ∂ν ≤ ∫⁻ ζ in T, g ζ ∂ν := by
  …

/-- **Averaging over disjoint discs**: if `μ(D^{δ/2}(a)) ≥ c > 0` and `F(a) ≤ K g(ζ)` on
`D^{δ/2}(a) ⊆ T` for every `a ∈ S`, then `∑_{a ∈ S} F(a) ≤ (K/c) ∫_T g dμ`. -/
theorem IsRhoSeparatedWith.tsum_le {μ : Measure ℂ} {Cd : ℝ≥0} {δ c K : ℝ} {S T : Set ℂ}
    (hμ : IsDoublingMeasure μ Cd) (hδ : 0 < δ) (hc : 0 < c) (hS : IsRhoSeparatedWith μ δ S)
    (hST : ∀ a ∈ S, rhoBall μ a (δ / 2) ⊆ T)
    (hμc : ∀ a ∈ S, ENNReal.ofReal c ≤ μ (rhoBall μ a (δ / 2))) (F g : ℂ → ℝ≥0∞)
    (hFg : ∀ a ∈ S, ∀ ζ ∈ rhoBall μ a (δ / 2), F a ≤ ENNReal.ofReal K * g ζ) :
    ∑' a : S, F a ≤ ENNReal.ofReal (K / c) * ∫⁻ ζ in T, g ζ ∂μ := by
  …

/-- Points of `D^{δ/2}(a)`, `δ ≤ 1`, are at distance `< ρ(a)/2` from `a`. -/
theorem dist_lt_half_of_mem_rhoBall {μ : Measure ℂ} {δ : ℝ} (hδ1 : δ ≤ 1) {a ζ : ℂ}
    (hζ : ζ ∈ rhoBall μ a (δ / 2)) : dist ζ a < massRadius μ a / 2 := by
  …

/-- For `ζ ∈ D^{δ/2}(a)`, `δ ≤ 1`: `1 + |z-ζ|/ρ(z) ≤ (3/2)(1 + |z-a|/ρ(z))` (Lipschitz
property (6) of `ρ`). -/
theorem one_add_qdist_le_of_mem_rhoBall {μ : Measure ℂ} {δ : ℝ} (hδ1 : δ ≤ 1) {z a ζ : ℂ}
    (hρz : 0 < massRadius μ z) (hζ : ζ ∈ rhoBall μ a (δ / 2)) :
    1 + qdist μ z ζ ≤ 3 / 2 * (1 + qdist μ z a) := by
  …

/-- For `ζ ∈ D^{δ/2}(a)`, `δ ≤ 1`: `1 + |ζ-z|/ρ(ζ) ≤ 2(1 + |a-z|/ρ(a))` (by (6),
`ρ(ζ) ≥ ρ(a)/2`). -/
theorem one_add_qdist_le_of_mem_rhoBall' {μ : Measure ℂ} {δ : ℝ} (hδ1 : δ ≤ 1) {z a ζ : ℂ}
    (hρa : 0 < massRadius μ a) (hζ : ζ ∈ rhoBall μ a (δ / 2)) :
    1 + qdist μ ζ z ≤ 2 * (1 + qdist μ a z) := by
  …

/-- **Lemma 6** (p. 870): for a `ρ`-separated `Λ` and `m` large,
`sup_z ∑_{λ ∈ Λ} (1 + |z-λ|/ρ(z))^{-m} < ∞` (and the same with `ρ(λ)`); the bound depends only
on `Cd`, `δ`, `m`. -/
theorem lemma6 (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ,
      IsDoublingMeasure μ Cd → ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ → ∀ z : ℂ,
        ∑' a : Λ, ENNReal.ofReal ((1 + qdist μ z a) ^ (-m)) ≤ ENNReal.ofReal C ∧
          ∑' a : Λ, ENNReal.ofReal ((1 + qdist μ a z) ^ (-m)) ≤ ENNReal.ofReal C := by
  …

/-- **Corollary 7** (p. 871): the tails of the sums of Lemma 6 tend to `0` uniformly. -/
theorem corollary7 (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ →
        ∀ z : ℂ, ∑' a : ↥(Λ \ rhoBall μ z R), ENNReal.ofReal ((1 + qdist μ z a) ^ (-m)) ≤
          ENNReal.ofReal ε := by
  …

/-- **Corollary 7, decay measured at the summation point**: the sums
`∑_{λ : |z-λ| ≥ Rρ(λ)} (1 + |z-λ|/ρ(λ))^{-m}` over a `δ`-separated `Λ` tend to `0` as `R → ∞`,
uniformly in `z`, `Λ` and `μ`. -/
theorem corollary7' (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ →
        ∀ z : ℂ, ∑' a : ↥{a ∈ Λ | R * massRadius μ a ≤ dist z a},
          ENNReal.ofReal ((1 + qdist μ a z) ^ (-m)) ≤ ENNReal.ofReal ε := by
  …

/-- Counting for separated sequences: `#(Λ ∩ D̄^r(z)) ≤ C r^s` for `r ≥ 1`. -/
theorem countRho_le (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C s : ℝ, 0 < C ∧ 0 < s ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ → ∀ (z : ℂ) (r : ℝ), 1 ≤ r →
        (countRho μ Λ z r : ℝ≥0∞) ≤ ENNReal.ofReal (C * r ^ s) := by
  …

/-- **Bounded overlap**: a point lies in at most `N(Cd, δ, r)` of the discs `D^r(λ)`,
`λ ∈ Λ` (used for Bessel-type inequalities `∑_λ ∫_{D^r(λ)} ≤ N ∫`). -/
theorem encard_setOf_mem_rhoBall_le (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (r : ℝ) :
    ∃ N : ℕ, ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ Λ : Set ℂ,
      IsRhoSeparatedWith μ δ Λ → ∀ z : ℂ, {a ∈ Λ | z ∈ rhoBall μ a r}.encard ≤ N := by
  …

end MMO
```

## 6. Implementation notes

- Measurability: `fun ζ ↦ ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-m))` is continuous (ρ continuous and positive), hence
  measurable; but most bounds are obtained by `lintegral_mono` against explicit indicator series, which needs no
  measurability of the integrand.
- `rhoBall μ z R = ball z (R * massRadius μ z)`, and membership is `dist ζ z < R ρ(z)`; `qdist μ z ζ` uses
  `dist z ζ`: insert `dist_comm` where needed.
- The paper's `m ∈ ℕ` becomes `m : ℝ`, `m ≥ m₀`; integer exponents are recovered with `Real.rpow_natCast`.
- In `lemma6` the two estimates use different integral lemmas (`lemma5b` vs `lemma5b'`); the common `m₀` is the max.
- Every top-level binder is used: `hδ` (positivity of `c_δ`; passed to `corollary7` in `corollary7'`), `hμ` and `hδ`
  in `countable`, `hδ` and `hΛ` in `mono`; `R₀` in `sigma_rhoBall_bounds` and `r` in `encard_setOf_mem_rhoBall_le`
  have no hypothesis (for `R₀ ≤ 0` the statement is vacuous, for `r ≤ 0` the set is empty).
- `remark2'` and `corollary7'` integrate/sum over sets defined by `ρ(ζ)` (resp. `ρ(a)`), which are measurable but need
  not be proved so: `lintegral_mono_set` and `ENNReal.tsum_mono_subtype` need no measurability.

### 6.1 Formal proof (branch `impl/im-integrals`)

All 20 statements are proved; the M02 statements are used as black boxes (`#print axioms`: the only
`sorryAx` comes from `Doubling/Basic.lean`; `isRhoSeparated_iff` and
`IsDoublingMeasure.locallyIntegrable_log_norm_sub` are already axiom-clean). No frozen statement has an
unused hypothesis. Constants differ from the table of §3 in inessential ways (listed below).

**Auxiliary lemmas added** (all in `Integrals.lean`):
- `rpow_neg_le_mul_rpow_neg`: `0 < u ≤ L v`, `m ≥ 0` ⟹ `v^{-m} ≤ L^m u^{-m}` (every comparison of
  integrands goes through it).
- `lintegral_compl_ball_rpow_le`, `lintegral_rpow_le`: the dyadic bound (D)/(D_K) of §4.2 for an
  **arbitrary** measure `ν` and centre `z`, radius unit `ρ₀ > 0`, under
  `ν(D(z, 2^k ρ₀)) ≤ B (2^k)^s` for all `k`: tail `∫_{|ζ-z| ≥ 2^K ρ₀} (1+|z-ζ|/ρ₀)^{-m} dν ≤ 2B2^s 2^{-K}` and
  total `≤ B + 2B2^s`, for `m ≥ s + 1`. The shell index is `exists_nat_pow_near`. One lemma serves
  `lemma5b`, `remark2` (with `ν = μ`) and `lemma5b_sigma` (with `ν = σ`).
- `exists_measure_rhoBall_le` (`μ(D^R(z)) ≤ B R^s`, `R ≥ 1`, `s = 1/γ`; the `max` of
  `measure_rhoBall_bounds` is `R^{1/γ}` since `γ ≤ 1`), `exists_measure_rhoBall_ge` (`μ(D^r(z)) ≥ c(r) > 0`,
  the `min` is kept, only its positivity is used), `exists_sigmaMeasure_rhoBall_le`
  (`σ(D^R(z)) ≤ π(A_c 2^{η_c})² R^{2+2η_c}`, `R ≥ 1`).
- `volume_ball_eq_ofReal` (`vol(D(a,r)) = π r²` from `Complex.volume_ball`), `sigmaMeasure_ball_le`,
  `le_sigmaMeasure_ball` (σ of `D(z, Rρ(z))` from a pointwise bound of the density by a multiple of `ρ(z)^{-2}`).
- `qdist_nonneg`; `ofReal_one_add_qdist_rpow_neg_le` (the consequence of (C′) used four times:
  `(1 + qdist μ ζ z)^{-m} ≤ A^m (1 + qdist μ z ζ)^{-mδ}`).
- `IsRhoSeparatedWith.tsum_setLIntegral_le` ((E4), via countability, `lintegral_iUnion` and
  `Set.Pairwise.subtype`, for any `S` with `D^{δ/2}(a) ⊆ T`) and `IsRhoSeparatedWith.tsum_le` (the averaging
  step: `μ(D^{δ/2}(a)) ≥ c`, `F(a) ≤ K g` on `D^{δ/2}(a)` ⟹ `∑_S F ≤ (K/c) ∫_T g dμ`); it serves `lemma6`,
  `corollary7` and `countRho_le`.
- `dist_lt_half_of_mem_rhoBall`, `one_add_qdist_le_of_mem_rhoBall` (factor `3/2`),
  `one_add_qdist_le_of_mem_rhoBall'` (factor `2`): the pointwise comparisons (E3) of §4.4.

**Deviations from §4.**
- `lemma5a`: the integral over `D(z,r)` is bounded by the integral over `ℂ` of the indicator series of
  `D(z, 2r/2^k)`; reverse doubling at `t = 2r/2^k` gives `μ(D(z,2r/2^k)) ≤ q^k μ(D(z,2r)) ≤ q^k Cd μ(D(z,r))` for
  every `k` (no special case `k = 0`), whence `C = log 2 · Cd (1 + Cd³)` (stated with `max(Cd,1)` so that
  `C > 0` without a doubling measure). The geometric series is summed in `ℝ` (`tsum_geometric_of_lt_one`).
- `lemma5a_offCenter`: `C = C_{5a} max(Cd,1)³`; case split `r ≤ 0` / `dist z w ≥ 3r` (integrand vanishes on
  `D(z,r)`) / `dist z w < 3r` (`D(w,2r) ⊆ D(z,8r)`), as in §4.1.
- `locallyIntegrable_log_norm_sub`: `OC.IsLocDoublingM μ` is `⟨Cd, fun x r hr _ ↦ h.doublingWith x r hr⟩`
  directly (no detour through `OC.IsDoubling.isLocallyDoubling`).
- `one_add_qdist_rpow_le`: written as `(1+t)^δ (1+t)^{1−δ} = 1+t ≤ A S (1+q) ` with `S = (1+t)^{1−δ} ≥ 1`
  and `t ≤ A S q`, then cancel `S`.
- `lemma5b`: `m₀ = s + 1`, `C = B + 2B2^s` (independent of `m`); `lemma5b'`: `m₀ = m₀(5b)/δ_c`,
  `C = A_c^m C_{5b}`; `lemma5b_sigma`: `m₀ = (s_σ + 1)/δ_c` (`s_σ = 2 + 2η_c`), `C = A_c^m C_σ`.
- `remark2`: `R = 2^K` with `2B2^s 2^{−K} < ε` (`exists_pow_lt_of_lt_one`); `remark2'`, `corollary7'` exactly as
  §4.2/§4.4 with `R = (A_c(1+R₂))^{δ_c^{-1}}` (`Real.rpow_inv_rpow`).
- `sigmaMeasure_ball_lt_top`: no compactness argument; for `r > 0`, `D(z,r) = D^{r/ρ(z)}(z)` and
  `sigma_rhoBall_bounds` at `R₀ = r/ρ(z)` gives finiteness.
- `lemma6`: `C = (3/2)^m C_{5b}/c_δ + 2^m C_{5b'}/c_δ` (sum instead of max); `c_δ` is the constant of
  `exists_measure_rhoBall_ge` at `δ'/2`, `δ' = min δ 1`.
- `countRho_le`: no finite subsets. The averaging lemma with `F = g = 1` and `T = D^{2r}(z)` gives
  `#(Λ ∩ D̄^r(z)) · c_δ ≤ μ(D^{2r}(z))` directly, with `∑'_{a∈S} 1 = #S` (`ENNReal.tsum_set_one`);
  `C = B 2^s / c_δ`.
- `encard_setOf_mem_rhoBall_le`: through (C′) (`one_add_qdist_rpow_le` at `(z, a)`) instead of the first
  inequality of `massRadius_comparison`: `z ∈ D^r(a)` ⟹ `qdist μ a z < max r 0` ⟹
  `qdist μ z a ≤ R' := max 1 ((A(1 + max r 0))^{1/δ})`; then `countRho_le` at `R'`, `N = ⌈C R'^s⌉₊`.

No new mistakes or gaps of the paper were found beyond those already listed in §1 (the counting bound
being a special case `F ≡ 1` of the averaging step of Lemma 6 is a simplification of the formal proof
only).
