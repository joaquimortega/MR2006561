# M02 — Global doubling measures (paper §2.1, pp. 868–869)

**Lean file:** `MarcoMassanedaOrtega/Doubling/Basic.lean` (imports `Basic.lean` and `Bridge.lean`, hence the
vendored `OrtegaCerdaMultipliers`).

**Paper:** p. 868 (Definition 5, Lemma 1, Remark 1 (4), (5)), p. 869 ((6), Lemma 2, Corollary 3).

**Statements covered:** facts for an arbitrary measure (§2.9 and §6):
`massRadius_nonneg`, `massRadius_le_add_dist`, `continuous_massRadius_any`, `massRadius_antitone_measure`,
`isDoublingWith_smul`, `IsDoublingWeight.const_mul`;
`IsDoublingWeight.isDoublingMeasure`, `IsDoublingWeight.exists_isDoublingMeasure`;
in namespace `IsDoublingMeasure`: `mono`, `one_le_const`, `measure_ball_pos`, `measure_closedBall_lt_top`,
`isLocallyFiniteMeasure`, `sigmaFinite`, `measure_ball_two_pow_le`, `reverse_doubling`, `reverse_doubling_pow`,
`measure_sphere`, `measure_re_eq`, `measure_im_eq`, `measure_singleton`, `measure_closedBall_eq`,
`continuous_measure_ball`, `continuousOn_measure_ball`, `strictMonoOn_measure_ball`, `tendsto_measure_ball_atTop`,
`massRadius_pos`, `measure_ball_massRadius`, `measure_closedBall_massRadius`, `measure_rhoBall_one`,
`measure_ball_lt_one_iff`, `one_le_measure_ball_iff`, `lipschitzWith_massRadius`, `continuous_massRadius`, `smul`;
top level: `measure_ball_le_rpow`, `rpow_le_measure_ball`, `lemma1`, `measure_rhoBall_bounds`, `lemma2`,
`corollary3`, `massRadius_comparison`, `qdist_triangle`, `remark1_five`, `massRadius_smul_comparison`.

**Depends on:**
- **M00** (`Defs.lean`, `Basic.lean`, `Bridge.lean`): uses `IsDoublingWith`, `IsDoubling`, `IsDoublingWeight`,
  `IsSubharmonicWeight` (fields, §4.0.6, §4.1.1), `massRadius`, `IsDoublingMeasure` (fields `doublingWith`, `ne_zero`,
  `measure_ball_lt_top`), `rhoBall`, `qdist`; `isDoubling_iff_oc` (`Iff.rfl`, §6), `massRadius_eq_oc` (`rfl`, §6),
  `isSubharmonicWeight_iff_oc` (§4.1.1).
- **OC** (vendored, `OrtegaCerdaMultipliers/Doubling/{Abstract,Plane,Export}.lean`, all proved; M01 §10):
  - `OC.IsDoubling.isLocallyDoubling : OC.IsDoubling μ → OC.IsLocallyDoubling μ` (§2.4);
    `OC.isLocallyDoubling_iff (μ) : IsLocallyDoubling μ ↔ IsLocDoublingM μ` (`Iff.rfl`, so `hloc` is accepted where an
    `IsLocDoublingM μ` is expected); `OC.massRadius_eq (μ) : massRadius μ = massRadiusM μ` (`rfl`, §6);
  - `OC.measure_sphere_plane (hd : IsLocallyDoubling μ) (hfin : ∀ z r, μ (ball z r) < ∞) (z) (r) : μ (sphere z r) = 0`
    (§4.1.9);
  - `OC.measure_eq_zero_of_isPorous_plane (hd) (hfin) {E} (hE : IsPorous E) : μ E = 0` and
    `OC.isPorous_line (p v : ℂ) : IsPorous {z : ℂ | ∃ t : ℝ, z = p + t * v}` (§4.1.9);
  - `OC.continuous_measure_ball_plane (hd) (hfin) (z) : Continuous fun r : ℝ ↦ μ (ball z r)` (§4.1.10);
  - `OC.IsLocDoublingM.massRadiusM_pos (hd) (hfin) {x} (hne : ∃ r, 0 < r ∧ 1 ≤ μ (ball x r)) : 0 < massRadiusM μ x`
    (§4.2.1);
  - `OC.IsLocDoublingM.measure_ball_massRadiusM (hd) (hfin) {x} (hne) : μ (ball x (massRadiusM μ x)) = 1` (§4.2.2);
  - `OC.measure_ball_lt_one_of_lt_massRadiusM {μ} {x} {r} (hr : r < massRadiusM μ x) : μ (ball x r) < 1` (no
    hypotheses, §4.2.3);
  - `OC.lipschitzWith_massRadiusM (hne : ∀ x, ∃ r, 0 < r ∧ 1 ≤ μ (ball x r)) : LipschitzWith 1 (massRadiusM μ)` (§4.2.4);
  - `OC.IsSubharmonicWeight.measure_ball_lt_top (h : IsSubharmonicWeight univ φ μ) (z r) : μ (ball z r) < ∞` (§4.1.1,
    alternative);
  - `OC.rpow_logb_comm (ha : 0 < a) (hq : 0 < q) : a ^ Real.logb 2 q = q ^ Real.logb 2 a` (§4.3.1, §4.3.2).

  **Do not use** the `Export.lean` lemmas with the hypothesis `hm : ∃ R > 0, ∀ z, 1 ≤ μ (ball z R)`
  (`OC.massRadius_pos`, `OC.measure_ball_massRadius`, `OC.lipschitzWith_massRadius`, `OC.lemma3_plane`, …): `hm` says
  that `ρ` is bounded, which fails for general doubling measures (e.g. `|z|^{-1} dm`, where `ρ(z) ≃ |z|^{1/2}`).
  Use the abstract `…M` versions with the pointwise hypothesis `hne`, which we get from `tendsto_measure_ball_atTop`.
- **Mathlib** (names checked with `grep` in `.lake/packages/mathlib/Mathlib`): `Metric.ball_disjoint_ball`,
  `Metric.ball_union_sphere`, `Metric.sphere_zero`, `Metric.iUnion_ball_nat`, `Metric.closedBall_subset_ball`,
  `measure_union`, `measure_mono`, `measure_mono_null`, `measure_union_le`, `measure_iUnion_null_iff`,
  `MeasureTheory.Measure.measure_univ_eq_zero`, `MeasureTheory.Measure.smul_apply`,
  `MeasureTheory.sigmaFinite_of_locallyFinite`, `ENNReal.lt_add_right`, `ENNReal.mul_inv_cancel`,
  `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.toReal_mono`, `ENNReal.continuousOn_toReal`,
  `ENNReal.tendsto_nhds_top`, `Real.rpow_logb`, `Real.rpow_natCast`, `Real.rpow_le_rpow_of_exponent_le`,
  `Real.rpow_le_rpow`, `Real.self_le_rpow_of_le_one`, `Real.sInf_nonneg`, `Nat.ceil_lt_add_one`, `Nat.le_ceil`,
  `Nat.floor_le`, `Nat.lt_floor_add_one`, `one_add_mul_le_pow`, `LipschitzWith.of_le_add`, `LipschitzWith.continuous`,
  `Complex.re_add_im`, `mul_le_mul_left` (in this Mathlib: `b ≤ c → b * a ≤ c * a`),
  `ENNReal.mul_le_mul_iff_left (h0 : c ≠ 0) (htop : c ≠ ⊤) : a * c ≤ b * c ↔ a ≤ b`; for §4.0: `csInf_le`, `le_csInf`,
  `csInf_le_csInf`, `Real.sInf_empty`, `MeasureTheory.Measure.le_iff'`, `MeasureTheory.integral_smul_measure`
  (`∫ f ∂(c • μ) = c.toReal • ∫ f ∂μ`), `MeasureTheory.integral_const_mul`, `ENNReal.toReal_ofReal`, `ENNReal.ofReal_pos`,
  `ENNReal.mul_lt_top`, `Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_one`.

**Used by:** every later module, M03–M21 (M01 only describes how its `OC` lemmas are fed with M02's facts). The
quantitative core (`massRadius_comparison`, `corollary3`, `measure_rhoBall_bounds`, `lipschitzWith_massRadius`,
`massRadius_pos`) is used almost everywhere; the null lines/circles and the continuity and strict monotonicity of
`r ↦ μ(D(z,r))` mainly by M04, M05, M12, M15, M17; `remark1_five` by M10, M13; `massRadius_smul_comparison` by the modules
that rescale weights (M05, M06, M08, M09, M11, M14, M16, M17, M19); M21 uses `massRadius_comparison`.
`qdist_triangle` (the substitute for the triangle inequality of `d_φ`, TeX l. 1296–1299 and 1638) is not cited by any
other module doc. The facts for arbitrary measures (§4.0) are declared only here and used by M06–M11, M14, M16–M20.

---

## 1. The paper

Throughout §2.1 "μ is a positive doubling measure non-identically zero" (p. 868).

- **Definition 5** (p. 868). `μ(D(z,2r)) ≤ C μ(D(z,r))` for all `z ∈ ℂ`, `r > 0`; `C_μ` is the infimum of such `C`.
- **Lemma 1** (p. 868, [Chr91, Lemma 2.1]). "Let μ be a doubling measure in ℂ. There exists γ > 0 such that for any
  disks D, D′ of respective radius r(D) > r(D′) with D ∩ D′ ≠ ∅:
  `(μ(D)/μ(D′))^γ ≲ r(D)/r(D′) ≲ (μ(D)/μ(D′))^{1/γ}`."
- **Remark 1** (p. 868). "This implies that for all z ∈ ℂ and r > 1, `r^γ ≲ μ(D^r(z)) ≲ r^{1/γ}`. (4)
  … Therefore, there exist η, C₀ > 0 and β ∈ (0,1) such that `C₀⁻¹|z|^{-η} ≤ ρ(z) ≤ C₀|z|^β`, `|z| > 1`. (5)"
- **(6)** (p. 869). "`|ρ(z) − ρ(ζ)| ≤ |z − ζ|`, z, ζ ∈ ℂ. To see this there is no loss of generality in assuming that
  z, ζ ∈ ℝ, ζ < z and ρ(ζ) < ρ(z). Then ζ − ρ(ζ) < z − ρ(z), since otherwise D(ζ) ⊂ D(z), contradicting the fact that
  μ(D(z)) = μ(D(ζ)) = 1."
- **Lemma 2** (p. 869, [Chr91, p. 205]). "If ζ ∉ D(z) then `ρ(z)/ρ(ζ) ≲ (|z−ζ|/ρ(ζ))^{1−δ}` for some δ ∈ (0,1)
  depending only on the doubling constant C_μ." (Only cited; no proof in the paper.)
- **Corollary 3** (p. 869). "As a consequence of Lemma 1 and (5) we have: For every r > 1 there exists γ > 0 such
  that if ζ ∈ D^r(z) then `1/r^γ ≲ ρ(z)/ρ(ζ) ≲ r^γ`."

### Issues found

- **[NOTEBOOK] (S) Lemma 1, hypotheses.** The strict inequality `r(D) > r(D′)` is not needed (`r(D) ≥ r(D′)` works), and
  the proof gives `γ ≤ 1`, which is used implicitly in (4) (`r^γ ≤ r^{1/γ}` for `r ≥ 1`). The constants depend only
  on `C_μ`, and the statement holds at **all** scales (the doubling hypothesis is global). The "in particular, the support
  of μ has positive Hausdorff dimension" is not formalized (not used).
- **[NOTEBOOK] (S) Remark 1, (4) for small r.** For `0 < r ≤ 1` the same argument gives `r^{1/γ} ≲ μ(D^r(z)) ≲ r^γ`;
  we state both ranges (`measure_rhoBall_bounds`). Lemma 5(b) in the paper uses `μ(D^{1/t}(z)) ≲ t^{-k}` only for `t < 1`.
- **[NOTEBOOK] (S/G) (6).** The reduction "no loss of generality in assuming z, ζ ∈ ℝ" needs a rigid motion of the
  plane *and of the measure* (legitimate, since the claim is about an arbitrary doubling μ, but unexplained); the
  contradiction "D(ζ) ⊂ D(z) contradicts μ(D(z)) = μ(D(ζ)) = 1" needs that `D(z) \ D(ζ)` contains a disc of positive
  mass, i.e. strict monotonicity of `r ↦ μ(D(z,r))`. A direct argument needs neither the reduction nor doubling:
  `D(z,r) ⊆ D(ζ, r + |z−ζ|)`, so `μ(D(z,r)) ≥ 1 ⇒ ρ(ζ) ≤ r + |z−ζ|`; taking the infimum over `r`,
  `ρ(ζ) ≤ ρ(z) + |z−ζ|`, and symmetrically (§4.3.12).
- **[NOTEBOOK] (S) Lemma 2.** The paper only cites Christ. A complete proof (§4.4.2) gives the more natural form
  `ρ(z) ≤ A |z−ζ|^{1−δ} ρ(ζ)^δ` whenever `|z−ζ| ≥ ρ(ζ)` (hypothesis on `ρ(ζ)`, not `ρ(z)`); the printed form follows,
  and the general form `ρ(z)/ρ(ζ) ≤ A(1 + |z−ζ|/ρ(ζ))^{1−δ}` holds for **all** z, ζ. The printed orientation (hypothesis
  `ζ ∉ D(z)`, denominators `ρ(ζ)`) is correct as printed (this settles the item "orientation of Lemma 2" left open in
  `fixed/SOURCE_DIFFERENCES.md` §3c). Its proof only uses Lemma 1 (both inequalities); `δ = δ₀/s` where `s` is the
  doubling exponent and `δ₀` the reverse-doubling exponent.
- **[NOTEBOOK] (T) Corollary 3, reference.** "As a consequence of Lemma 1 and (5)" should be "(4)": Corollary 3 is a
  local, scale-invariant statement, and (5) has constants depending on `ρ(0)`. *Confirmed independently by the
  page-by-page check, `fixed/SOURCE_DIFFERENCES.md` B22.*
- **[NOTEBOOK] (S) Corollary 3, quantifiers.** "For every r > 1 there exists γ > 0" — with γ allowed to depend on r the
  statement is just `ρ(z) ≃_r ρ(ζ)`. In fact γ can be taken **independent of r** (and the implicit constants depend
  only on `C_μ`): `γ = max(η, 1 − δ)` with `δ, η` from Lemma 2 / (5) in scale-invariant form (`massRadius_comparison`).
  This uniform form is what later uses need (e.g. Lemma 9, Theorem 14).

## 2. Design decisions

1. **The structure `IsDoublingMeasure μ Cd`** (M00 §3.1) packages "doubling with constant `Cd`, nonzero, finite on
   balls". Finiteness on balls is *not* a consequence of the other two: `∞ · vol` is doubling. For a doubling weight
   `(φ, μ)` it comes from `IsSubharmonicWeight.finite_of_compact` (`IsDoublingWeight.isDoublingMeasure`).
2. **Uniform constants** (README §2.6): every quantitative statement has the shape `∀ Cd, ∃ consts, ∀ μ,
   IsDoublingMeasure μ Cd → …`. Constants are explicit functions of `Cd` only (and of `r`, `c`, … when these are
   parameters). Inside a proof we use `D := max (Cd : ℝ) 2 ≥ 2` as a doubling constant (`mono`), so that
   `s := Real.logb 2 D ≥ 1`, and `η₀ := (max (Cd:ℝ) 1)^{-3} ∈ (0,1]`; for an actual doubling measure `Cd ≥ 1`
   (`one_le_const`) so `η₀ = Cd⁻³`.
3. **Measures of balls are `ℝ≥0∞`**; the inequalities are multiplicative (`≤ ENNReal.ofReal A * μ …`). Lemma 1 is the
   only statement with a ratio; it uses `toReal` of measures that are positive and finite (by `measure_ball_pos` and
   `measure_ball_lt_top`).
4. **Qualitative facts via OC.** Global doubling implies local doubling (`OC.IsDoubling.isLocallyDoubling`), so the
   proved OC theory of null porous sets, continuity of `r ↦ μ(D(z,r))` and of the mass radius applies verbatim. The
   bridging is definitional: `IsDoublingWith μ Cd` is the body of `OC.IsDoubling μ`, and `massRadius = OC.massRadiusM`
   is `rfl`. Throughout §4 we write
   - `hloc : OC.IsLocallyDoubling μ := OC.IsDoubling.isLocallyDoubling ⟨Cd, h.doublingWith⟩`,
   - `hfin : ∀ z r, μ (ball z r) < ∞ := h.measure_ball_lt_top`,
   - `hne z : ∃ r, 0 < r ∧ 1 ≤ μ (ball z r)` (from `tendsto_measure_ball_atTop`, §4.1.11).
5. **The quantitative facts are proved directly and globally**, with the OC arguments simplified: since doubling holds
   at every scale there is no "scale-up" lemma and every constant is scale invariant.
6. **Change to a pre-agreed statement (flagged).** `measure_ball_lt_one_iff` had a hypothesis `(hr : 0 < r)` which no
   proof needs (for `r ≤ 0` the ball is empty and `ρ > 0`, so both sides hold); it would be an unused variable after
   implementation (the linter fires on unused *top-level* binders even when the proof is a tactic block; we checked
   this on a test file). It was removed; no caller passes `hr`. Other changes: item 8.
7. **Additions** (not pre-agreed, for downstream convenience): `mono`, `sigmaFinite`, `measure_ball_two_pow_le`,
   `reverse_doubling`, `reverse_doubling_pow`, `measure_closedBall_eq`, `continuous_measure_ball`,
   `measure_rhoBall_one`, `one_le_measure_ball_iff`; after review rv1: `qdist_triangle` (finding 4) and the six
   facts for arbitrary measures (finding 6, item 9).
8. **Changes after review rv1 (finding 5).** `measure_ball_le_rpow`, `rpow_le_measure_ball`, `lemma1`,
   `massRadius_comparison` and `corollary3` export `1 ≤ A` instead of `0 < A` (strictly stronger; the constants of §3
   are `≥ 1`, and every downstream use of `A_c` needs `A_c ≥ 1`). Callers that need `0 < A` get it by
   `zero_lt_one.trans_le hA`.
9. **Facts for an arbitrary measure** (§4.0). `massRadius_nonneg`, `massRadius_le_add_dist`, `continuous_massRadius_any`,
   `massRadius_antitone_measure`, `isDoublingWith_smul`, `IsDoublingWeight.const_mul` hold without doubling (or for
   every scaling factor). They live in namespace `MMO` (not `IsDoublingMeasure`, since they have no doubling
   hypothesis) and are the only declarations of these facts; M07, M08, M09, M11, M14, … use them directly.

## 3. Constants (all depend only on `Cd`)

| name | value | where |
|---|---|---|
| `D` | `max Cd 2` | doubling constant used in proofs, `D ≥ 2` |
| `s` | `logb 2 D ≥ 1` | doubling exponent (`measure_ball_le_rpow`) |
| `A_up` | `D²` | `measure_ball_le_rpow` |
| `η₀` | `(max Cd 1)⁻³ ∈ (0,1]` | reverse doubling |
| `δ₀` | `logb 2 (1 + η₀) ∈ (0,1]` | reverse-doubling exponent |
| `A_low` | `2D` | `rpow_le_measure_ball` |
| `γ` | `min (1/s) δ₀ ≤ 1` | `lemma1`, `measure_rhoBall_bounds` |
| `A₁` | `max (1, 2 A_up^{1/s}, (A_low D²)^{1/γ})` | `lemma1` |
| `A₄` | `A₁^{1/γ}` | `measure_rhoBall_bounds` |
| `δ₂` | `min (δ₀/s) (1/2)` | `lemma2` |
| `A₂` | `2 (A_low A_up)^{1/s}` | Lemma 2 core (L2*) |
| `η` | `(1−δ₂)/δ₂ ≥ 1` | `massRadius_comparison` |
| `A_c` | `max (2, A₂, A₂^{1/δ₂}) ≥ 2` | `massRadius_comparison`, `qdist_triangle` |
| `A₃`, `γ₃` | `A_c 2^{γ₃}`, `γ₃ = max(η, 1−δ₂) = η` | `corollary3` |

## 4. Detailed proofs

Notation: `B(x,r) = ball x r`, `ρ = massRadius μ`, `d = dist z ζ = |z − ζ|`, `t = qdist μ z ζ = d/ρ(z)`,
`S_x := {r : ℝ | 0 < r ∧ 1 ≤ μ(B(x,r))}` (so `ρ(x) = sInf S_x`). `h : IsDoublingMeasure μ Cd` is fixed in §4.1–4.3.

### 4.0 Facts for an arbitrary measure 

No doubling, finiteness or nonvanishing of `μ` is assumed in this subsection. Every `S_x` is bounded below by `0`
(`BddBelow S_x := ⟨0, fun r hr ↦ hr.1.le⟩`), and `S_x` may be empty, in which case `ρ(x) = sInf ∅ = 0`
(`Real.sInf_empty`).

**4.0.1 `massRadius_nonneg`.** `Real.sInf_nonneg` with `fun r hr ↦ hr.1.le` (this covers `S_z = ∅`).

**4.0.2 `massRadius_le_add_dist`** (`ρ(z) ≤ ρ(w) + d`, `d := dist z w`). Key inclusion: `B(w,r) ⊆ B(z, r + d)` for
every `r` (`|ζ − z| ≤ |ζ − w| + |w − z| < r + d`), and symmetrically `B(z,r) ⊆ B(w, r + d)`.
- If `S_w ≠ ∅`: for `r ∈ S_w`, `r + d > 0` and `μ(B(z, r+d)) ≥ μ(B(w,r)) ≥ 1` (`measure_mono`), so `r + d ∈ S_z` and
  `ρ(z) ≤ r + d` (`csInf_le`). Thus `ρ(z) − d` is a lower bound of `S_w`, and `ρ(z) − d ≤ sInf S_w = ρ(w)`
  (`le_csInf`, `S_w` nonempty).
- If `S_w = ∅`: then `S_z = ∅` as well (if `r ∈ S_z` then `r + d ∈ S_w` by the symmetric inclusion), so
  `ρ(z) = 0 ≤ 0 + d = ρ(w) + d`.

So the statement holds for **every** measure, including those for which all discs have mass `< 1` (`ρ ≡ 0`) or some
discs have infinite mass.

**4.0.3 `continuous_massRadius_any`.** `LipschitzWith.of_le_add (massRadius_le_add_dist μ) : LipschitzWith 1 (massRadius μ)`,
then `LipschitzWith.continuous`. (The same term has the type of `IsDoublingMeasure.lipschitzWith_massRadius`, but it
must not be used as the proof of that statement: its hypothesis `h` would be unused, §4.2.4.)

**4.0.4 `massRadius_antitone_measure`** (`μ ≤ ν`, `hz : S_{μ,z} ≠ ∅` ⇒ `ρ_ν(z) ≤ ρ_μ(z)`). `μ ≤ ν` gives
`μ(B(z,r)) ≤ ν(B(z,r))` (`Measure.le_iff'`), so `S_{μ,z} ⊆ S_{ν,z}`; conclude with
`csInf_le_csInf (BddBelow S_{ν,z}) hz (S_{μ,z} ⊆ S_{ν,z})`. The hypothesis `hz` is necessary: for `μ = 0 ≤ ν = vol`,
`ρ_0(z) = sInf ∅ = 0 < π^{−1/2} = ρ_vol(z)`.

**4.0.5 `isDoublingWith_smul`** (every `c : ℝ≥0∞`). `(c • μ)(s) = c * μ(s)` (`Measure.smul_apply`, `smul_eq_mul`). For
`r > 0`: `c μ(B(z,2r)) ≤ c (Cd μ(B(z,r))) = Cd (c μ(B(z,r)))` (`gcongr` with the doubling inequality of `μ`;
`mul_left_comm`). Multiplication in `ℝ≥0∞` is monotone with no finiteness condition, so `c = ∞` is allowed (if
`μ(B(z,r)) = 0` then `μ(B(z,2r)) = 0` and both sides are `0`).

**4.0.6 `IsDoublingWeight.const_mul`** (`c > 0`). Put `c' := ENNReal.ofReal c`: `c' ≠ 0` (`ENNReal.ofReal_pos.2 hc`),
`c' ≠ ∞`, `c'.toReal = c` (`ENNReal.toReal_ofReal hc.le`). The field `weight : IsSubharmonicWeight univ (c φ) (c' • μ)`
is built from the four fields of `hφ.weight`:
- `continuousOn`: `continuousOn_const.mul hφ.weight.continuousOn`;
- `finite_of_compact K hK hKc`: `(c' • μ) K = c' * μ K < ∞` (`ENNReal.mul_lt_top`, `hφ.weight.finite_of_compact`);
- `carried`: `(c' • μ) univᶜ = c' * 0 = 0`;
- `laplacian_eq χ …`: `∫ (c φ) Δχ = c ∫ φ Δχ` (`mul_assoc`, `integral_const_mul`; no integrability needed)
  `= c ∫ χ dμ` (`hφ.weight.laplacian_eq`) `= c'.toReal • ∫ χ dμ = ∫ χ d(c' • μ)` (`integral_smul_measure`);
and the remaining fields of `IsDoublingWeight`:
- `doubling`: `obtain ⟨Cd, hd⟩ := hφ.doubling`, then `⟨Cd, isDoublingWith_smul hd c'⟩`;
- `ne_zero`: if `c' • μ = 0` then `c' * μ univ = 0`, so `μ univ = 0` (`mul_eq_zero`, `c' ≠ 0`) and `μ = 0`
  (`Measure.measure_univ_eq_zero`), contradicting `hφ.ne_zero`.
`hc` is necessary: for `c ≤ 0`, `ofReal c • μ = 0` and `ne_zero` fails.

### 4.1 Elementary facts

**4.1.1 `IsDoublingWeight.isDoublingMeasure`.** `doublingWith := hd`, `ne_zero := hφ.ne_zero`,
`measure_ball_lt_top z r := (measure_mono ball_subset_closedBall).trans_lt
(hφ.weight.finite_of_compact _ (subset_univ _) (isCompact_closedBall z r))` (or `OC.IsSubharmonicWeight.measure_ball_lt_top`
through `isSubharmonicWeight_iff_oc`). **`exists_isDoublingMeasure`:** `obtain ⟨Cd, hd⟩ := hφ.doubling`.

**4.1.2 `mono`.** `μ(B(z,2r)) ≤ Cd μ(B(z,r)) ≤ Cd' μ(B(z,r))` (`ENNReal.coe_le_coe.2 hC`, then `mul_le_mul_left`,
which in this Mathlib is `b ≤ c → b * a ≤ c * a`; or `gcongr`).

**4.1.3 `measure_ball_two_pow_le`.** Induction on `k`. `k = 0`: `2^0 r = r`, `Cd^0 = 1`. Step: if `r ≤ 0` then
`2^{k+1} r ≤ 0` and `B(z, 2^{k+1} r) = ∅` (`ball_eq_empty`), so the left side is `0`. If `r > 0`, apply the doubling
inequality at radius `2^k r > 0`: `μ(B(z, 2·2^k r)) ≤ Cd μ(B(z,2^k r)) ≤ Cd · Cd^k μ(B(z,r))` (`pow_succ`, `mul_assoc`).

**4.1.4 `measure_ball_pos`.** `ℂ = ⋃ₙ B(0,n)` (`Metric.iUnion_ball_nat`); if all `μ(B(0,n)) = 0` then
`μ univ = 0` (`measure_iUnion_null_iff`) and `μ = 0` (`Measure.measure_univ_eq_zero`), contradicting `h.ne_zero`. Fix
`n` with `μ(B(0,n)) ≠ 0`. Given `z`, `r > 0`, choose `k` with `n + ‖z‖ ≤ 2^k r` (`pow_unbounded_of_one_lt`). Then
`B(0,n) ⊆ B(z, 2^k r)` (if `|w| < n`, `|w − z| ≤ |w| + |z| < n + |z|`), so
`0 < μ(B(0,n)) ≤ μ(B(z,2^k r)) ≤ Cd^k μ(B(z,r))` (4.1.3), and `μ(B(z,r)) ≠ 0`.

**4.1.5 `one_le_const`.** Let `a := μ(B(0,1))`; `0 < a < ∞` (4.1.4, `measure_ball_lt_top`). `a ≤ μ(B(0,2)) ≤ Cd a`,
so `1 · a ≤ Cd · a` and `1 ≤ Cd` (`(ENNReal.mul_le_mul_iff_left ha0 hatop).1`, where
`ENNReal.mul_le_mul_iff_left (h0 : c ≠ 0) (htop : c ≠ ⊤) : a * c ≤ b * c ↔ a ≤ b`; `ENNReal.one_le_coe_iff`).

**4.1.6 `measure_closedBall_lt_top`, `isLocallyFiniteMeasure`, `sigmaFinite`.** `closedBall z r ⊆ ball z (r+1)`
(`closedBall_subset_ball (lt_add_one r)`). Local finiteness: the neighbourhood `ball z 1` has finite mass.
σ-finiteness: `sigmaFinite_of_locallyFinite` (ℂ is second countable).

**4.1.7 `reverse_doubling`.** If `t ≤ 0`, `B(z,t) = ∅` and the left side is `0`. Let `t > 0`, `y := z + (3t/2 : ℝ)`, so
`dist z y = 3t/2`.
1. `Disjoint (B(z,t)) (B(y,t/2))` by `ball_disjoint_ball` (`t + t/2 ≤ 3t/2`).
2. `B(z,t) ∪ B(y,t/2) ⊆ B(z,2t)`: for `w ∈ B(y,t/2)`, `|w − z| ≤ |w − y| + 3t/2 < 2t`.
3. Hence `μ(B(z,t)) + μ(B(y,t/2)) = μ(B(z,t) ∪ B(y,t/2)) ≤ μ(B(z,2t))` (`measure_union`, `measurableSet_ball`).
4. `B(z,t) ⊆ B(y,4t)` (`|w − y| < t + 3t/2`), and `4t = 2³ (t/2)`, so by 4.1.3 `μ(B(z,t)) ≤ Cd³ μ(B(y,t/2))`.
5. `Cd³ ≠ 0` (`one_le_const`) and `≠ ∞`, so `(Cd³)⁻¹ μ(B(z,t)) ≤ (Cd³)⁻¹ Cd³ μ(B(y,t/2)) = μ(B(y,t/2))`
   (`ENNReal.mul_inv_cancel`).
6. `(1 + (Cd³)⁻¹) μ(B(z,t)) = μ(B(z,t)) + (Cd³)⁻¹ μ(B(z,t)) ≤ μ(B(z,t)) + μ(B(y,t/2)) ≤ μ(B(z,2t))`.

No finiteness of `μ` is used. The point `y` at distance exactly `3t/2` is where the geometry of ℂ enters.

**4.1.8 `reverse_doubling_pow`.** Induction on `k`, applying 4.1.7 at radius `2^k t`:
`(1+η)^{k+1} μ(B(z,t)) ≤ (1+η) μ(B(z,2^k t)) ≤ μ(B(z,2^{k+1}t))`.

**4.1.9 Null sets** (`measure_sphere`, `measure_re_eq`, `measure_im_eq`, `measure_singleton`,
`measure_closedBall_eq`). With `hloc`, `hfin` of §2.4:
- `measure_sphere z r := OC.measure_sphere_plane hloc hfin z r`.
- `measure_re_eq x`: `{w | w.re = x} ⊆ {w | ∃ t : ℝ, w = (x : ℂ) + t * I}` (`w = w.re + w.im · I`,
  `Complex.re_add_im`); conclude with `measure_mono_null` and
  `OC.measure_eq_zero_of_isPorous_plane hloc hfin (OC.isPorous_line x I)`.
- `measure_im_eq y`: `{w | w.im = y} ⊆ {w | ∃ t : ℝ, w = (y * I) + t * 1}` (`w = y I + w.re`), same conclusion.
- `measure_singleton z`: `{z} = sphere z 0` (`Metric.sphere_zero`).
- `measure_closedBall_eq z r`: `closedBall z r = ball z r ∪ sphere z r` (`Metric.ball_union_sphere`), so
  `μ(closedBall) ≤ μ(ball) + μ(sphere) = μ(ball)` (`measure_union_le`) and `μ(ball) ≤ μ(closedBall)` (`measure_mono`).

*Why porosity.* (Summary of OC's proof, `M03_Doubling.md` §3.9 of MR1949832.) A set `E` is porous if every `y ∈ E`
has, at every small scale `s`, a point `y'` with `|y − y'| ≤ s` and `B(y', κs) ∩ E = ∅`. Covering a bounded porous `E`
at scale `s` by a maximal `4s`-separated family and using doubling, `μ(E) ≤ C^k μ(Sh(s))` where
`Sh(s) = {κs/2 ≤ dist(·,E) < 2s}`; the shells at scales `s₀(κ/4)ⁿ` are disjoint inside a ball of finite mass, so
`μ(E) = 0`. Lines and circles are porous with `κ = 1`. (The naive covering argument fails: it gives `n^{1−γ}`.)

**4.1.10 Continuity and strict monotonicity.**
- `continuous_measure_ball z := OC.continuous_measure_ball_plane hloc hfin z`. (OC's proof: the left limit at `r` is
  `μ(B(z,r))` by continuity from below, the right limit is `μ(closedBall z r)` by continuity from above (finite by
  `hfin`), equal by `measure_closedBall_eq`.)
- `continuousOn_measure_ball z`: compose with `ENNReal.toReal`, continuous on `{a | a ≠ ∞}`
  (`ENNReal.continuousOn_toReal`), which contains the range by `hfin`.
- `strictMonoOn_measure_ball z`: let `0 < r < r'`, `y := z + ((r+r')/2 : ℝ)`, `ε := (r'−r)/2 > 0`. Then
  `B(y,ε) ⊆ B(z,r')` (`|w − z| < (r+r')/2 + ε = r'`) and `Disjoint (B(z,r)) (B(y,ε))` (`r + ε = dist z y`). So
  `μ(B(z,r')) ≥ μ(B(z,r)) + μ(B(y,ε)) > μ(B(z,r))` by `ENNReal.lt_add_right` (`μ(B(z,r)) ≠ ∞`, `μ(B(y,ε)) ≠ 0`
  by 4.1.4).

**4.1.11 `tendsto_measure_ball_atTop`.** `r ↦ μ(B(z,r))` is monotone. Let `a := μ(B(z,1))`, `0 < a < ∞`, and
`η := (Cd³)⁻¹ > 0` as a real number. By 4.1.8 and Bernoulli (`one_add_mul_le_pow`),
`μ(B(z,2^k)) ≥ (1+η)^k a ≥ (1 + kη) a`. Given `M : ℝ≥0`, choose `k > M/(η a.toReal)`; then for `r ≥ 2^k`,
`μ(B(z,r)) ≥ μ(B(z,2^k)) > M`. Conclude with `ENNReal.tendsto_nhds_top`.

*Consequence used below (`hne`):* for every `z` there is `r > 0` with `1 ≤ μ(B(z,r))` (eventually `1 < μ(B(z,r))`
along `atTop`, intersected with `eventually_gt_atTop 0`).

### 4.2 The mass radius

**4.2.1 `massRadius_pos z`** `:= OC.IsLocDoublingM.massRadiusM_pos hloc hfin (hne z)`. (OC's proof: `μ(B(z,1/(n+1))) →
μ{z} = 0` by continuity from above, so some `r₀ > 0` has `μ(B(z,r₀)) < 1`; every admissible radius exceeds `r₀`,
so `ρ(z) ≥ r₀` by `le_csInf`, the set being nonempty by `hne`.)

**4.2.2 `measure_ball_massRadius z`** `:= OC.IsLocDoublingM.measure_ball_massRadiusM hloc hfin (hne z)`. (OC: `≤ 1` by
continuity from below along radii `< ρ(z)`, `μ(closedBall z ρ) ≥ 1` by continuity from above, and
`closedBall = ball` up to the null sphere.) **`measure_closedBall_massRadius`:** `measure_closedBall_eq` and 4.2.2.
**`measure_rhoBall_one`:** `rhoBall μ z 1 = ball z (1 * ρ z)`, `one_mul`, 4.2.2.

**4.2.3 `measure_ball_lt_one_iff z`** (all `r`). (⇐) `OC.measure_ball_lt_one_of_lt_massRadiusM`. (⇒) If
`ρ(z) ≤ r`, then `B(z,ρ(z)) ⊆ B(z,r)`, so `1 = μ(B(z,ρ(z))) ≤ μ(B(z,r))` (4.2.2), contradicting `< 1`.
**`one_le_measure_ball_iff`:** the negation of both sides (`not_lt`).

**4.2.4 `lipschitzWith_massRadius`** `:= OC.lipschitzWith_massRadiusM hne` (`massRadius μ = OC.massRadiusM μ` is
`rfl`), with `hne : ∀ z, ∃ r, 0 < r ∧ 1 ≤ μ (B(z,r))` obtained from `h.tendsto_measure_ball_atTop` (§4.1.11). The fact
itself needs no doubling (`LipschitzWith.of_le_add (massRadius_le_add_dist μ)`, §4.0.3), but the statement has the
explicit hypothesis `h` (consumers use the dot notation `h.lipschitzWith_massRadius`), so the proof must go through `h`,
otherwise `h` is an unused variable. **`continuous_massRadius`:** `h.lipschitzWith_massRadius.continuous` (not
`continuous_massRadius_any μ`, for the same reason).

**4.2.5 `smul`.** `(c • μ) s = c * μ s` (`Measure.smul_apply`, `smul_eq_mul`).
Doubling: `c μ(B(z,2r)) ≤ c (Cd μ(B(z,r))) = Cd (c μ(B(z,r)))` (`mul_left_comm`). Nonzero: if `c • μ = 0` then
`c • μ univ = c * μ univ = 0`, so `μ univ = 0` (`hc`) and `μ = 0`. Finite: `ENNReal.mul_lt_top` with `hc'`.

### 4.3 Lemma 1 at all scales

**4.3.1 `measure_ball_le_rpow`** (constants `A_up = D²`, `s = logb 2 D`). Let `0 < r ≤ R`, `dist z z' ≤ R`.
1. `B(z',R) ⊆ B(z,2R)` (`|w − z| ≤ |w − z'| + |z' − z| < 2R`).
2. Let `x := 2R/r ≥ 2` and `k := ⌈logb 2 x⌉₊`. Then `2R ≤ 2^k r` (`Nat.le_ceil`, `Real.rpow_logb`) and
   `k < logb 2 x + 1 = logb 2 (R/r) + 2` (`Nat.ceil_lt_add_one`, `logb 2 x ≥ 1 ≥ 0`).
3. By 4.1.3 (with `Cd ≤ D`): `μ(B(z',R)) ≤ μ(B(z,2^k r)) ≤ D^k μ(B(z,r))`.
4. `D^k ≤ D^{logb 2 (R/r) + 2} = D² · D^{logb 2 (R/r)} = D² (R/r)^{logb 2 D}` (`Real.rpow_natCast`,
   `Real.rpow_le_rpow_of_exponent_le` since `D ≥ 1`, `Real.rpow_add`, `OC.rpow_logb_comm`).
5. In `ℝ≥0∞`: `(Cd : ℝ≥0∞)^k ≤ ENNReal.ofReal (D^k) ≤ ENNReal.ofReal (D² (R/r)^s)`.

`s = logb 2 D ≥ 1 > 0` since `D ≥ 2`, and `A_up = D² ≥ 4 ≥ 1` (the exported `1 ≤ A`). (If `Cd < 1` there is no `μ` at
all, by `one_le_const`; the constants are still well defined.)

**4.3.2 `rpow_le_measure_ball`** (constants `A_low = 2D`, `δ₀ = logb 2 (1 + η₀)`). Let `0 < r`, `B(z,r) ⊆ B(z',R)`.
1. **Geometry.** `z ∈ B(z,r)` gives `dist z z' < R`. Also `r ≤ R`: otherwise pick `u` with `|u| = 1` and
   `z − z' = |z − z'| u` (any `u` if `z = z'`), and `w := z + τ u` with `max(0, R − |z−z'|) ≤ τ < r` (possible as
   `R − |z − z'| < R < r`); then `|w − z| = τ < r` but `|w − z'| = |z − z'| + τ ≥ R`, contradicting the inclusion.
2. Let `k := ⌊logb 2 (R/r)⌋₊` (`R/r ≥ 1`). Then `2^k r ≤ R` (`Nat.floor_le`, `Real.rpow_logb`) and
   `k > logb 2 (R/r) − 1` (`Nat.lt_floor_add_one`).
3. 4.1.8: `(1+η₀)^k μ(B(z,r)) ≤ μ(B(z,2^k r)) ≤ μ(B(z,R))`.
4. `B(z,R) ⊆ B(z',2R)` (step 1), so `μ(B(z,R)) ≤ μ(B(z',2R)) ≤ Cd μ(B(z',R))`.
5. `(R/r)^{δ₀} = (1+η₀)^{logb 2 (R/r)} ≤ (1+η₀)^{k+1}` (`OC.rpow_logb_comm`, monotonicity in the exponent since
   `1 + η₀ ≥ 1`). Hence `(R/r)^{δ₀} μ(B(z,r)) ≤ (1+η₀) Cd μ(B(z',R)) ≤ 2D μ(B(z',R))`.

Degenerate cases: if `R ≤ 0` the inclusion is impossible (`B(z,r) ∋ z`, `B(z',R) = ∅`); the proof never divides by
`R`. `δ₀ ∈ (0,1]` since `η₀ ∈ (0,1]`, and `A_low = 2D ≥ 4 ≥ 1` (the exported `1 ≤ A`).

**4.3.3 `lemma1`** (constants `γ = min (1/s) δ₀`, `A₁`). Let `0 < r' ≤ r`, `w₀ ∈ B(z,r) ∩ B(z',r')`. Put
`a := μ(B(z,r)).toReal`, `a' := μ(B(z',r')).toReal`, both `> 0` (4.1.4 and finiteness), `Q := a/a'`.
Geometry: `|z − z'| ≤ |z − w₀| + |w₀ − z'| < r + r' ≤ 2r`.
- **Upper.** 4.3.1 with small disc `B(z',r')`, big disc `B(z,2r)` (`r' ≤ 2r`, `dist z' z ≤ 2r`):
  `μ(B(z,r)) ≤ μ(B(z,2r)) ≤ A_up (2r/r')^s μ(B(z',r'))`, i.e. `Q ≤ A_up 2^s (r/r')^s` (pass to reals with
  `ENNReal.toReal_mono`, `ENNReal.toReal_mul`, `ENNReal.toReal_ofReal`). If `Q ≥ 1`:
  `Q^γ ≤ Q^{1/s} ≤ (A_up 2^s)^{1/s} (r/r') = 2 A_up^{1/s} (r/r')` (`Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_le_rpow`).
  If `Q < 1`: `Q^γ ≤ 1 ≤ r/r'`. So `Q^γ ≤ A₁ (r/r')`.
- **Lower.** `B(z',r') ⊆ B(z,3r)` (`|w − z| < r' + |z' − z| < 3r`). 4.3.2: `(3r/r')^{δ₀} μ(B(z',r')) ≤ A_low μ(B(z,3r))`,
  and `μ(B(z,3r)) ≤ μ(B(z,4r)) ≤ D² μ(B(z,r))`. So `(r/r')^{δ₀} ≤ K Q` with `K := A_low D²` (dropping `3^{δ₀} ≥ 1`),
  and in particular `Q ≥ q₀ := K⁻¹` (as `r/r' ≥ 1`). Then `r/r' ≤ K^{1/δ₀} Q^{1/δ₀}`, and since `1/δ₀ ≤ 1/γ` and `Q ≥ q₀`
  with `q₀ ≤ 1`: `Q^{1/δ₀} = Q^{1/γ} Q^{1/δ₀ − 1/γ} ≤ Q^{1/γ} q₀^{1/δ₀ − 1/γ}` (exponent `≤ 0`;
  `Real.rpow_le_rpow_of_nonpos`). Hence `r/r' ≤ K^{1/δ₀} K^{1/γ − 1/δ₀} Q^{1/γ} = K^{1/γ} Q^{1/γ} ≤ A₁ Q^{1/γ}`.
- `0 < γ ≤ δ₀ ≤ 1`, and `A₁ ≥ 1` by definition (the exported `1 ≤ A`).

**4.3.4 `measure_rhoBall_bounds`** (constants `γ` of 4.3.3, `A₄ = A₁^{1/γ}`). Let `r > 0`, `m := μ(D^r(z)).toReal > 0`.
- `r ≥ 1`: apply 4.3.3 to `D = D^r(z)`, `D' = B(z,ρ(z))` (concentric, radii `rρ ≥ ρ`, `μ(D') = 1` by 4.2.2):
  `m^γ ≤ A₁ r` and `r ≤ A₁ m^{1/γ}`, so `A₁^{-γ} r^γ ≤ m ≤ A₁^{1/γ} r^{1/γ}`. Here `min(r^γ, r^{1/γ}) = r^γ` and
  `max = r^{1/γ}` since `γ ≤ 1 ≤ 1/γ`, `r ≥ 1`.
- `0 < r ≤ 1`: apply 4.3.3 to `D = B(z,ρ(z))`, `D' = D^r(z)`: `m^{-γ} ≤ A₁ r^{-1}`, `r^{-1} ≤ A₁ m^{-1/γ}`, so
  `A₁^{-1/γ} r^{1/γ} ≤ m ≤ A₁^γ r^γ`; now `min = r^{1/γ}`, `max = r^γ`.
- Since `A₁ ≥ 1`: `A₁^{-1/γ} ≤ A₁^{-γ}` and `A₁^γ ≤ A₁^{1/γ}`, so `A₄ = A₁^{1/γ}` works in both ranges. Convert to
  `ℝ≥0∞` with `ENNReal.ofReal_toReal` (finite) and `ENNReal.ofReal_le_ofReal`.

### 4.4 Lemma 2, the global comparison of ρ, Corollary 3, (5)

**4.4.1 Core inequality (L2\*)**: for all `z, ζ` with `d := |z − ζ| ≥ ρ(ζ)`:
`ρ(z) ≤ A₂ d^{1−δ₂} ρ(ζ)^{δ₂}`.
1. `B(ζ,ρ(ζ)) ⊆ B(ζ,d)`; 4.3.2: `(d/ρ(ζ))^{δ₀} = (d/ρ(ζ))^{δ₀} μ(B(ζ,ρ(ζ))) ≤ A_low μ(B(ζ,d))`.
2. `B(ζ,d) ⊆ B(z,2d)` (`|w − z| < d + d`).
3. For `0 < τ ≤ 2d`, 4.3.1 (concentric at `z`): `μ(B(z,2d)) ≤ A_up (2d/τ)^s μ(B(z,τ))`.
4. Let `τ₀ := 2 (A_low A_up)^{1/s} d^{1 − δ₀/s} ρ(ζ)^{δ₀/s}`, chosen so that `A_up (2d/τ₀)^s = (d/ρ(ζ))^{δ₀}/A_low`.
   - If `τ₀ ≤ 2d`: by 1–3, `A_up (2d/τ₀)^s μ(B(z,τ₀)) ≥ μ(B(z,2d)) ≥ μ(B(ζ,d)) ≥ (d/ρ(ζ))^{δ₀}/A_low
     = A_up (2d/τ₀)^s`, so `μ(B(z,τ₀)) ≥ 1` and `ρ(z) ≤ τ₀` (`one_le_measure_ball_iff`).
   - If `τ₀ > 2d`: `μ(B(z,2d)) ≥ μ(B(ζ,d)) ≥ μ(B(ζ,ρ(ζ))) = 1`, so `ρ(z) ≤ 2d < τ₀`.
5. Since `ρ(ζ)/d ≤ 1` and `δ₂ ≤ δ₀/s`: `d^{1−δ₀/s} ρ(ζ)^{δ₀/s} = d (ρ(ζ)/d)^{δ₀/s} ≤ d (ρ(ζ)/d)^{δ₂}`
   (`Real.rpow_le_rpow_of_exponent_ge` for a base in `(0,1]`). So `ρ(z) ≤ A₂ d^{1−δ₂} ρ(ζ)^{δ₂}`.

`δ₂ = min(δ₀/s, 1/2) ∈ (0, 1/2]`, so `δ₂ < 1`.

**4.4.2 `lemma2`** (constants `A = max A₂ 1`, `δ = δ₂`). Let `ρ(z) ≤ d`.
- If `d ≥ ρ(ζ)`: by (L2\*), `ρ(z)/ρ(ζ) ≤ A₂ d^{1−δ₂} ρ(ζ)^{δ₂ − 1} = A₂ (d/ρ(ζ))^{1−δ₂}`.
- If `d < ρ(ζ)`: `x := d/ρ(ζ) ∈ [0,1)` and `ρ(z)/ρ(ζ) ≤ x ≤ x^{1−δ₂}` (`Real.self_le_rpow_of_le_one`), `≤ A x^{1−δ₂}`.
The hypothesis `ρ(z) ≤ d` is used in the second case.

**4.4.3 `massRadius_comparison`** (constants `A_c`, `δ = δ₂`, `η = (1−δ₂)/δ₂`). Fix `z, ζ`, `t = d/ρ(z)`.
- *First inequality* `ρ(ζ) ≤ A_c ρ(z)(1+t)^{1−δ₂}`. If `d ≥ ρ(z)`: (L2\*) with the roles of `z, ζ` exchanged:
  `ρ(ζ) ≤ A₂ d^{1−δ₂} ρ(z)^{δ₂} = A₂ ρ(z) t^{1−δ₂} ≤ A₂ ρ(z)(1+t)^{1−δ₂}`. If `d < ρ(z)`: (6) gives
  `ρ(ζ) ≤ ρ(z) + d < 2ρ(z) ≤ 2ρ(z)(1+t)^{1−δ₂}`.
- *Second inequality* `ρ(z) ≤ A_c ρ(ζ)(1+t)^η`. Let `u := d/ρ(ζ)`, so `u/t = ρ(z)/ρ(ζ)` (if `d = 0` the claim is
  `ρ(z) ≤ A_c ρ(z)`). If `d ≥ ρ(ζ)`: (L2\*) gives `u/t ≤ A₂ u^{1−δ₂}`, i.e. `u^{δ₂} ≤ A₂ t`, so
  `u ≤ (A₂ t)^{1/δ₂}` and `ρ(z)/ρ(ζ) ≤ A₂ u^{1−δ₂} ≤ A₂ (A₂ t)^{η} = A₂^{1/δ₂} t^η ≤ A₂^{1/δ₂} (1+t)^η`. If
  `d < ρ(ζ)`: `ρ(z) ≤ ρ(ζ) + d < 2ρ(ζ)`.
- `η = (1−δ₂)/δ₂ ≥ 1 > 0`, and `A_c ≥ 2 ≥ 1` (the exported `1 ≤ A`).

**4.4.4 `corollary3`** (constants `γ₃ := max(η, 1 − δ₂) = η`, `A₃ := A_c 2^{γ₃}`). Let `r ≥ 1`, `d ≤ rρ(z)`, so
`t ≤ r` and `1 + t ≤ 2r`.
- Upper: `ρ(z)/ρ(ζ) ≤ A_c (1+t)^η ≤ A_c (2r)^η = A_c 2^η r^η`.
- Lower: `ρ(ζ)/ρ(z) ≤ A_c (2r)^{1−δ₂} ≤ A_c 2^{γ₃} r^{γ₃}` (`r ≥ 1`), so `ρ(z)/ρ(ζ) ≥ A₃⁻¹ r^{−γ₃}`.
Here the hypothesis `1 ≤ r` is used (`(1+t) ≤ 2r`, and `r^{1−δ₂} ≤ r^{γ₃}`). `A₃ = A_c 2^{γ₃} ≥ 1` (the exported
`1 ≤ A`).

**4.4.4′ `qdist_triangle`** (constant `A := A_c`). Fix `z, w, ζ`; `ρ(z) > 0` (`massRadius_pos`). Write
`a := qdist μ z w = |z−w|/ρ(z)` and `b := qdist μ w ζ = |w−ζ|/ρ(w)`, both `≥ 0`. Note that `qdist` is normalised by
its *first* point, so the second leg must be renormalised from `ρ(w)` to `ρ(z)`:
1. Triangle inequality: `qdist μ z ζ = |z−ζ|/ρ(z) ≤ |z−w|/ρ(z) + |w−ζ|/ρ(z) = a + b · ρ(w)/ρ(z)`.
2. First inequality of `massRadius_comparison` at the pair `(z, w)`: `ρ(w) ≤ A_c ρ(z)(1 + a)^{1−δ₂}`, and
   `(1+a)^{1−δ₂} ≤ (1+a)^1 = 1 + a` (`Real.rpow_le_rpow_of_exponent_le`, base `≥ 1`, exponent `1 − δ₂ ≤ 1`). So
   `ρ(w)/ρ(z) ≤ A_c (1 + a)`.
3. Hence `1 + qdist μ z ζ ≤ (1 + a) + A_c (1+a) b ≤ A_c (1 + a) + A_c (1 + a) b = A_c (1+a)(1+b)` (`A_c ≥ 1`, `b ≥ 0`).
Only the first inequality of `massRadius_comparison` and `A_c ≥ 1` are used; `A` depends only on `Cd`. (The paper's
uses, `d_φ(z,ζ) ≃ d_φ(a_p,a_{p₀})` in the proof of Theorem 14 and `d_φ(z,σ_i) ≃ d_φ(z,η)` in that of Theorem 18,
combine this with `qdist μ w ζ ≤ R` for bounded `R`.)

**4.4.5 `remark1_five`** (constants depend on `ρ(0)`). Apply 4.4.3 to the pair `(0, z)`, `dist 0 z = ‖z‖`
(`dist_zero_left`), `t = ‖z‖/ρ(0)`. For `‖z‖ > 1`: `1 + t ≤ (1 + 1/ρ(0)) ‖z‖`. Then
`ρ(z) ≤ A_c ρ(0)(1 + 1/ρ(0))^{1−δ₂} ‖z‖^{1−δ₂}` and
`ρ(z) ≥ ρ(0) / (A_c (1+1/ρ(0))^η ‖z‖^η)`. Take `β := 1 − δ₂ ∈ (0,1)`, `η` as in 4.4.3 and
`C₀ := max (A_c ρ(0)(1+1/ρ(0))^{1−δ₂}) (A_c (1+1/ρ(0))^η / ρ(0))`.

**4.4.6 `massRadius_smul_comparison`** (constant `A := max 1 K`, `K := (A_low · max(c, c⁻¹))^{1/δ₀}`). Let
`ν := ENNReal.ofReal c • μ`; `ν` is doubling with `Cd` (`smul`, `ENNReal.ofReal_pos.2 hc`, `ENNReal.ofReal_ne_top`), and
`ν s = ENNReal.ofReal c * μ s`. Note `K^{δ₀} = A_low max(c,c⁻¹)`.
- *`c ≥ 1`.* `ν(B(z,ρ_μ(z))) = c ≥ 1` so `ρ_ν(z) ≤ ρ_μ(z) ≤ A ρ_μ(z)`. Conversely let `r := ρ_ν(z) > 0`; `ν(B(z,r)) = 1`
  so `μ(B(z,r)) = c⁻¹`; 4.3.2 (concentric, `K ≥ 1`): `μ(B(z,Kr)) ≥ K^{δ₀} μ(B(z,r))/A_low ≥ c · c⁻¹ = 1`, so
  `ρ_μ(z) ≤ K r`, i.e. `A⁻¹ ρ_μ ≤ ρ_ν`.
- *`c < 1`.* `μ(B(z,ρ_ν(z))) = c⁻¹ ≥ 1`, so `ρ_μ ≤ ρ_ν`, hence `A⁻¹ρ_μ ≤ ρ_ν`. Let `r := ρ_μ(z)`:
  `ν(B(z,Kr)) = c μ(B(z,Kr)) ≥ c K^{δ₀}/A_low ≥ c c⁻¹ = 1`, so `ρ_ν ≤ Kr ≤ A ρ_μ`.
- `hc` is needed: for `c ≤ 0`, `ofReal c • μ = 0` and `massRadius 0 z = sInf ∅ = 0`, so `A⁻¹ρ_μ ≤ 0` fails.

## 5. Lean statements (verbatim copy of `MarcoMassanedaOrtega/Doubling/Basic.lean`, proofs omitted)

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Basic
import MarcoMassanedaOrtega.Bridge

/-!
# M02 — Doubling measures (paper, §2.1, pp. 868–869): core API

Pre-agreed interface used by all later modules (blueprint `M00_Defs.md` §4, `M02_Doubling.md`).
Every quantitative statement is *uniform*: its constants depend only on the doubling constant
`Cd` (and on the explicit parameters).

The qualitative facts (null circles and lines, continuity of `r ↦ μ(D(z,r))`, `μ(D(z,ρ(z))) = 1`)
are obtained from the vendored local theory `OC.IsLocDoublingM` (global doubling implies local
doubling, `OC.IsDoubling.isLocallyDoubling`); the quantitative ones (Lemma 1 at all scales,
reverse doubling, Lemma 2, Corollary 3) are proved directly, with scale-invariant constants.
The first section collects facts about `ρ` and about doubling that hold for an arbitrary measure.
See `blueprint/M02_Doubling.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## `ρ` and doubling for arbitrary measures

These facts need no doubling (or hold for every scaling factor).  They are used by M07, M08, M09
and later modules. -/

/-- `ρ ≥ 0` for every measure (`massRadius` is an infimum of positive radii, `sInf ∅ = 0`). -/
theorem massRadius_nonneg (μ : Measure ℂ) (z : ℂ) : 0 ≤ massRadius μ z :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- `ρ` is 1-Lipschitz for **every** measure (no doubling needed): if `μ(D(w, r)) ≥ 1` then
`μ(D(z, r + |z - w|)) ≥ 1`; if no disc around `w` has mass `≥ 1`, neither has any disc around `z`,
and both radii are `0`. -/
theorem massRadius_le_add_dist (μ : Measure ℂ) (z w : ℂ) :
    massRadius μ z ≤ massRadius μ w + dist z w := by
  …

/-- `ρ` is continuous for every measure (so `sigmaMeasure μ` has a measurable density). -/
theorem continuous_massRadius_any (μ : Measure ℂ) : Continuous (massRadius μ) :=
  (LipschitzWith.of_le_add (massRadius_le_add_dist μ)).continuous

/-- A larger measure has a smaller mass radius (at a point where some disc has `μ`-mass `≥ 1`;
otherwise `ρ_μ(z) = sInf ∅ = 0`). -/
theorem massRadius_antitone_measure {μ ν : Measure ℂ} (h : μ ≤ ν) {z : ℂ}
    (hz : ∃ r : ℝ, 0 < r ∧ 1 ≤ μ (ball z r)) : massRadius ν z ≤ massRadius μ z :=
  csInf_le_csInf ⟨0, fun _ hr ↦ hr.1.le⟩ hz fun _ hr ↦ ⟨hr.1, hr.2.trans (Measure.le_iff'.1 h _)⟩

/-- Scaling the measure: `IsDoublingWith (c • μ) Cd` for every `c : ℝ≥0∞`. -/
theorem isDoublingWith_smul {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingWith μ Cd) (c : ℝ≥0∞) :
    IsDoublingWith (c • μ) Cd := by
  …

/-- `cφ` is a doubling weight with Laplacian `cμ`, for `c > 0` (the weights `εφ`, `(1 ± ε)φ`). -/
theorem IsDoublingWeight.const_mul {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {c : ℝ} (hc : 0 < c) : IsDoublingWeight (fun z ↦ c * φ z) (ENNReal.ofReal c • μ) := by
  …

/-! ## Qualitative facts -/

theorem IsDoublingWeight.isDoublingMeasure {φ : ℂ → ℝ} {μ : Measure ℂ} {Cd : ℝ≥0}
    (hφ : IsDoublingWeight φ μ) (hd : IsDoublingWith μ Cd) : IsDoublingMeasure μ Cd :=
  ⟨hd, hφ.ne_zero, fun z r ↦ (measure_mono ball_subset_closedBall).trans_lt
    (hφ.weight.finite_of_compact _ (subset_univ _) (isCompact_closedBall z r))⟩

theorem IsDoublingWeight.exists_isDoublingMeasure {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) : ∃ Cd : ℝ≥0, IsDoublingMeasure μ Cd := by
  …

/-- A point at prescribed distance `a ≥ 0` from `z` (used for the disjoint-disc arguments). -/
private theorem dist_add_ofReal (z : ℂ) {a : ℝ} (ha : 0 ≤ a) : dist z (z + (a : ℂ)) = a := by
  …

namespace IsDoublingMeasure

variable {μ : Measure ℂ} {Cd : ℝ≥0}

/-- A doubling measure with constant `Cd` is doubling with every larger constant. -/
theorem mono {Cd' : ℝ≥0} (h : IsDoublingMeasure μ Cd) (hC : Cd ≤ Cd') :
    IsDoublingMeasure μ Cd' :=
  ⟨fun z r hr ↦ (h.doublingWith z r hr).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 hC) _),
    h.ne_zero, h.measure_ball_lt_top⟩

/-- Iterated doubling: `μ(D(z, 2^k r)) ≤ Cd^k μ(D(z, r))` (every `r`; both sides vanish if
`r ≤ 0`). -/
theorem measure_ball_two_pow_le (h : IsDoublingMeasure μ Cd) (z : ℂ) (r : ℝ) (k : ℕ) :
    μ (ball z (2 ^ k * r)) ≤ (Cd : ℝ≥0∞) ^ k * μ (ball z r) := by
  …

theorem measure_ball_pos (h : IsDoublingMeasure μ Cd) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    0 < μ (ball z r) := by
  …

theorem one_le_const (h : IsDoublingMeasure μ Cd) : 1 ≤ Cd := by
  …

theorem measure_closedBall_lt_top (h : IsDoublingMeasure μ Cd) (z : ℂ) (r : ℝ) :
    μ (closedBall z r) < ∞ :=
  (measure_mono (closedBall_subset_ball (lt_add_one r))).trans_lt (h.measure_ball_lt_top z _)

theorem isLocallyFiniteMeasure (h : IsDoublingMeasure μ Cd) : IsLocallyFiniteMeasure μ :=
  ⟨fun z ↦ ⟨ball z 1, ball_mem_nhds z one_pos, h.measure_ball_lt_top z 1⟩⟩

theorem sigmaFinite (h : IsDoublingMeasure μ Cd) : SigmaFinite μ := by
  …

/-- **Reverse doubling** at every scale: `(1 + Cd⁻³) μ(D(z, t)) ≤ μ(D(z, 2t))`
(for `t ≤ 0` both sides vanish). -/
theorem reverse_doubling (h : IsDoublingMeasure μ Cd) (z : ℂ) (t : ℝ) :
    (1 + ((Cd : ℝ≥0∞) ^ 3)⁻¹) * μ (ball z t) ≤ μ (ball z (2 * t)) := by
  …

/-- Iterated reverse doubling: `(1 + Cd⁻³)^k μ(D(z, t)) ≤ μ(D(z, 2^k t))`. -/
theorem reverse_doubling_pow (h : IsDoublingMeasure μ Cd) (z : ℂ) (t : ℝ) (k : ℕ) :
    (1 + ((Cd : ℝ≥0∞) ^ 3)⁻¹) ^ k * μ (ball z t) ≤ μ (ball z (2 ^ k * t)) := by
  …

/-- Circles are null (paper, p. 862: "doubling measures have no mass on circles"). -/
theorem measure_sphere (h : IsDoublingMeasure μ Cd) (z : ℂ) (r : ℝ) : μ (sphere z r) = 0 :=
  OC.measure_sphere_plane (OC.IsDoubling.isLocallyDoubling ⟨Cd, h.doublingWith⟩)
    h.measure_ball_lt_top z r

/-- Vertical lines are null (needed for the partition into rectangles, M05). -/
theorem measure_re_eq (h : IsDoublingMeasure μ Cd) (x : ℝ) : μ {w : ℂ | w.re = x} = 0 := by
  …

/-- Horizontal lines are null. -/
theorem measure_im_eq (h : IsDoublingMeasure μ Cd) (y : ℝ) : μ {w : ℂ | w.im = y} = 0 := by
  …

theorem measure_singleton (h : IsDoublingMeasure μ Cd) (z : ℂ) : μ {z} = 0 := by
  …

/-- Closed and open discs have the same mass. -/
theorem measure_closedBall_eq (h : IsDoublingMeasure μ Cd) (z : ℂ) (r : ℝ) :
    μ (closedBall z r) = μ (ball z r) :=
  OC.IsLocDoublingM.measure_closedBall (OC.IsDoubling.isLocallyDoubling ⟨Cd, h.doublingWith⟩)
    h.measure_ball_lt_top z r

/-- `r ↦ μ(D(z, r))` is continuous (as an `ℝ≥0∞`-valued function on all of `ℝ`). -/
theorem continuous_measure_ball (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    Continuous fun r : ℝ ↦ μ (ball z r) :=
  OC.continuous_measure_ball_plane (OC.IsDoubling.isLocallyDoubling ⟨Cd, h.doublingWith⟩)
    h.measure_ball_lt_top z

/-- `r ↦ μ(D(z, r))` is continuous on `(0, ∞)`. -/
theorem continuousOn_measure_ball (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    ContinuousOn (fun r : ℝ ↦ (μ (ball z r)).toReal) (Ioi 0) := fun r _ ↦
  (ContinuousAt.comp (g := ENNReal.toReal) (f := fun r : ℝ ↦ μ (ball z r))
    (ENNReal.continuousAt_toReal (h.measure_ball_lt_top z r).ne)
    (h.continuous_measure_ball z).continuousAt).continuousWithinAt

/-- `r ↦ μ(D(z, r))` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_measure_ball (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    StrictMonoOn (fun r : ℝ ↦ μ (ball z r)) (Ioi 0) := by
  …

/-- `μ(ℂ) = ∞`; more precisely `μ(D(z, r)) → ∞` as `r → ∞`. -/
theorem tendsto_measure_ball_atTop (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    Tendsto (fun r : ℝ ↦ μ (ball z r)) atTop (𝓝 ∞) := by
  …

/-- Every point has a disc of mass `≥ 1` around it (the hypothesis `hne` of the vendored
theory of the mass radius). -/
private theorem exists_one_le (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    ∃ r : ℝ, 0 < r ∧ 1 ≤ μ (ball z r) := by
  …

theorem massRadius_pos (h : IsDoublingMeasure μ Cd) (z : ℂ) : 0 < massRadius μ z :=
  OC.IsLocDoublingM.massRadiusM_pos (OC.IsDoubling.isLocallyDoubling ⟨Cd, h.doublingWith⟩)
    h.measure_ball_lt_top (h.exists_one_le z)

/-- `μ(D(z, ρ(z))) = 1` (paper, p. 862). -/
theorem measure_ball_massRadius (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    μ (ball z (massRadius μ z)) = 1 :=
  OC.IsLocDoublingM.measure_ball_massRadiusM
    (OC.IsDoubling.isLocallyDoubling ⟨Cd, h.doublingWith⟩) h.measure_ball_lt_top
    (h.exists_one_le z)

theorem measure_closedBall_massRadius (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    μ (closedBall z (massRadius μ z)) = 1 := by
  …

/-- `μ(D^1(z)) = 1`. -/
theorem measure_rhoBall_one (h : IsDoublingMeasure μ Cd) (z : ℂ) : μ (rhoBall μ z 1) = 1 := by
  …

/-- `μ(D(z, r)) < 1 ↔ r < ρ(z)`.  (For `r ≤ 0` both sides hold.  The pre-agreed version had a
superfluous hypothesis `0 < r`, removed because it would be an unused variable.) -/
theorem measure_ball_lt_one_iff (h : IsDoublingMeasure μ Cd) (z : ℂ) {r : ℝ} :
    μ (ball z r) < 1 ↔ r < massRadius μ z := by
  …

/-- `1 ≤ μ(D(z, r)) ↔ ρ(z) ≤ r` (the contrapositive form of `measure_ball_lt_one_iff`). -/
theorem one_le_measure_ball_iff (h : IsDoublingMeasure μ Cd) (z : ℂ) {r : ℝ} :
    1 ≤ μ (ball z r) ↔ massRadius μ z ≤ r := by
  …

/-- **(6), p. 869**: `ρ` is 1-Lipschitz, `|ρ(z) - ρ(ζ)| ≤ |z - ζ|`. -/
theorem lipschitzWith_massRadius (h : IsDoublingMeasure μ Cd) : LipschitzWith 1 (massRadius μ) :=
  OC.lipschitzWith_massRadiusM h.exists_one_le

theorem continuous_massRadius (h : IsDoublingMeasure μ Cd) : Continuous (massRadius μ) :=
  h.lipschitzWith_massRadius.continuous

/-- Scaling the measure: `c μ` is doubling with the same constant. -/
theorem smul (h : IsDoublingMeasure μ Cd) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) :
    IsDoublingMeasure (c • μ) Cd := by
  …

/-- `0 < μ(D(z, r))` as a real number, for `r > 0`. -/
private theorem toReal_measure_ball_pos (h : IsDoublingMeasure μ Cd) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    0 < (μ (ball z r)).toReal :=
  ENNReal.toReal_pos (h.measure_ball_pos z hr).ne' (h.measure_ball_lt_top z r).ne

/-- `μ(D(z, ρ(z))) = 1` as a real number. -/
private theorem toReal_measure_ball_massRadius (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    (μ (ball z (massRadius μ z))).toReal = 1 := by
  …

/-- `ρ(z) ≤ r` as soon as `μ(D(z, r)) ≥ 1` in real terms. -/
private theorem massRadius_le_of_one_le_toReal (h : IsDoublingMeasure μ Cd) (z : ℂ) {r : ℝ}
    (hr : 1 ≤ (μ (ball z r)).toReal) : massRadius μ z ≤ r := by
  …

end IsDoublingMeasure

/-! ## Lemma 1 and its consequences (uniform constants) -/

/-- Pass an inequality `a ≤ x b` from `ℝ≥0∞` to `ℝ`. -/
private theorem toReal_le_mul_toReal {a b : ℝ≥0∞} {x : ℝ} (hx : 0 ≤ x) (hb : b ≠ ∞)
    (h : a ≤ ENNReal.ofReal x * b) : a.toReal ≤ x * b.toReal := by
  …

/-- **Upper doubling bound**: for discs `D(z, r) ⊆ D(z', R)`-like configurations,
`μ(D(z', R)) ≤ A (R/r)^s μ(D(z, r))` whenever `r ≤ R` and `|z - z'| ≤ R`. -/
theorem measure_ball_le_rpow (Cd : ℝ≥0) :
    ∃ A s : ℝ, 1 ≤ A ∧ 0 < s ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z z' : ℂ) (r R : ℝ), 0 < r → r ≤ R → dist z z' ≤ R →
        μ (ball z' R) ≤ ENNReal.ofReal (A * (R / r) ^ s) * μ (ball z r) := by
  …

/-- **Reverse doubling bound**: `(R/r)^δ μ(D(z, r)) ≲ μ(D(z', R))` whenever
`D(z, r) ⊆ D(z', R)`. -/
theorem rpow_le_measure_ball (Cd : ℝ≥0) :
    ∃ A δ : ℝ, 1 ≤ A ∧ 0 < δ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z z' : ℂ) (r R : ℝ), 0 < r → ball z r ⊆ ball z' R →
        ENNReal.ofReal ((R / r) ^ δ) * μ (ball z r) ≤ ENNReal.ofReal A * μ (ball z' R) := by
  …

/-- Real-valued form of `measure_ball_le_rpow`. -/
private theorem measure_ball_le_rpow_real (Cd : ℝ≥0) :
    ∃ A s : ℝ, 1 ≤ A ∧ 0 < s ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z z' : ℂ) (r R : ℝ), 0 < r → r ≤ R → dist z z' ≤ R →
        (μ (ball z' R)).toReal ≤ A * (R / r) ^ s * (μ (ball z r)).toReal := by
  …

/-- Real-valued form of `rpow_le_measure_ball`. -/
private theorem rpow_le_measure_ball_real (Cd : ℝ≥0) :
    ∃ A δ : ℝ, 1 ≤ A ∧ 0 < δ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z z' : ℂ) (r R : ℝ), 0 < r → ball z r ⊆ ball z' R →
        (R / r) ^ δ * (μ (ball z r)).toReal ≤ A * (μ (ball z' R)).toReal := by
  …

/-- **Lemma 1** (paper, p. 868; [Chr91, Lemma 2.1]) in the printed form: there is `γ > 0` such that
for discs `D = D(z, r)`, `D' = D(z', r')` with `r ≥ r'` and `D ∩ D' ≠ ∅`,
`(μ(D)/μ(D'))^γ ≲ r/r' ≲ (μ(D)/μ(D'))^{1/γ}`. -/
theorem lemma1 (Cd : ℝ≥0) :
    ∃ γ A : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 1 ≤ A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z z' : ℂ) (r r' : ℝ), 0 < r' → r' ≤ r → (ball z r ∩ ball z' r').Nonempty →
        ((μ (ball z r)).toReal / (μ (ball z' r')).toReal) ^ γ ≤ A * (r / r') ∧
          r / r' ≤ A * ((μ (ball z r)).toReal / (μ (ball z' r')).toReal) ^ (1 / γ) := by
  …

/-- **Remark 1, (4)** (p. 868): `r^γ ≲ μ(D^r(z)) ≲ r^{1/γ}` for `r ≥ 1`, and
`r^{1/γ} ≲ μ(D^r(z)) ≲ r^γ` for `0 < r ≤ 1`, uniformly in `z`. -/
theorem measure_rhoBall_bounds (Cd : ℝ≥0) :
    ∃ γ A : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z : ℂ) (r : ℝ), 0 < r →
        ENNReal.ofReal (A⁻¹ * min (r ^ γ) (r ^ (1 / γ))) ≤ μ (rhoBall μ z r) ∧
          μ (rhoBall μ z r) ≤ ENNReal.ofReal (A * max (r ^ γ) (r ^ (1 / γ))) := by
  …

/-- **Core of Lemma 2** (blueprint §4.4.1, (L2*)): if `|z - ζ| ≥ ρ(ζ)` then
`ρ(z) ≤ A₂ ρ(ζ) (|z - ζ|/ρ(ζ))^{1-δ₂}`, with `A₂, δ₂` depending only on `Cd`. -/
private theorem massRadius_le_core (Cd : ℝ≥0) :
    ∃ A δ : ℝ, 1 ≤ A ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ z ζ : ℂ, massRadius μ ζ ≤ dist z ζ →
        massRadius μ z ≤ A * massRadius μ ζ * (dist z ζ / massRadius μ ζ) ^ (1 - δ) := by
  …

/-- **Lemma 2** (p. 869; [Chr91, p. 205]): if `ζ ∉ D(z)` then
`ρ(z)/ρ(ζ) ≲ (|z - ζ|/ρ(ζ))^{1-δ}` for some `δ ∈ (0, 1)` depending only on `Cd`. -/
theorem lemma2 (Cd : ℝ≥0) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ < 1 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ z ζ : ℂ, massRadius μ z ≤ dist z ζ →
        massRadius μ z / massRadius μ ζ ≤ A * (dist z ζ / massRadius μ ζ) ^ (1 - δ) := by
  …

/-- **Global comparison of `ρ`** (scale-invariant form of Remark 1, (5), p. 868, and of
Lemma 2): `ρ(ζ) ≤ A ρ(z) (1 + |z-ζ|/ρ(z))^{1-δ}` and `ρ(z) ≤ A ρ(ζ) (1 + |z-ζ|/ρ(z))^η`. -/
theorem massRadius_comparison (Cd : ℝ≥0) :
    ∃ A δ η : ℝ, 1 ≤ A ∧ 0 < δ ∧ δ < 1 ∧ 0 < η ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ z ζ : ℂ,
        massRadius μ ζ ≤ A * massRadius μ z * (1 + qdist μ z ζ) ^ (1 - δ) ∧
          massRadius μ z ≤ A * massRadius μ ζ * (1 + qdist μ z ζ) ^ η := by
  …

/-- **Corollary 3** (p. 869): for every `r ≥ 1` there are `A, γ` with
`r^{-γ}/A ≤ ρ(z)/ρ(ζ) ≤ A r^γ` whenever `ζ ∈ D^r(z)`.  We state it with an explicit power of `r`
and constants depending only on `Cd` (one `γ` for all `r`). -/
theorem corollary3 (Cd : ℝ≥0) :
    ∃ A γ : ℝ, 1 ≤ A ∧ 0 < γ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z ζ : ℂ) (r : ℝ), 1 ≤ r → dist z ζ ≤ r * massRadius μ z →
        A⁻¹ * r ^ (-γ) ≤ massRadius μ z / massRadius μ ζ ∧
          massRadius μ z / massRadius μ ζ ≤ A * r ^ γ := by
  …

/-- **Quasi-triangle inequality for `qdist`** (the substitute for the triangle inequality of
`d_φ`): `1 + |z-ζ|/ρ(z) ≤ A (1 + |z-w|/ρ(z)) (1 + |w-ζ|/ρ(w))`, with `A` depending only on `Cd`
(from `massRadius_comparison`: `ρ(w)/ρ(z) ≤ A (1 + |z-w|/ρ(z))`). -/
theorem qdist_triangle (Cd : ℝ≥0) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z w ζ : ℂ,
      1 + qdist μ z ζ ≤ A * (1 + qdist μ z w) * (1 + qdist μ w ζ) := by
  …

/-- **Remark 1, (5)** (p. 868) as printed: `C₀⁻¹ |z|^{-η} ≤ ρ(z) ≤ C₀ |z|^β` for `|z| > 1`, with
`β < 1` (here the constants depend on `μ`, through `ρ(0)`). -/
theorem remark1_five {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd) :
    ∃ C₀ η β : ℝ, 0 < C₀ ∧ 0 < η ∧ 0 < β ∧ β < 1 ∧ ∀ z : ℂ, 1 < ‖z‖ →
      C₀⁻¹ * ‖z‖ ^ (-η) ≤ massRadius μ z ∧ massRadius μ z ≤ C₀ * ‖z‖ ^ β := by
  …

/-- Scaling: for `c ≥ 1`, `ρ_{cμ} ≤ ρ_μ ≤ A(c) ρ_{cμ}`, and for `0 < c ≤ 1`,
`ρ_μ ≤ ρ_{cμ} ≤ A(c) ρ_μ` (the weights `(1 ± ε)φ`). -/
theorem massRadius_smul_comparison (Cd : ℝ≥0) (c : ℝ) (hc : 0 < c) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ,
      A⁻¹ * massRadius μ z ≤ massRadius (ENNReal.ofReal c • μ) z ∧
        massRadius (ENNReal.ofReal c • μ) z ≤ A * massRadius μ z := by
  …

end MMO
```

## 6. Implementation notes

- Suggested `private` helpers (not part of the interface, names free): the terms `hloc`, `hfin`, `hne` of §2.4 (e.g. a
  private lemma `∀ z, ∃ r, 0 < r ∧ 1 ≤ μ (ball z r)` for `hne`), and the real-valued positivity
  `0 < (μ (ball z r)).toReal` for `r > 0` (from `measure_ball_pos` and `measure_ball_lt_top`).
- **Facts for arbitrary measures** (§2.9). The facts of §4.0 are declared only in this file.
- `IsDoublingWith μ Cd` unfolds to the body of `OC.IsDoubling μ`, so `⟨Cd, h.doublingWith⟩ : OC.IsDoubling μ` should
  typecheck by `exact`; if elaboration complains, use `isDoubling_iff_oc.1 ⟨Cd, h.doublingWith⟩`.
- `massRadius μ = OC.massRadiusM μ` is `rfl` (`OC.massRadius_eq`, `MMO.massRadius_eq_oc`): the OC lemmas about
  `massRadiusM` apply after `show` or `rw [massRadius_eq_oc, OC.massRadius_eq]`.
- In 4.3.1–4.3.3 keep everything in `ℝ≥0∞` as long as possible and pass to reals only for the exponent juggling
  of Lemma 1; all measures of balls of positive radius are in `(0, ∞)`.
- Every top-level hypothesis of every statement is used by the proofs above (checked individually: `hr` of
  `measure_ball_pos`, `hc hc'` of `smul`, `hc` of `massRadius_smul_comparison`, `hC` of `mono`, `hz` of
  `massRadius_antitone_measure`, `hc` of `IsDoublingWeight.const_mul`; `h` of `lipschitzWith_massRadius` and
  `continuous_massRadius` only through the routes prescribed in §4.2.4). The unused-variables linter flags a top-level
  hypothesis that does not occur in the final proof term; a hypothesis consumed implicitly (by `linarith`,
  `simp [*]`, `positivity`, …) counts as used when it ends up in the term (checked in review rv1, finding 10). Explicit
  references are therefore not required, only harmless.

### 6.1 Implementation notes (formal proof, branch `impl/im-doubling`)

**Status.** All 45 statements of `Doubling/Basic.lean` are proved: no `sorry`, no warnings, statements unchanged
(`check_statements.py scaffold-reviewed`), and `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for
each of them (M02 imports only M00, `Bridge.lean` and the vendored `OC` library, all proved). Every top-level
hypothesis is used (the unused-variables linter is silent); in particular `h` of `lipschitzWith_massRadius` /
`continuous_massRadius` enters through `hne`, as prescribed in §4.2.4.

**Auxiliary declarations** (all `private`, in `Doubling/Basic.lean`, to avoid name clashes with the modules being
implemented in parallel; any of them can be made public on request):
- `dist_add_ofReal z (ha : 0 ≤ a) : dist z (z + a) = a` — the point at prescribed distance used in
  `reverse_doubling` and `strictMonoOn_measure_ball`.
- `IsDoublingMeasure.exists_one_le h z : ∃ r, 0 < r ∧ 1 ≤ μ (ball z r)` — the hypothesis `hne` of §2.4
  (from `tendsto_measure_ball_atTop`).
- `IsDoublingMeasure.toReal_measure_ball_pos` (`0 < μ(B(z,r)).toReal` for `r > 0`),
  `IsDoublingMeasure.toReal_measure_ball_massRadius` (`μ(B(z,ρ(z))).toReal = 1`),
  `IsDoublingMeasure.massRadius_le_of_one_le_toReal` (`1 ≤ μ(B(z,r)).toReal → ρ(z) ≤ r`).
- `toReal_le_mul_toReal`: `a ≤ ofReal x * b`, `b ≠ ∞` ⟹ `a.toReal ≤ x * b.toReal`.
- `measure_ball_le_rpow_real`, `rpow_le_measure_ball_real`: the real-valued forms of the two basic estimates
  (same constants), used by everything from `lemma1` on.
- `massRadius_le_core` — (L2\*) in the form used by both consumers:
  `ρ(ζ) ≤ |z−ζ| ⟹ ρ(z) ≤ A₂ ρ(ζ) (|z−ζ|/ρ(ζ))^{1−δ₂}`, with `1 ≤ A₂`, `0 < δ₂ ≤ 1/2`.

**Deviations from §4 / the constants table §3** (all constants still depend only on `Cd`):
- §4.1.9 `measure_closedBall_eq` is `OC.IsLocDoublingM.measure_closedBall` directly (same argument inside OC).
- §4.1.11 `tendsto_measure_ball_atTop`: instead of Bernoulli, `q^k → ∞` for `q = 1 + Cd⁻³ > 1`
  (`ENNReal.tendsto_pow_atTop_nhds_top_iff`), times `μ(B(z,1)) ≠ 0` (`ENNReal.Tendsto.mul_const`), then monotonicity
  on `[2^k, ∞)` (`ENNReal.tendsto_nhds_top_iff_nnreal`).
- §4.3.1 `measure_ball_le_rpow`: `k = ⌈logb 2 (R/r)⌉₊` and `B(z',R) ⊆ B(z, 2^{k+1} r)` (the arrangement of
  `OC.IsLocDoublingM.measure_ball_le_rpow`); same constants `A_up = D²`, `s = logb 2 D`, `D = max Cd 2`.
- §4.3.2 `rpow_le_measure_ball`: **the geometric step 1 (`r ≤ R` from the inclusion) is not needed**: if `R < r`
  then `(R/r)^δ ≤ 1` and the inclusion itself gives `μ(B(z,r)) ≤ μ(B(z',R)) ≤ A μ(B(z',R))` (`A ≥ 1`); `R > 0`
  because `z ∈ B(z',R)`. The reverse-doubling exponent is `δ₀ = logb 2 (1 + D⁻³)` with `D = max Cd 2` (reverse
  doubling of `h.mono` at constant `D`), instead of `logb 2 (1 + (max Cd 1)⁻³)`; `A_low = 2D` as in §3.
- §4.3.3 `lemma1`: built from the *existential* constants `(A_up, s)`, `(A_low, δ₀)` of the two previous lemmas,
  `γ = min(1, 1/s, δ₀)`. Upper bound as in the blueprint. Lower bound simplified: since `q = r/r' ≥ 1` and
  `γ ≤ δ₀`, `q^γ ≤ q^{δ₀} ≤ (3q)^{δ₀} ≤ K Q` with `K = A_low · A_up 3^s` (the factor
  `μ(B(z,3r)) ≤ A_up 3^s μ(B(z,r))` comes from `measure_ball_le_rpow` instead of `D²`), hence
  `q ≤ K^{1/γ} Q^{1/γ}`; the two-case argument with `Q ≥ 1/K` is avoided. `A₁ = max(1, 2A_up^{1/s}, K^{1/γ})`.
- §4.3.4 `measure_rhoBall_bounds`: proved directly from `measure_ball_le_rpow` / `rpow_le_measure_ball` on the
  concentric discs `B(z,ρ(z))`, `B(z,rρ(z))` (not via `lemma1`); `γ = min(1, 1/s, δ₀)`, `A = max(A_up, A_low)`.
  The `min`/`max` are never evaluated: `min ≤ r^γ ≤ r^{δ₀}`, `r^s ≤ r^{1/γ} ≤ max` for `r ≥ 1`, and reversed for
  `r < 1`.
- §4.4.1 (L2\*): the auxiliary radius `τ₀` and its case split are replaced by a direct argument.
  `B(ζ,ρ(ζ)) ⊆ B(z,2d)` gives `μ(B(z,2d)) ≥ 1`, i.e. `ρ(z) ≤ 2d`; then `rpow_le_measure_ball` on that inclusion and
  `measure_ball_le_rpow` with the small disc `B(z,ρ(z))` (mass 1) give `y^{δ₀} ≤ K w^s` with `y = 2d/ρ(ζ) ≥ 2`,
  `w = 2d/ρ(z)`, `K = A_low A_up`; so `y^{δ₀/s} ≤ K^{1/s} w` and
  `ρ(z)/ρ(ζ) = y/w ≤ K^{1/s} y^{1−δ₀/s} ≤ K^{1/s} y^{1−δ₂} ≤ 2K^{1/s} (d/ρ(ζ))^{1−δ₂}`. Same `A₂ = 2(A_low A_up)^{1/s}`,
  `δ₂ = min(δ₀/s, 1/2)`.
- §4.4.3 `massRadius_comparison`: `A_c = max(2, A₂^{1/δ₂})` (equal to the table's value, since `A₂ ≤ A₂^{1/δ₂}`).
- §4.4.4 `corollary3`: from the existential constants `(A, δ, η)` of `massRadius_comparison`:
  `γ₃ = max(η, 1−δ)`, `A₃ = A 2^{γ₃}`.
- §4.4.6 `massRadius_smul_comparison`: **no case split on `c ≥ 1` / `c < 1`.** One key step — if `λ(B(z,r)) ≥ m`
  (real) and `A_low ≤ K^{δ₀} m` then `ρ_λ(z) ≤ K r`, by `rpow_le_measure_ball` for `B(z,r) ⊆ B(z,Kr)` — is applied
  to `λ = μ`, `r = ρ_{cμ}(z)`, `m = c⁻¹` and to `λ = cμ` (doubling with the same `Cd`, `smul`), `r = ρ_μ(z)`, `m = c`.
  With `K = (A_low max(c, c⁻¹))^{1/δ₀} ≥ 1` both hypotheses hold, giving `ρ_μ ≤ K ρ_{cμ}` and `ρ_{cμ} ≤ K ρ_μ`;
  `A = K`.

**Unused hypotheses of frozen statements:** none.

**[NOTEBOOK] candidates:** no new problem in the paper. The formal proofs confirm the items of §1 (Lemma 1 with
`r(D) ≥ r(D′)`, `γ ≤ 1` and constants depending only on `C_μ`; (4) for `0 < r ≤ 1`; (6) needs neither doubling nor
the reduction to the real line; Lemma 2 with the hypothesis on `ρ(ζ)` and its general form; Corollary 3 with `γ`
independent of `r`). One further simplification (S) for the proof of Lemma 2 (only cited in the paper, p. 869):
the reverse-doubling bound at the pair `B(ζ,ρ(ζ)) ⊆ B(z,2|z−ζ|)` and the doubling bound at the small disc
`B(z,ρ(z))`, both of mass 1, give `ρ(z)/ρ(ζ) ≲ (|z−ζ|/ρ(ζ))^{1−δ₀/s}` in two lines (see (L2\*) above).

**Blueprint sync.** `scripts/sync_blueprint_statements.py --check` now reports §5 of this document as out of date,
because §5 is the verbatim copy of the scaffold (with `sorry`). Regenerating it requires adding
`Doubling/Basic.lean` to `PROVED` in the script (left to the coordinator; note that the script elides only
`:= by` proofs, so the term-mode proofs of this file would still be shown).
