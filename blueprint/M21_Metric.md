# M21 — The metric `d_φ` and Lemma 4 (paper p. 869–870) — optional

**Lean file:** `MarcoMassanedaOrtega/Metric.lean` (imports `Doubling/Basic.lean`).

**Paper:** p. 869 (definition of `d_φ`, Lemma 4, the remark on ρ-separation), p. 870 (proof of Lemma 4).

**Statements covered:** definitions `segLength`, `polyLength`, `rhoDist`; `segLength_nonneg`, `rhoDist_nonneg`,
`rhoDist_le_segLength`, `rhoDist_self`, `rhoDist_comm`, `rhoDist_triangle`, `lemma4a`, `lemma4b`,
`isRhoSeparated_iff_rhoDist`.

**Depends on:**
- **M00** (`Defs.lean`, `Basic.lean`): uses `massRadius`, `IsRhoSeparated`, `IsDoublingMeasure`, `qdist`.
- **M02** (`Doubling/Basic.lean`): uses `massRadius_nonneg` (§2, §4.1; no hypothesis on `μ`),
  `IsDoublingMeasure.massRadius_pos` (§4.2–4.4), `IsDoublingMeasure.continuous_massRadius` (§4.2, §4.3: continuity of
  the integrands), `massRadius_comparison` (second inequality in §4.2, first inequality in §4.3).
- **Mathlib:** `intervalIntegral.integral_nonneg`, `intervalIntegral.integral_comp_sub_left`,
  `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_hasDerivAt_right`,
  `image_norm_le_of_norm_deriv_right_le_deriv_boundary`, `ciInf_le`, `le_ciInf`, `List.reverse_cons`,
  `Real.rpow_le_rpow`, `Real.rpow_le_rpow_of_exponent_le`.

**Used by:** nobody (README §2.5: the project works with `qdist`). It documents that the replacement of `d_φ` by
`qdist` is harmless and records the error in Lemma 4(b).

---

## 1. The paper

"It will be convenient to express some of the results in terms of the distance `d_φ` induced by the metric
`ρ^{−2}(z) dz ⊗ dz̄`."

**Lemma 4.** "There exists δ ∈ (0,1) such that for every r > 0 there exists C_r > 0 such that
(a) `C_r⁻¹ |z−ζ|/ρ(z) ≤ d_φ(z,ζ) ≤ C_r |z−ζ|/ρ(z)` if `|z−ζ| ≤ rρ(z)`;
(b) `C_r⁻¹ (|z−ζ|/ρ(z))^δ ≤ d_φ(z,ζ) ≤ C_r (|z−ζ|/ρ(z))^{2−δ}` if `|z−ζ| > rρ(z)`.
This shows, in particular, that a sequence Λ is ρ-separated if and only if there exists δ > 0 such that
`inf_{λ≠λ'} d_φ(λ,λ') > δ`."

*Proof.* "By definition `d_φ(z,ζ) = inf ∫_0^1 |γ'(t)| ρ^{−1}(γ(t)) dt`, where the infimum is taken over all piecewise
C¹ curves γ : [0,1] → ℂ with γ(0) = z and γ(1) = ζ. The lower inequalities are contained in [C, Lemma 3.1] and its
proof. The upper estimate in case (a) is immediate from Corollary 3. In case (b) take γ(t) = z + t(ζ−z) and use
Lemma 2; then `d_φ(z,ζ) ≤ |ζ−z| ∫_0^1 dt/ρ(γ(t)) ≲ ∫_0^1 (t|ζ−z|)^{1−δ}/(ρ(z))^{2−δ} dt ≲ (|z−ζ|/ρ(z))^{2−δ}`."

### Issues found

- **[NOTEBOOK] (E) Lemma 4(b), upper bound: false as printed.** Counterexample: `μ = Δφ = |w|^{10} dm` (doubling;
  `φ = c|w|^{12}`). For `|w| ≥ 1`, `ρ(w) ≃ |w|^{−5}`, and `ρ(0) ≃ 1`. Every curve from `0` to `ζ` crosses the annuli
  `{s ≤ |w| ≤ s + ds}`, so `d_φ(0,ζ) ≳ ∫_1^{|ζ|} s^5 ds ≃ |ζ|^6`, while the printed bound gives
  `d_φ(0,ζ) ≲ (|ζ|/ρ(0))^{2−δ} ≲ |ζ|^2`. In general `d_φ(z,ζ)` can grow like any power of `|z−ζ|/ρ(z)` (take
  `|w|^a dm` with `a` large; the doubling constant grows with `a`), so **no exponent below an exponent depending on
  `C_μ` is possible**. The proof applies Lemma 2 to the pair `(z, γ(t))`, which bounds `ρ(z)/ρ(γ(t))` by a power of
  `|z−γ(t)|/ρ(γ(t))` — with `ρ(γ(t))`, not `ρ(z)`, in the denominator — and the middle term also drops a factor
  `|ζ−z|`. Done correctly the same method gives the exponent `1/δ` (§4.4): **corrected (b):**
  `C_r⁻¹ (|z−ζ|/ρ(z))^δ ≤ d_φ(z,ζ) ≤ C_r (|z−ζ|/ρ(z))^{1/δ}` for `|z−ζ| > rρ(z)`, with `δ ∈ (0,1)` depending only on
  `C_μ`. Consequences: none. Every later use of Lemma 4(b) is either the lower bound or "for m large enough", where a
  polynomial upper bound suffices (NOTEBOOK N-03). *Confirmed independently: `fixed/SOURCE_DIFFERENCES.md` B1
  (with the example `φ = |z|^6`, `d_φ(0,ζ) ≃ |ζ|^3`).*
- **[NOTEBOOK] (S) The lower bounds** are attributed to [Chr91, Lemma 3.1] "and its proof". A self-contained proof
  (§4.3) needs only the upper envelope `ρ(w) ≤ U(|w−z|)` from Lemma 2 / `massRadius_comparison` and a radial
  "potential" `G(|w − z|)` with `G' = 1/U`; it gives the single inequality
  `d_φ(z,ζ) ≥ q/(A(1+q)^{1−δ})`, `q = |z−ζ|/ρ(z)`, which contains both lower bounds (a) and (b).
- **[NOTEBOOK] (S) Constants.** `δ` depends only on `C_μ`, and `C_r` only on `C_μ` and `r`; for (a), `C_r` can be taken
  `A(1 + max(r,1))^{max(η, 1−δ)}`.

## 2. Design decisions

1. **Polygonal paths.** `d_φ` is defined as the infimum over polygonal paths (lists of vertices) of the sum of the
   `ρ`-lengths of the segments, `segLength μ a b = |b − a| ∫_0^1 ρ(a + t(b−a))^{−1} dt`. For continuous `ρ > 0` this
   equals the infimum over piecewise `C¹` curves (approximate a `C¹` curve uniformly, with tangents, by inscribed
   polygons; `ρ^{−1}` is uniformly continuous on a neighbourhood of the curve). We do not prove this equality; Lemma 4 is
   proved for our definition directly, and its proof (§4.3) works verbatim for any rectifiable curve.
2. `rhoDist μ z ζ := ⨅ l : List ℂ, polyLength μ (z :: (l ++ [ζ]))` is a real `iInf`; the family is bounded below by `0`
   (every `segLength ≥ 0` since `massRadius ≥ 0` always, `massRadius_nonneg`), so `ciInf_le` / `le_ciInf` apply. No junk issues: the
   definitions make sense for every measure.
3. **Lemma 4 is stated uniformly** (constants depending on `Cd`, and on `r`), with the corrected upper exponent in (b).
   Lemma 4(a) is stated for every `r : ℝ` (for `r ≤ 0` the hypothesis forces `z = ζ` or is void, and the statement
   still holds), so no positivity hypothesis on `r` (it would be an unused variable).

## 3. Constants

`A, δ_c, η` from `massRadius_comparison` (`A ≥ 1`), `R := max r 1`.

| statement | constant |
|---|---|
| (L) lower bound | `rhoDist μ z ζ ≥ q / (A (1+q)^{1−δ_c})` |
| (U) upper bound | `rhoDist μ z ζ ≤ A q (1+q)^η` |
| `lemma4a` | `C = A (1+R)^{max(η, 1−δ_c)}` |
| `lemma4b` | `δ = min(δ_c, 1/(1+η), 1/2)`; `C = max(c_r⁻¹, C'_r)` with `c_r`, `C'_r` explicit in §4.4 |

## 4. Detailed proofs

Fix `μ` with `IsDoublingMeasure μ Cd`; `ρ` is continuous and positive (`h.continuous_massRadius`, `h.massRadius_pos`).

### 4.1 Elementary properties

- **`segLength_nonneg`:** `‖b−a‖ ≥ 0` and `∫_0^1 ρ(…)⁻¹ ≥ 0` (`intervalIntegral.integral_nonneg`, `ρ ≥ 0` by
  `massRadius_nonneg μ`, M02); no hypothesis on μ. **`polyLength ≥ 0`** by induction on the list.
- **`rhoDist_nonneg`:** `le_ciInf` (the index type `List ℂ` is nonempty).
- **`rhoDist_le_segLength`:** the list `l = []` gives `polyLength μ [z, ζ] = segLength μ z ζ + polyLength μ [ζ] =
  segLength μ z ζ + 0`; `ciInf_le` with the lower bound `0`.
- **`rhoDist_self`:** `0 ≤ rhoDist μ z z ≤ segLength μ z z = ‖z − z‖ · … = 0`.
- **`rhoDist_comm`:** (i) `segLength μ a b = segLength μ b a`: `‖b − a‖ = ‖a − b‖` and the substitution `t ↦ 1 − t`
  (`intervalIntegral.integral_comp_sub_left` with `d = 1`), since `b + (1−t)(a−b) = a + t(b−a)`. (ii)
  `polyLength μ L.reverse = polyLength μ L` by induction (`List.reverse_cons`, a lemma
  `polyLength (L ++ [x, y]) = polyLength (L ++ [x]) + segLength x y`). (iii) `(z :: (l ++ [ζ])).reverse =
  ζ :: (l.reverse ++ [z])`, so the two families of path lengths are the same up to the bijection `l ↦ l.reverse`;
  apply `le_antisymm` with `ciInf_le` both ways.
- **`rhoDist_triangle`:** concatenation: `polyLength μ (A ++ [w]) + polyLength μ (w :: B) = polyLength μ (A ++ w :: B)`
  (induction on `A`). For lists `l₁, l₂`, with `A = z :: l₁` and `B = l₂ ++ [ζ]`, the right side is the length of the
  path `z :: ((l₁ ++ w :: l₂) ++ [ζ])`. Hence `rhoDist μ z ζ ≤ P₁(l₁) + P₂(l₂)` for all `l₁, l₂`; take infima one at a
  time (`le_ciInf` applied to `rhoDist − P₂(l₂) ≤ P₁(l₁)`, then to the second variable).

### 4.2 Upper bound (U)

Let `q := qdist μ z ζ = d/ρ(z)` and `γ(t) := z + t(ζ − z)`, `|z − γ(t)| = t d`. The second inequality of
`massRadius_comparison` at `(z, γ(t))`: `ρ(z) ≤ A ρ(γ(t)) (1 + t q)^η`, so `ρ(γ(t))^{−1} ≤ A (1+tq)^η / ρ(z) ≤
A (1+q)^η/ρ(z)`. Integrating (`intervalIntegral.integral_mono_on`): `rhoDist ≤ segLength μ z ζ ≤ d · A(1+q)^η/ρ(z) =
A q (1+q)^η`.

### 4.3 Lower bound (L)

Fix `z`. Let `U(u) := A ρ(z)(1 + u/ρ(z))^{1−δ_c}` for `u ≥ 0`; it is continuous, increasing, `≥ Aρ(z) > 0`, and
`ρ(w) ≤ U(|w − z|)` for all `w` (first inequality of `massRadius_comparison` at `(z, w)`). Let
`G(s) := ∫_0^s du/U(u)` (`s ≥ 0`), so `G` is `C¹` on `[0,∞)` with `G' = 1/U` (`intervalIntegral.integral_hasDerivAt_right`),
increasing, and **`G(s) ≥ s/U(s)`** (the integrand is `≥ 1/U(s)` on `[0,s]`).

*Claim:* for every segment `[a, b]`, `|G(|b−z|) − G(|a−z|)| ≤ segLength μ a b`.
Proof. Let `γ(t) = a + t(b−a)`, `φ(t) := |γ(t) − z|`, `g(t) := G(φ(t)) − G(φ(0))` on `[0,1]`. `φ` has a right derivative
`φ'_+(t)` at every `t` with `|φ'_+(t)| ≤ |b − a|`: where `γ(t) ≠ z` it is differentiable (norm of a nonvanishing affine
map) with `|φ'(t)| ≤ |b−a|`; at the (at most one, if `b ≠ a`) `t` with `γ(t) = z`, `φ(t + h) = h|b−a|` for `h ≥ 0`, so
`φ'_+(t) = |b−a|`. Hence `g` has right derivative `g'_+(t) = G'(φ(t)) φ'_+(t)` with
`|g'_+(t)| ≤ |b−a|/U(φ(t)) ≤ |b−a|/ρ(γ(t))`. Let `B(t) := |b−a| ∫_0^t ρ(γ(u))^{−1} du`: continuous with derivative
`|b−a| ρ(γ(t))^{−1}` (FTC; the integrand is continuous). `image_norm_le_of_norm_deriv_right_le_deriv_boundary`
(with `‖g(0)‖ = 0 = B(0)`) gives `|g(1)| ≤ B(1) = segLength μ a b`.

*Telescoping:* for a path `z = z₀, …, z_{n+1} = ζ`,
`polyLength ≥ ∑ |G(|z_{i+1} − z|) − G(|z_i − z|)| ≥ G(|ζ − z|) − G(0) = G(d)`. Taking the infimum,
`rhoDist μ z ζ ≥ G(d) ≥ d/U(d) = q/(A(1+q)^{1−δ_c})`. **(L)**

### 4.4 Lemma 4

**`lemma4a`** (any `r`; `R := max r 1`). If `d ≤ rρ(z)` then `q ≤ R`.
- Lower: `(1+q)^{1−δ_c} ≤ (1+R)^{1−δ_c}`, so by (L) `rhoDist ≥ q/(A(1+R)^{1−δ_c})`.
- Upper: by (U) `rhoDist ≤ A(1+R)^η q`.
`C := A(1+R)^{max(η,1−δ_c)}` works for both (`A ≥ 1`, `1 + R ≥ 1`).

**`lemma4b`** (`δ := min(δ_c, 1/(1+η), 1/2) ∈ (0,1)`). Let `r > 0` and `q > r`.
- Lower: `q/(1+q)^{1−δ_c} = q^{δ_c} (q/(1+q))^{1−δ_c} ≥ q^{δ_c} (r/(1+r))^{1−δ_c}` (`x ↦ x/(1+x)` increasing). And
  `q^{δ_c} ≥ min(1, r^{δ_c − δ}) q^{δ}` (for `q ≥ 1`, `q^{δ_c} ≥ q^δ`; for `r < q < 1`,
  `q^{δ_c} = q^δ q^{δ_c−δ} ≥ q^δ r^{δ_c−δ}`). So `rhoDist ≥ c_r q^δ` with
  `c_r := A⁻¹ (r/(1+r))^{1−δ_c} min(1, r^{δ_c−δ})`.
- Upper: `1 + q ≤ (1 + 1/r) q`, so by (U) `rhoDist ≤ A (1+1/r)^η q^{1+η}`, and `1+η ≤ 1/δ` gives
  `q^{1+η} ≤ max(1, r^{1+η−1/δ}) q^{1/δ}` (same case split). So `rhoDist ≤ C'_r q^{1/δ}`.
- `C := max(c_r⁻¹, C'_r)`. The hypothesis `0 < r` is needed (for `r ≤ 0` the lower bound would claim
  `rhoDist ≳ q^δ` for small `q`, contradicting (U)).

**`isRhoSeparated_iff_rhoDist`.** (⇒) If `|a − b| ≥ δ₀ max(ρ(a),ρ(b))` then `q = qdist μ a b ≥ δ₀`, and by (L),
monotone in `q` (`q/(1+q)^{1−δ_c} = q^{δ_c}(q/(1+q))^{1−δ_c}`), `rhoDist μ a b ≥ ε := δ₀/(A(1+δ₀)^{1−δ_c}) > 0`.
(⇐) Let `rhoDist μ a b ≥ ε` for `a ≠ b`. With `C₁` from `lemma4a` at `r = 1`: if `qdist μ a b ≤ 1` then
`ε ≤ C₁ qdist μ a b`; so `qdist μ a b ≥ min(1, ε/C₁)`, i.e. `|a−b| ≥ min(1, ε/C₁) ρ(a)`. By `rhoDist_comm` the same
holds with `ρ(b)`. So Λ is ρ-separated with `δ₀ := min(1, ε/C₁)`.

## 5. Lean statements (verbatim copy of `MarcoMassanedaOrtega/Metric.lean`)

```lean
import MarcoMassanedaOrtega.Doubling.Basic

/-!
# M21 — The metric `d_φ` and Lemma 4 (paper, p. 869)

The paper's distance `d_φ` is the path metric of `ρ⁻² dz ⊗ dz̄`,
`d_φ(z, ζ) = inf ∫₀¹ |γ'(t)| ρ(γ(t))⁻¹ dt` over piecewise `C¹` curves from `z` to `ζ`.  We take
the infimum over **polygonal** paths (finite lists of vertices), which gives the same value for
continuous `ρ > 0` and avoids reparametrisation and concatenation of `C¹` curves.

The rest of the project does not use `d_φ` (blueprint README §2.5): every statement is phrased
with `qdist μ z ζ = |z - ζ|/ρ(z)`.  This module records the comparison (Lemma 4), with the upper
exponent of Lemma 4(b) corrected (NOTEBOOK: the printed exponent `2 - δ` is false).
See `blueprint/M21_Metric.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-- The `ρ`-length of the segment `[a, b]`: `|b - a| ∫₀¹ ρ(a + t(b - a))⁻¹ dt`. -/
def segLength (μ : Measure ℂ) (a b : ℂ) : ℝ :=
  ‖b - a‖ * ∫ t in (0 : ℝ)..1, (massRadius μ (a + (t : ℂ) * (b - a)))⁻¹

/-- The `ρ`-length of the polygonal path through the vertices of a list. -/
def polyLength (μ : Measure ℂ) : List ℂ → ℝ
  | a :: b :: l => segLength μ a b + polyLength μ (b :: l)
  | _ => 0

/-- The distance `d_φ(z, ζ)` (with `Δφ = μ`): the infimum of the `ρ`-lengths of the polygonal
paths `z = z₀, z₁, …, z_n, z_{n+1} = ζ`. -/
def rhoDist (μ : Measure ℂ) (z ζ : ℂ) : ℝ :=
  ⨅ l : List ℂ, polyLength μ (z :: (l ++ [ζ]))

theorem segLength_nonneg (μ : Measure ℂ) (a b : ℂ) : 0 ≤ segLength μ a b := sorry

theorem rhoDist_nonneg (μ : Measure ℂ) (z ζ : ℂ) : 0 ≤ rhoDist μ z ζ := sorry

theorem rhoDist_le_segLength (μ : Measure ℂ) (z ζ : ℂ) : rhoDist μ z ζ ≤ segLength μ z ζ := sorry

theorem rhoDist_self (μ : Measure ℂ) (z : ℂ) : rhoDist μ z z = 0 := sorry

theorem rhoDist_comm (μ : Measure ℂ) (z ζ : ℂ) : rhoDist μ z ζ = rhoDist μ ζ z := sorry

theorem rhoDist_triangle (μ : Measure ℂ) (z w ζ : ℂ) :
    rhoDist μ z ζ ≤ rhoDist μ z w + rhoDist μ w ζ := sorry

/-- **Lemma 4(a)** (p. 869): at bounded scale, `d_φ(z, ζ) ≃ |z - ζ|/ρ(z)`:
for every `r` there is `C` (depending on `Cd`, `r`) with
`C⁻¹ |z-ζ|/ρ(z) ≤ d_φ(z,ζ) ≤ C |z-ζ|/ρ(z)` if `|z - ζ| ≤ rρ(z)`. -/
theorem lemma4a (Cd : ℝ≥0) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ,
      dist z ζ ≤ r * massRadius μ z →
        C⁻¹ * qdist μ z ζ ≤ rhoDist μ z ζ ∧ rhoDist μ z ζ ≤ C * qdist μ z ζ := sorry

/-- **Lemma 4(b)** (p. 869), corrected: there is `δ ∈ (0, 1)` (depending on `Cd`) such that for
every `r > 0`, `C⁻¹ (|z-ζ|/ρ(z))^δ ≤ d_φ(z,ζ) ≤ C (|z-ζ|/ρ(z))^{1/δ}` if `|z - ζ| > rρ(z)`.
The paper prints the upper exponent `2 - δ`, which is false in general (NOTEBOOK; for
`μ = |z|^{10} dm` and `z = 0`, `d_φ(0, ζ) ≃ |ζ|^6`). -/
theorem lemma4b (Cd : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ, r * massRadius μ z < dist z ζ →
        C⁻¹ * qdist μ z ζ ^ δ ≤ rhoDist μ z ζ ∧ rhoDist μ z ζ ≤ C * qdist μ z ζ ^ (1 / δ) :=
  sorry

/-- (p. 869, after Lemma 4): `Λ` is `ρ`-separated iff `inf_{λ ≠ λ'} d_φ(λ, λ') > 0`. -/
theorem isRhoSeparated_iff_rhoDist {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd)
    (Λ : Set ℂ) :
    IsRhoSeparated μ Λ ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → ε ≤ rhoDist μ a b := sorry

end MMO
```

## 6. Implementation notes

- Low priority (optional module). Only the library root `MarcoMassanedaOrtega.lean` imports `Metric.lean`.
- The right derivative of `t ↦ ‖γ(t) − z‖` at a zero of `γ(t) − z` is the only non-smooth point; alternatively apply
  the mean-value argument on the two subintervals where `γ(t) ≠ z` and use continuity.
- `polyLength` is defined by structural recursion with the pattern `a :: b :: l`; the concatenation and reversal lemmas
  are proved by induction on the first list.
