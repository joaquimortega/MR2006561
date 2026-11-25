# M21 — The metric `d_φ` and Lemma 4 (paper p. 869–870) — optional

**Lean file:** `MarcoMassanedaOrtega/Metric.lean` (imports `Doubling/Basic.lean`).

**Paper:** p. 869 (definition of `d_φ`, Lemma 4, the remark on ρ-separation), p. 870 (proof of Lemma 4).

**Statements covered:** definitions `segLength`, `polyLength`, `rhoDist`; `segLength_nonneg`, `rhoDist_nonneg`,
`rhoDist_le_segLength`, `rhoDist_self`, `rhoDist_comm`, `rhoDist_triangle`, `lemma4a`, `lemma4b`,
`isRhoSeparated_iff_rhoDist`.

**Depends on:**
- **M00** (`Defs.lean`, `Basic.lean`): uses `massRadius`, `IsRhoSeparated`, `IsDoublingMeasure`, `qdist`.
- **M02** (`Doubling/Basic.lean`): uses `massRadius_nonneg` (§2, §4.1; no hypothesis on `μ`),
  `IsDoublingMeasure.massRadius_pos` (§4.2–4.4), `continuous_massRadius_any` (§4.2, §4.3: continuity of
  the integrands; the formal proof uses this hypothesis-free form), `massRadius_comparison` (second inequality in §4.2,
  first inequality in §4.3).
- **Mathlib:** `intervalIntegral.integral_nonneg`, `intervalIntegral.integral_comp_sub_left`,
  `intervalIntegral.integral_mono_on`, `Continuous.integral_hasStrictDerivAt`,
  `image_le_of_deriv_right_le_deriv_boundary`, `DifferentiableAt.norm`, `norm_deriv_le_of_lipschitz`,
  `ciInf_le`, `le_ciInf`, `le_ciInf_add_ciInf`, `Function.Surjective.iInf_comp`, `List.reverse_cons`,
  `Real.rpow_le_rpow`, `Real.rpow_le_rpow_of_exponent_le`, `Real.mul_rpow`, `Real.rpow_add`.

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

## 5. Lean statements (verbatim copy of `MarcoMassanedaOrtega/Metric.lean`, proofs omitted)

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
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

/-! ## Elementary properties of polygonal lengths -/

theorem segLength_nonneg (μ : Measure ℂ) (a b : ℂ) : 0 ≤ segLength μ a b :=
  mul_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg zero_le_one
    fun _ _ ↦ inv_nonneg.2 (massRadius_nonneg μ _))

private theorem polyLength_nonneg (μ : Measure ℂ) : ∀ L : List ℂ, 0 ≤ polyLength μ L
  | a :: b :: l => add_nonneg (segLength_nonneg μ a b) (polyLength_nonneg μ (b :: l))
  | [] => by simp [polyLength]
  | [_] => by simp [polyLength]

private theorem bddBelow_polyLength (μ : Measure ℂ) (z ζ : ℂ) :
    BddBelow (range fun l : List ℂ ↦ polyLength μ (z :: (l ++ [ζ]))) :=
  ⟨0, by rintro _ ⟨l, rfl⟩; exact polyLength_nonneg μ _⟩

private theorem rhoDist_le_polyLength (μ : Measure ℂ) (z ζ : ℂ) (l : List ℂ) :
    rhoDist μ z ζ ≤ polyLength μ (z :: (l ++ [ζ])) :=
  ciInf_le (bddBelow_polyLength μ z ζ) l

theorem rhoDist_nonneg (μ : Measure ℂ) (z ζ : ℂ) : 0 ≤ rhoDist μ z ζ :=
  le_ciInf fun _ ↦ polyLength_nonneg μ _

theorem rhoDist_le_segLength (μ : Measure ℂ) (z ζ : ℂ) : rhoDist μ z ζ ≤ segLength μ z ζ := by
  …

theorem rhoDist_self (μ : Measure ℂ) (z : ℂ) : rhoDist μ z z = 0 :=
  le_antisymm ((rhoDist_le_segLength μ z z).trans_eq (by simp [segLength]))
    (rhoDist_nonneg μ z z)

/-- `segLength` is symmetric (substitution `t ↦ 1 - t`). -/
private theorem segLength_comm (μ : Measure ℂ) (a b : ℂ) :
    segLength μ a b = segLength μ b a := by
  …

/-- Concatenation of polygonal paths at a common vertex. -/
private theorem polyLength_append (μ : Measure ℂ) (w : ℂ) (B : List ℂ) :
    ∀ A : List ℂ, polyLength μ (A ++ [w]) + polyLength μ (w :: B) = polyLength μ (A ++ w :: B)
  | [] => by simp [polyLength]
  | [a] => by simp [polyLength]
  | a :: b :: A => by
    have h := polyLength_append μ w B (b :: A)
    simp only [List.cons_append, polyLength] at h ⊢
    linarith

private theorem polyLength_reverse (μ : Measure ℂ) :
    ∀ L : List ℂ, polyLength μ L.reverse = polyLength μ L
  | [] => rfl
  | [_] => rfl
  | a :: b :: L => by
    have h1 := polyLength_reverse μ (b :: L)
    have h2 := polyLength_append μ b [a] L.reverse
    have h3 : (a :: b :: L).reverse = L.reverse ++ b :: [a] := by simp
    rw [h3, ← h2, ← List.reverse_cons, h1]
    simp only [polyLength, segLength_comm μ b a]
    ring

theorem rhoDist_comm (μ : Measure ℂ) (z ζ : ℂ) : rhoDist μ z ζ = rhoDist μ ζ z := by
  …

theorem rhoDist_triangle (μ : Measure ℂ) (z w ζ : ℂ) :
    rhoDist μ z ζ ≤ rhoDist μ z w + rhoDist μ w ζ := by
  …

/-! ## The radial potential: lower bound for `d_φ` (blueprint §4.3) -/

/-- For a continuous `g ≥ 0` with `g(|w - z|) ≤ ρ(w)⁻¹`, the potential
`G(s) = ∫₀ˢ g` satisfies `G(|b - z|) - G(|a - z|) ≤ segLength μ a b`. -/
private theorem sub_le_segLength {μ : Measure ℂ} (hρ : ∀ w, 0 < massRadius μ w) {z : ℂ}
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ u, 0 ≤ g u)
    (hgρ : ∀ w, g ‖w - z‖ ≤ (massRadius μ w)⁻¹) (a b : ℂ) :
    (∫ u in (0 : ℝ)..‖b - z‖, g u) - ∫ u in (0 : ℝ)..‖a - z‖, g u ≤ segLength μ a b := by
  …

/-- Telescoping the segment bound along a polygonal path. -/
private theorem sub_le_polyLength {μ : Measure ℂ} (F : ℂ → ℝ)
    (hF : ∀ a b, F b - F a ≤ segLength μ a b) :
    ∀ (l : List ℂ) (a c : ℂ), F c - F a ≤ polyLength μ (a :: (l ++ [c]))
  | [], a, c => by simpa [polyLength] using hF a c
  | b :: l, a, c => by
    have h1 := sub_le_polyLength F hF l b c
    have h2 := hF a b
    simp only [List.cons_append, polyLength] at h1 ⊢
    linarith

private theorem integral_le_rhoDist {μ : Measure ℂ} (hρ : ∀ w, 0 < massRadius μ w) {z : ℂ}
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ u, 0 ≤ g u)
    (hgρ : ∀ w, g ‖w - z‖ ≤ (massRadius μ w)⁻¹) (ζ : ℂ) :
    ∫ u in (0 : ℝ)..‖ζ - z‖, g u ≤ rhoDist μ z ζ := by
  …

/-- The lower bound (L) and the upper bound (U) of blueprint §4.2–4.3, for the constants of
`massRadius_comparison`: with `q = |z - ζ|/ρ(z)`,
`q / (A (1 + q)^{1-δ}) ≤ d_φ(z, ζ) ≤ A q (1 + q)^η`. -/
private theorem rhoDist_bounds {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {A δ η : ℝ} (hA : 1 ≤ A) (hδ1 : δ < 1) (hη : 0 < η)
    (hcomp : ∀ z ζ : ℂ, massRadius μ ζ ≤ A * massRadius μ z * (1 + qdist μ z ζ) ^ (1 - δ) ∧
      massRadius μ z ≤ A * massRadius μ ζ * (1 + qdist μ z ζ) ^ η) (z ζ : ℂ) :
    qdist μ z ζ / (A * (1 + qdist μ z ζ) ^ (1 - δ)) ≤ rhoDist μ z ζ ∧
      rhoDist μ z ζ ≤ A * qdist μ z ζ * (1 + qdist μ z ζ) ^ η := by
  …

/-! ## Lemma 4 -/

/-- **Lemma 4(a)** (p. 869): at bounded scale, `d_φ(z, ζ) ≃ |z - ζ|/ρ(z)`:
for every `r` there is `C` (depending on `Cd`, `r`) with
`C⁻¹ |z-ζ|/ρ(z) ≤ d_φ(z,ζ) ≤ C |z-ζ|/ρ(z)` if `|z - ζ| ≤ rρ(z)`. -/
theorem lemma4a (Cd : ℝ≥0) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ,
      dist z ζ ≤ r * massRadius μ z →
        C⁻¹ * qdist μ z ζ ≤ rhoDist μ z ζ ∧ rhoDist μ z ζ ≤ C * qdist μ z ζ := by
  …

/-- **Lemma 4(b)** (p. 869), corrected: there is `δ ∈ (0, 1)` (depending on `Cd`) such that for
every `r > 0`, `C⁻¹ (|z-ζ|/ρ(z))^δ ≤ d_φ(z,ζ) ≤ C (|z-ζ|/ρ(z))^{1/δ}` if `|z - ζ| > rρ(z)`.
The paper prints the upper exponent `2 - δ`, which is false in general (NOTEBOOK; for
`μ = |z|^{10} dm` and `z = 0`, `d_φ(0, ζ) ≃ |ζ|^6`). -/
theorem lemma4b (Cd : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ, r * massRadius μ z < dist z ζ →
        C⁻¹ * qdist μ z ζ ^ δ ≤ rhoDist μ z ζ ∧ rhoDist μ z ζ ≤ C * qdist μ z ζ ^ (1 / δ) := by
  …

/-- (p. 869, after Lemma 4): `Λ` is `ρ`-separated iff `inf_{λ ≠ λ'} d_φ(λ, λ') > 0`. -/
theorem isRhoSeparated_iff_rhoDist {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd)
    (Λ : Set ℂ) :
    IsRhoSeparated μ Λ ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → ε ≤ rhoDist μ a b := by
  …

end MMO
```

## 6. Implementation notes

- Low priority (optional module). Only the library root `MarcoMassanedaOrtega.lean` imports `Metric.lean`.
- The right derivative of `t ↦ ‖γ(t) − z‖` at a zero of `γ(t) − z` is the only non-smooth point; alternatively apply
  the mean-value argument on the two subintervals where `γ(t) ≠ z` and use continuity.
- `polyLength` is defined by structural recursion with the pattern `a :: b :: l`; the concatenation and reversal lemmas
  are proved by induction on the first list.

### 6.1 The formal proof (implementation, 2026-11-04)

**Status.** All nine statements are proved; `Metric.lean` has no `sorry` and builds without warnings. `#print axioms`
of every statement: only `propext, Classical.choice, Quot.sound` (M02 is sorry-free). No unused hypotheses in the
frozen statements.

**Auxiliary lemmas** (all `private`, in `Metric.lean`):
- list API: `polyLength_nonneg`, `bddBelow_polyLength`, `rhoDist_le_polyLength` (`ciInf_le`),
  `segLength_comm` (substitution `t ↦ 1 − t`), `polyLength_append`
  (`polyLength (A ++ [w]) + polyLength (w :: B) = polyLength (A ++ w :: B)`; the only induction needed: it gives the
  triangle inequality and, with `B = [a]`, the step of `polyLength_reverse`);
- (L): `sub_le_segLength` (the segment claim of §4.3 for an arbitrary continuous `g ≥ 0` with
  `g(|w − z|) ≤ ρ(w)⁻¹` and `G = ∫₀ g`; only the one-sided bound `G(|b−z|) − G(|a−z|) ≤ segLength μ a b` is proved,
  which is all the telescoping needs), `sub_le_polyLength` (telescoping, induction on the list),
  `integral_le_rhoDist` (`G(|ζ − z|) ≤ rhoDist μ z ζ`);
- `rhoDist_bounds`: (L) and (U) together, with the constants `A, δ, η` and the two inequalities of
  `massRadius_comparison` as explicit hypotheses (so that `lemma4a`, `lemma4b` take them from one `obtain`).

**Deviations from §4 (all minor).**
- The envelope is `U(u) = Aρ(z)(1 + |u|/ρ(z))^{1−δ_c}` (with `|u|`), continuous and positive on all of `ℝ`, so
  `Continuous.integral_hasStrictDerivAt` gives `G' = 1/U` everywhere; the same lemma differentiates
  `B(t) = G(|a−z|) + |b−a| ∫₀ᵗ ρ(γ(u))⁻¹ du`. The fencing theorem used is the scalar one-sided
  `image_le_of_deriv_right_le_deriv_boundary` (instead of the norm version).
- Right derivative of `φ(t) = |γ(t) − z|`: at `γ(t) ≠ z`, `DifferentiableAt.norm` gives a derivative, bounded by
  `|b − a|` via `norm_deriv_le_of_lipschitz` (`φ` is `|b−a|`-Lipschitz); no inner-product formula is needed. At
  `γ(t) = z`, `φ(s) = (s − t)|b − a|` on `[t, ∞)` (`HasDerivWithinAt.congr_of_mem`).
- `G(d) ≥ d/U(d)` by `intervalIntegral.integral_mono_on` against the constant `1/U(d)`.
- `lemma4b`: `δ := min(δ_c, 1/(1+η))` (the `1/2` of §3 is not needed, `δ ≤ δ_c < 1`), and
  `C := A(1 + 1/r)^{1/δ}` for both bounds. Both bounds use `1 + q ≤ (1 + 1/r) q` (from `q > r`), with no case split:
  lower, `A(1+q)^{1−δ_c} ≤ A(1+q)^{1−δ} ≤ A(1+1/r)^{1−δ} q^{1−δ} ≤ C q^{1−δ}` and `q/q^{1−δ} = q^δ`;
  upper, `A q (1+q)^η ≤ A(1+q)^{1+η} ≤ A(1+q)^{1/δ} ≤ C q^{1/δ}`.
- `isRhoSeparated_iff_rhoDist` (⇒) uses the lower bound of `lemma4b` at `r = δ₀/2` (`q ≥ δ₀` gives
  `rhoDist ≥ C⁻¹ δ₀^δ`) instead of the monotonicity of `q ↦ q/(1+q)^{1−δ_c}`.

No new mistakes or gaps in the paper were found beyond the [NOTEBOOK] items of §1.
