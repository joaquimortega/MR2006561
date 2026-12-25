/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Peak
import MarcoMassanedaOrtega.NoSampInt
import MarcoMassanedaOrtega.Regularization
import MarcoMassanedaOrtega.Inclusions.Estimates

/-!
# M14 — Inclusions between spaces of interpolating and sampling sequences
(paper, §4.3–4.4, pp. 897–901)

Blueprint: `blueprint/M14_Inclusions.md`.

* Division by simple zeros (`exists_differentiable_eq_mul_of_simple_zeros`).
* Synthesis `v ↦ ∑ v_a g_a` for families with fast decay (`synthesis`), peak families built from a
  dual family (`exists_peakFamily_of_dualFamily`), interpolation from a dual family
  (`isInterpolating_of_dualFamily`).
* **Lemma 34** (`lemma34`) and **Theorem 35** (`theorem35`), for general doubling weights.
* Sampling from a pointwise domination (`isSampling_of_forall_le_tsum`); a sampling set for
  `F^p` is a uniqueness set for `F^∞` (`IsSampling.isUniquenessSet_top`).
* **Theorem 36**: steps (a), (b) for regular weights (`theorem36a`, `theorem36b`, via the weak
  limits of M12–M13), step (c) for general doubling weights without duality (`theorem36c`), the
  regular form (`theorem36_regular`) and the main statement (`theorem36`, via the transfer of M08).

Imports: M09 (`theorem18`, `remark6`), M13 (Lemma 27(a), the interpolation constant, Corollary 32,
Proposition 28(a), Lemma 29, `IsUniquenessSet`), M08 (Theorem 14, transfer).  M13 must not import
this file (Theorem 31 and Corollary 32 are proved there without Theorems 35 and 36).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Division by simple zeros -/

/-- If `g` is entire with only simple zeros and `F` is entire and vanishes at the zeros of `g`,
then `F = Q g` with `Q` entire. -/
theorem exists_differentiable_eq_mul_of_simple_zeros {F g : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hg : Differentiable ℂ g) (hsimple : ∀ a, g a = 0 → deriv g a ≠ 0)
    (hFg : ∀ a, g a = 0 → F a = 0) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ ∀ z, F z = Q z * g z := by
  classical
  set Q : ℂ → ℂ := fun z ↦ if g z = 0 then deriv F z / deriv g z else F z / g z with hQ
  refine ⟨Q, fun z₀ ↦ ?_, fun z ↦ ?_⟩
  · by_cases hz₀ : g z₀ = 0
    · -- near a zero `a = z₀`: `Q = dslope F a / dslope g a`
      have hGd : Differentiable ℂ (dslope g z₀) :=
        differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2
          hg.differentiableOn)
      have hΦd : Differentiable ℂ (dslope F z₀) :=
        differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2
          hF.differentiableOn)
      have hGa : dslope g z₀ z₀ ≠ 0 := by rw [dslope_same]; exact hsimple z₀ hz₀
      have hev : ∀ᶠ z in 𝓝 z₀, dslope g z₀ z ≠ 0 :=
        hGd.continuous.continuousAt.eventually_ne hGa
      have heq : (fun z ↦ dslope F z₀ z / dslope g z₀ z) =ᶠ[𝓝 z₀] Q := by
        filter_upwards [hev] with z hz
        by_cases hza : z = z₀
        · subst hza
          simp only [hQ, hz₀, ↓reduceIte, dslope_same]
        · have hgz : g z = (z - z₀) * dslope g z₀ z := by
            have := sub_smul_dslope g z₀ z
            rw [hz₀, sub_zero, smul_eq_mul] at this
            exact this.symm
          have hFz : F z = (z - z₀) * dslope F z₀ z := by
            have := sub_smul_dslope F z₀ z
            rw [hFg z₀ hz₀, sub_zero, smul_eq_mul] at this
            exact this.symm
          have hz0 : z - z₀ ≠ 0 := sub_ne_zero.2 hza
          have hgz0 : g z ≠ 0 := by rw [hgz]; exact mul_ne_zero hz0 hz
          simp only [hQ, hgz0, ↓reduceIte]
          rw [hgz, hFz, mul_div_mul_left _ _ hz0]
      exact ((hΦd z₀).div (hGd z₀) hGa).congr_of_eventuallyEq heq.symm
    · have hev : ∀ᶠ z in 𝓝 z₀, g z ≠ 0 := hg.continuous.continuousAt.eventually_ne hz₀
      have heq : (fun z ↦ F z / g z) =ᶠ[𝓝 z₀] Q := by
        filter_upwards [hev] with z hz
        simp only [hQ, hz, ↓reduceIte]
      exact ((hF z₀).div (hg z₀) hz₀).congr_of_eventuallyEq heq.symm
  · by_cases hz : g z = 0
    · rw [hz, mul_zero, hFg z hz]
    · simp only [hQ, hz, ↓reduceIte]
      rw [div_mul_cancel₀ _ hz]

/-! ## Synthesis with families of fast decay -/

/-- `∑_a v_a g_a(b) = v_b` at `b ∈ Λ` when `g_a(b) = δ_{ab}` on `Λ`. -/
private theorem tsum_dual_eval {Λ : Set ℂ} {g : ℂ → ℂ → ℂ}
    (hgδ : ∀ a ∈ Λ, ∀ b ∈ Λ, g a b = if a = b then 1 else 0) (v : ℂ → ℂ) {b : ℂ} (hb : b ∈ Λ) :
    ∑' a : Λ, v a * g a b = v b := by
  rw [tsum_eq_single (⟨b, hb⟩ : Λ)]
  · simp [hgδ b hb b hb]
  · intro a ha
    have : (a : ℂ) ≠ b := fun h ↦ ha (Subtype.ext h)
    simp [hgδ a a.property b hb, this]

/-- Comparison of the peak bounds for `μ` and `(1 + ε) μ`: the decay of a peak family with
respect to `ρ_μ` transfers to `ρ_{(1+ε)μ}`, at the price of the factor `A^m`. -/
private theorem peakBound_smul {φ : ℂ → ℝ} {μ : Measure ℂ} {ε A C₁ : ℝ} {m : ℕ} {Λ : Set ℂ}
    {g : ℂ → ℂ → ℂ} (hA1 : 1 ≤ A) (hρ : ∀ a, 0 < massRadius μ a) (hC₁ : 0 ≤ C₁)
    (hA : ∀ a, A⁻¹ * massRadius μ a ≤ massRadius (ENNReal.ofReal (1 + ε) • μ) a)
    (hgb : ∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤
      C₁ * Real.exp ((1 + ε) * (φ z - φ a)) / (1 + (dist z a / massRadius μ a) ^ m)) :
    ∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤ (C₁ * A ^ m) *
      Real.exp ((1 + ε) * φ z - (1 + ε) * φ a) /
        (1 + (dist z a / massRadius (ENNReal.ofReal (1 + ε) • μ) a) ^ m) := by
  intro a ha z
  have h1 := Incl.inv_one_add_div_pow_le hA1 (hρ a) (hA a) (dist_nonneg (x := z) (y := a)) m
  calc ‖g a z‖ ≤ C₁ * Real.exp ((1 + ε) * (φ z - φ a)) /
        (1 + (dist z a / massRadius μ a) ^ m) := hgb a ha z
    _ = C₁ * Real.exp ((1 + ε) * (φ z - φ a)) *
        (1 / (1 + (dist z a / massRadius μ a) ^ m)) := by rw [mul_one_div]
    _ ≤ C₁ * Real.exp ((1 + ε) * (φ z - φ a)) *
        (A ^ m / (1 + (dist z a / massRadius (ENNReal.ofReal (1 + ε) • μ) a) ^ m)) := by
        gcongr
    _ = _ := by
        rw [show (1 + ε) * φ z - (1 + ε) * φ a = (1 + ε) * (φ z - φ a) by ring]
        ring

/-- Lemma 34, the individual peak functions: from the synthesis estimate applied to the
indicator of `{a}`. -/
private theorem lemma34_unit {ψ : ℂ → ℝ} {ν : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    {g : ℂ → ℂ → ℂ} {Cs : ℝ} (hp0 : p ≠ 0)
    (hsyn : ∀ v : ℂ → ℂ, seqNorm ψ p Λ v < ∞ →
      (∀ z, Summable fun a : Λ ↦ v a * g a z) ∧
      MemFock ψ ν p (fun z ↦ ∑' a : Λ, v a * g a z) ∧
      fockNorm ψ ν p (fun z ↦ ∑' a : Λ, v a * g a z) ≤ ENNReal.ofReal Cs * seqNorm ψ p Λ v) :
    ∀ a ∈ Λ, MemFock ψ ν p (g a) ∧
      fockNorm ψ ν p (g a) ≤ ENNReal.ofReal Cs * ENNReal.ofReal (Real.exp (-ψ a)) := by
  intro a ha
  have hga : (fun z ↦ ∑' b : Λ, (if (b : ℂ) = a then (1 : ℂ) else 0) * g b z) = g a := by
    funext z
    rw [tsum_eq_single (⟨a, ha⟩ : Λ)]
    · simp
    · intro b hb
      have : (b : ℂ) ≠ a := fun h ↦ hb (Subtype.ext h)
      simp [this]
  have hind : seqNorm ψ p Λ (fun b ↦ if b = a then 1 else 0) =
      ENNReal.ofReal (Real.exp (-ψ a)) := Incl.seqNorm_indicator hp0 ha
  obtain ⟨-, hmem, hnorm⟩ := hsyn (fun b ↦ if b = a then 1 else 0)
    (by rw [hind]; exact ENNReal.ofReal_lt_top)
  rw [hga] at hmem hnorm
  exact ⟨hmem, hind ▸ hnorm⟩

/-- Lemma 34, constants: `X ≤ K N` and `K ≤ C` give `C⁻¹ X ≤ N`. -/
private theorem ofReal_inv_mul_le {X N : ℝ≥0∞} {K C : ℝ} (hC0 : 0 < C) (hK : K ≤ C)
    (h : X ≤ ENNReal.ofReal K * N) : ENNReal.ofReal C⁻¹ * X ≤ N := by
  calc ENNReal.ofReal C⁻¹ * X ≤ ENNReal.ofReal C⁻¹ * (ENNReal.ofReal K * N) := by gcongr
    _ = ENNReal.ofReal (C⁻¹ * K) * N := by
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hC0.le), mul_assoc]
    _ ≤ 1 * N := by
        gcongr
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [inv_mul_le_iff₀ hC0, mul_one]; exact hK
    _ = N := one_mul _

/-- Lemma 34(c): the decay bound with exponent `m ≤ m'`. -/
private theorem lemma34_c {φ : ℂ → ℝ} {μ : Measure ℂ} {ε C₁ C : ℝ} {m m' : ℕ} {Λ : Set ℂ}
    {g : ℂ → ℂ → ℂ} (hmm' : m ≤ m') (hC₁ : 0 ≤ C₁) (hC : 2 * C₁ ≤ C)
    (hgb : ∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤
      C₁ * Real.exp ((1 + ε) * (φ z - φ a)) / (1 + (dist z a / massRadius μ a) ^ m')) :
    ∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤
      C * Real.exp ((1 + ε) * (φ z - φ a)) / (1 + (dist z a / massRadius μ a) ^ m) := by
  intro a ha z
  have hx : 0 ≤ dist z a / massRadius μ a := div_nonneg dist_nonneg (massRadius_nonneg μ a)
  have hE := Incl.inv_one_add_pow_le_of_le hx hmm'
  calc ‖g a z‖ ≤ C₁ * Real.exp ((1 + ε) * (φ z - φ a)) /
        (1 + (dist z a / massRadius μ a) ^ m') := hgb a ha z
    _ = C₁ * Real.exp ((1 + ε) * (φ z - φ a)) *
        (1 / (1 + (dist z a / massRadius μ a) ^ m')) := by rw [mul_one_div]
    _ ≤ C₁ * Real.exp ((1 + ε) * (φ z - φ a)) *
        (2 / (1 + (dist z a / massRadius μ a) ^ m)) := by
        gcongr
    _ = 2 * C₁ * Real.exp ((1 + ε) * (φ z - φ a)) /
        (1 + (dist z a / massRadius μ a) ^ m) := by ring
    _ ≤ _ := by
        have : 0 < 1 + (dist z a / massRadius μ a) ^ m := by positivity
        gcongr

/-- Synthesis helper: the decay weights `b_a(z) = (1 + |z - a|/ρ(a))^{-m}` are summable in `a`,
with the sum bounded by `C₆`. -/
private theorem synthesis_sums {Λ : Set ℂ} {b : ℂ → ℂ → ℝ} {C₆ : ℝ} (hC₆ : 0 < C₆)
    (hb0 : ∀ a z, 0 ≤ b a z)
    (hsumb : ∀ z, ∑' a : Λ, ENNReal.ofReal (b a z) ≤ ENNReal.ofReal C₆) :
    (∀ z, Summable fun a : Λ ↦ b a z) ∧ ∀ z, ∑' a : Λ, b a z ≤ C₆ := by
  have hbsum : ∀ z, Summable fun a : Λ ↦ b a z := fun z ↦
    Incl.summable_of_tsum_ofReal_ne_top (fun a ↦ hb0 _ _)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsumb z))
  refine ⟨hbsum, fun z ↦ ?_⟩
  have h := hsumb z
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun a ↦ hb0 _ _) (hbsum z)] at h
  exact (ENNReal.ofReal_le_ofReal_iff hC₆.le).1 h

/-- Synthesis helper: the termwise bound for `g_a` in terms of `b_a`. -/
private theorem synthesis_gb {φ : ℂ → ℝ} {μ : Measure ℂ} {Λ : Set ℂ} {m : ℕ} {C : ℝ}
    {g : ℂ → ℂ → ℂ} {b : ℂ → ℂ → ℝ} (hρ : ∀ z, 0 < massRadius μ z)
    (hb : ∀ a z, b a z = (1 + dist z a / massRadius μ a) ^ (-(m : ℝ)))
    (hgb : ∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤
      C * Real.exp (φ z - φ a) / (1 + (dist z a / massRadius μ a) ^ m)) :
    ∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤ max C 0 * 2 ^ m * Real.exp (φ z - φ a) * b a z := by
  intro a ha z
  have hE := Incl.inv_one_add_pow_le (div_nonneg (dist_nonneg (x := z) (y := a)) (hρ a).le) m
  rw [hb]
  calc ‖g a z‖ ≤ C * Real.exp (φ z - φ a) / (1 + (dist z a / massRadius μ a) ^ m) :=
        hgb a ha z
    _ = C * Real.exp (φ z - φ a) * (1 / (1 + (dist z a / massRadius μ a) ^ m)) := by
        rw [mul_one_div]
    _ ≤ max C 0 * Real.exp (φ z - φ a) * (2 ^ m * (1 + dist z a / massRadius μ a) ^ (-(m : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) hE
          (one_div_nonneg.2 (by have := (hρ a).le; positivity))
          (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
    _ = max C 0 * 2 ^ m * Real.exp (φ z - φ a) * (1 + dist z a / massRadius μ a) ^ (-(m : ℝ)) := by
        ring

/-- Synthesis helper: termwise bounds for `‖v_a g_a(z)‖` from the bound for `g_a`. -/
private theorem synthesis_terms {φ : ℂ → ℝ} {K β : ℝ} {va gz : ℂ} {a z : ℂ}
    (hgb : ‖gz‖ ≤ K * Real.exp (φ z - φ a) * β) :
    ‖va * gz‖ * Real.exp (-φ z) ≤ K * (‖va‖ * Real.exp (-φ a) * β) ∧
      ‖va * gz‖ ≤ K * Real.exp (φ z) * (‖va‖ * Real.exp (-φ a) * β) := by
  have h : ‖va * gz‖ * Real.exp (-φ z) ≤ K * (‖va‖ * Real.exp (-φ a) * β) := by
    rw [norm_mul]
    calc ‖va‖ * ‖gz‖ * Real.exp (-φ z)
        ≤ ‖va‖ * (K * Real.exp (φ z - φ a) * β) * Real.exp (-φ z) := by gcongr
      _ = K * (‖va‖ * (Real.exp (φ z - φ a) * Real.exp (-φ z)) * β) := by ring
      _ = K * (‖va‖ * Real.exp (-φ a) * β) := by
          rw [← Real.exp_add]
          ring_nf
  refine ⟨h, ?_⟩
  have he : Real.exp (-φ z) * Real.exp (φ z) = 1 := by
    rw [← Real.exp_add]; simp
  calc ‖va * gz‖ = ‖va * gz‖ * Real.exp (-φ z) * Real.exp (φ z) := by
        rw [mul_assoc, he, mul_one]
    _ ≤ K * (‖va‖ * Real.exp (-φ a) * β) * Real.exp (φ z) := by gcongr
    _ = K * Real.exp (φ z) * (‖va‖ * Real.exp (-φ a) * β) := by ring

/-- Synthesis helper: the sum `∑ v_a g_a` is entire. -/
private theorem synthesis_diff {φ : ℂ → ℝ} {μ : Measure ℂ} {Λ : Set ℂ} {m : ℕ} {K Sr : ℝ}
    {v : ℂ → ℂ} {g : ℂ → ℂ → ℂ} {α : ℂ → ℝ} {b : ℂ → ℂ → ℝ} (hφc : Continuous φ)
    (hρ : ∀ z, 0 < massRadius μ z) (hK : 0 ≤ K) (hSr0 : 0 ≤ Sr) (hb0 : ∀ a z, 0 ≤ b a z)
    (hα0 : ∀ a, 0 ≤ α a) (hb : ∀ a z, b a z = (1 + dist z a / massRadius μ a) ^ (-(m : ℝ)))
    (hgd : ∀ a ∈ Λ, Differentiable ℂ (g a)) (hbsum : ∀ z, Summable fun a : Λ ↦ b a z)
    (hαS : ∀ a ∈ Λ, α a ≤ Sr)
    (hterm' : ∀ (a : Λ) z, ‖v a * g a z‖ ≤ K * Real.exp (φ z) * (α a * b a z)) :
    Differentiable ℂ (fun z ↦ ∑' a : Λ, v a * g a z) := by
  have h1pos : ∀ x y : ℂ, 0 < 1 + dist x y / massRadius μ y := fun x y ↦ by
    have := div_nonneg (dist_nonneg (x := x) (y := y)) (hρ y).le; linarith
  refine Incl.differentiable_tsum (fun a ↦ (hgd a a.property).const_mul _) fun z₀ ↦ ?_
  obtain ⟨Kb, hK⟩ := (isCompact_closedBall z₀ (massRadius μ z₀ / 4)).exists_bound_of_continuousOn
    hφc.continuousOn
  refine ⟨massRadius μ z₀ / 4, by have := hρ z₀; positivity,
    fun a : Λ ↦ K * Real.exp Kb * (Sr * (2 ^ m * b a z₀)),
    (((hbsum z₀).mul_left _).mul_left _).mul_left _, fun a z hz ↦ ?_⟩
  have hφK : φ z ≤ Kb := (le_abs_self _).trans
    (by simpa [Real.norm_eq_abs] using hK z (ball_subset_closedBall hz))
  have hρa := hρ a
  have hbz : b a z ≤ 2 ^ m * b a z₀ := by
    have h1 := massRadius_le_add_dist μ z₀ a
    have h2 := dist_triangle z₀ z a
    have h3 : dist z₀ z < massRadius μ z₀ / 4 := by rw [dist_comm]; exact hz
    have h4 : dist z₀ a / massRadius μ a ≤ 1 + 2 * (dist z a / massRadius μ a) := by
      rw [div_le_iff₀ hρa, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hρa.ne']
      have := dist_nonneg (x := z) (y := (a : ℂ))
      linarith
    have h5 := rpow_neg_le_mul_rpow_neg (u := 1 + dist z₀ a / massRadius μ a)
      (v := 1 + dist z a / massRadius μ a) (L := 2) (m := m) (h1pos _ _) (h1pos _ _)
      two_pos (by linarith) (Nat.cast_nonneg m)
    rw [hb, hb]
    rwa [Real.rpow_natCast] at h5
  have := hb0 a z
  have := hα0 a
  calc ‖v a * g a z‖ ≤ K * Real.exp (φ z) * (α a * b a z) := hterm' a z
    _ ≤ K * Real.exp Kb * (Sr * (2 ^ m * b a z₀)) := by
        gcongr
        exact hαS a a.property

/-- Synthesis helper: the `F^∞_φ`-norm of the sum. -/
private theorem synthesis_bound_top {φ : ℂ → ℝ} {μ : Measure ℂ} {Λ : Set ℂ} {K C₆ Cfin : ℝ}
    {S : ℝ≥0∞} {α : ℂ → ℝ} {b : ℂ → ℂ → ℝ} {F : ℂ → ℂ} (hv : S ≠ ∞) (hK : 0 ≤ K)
    (hC₆ : 0 < C₆) (hCfin : K * C₆ ≤ Cfin)
    (hFle : ∀ z, ‖F z‖ * Real.exp (-φ z) ≤ K * ∑' a : Λ, α a * b a z)
    (hαbtsum : ∀ z, ∑' a : Λ, α a * b a z ≤ S.toReal * C₆) :
    fockNorm φ μ ∞ F ≤ ENNReal.ofReal Cfin * S := by
  rw [fockNorm_top]
  refine iSup_le fun z ↦ ?_
  calc ENNReal.ofReal (‖F z‖ * Real.exp (-φ z))
      ≤ ENNReal.ofReal (K * C₆ * S.toReal) := by
        refine ENNReal.ofReal_le_ofReal ((hFle z).trans ?_)
        have := hαbtsum z
        calc K * ∑' a : Λ, α a * b a z ≤ K * (S.toReal * C₆) := by gcongr
          _ = K * C₆ * S.toReal := by ring
    _ = ENNReal.ofReal (K * C₆) * S := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hv]
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal hCfin) _

/-- Synthesis helper: the `F^p_φ`-norm of the sum for `p < ∞` (a Schur-type estimate). -/
private theorem synthesis_bound_fin {φ : ℂ → ℝ} {μ : Measure ℂ} {Λ : Set ℂ} [Countable Λ]
    {K C₆ C₅ Cfin : ℝ} {p : ℝ≥0∞} {α : ℂ → ℝ} {b : ℂ → ℂ → ℝ} {F : ℂ → ℂ}
    (hp : 1 ≤ p) (hpt : p ≠ ∞) (hFc : Continuous F) (hφc : Continuous φ) (hK : 0 ≤ K)
    (hCfin : K * max C₆ 1 * max C₅ 1 ≤ Cfin) (hα0 : ∀ a, 0 ≤ α a) (hb0 : ∀ a z, 0 ≤ b a z)
    (hbmeas : ∀ a : Λ, Measurable fun z ↦ ENNReal.ofReal (b a z))
    (hsumb : ∀ z, ∑' a : Λ, ENNReal.ofReal (b a z) ≤ ENNReal.ofReal C₆)
    (hintb : ∀ a : Λ, ∫⁻ z, ENNReal.ofReal (b a z) ∂(sigmaMeasure μ) ≤ ENNReal.ofReal C₅)
    (hFle : ∀ z, ‖F z‖ * Real.exp (-φ z) ≤ K * ∑' a : Λ, α a * b a z)
    (hαbsum : ∀ z, Summable fun a : Λ ↦ α a * b a z) :
    fockNorm φ μ p F ≤ ENNReal.ofReal Cfin *
      (∑' a : Λ, ENNReal.ofReal (α a) ^ p.toReal) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  rw [Incl.fockNorm_eq_lintegral_sigma hp0 hpt hFc hφc]
  have hq : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpt hp
  have hG : ∀ z, ENNReal.ofReal (‖F z‖ * Real.exp (-φ z)) ≤
      ENNReal.ofReal K * ∑' a : Λ, ENNReal.ofReal (α a) * ENNReal.ofReal (b a z) := by
    intro z
    calc ENNReal.ofReal (‖F z‖ * Real.exp (-φ z))
        ≤ ENNReal.ofReal (K * ∑' a : Λ, α a * b a z) := ENNReal.ofReal_le_ofReal (hFle z)
      _ = _ := by
          rw [ENNReal.ofReal_mul hK,
            ENNReal.ofReal_tsum_of_nonneg (fun a ↦ mul_nonneg (hα0 _) (hb0 _ _)) (hαbsum z)]
          congr 1
          exact tsum_congr fun a ↦ ENNReal.ofReal_mul (hα0 _)
  have key := Incl.lintegral_tsum_rpow_le (ν := sigmaMeasure μ) hq
    (fun a : Λ ↦ ENNReal.ofReal (α a)) (fun a z ↦ ENNReal.ofReal (b a z)) hbmeas hK hsumb hintb _
    hG
  refine key.trans ?_
  gcongr

/-- **Synthesis estimate** (proofs of Lemma 34(d) and Theorem 35).  Let `Λ` be `ρ`-separated.
For `m` large, if the entire functions `g a` (`a ∈ Λ`) satisfy
`|g_a(z)| ≤ C e^{φ(z) - φ(a)} / (1 + (|z - a|/ρ(a))^m)`, then for every `p ∈ [1, ∞]` and every
`v ∈ ℓ^p_φ(Λ)` the series `∑ v_a g_a(z)` converges absolutely, its sum is in `F^p_φ`, and
`‖∑ v_a g_a‖_{F^p_φ} ≤ C' ‖v‖_{ℓ^p_φ(Λ)}`. -/
theorem synthesis {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hsep : IsRhoSeparated μ Λ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (C : ℝ) (g : ℂ → ℂ → ℂ),
      (∀ a ∈ Λ, Differentiable ℂ (g a)) →
      (∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤
        C * Real.exp (φ z - φ a) / (1 + (dist z a / massRadius μ a) ^ m)) →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∃ C' : ℝ, 0 < C' ∧ ∀ v : ℂ → ℂ, seqNorm φ p Λ v < ∞ →
        (∀ z, Summable fun a : Λ ↦ v a * g a z) ∧
        MemFock φ μ p (fun z ↦ ∑' a : Λ, v a * g a z) ∧
        fockNorm φ μ p (fun z ↦ ∑' a : Λ, v a * g a z) ≤
          ENNReal.ofReal C' * seqNorm φ p Λ v := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨δ, hδ, hΛ⟩ := (isRhoSeparated_iff μ Λ).1 hsep
  obtain ⟨m₆, -, h6⟩ := lemma6 Cd δ hδ
  obtain ⟨m₅, -, h5⟩ := lemma5b_sigma Cd
  refine ⟨⌈max m₆ m₅⌉₊, fun m hm C g hgd hgb p hp ↦ ?_⟩
  have hmr : max m₆ m₅ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  obtain ⟨C₆, hC₆, h6m⟩ := h6 m ((le_max_left _ _).trans hmr)
  obtain ⟨C₅, hC₅, h5m⟩ := h5 m ((le_max_right _ _).trans hmr)
  have : Countable Λ := (hΛ.countable hμ hδ).to_subtype
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hρ : ∀ z, 0 < massRadius μ z := hμ.massRadius_pos
  set Cp := max C 0
  -- the decay `b_a(z) = (1 + |z - a|/ρ(a))^{-m}`
  set b : ℂ → ℂ → ℝ := fun a z ↦ (1 + dist z a / massRadius μ a) ^ (-(m : ℝ))
  have hb0 : ∀ a z, 0 ≤ b a z := fun a z ↦
    Real.rpow_nonneg (by have := massRadius_nonneg μ a; positivity) _
  have hsumb : ∀ z, ∑' a : Λ, ENNReal.ofReal (b a z) ≤ ENNReal.ofReal C₆ := by
    intro z
    convert (h6m μ hμ Λ hΛ z).2 using 4 with a
    rw [qdist, dist_comm]
  have hintb : ∀ a, ∫⁻ z, ENNReal.ofReal (b a z) ∂(sigmaMeasure μ) ≤ ENNReal.ofReal C₅ := by
    intro a
    convert (h5m μ hμ a).1 using 4 with z
    rw [qdist, dist_comm]
  obtain ⟨hbsum, hbtsum⟩ := synthesis_sums hC₆ hb0 hsumb
  have hgb' := synthesis_gb (b := b) hρ (fun _ _ ↦ rfl) hgb
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  refine ⟨2 ^ m * max C 1 * max C₆ 1 * max C₅ 1, by positivity, fun v hv ↦ ?_⟩
  set α : ℂ → ℝ := fun a ↦ ‖v a‖ * Real.exp (-φ a)
  have hα0 : ∀ a, 0 ≤ α a := fun a ↦ by positivity
  have hterm := fun (a : Λ) z ↦ synthesis_terms (φ := φ) (va := v a) (hgb' a a.property z)
  set S := seqNorm φ p Λ v with hS
  have hαS : ∀ a ∈ Λ, α a ≤ S.toReal := fun a ha ↦
    (ENNReal.ofReal_le_iff_le_toReal hv.ne).1 (ofReal_le_seqNorm hp0 ha v)
  have hαbsum : ∀ z, Summable fun a : Λ ↦ α a * b a z := fun z ↦
    Summable.of_nonneg_of_le (fun a ↦ mul_nonneg (hα0 _) (hb0 _ _))
      (fun a ↦ mul_le_mul_of_nonneg_right (hαS a a.property) (hb0 _ _)) ((hbsum z).mul_left _)
  have hnsum : ∀ z, Summable fun a : Λ ↦ ‖v a * g a z‖ := fun z ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ (hterm a z).2)
      ((hαbsum z).mul_left _)
  have hsum : ∀ z, Summable fun a : Λ ↦ v a * g a z := fun z ↦
    Summable.of_norm_bounded ((hαbsum z).mul_left (Cp * 2 ^ m * Real.exp (φ z)))
      (fun a ↦ (hterm a z).2)
  have hαbtsum : ∀ z, ∑' a : Λ, α a * b a z ≤ S.toReal * C₆ := by
    intro z
    calc ∑' a : Λ, α a * b a z ≤ ∑' a : Λ, S.toReal * b a z :=
          (hαbsum z).tsum_le_tsum (fun a ↦ mul_le_mul_of_nonneg_right (hαS a a.property) (hb0 _ _))
            ((hbsum z).mul_left _)
      _ = S.toReal * ∑' a : Λ, b a z := tsum_mul_left
      _ ≤ S.toReal * C₆ := mul_le_mul_of_nonneg_left (hbtsum z) ENNReal.toReal_nonneg
  have hdiff := synthesis_diff (v := v) (g := g) (α := α) (b := b) (m := m) hφc hρ
    (by positivity) ENNReal.toReal_nonneg hb0 hα0 (fun _ _ ↦ rfl) hgd hbsum hαS
    (fun a z ↦ (hterm a z).2)
  have hFle : ∀ z, ‖∑' a : Λ, v a * g a z‖ * Real.exp (-φ z) ≤
      Cp * 2 ^ m * ∑' a : Λ, α a * b a z := by
    intro z
    calc ‖∑' a : Λ, v a * g a z‖ * Real.exp (-φ z)
        ≤ (∑' a : Λ, ‖v a * g a z‖) * Real.exp (-φ z) := by
          gcongr; exact norm_tsum_le_tsum_norm (hnsum z)
      _ = ∑' a : Λ, ‖v a * g a z‖ * Real.exp (-φ z) := tsum_mul_right.symm
      _ ≤ ∑' a : Λ, Cp * 2 ^ m * (α a * b a z) :=
          ((hnsum z).mul_right _).tsum_le_tsum (fun a ↦ (hterm a z).1) ((hαbsum z).mul_left _)
      _ = Cp * 2 ^ m * ∑' a : Λ, α a * b a z := tsum_mul_left
  have hC' : Cp * 2 ^ m * max C₆ 1 * max C₅ 1 ≤ 2 ^ m * max C 1 * max C₆ 1 * max C₅ 1 := by
    have hCp : Cp ≤ max C 1 := max_le_max le_rfl zero_le_one
    have : 0 ≤ max C₆ 1 * max C₅ 1 := by positivity
    calc Cp * 2 ^ m * max C₆ 1 * max C₅ 1 = 2 ^ m * Cp * (max C₆ 1 * max C₅ 1) := by ring
      _ ≤ 2 ^ m * max C 1 * (max C₆ 1 * max C₅ 1) := by gcongr
      _ = _ := by ring
  have hbound : fockNorm φ μ p (fun z ↦ ∑' a : Λ, v a * g a z) ≤
      ENNReal.ofReal (2 ^ m * max C 1 * max C₆ 1 * max C₅ 1) * S := by
    rcases eq_or_ne p ∞ with rfl | hpt
    · refine synthesis_bound_top hv.ne (by positivity) hC₆ (le_trans ?_ hC') hFle hαbtsum
      have : 0 ≤ Cp * 2 ^ m := by positivity
      calc Cp * 2 ^ m * C₆ = Cp * 2 ^ m * C₆ * 1 := (mul_one _).symm
        _ ≤ _ := by gcongr <;> simp
    · have h1pos : ∀ x y : ℂ, 0 < 1 + dist x y / massRadius μ y := fun x y ↦ by
        have := div_nonneg (dist_nonneg (x := x) (y := y)) (hρ y).le; linarith
      have hbmeas : ∀ a : Λ, Measurable fun z ↦ ENNReal.ofReal (b a z) := by
        intro a
        exact (((continuous_const.add ((continuous_id.dist continuous_const).div_const
          _)).rpow_const fun z ↦ Or.inl (h1pos z a).ne').measurable).ennreal_ofReal
      have hSeq : (∑' a : Λ, ENNReal.ofReal (α a) ^ p.toReal) ^ (1 / p.toReal) = S := by
        simp only [hS, seqNorm, hpt, ↓reduceIte, α]
      rw [← hSeq]
      exact synthesis_bound_fin hp hpt hdiff.continuous hφc (by positivity) hC' hα0 hb0 hbmeas
        hsumb (fun a ↦ hintb a) hFle hαbsum
  exact ⟨hsum, ⟨hdiff, hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv)⟩, hbound⟩

/-- **Peak family from a dual family** (proof of Lemma 34): if the entire functions `f a`
(`a ∈ Λ`) satisfy `f_a(b) = δ_{ab}` on `Λ` and `|f_a(z)| ≤ M e^{φ(z) - φ(a)}`, then
`g_a = f_a P_a`, with `P_a` the peak function of Theorem 18 for `ε`, satisfy (a) and
`|g_a(z)| ≤ C e^{(1+ε)(φ(z) - φ(a))} / (1 + (|z - a|/ρ(a))^m)`. -/
theorem exists_peakFamily_of_dualFamily {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {Λ : Set ℂ} {M : ℝ} {f : ℂ → ℂ → ℂ} (hf : ∀ a ∈ Λ, Differentiable ℂ (f a))
    (hδ : ∀ a ∈ Λ, ∀ b ∈ Λ, f a b = if a = b then 1 else 0)
    (hM : ∀ a ∈ Λ, ∀ z, ‖f a z‖ ≤ M * Real.exp (φ z - φ a)) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ (C : ℝ) (g : ℂ → ℂ → ℂ), 0 < C ∧ (∀ a ∈ Λ, Differentiable ℂ (g a)) ∧
      (∀ a ∈ Λ, ∀ b ∈ Λ, g a b = if a = b then 1 else 0) ∧
      ∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤
        C * Real.exp ((1 + ε) * (φ z - φ a)) / (1 + (dist z a / massRadius μ a) ^ m) := by
  obtain ⟨C₁₈, hP⟩ := theorem18 φ μ hφ ε hε m
  choose P hPd hP1 hPb using hP
  refine ⟨max (M * C₁₈) 1, fun a z ↦ f a z * P a z, by positivity,
    fun a ha ↦ (hf a ha).mul (hPd a), fun a ha b hb ↦ ?_, fun a ha z ↦ ?_⟩
  · simp only
    rw [hδ a ha b hb]
    split_ifs with hab
    · subst hab; rw [hP1, one_mul]
    · rw [zero_mul]
  · have hD : 0 < 1 + (dist z a / massRadius μ a) ^ m := by
      have := pow_nonneg (div_nonneg (dist_nonneg (x := z) (y := a)) (massRadius_nonneg μ a)) m
      linarith
    have hM0 : 0 ≤ M * Real.exp (φ z - φ a) := (norm_nonneg _).trans (hM a ha z)
    simp only [norm_mul]
    calc ‖f a z‖ * ‖P a z‖
        ≤ (M * Real.exp (φ z - φ a)) *
            (C₁₈ * Real.exp (ε * (φ z - φ a)) / (1 + (dist z a / massRadius μ a) ^ m)) :=
          mul_le_mul (hM a ha z) (hPb a z) (norm_nonneg _) hM0
      _ = M * C₁₈ * Real.exp ((1 + ε) * (φ z - φ a)) /
            (1 + (dist z a / massRadius μ a) ^ m) := by
          rw [show (1 + ε) * (φ z - φ a) = (φ z - φ a) + ε * (φ z - φ a) by ring, Real.exp_add]
          ring
      _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) hD.le

/-- **Interpolation from a dual family** (proofs of Theorem 35 and Lemma 38): if `Λ` is
`ρ`-separated and there are entire `f a` with `f_a(b) = δ_{ab}` on `Λ` and
`|f_a(z)| ≤ M e^{φ(z) - φ(a)}`, then `Λ ∈ Int F^p_{(1+ε)φ}` for every `ε > 0`, `p ∈ [1, ∞]`. -/
theorem isInterpolating_of_dualFamily {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) {M : ℝ} {f : ℂ → ℂ → ℂ}
    (hf : ∀ a ∈ Λ, Differentiable ℂ (f a))
    (hδ : ∀ a ∈ Λ, ∀ b ∈ Λ, f a b = if a = b then 1 else 0)
    (hM : ∀ a ∈ Λ, ∀ z, ‖f a z‖ ≤ M * Real.exp (φ z - φ a)) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsInterpolating (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p Λ := by
  have hc : (0 : ℝ) < 1 + ε := by linarith
  have hφ' := hφ.const_mul hc
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hsep' : IsRhoSeparated (ENNReal.ofReal (1 + ε) • μ) Λ :=
    (isRhoSeparated_smul_iff hμ hc Λ).2 hsep
  obtain ⟨A, hA1, hA⟩ := massRadius_smul_comparison Cd (1 + ε) hc
  obtain ⟨m₀, hm₀⟩ := synthesis hφ' hsep'
  obtain ⟨C₁, g, hC₁, hgd, hgδ, hgb⟩ := exists_peakFamily_of_dualFamily hφ hf hδ hM hε m₀
  have hgb' := peakBound_smul hA1 hμ.massRadius_pos hC₁.le (fun a ↦ (hA μ hμ a).1) hgb
  obtain ⟨C', -, hsyn⟩ := hm₀ m₀ le_rfl (C₁ * A ^ m₀) g hgd hgb' p hp
  intro v hv
  obtain ⟨-, hmem, -⟩ := hsyn v hv
  exact ⟨_, hmem, fun b hb ↦ tsum_dual_eval hgδ v hb⟩

/-! ## Lemma 34 and Theorem 35 -/

/-- **Step 0 of Lemma 34**: an interpolating sequence has a dual family
`f_a(b) = δ_{ab}`, `|f_a(z)| ≤ M e^{φ(z) - φ(a)}` (interpolation constant and the pointwise
bound of Lemma 19(a)). -/
private theorem exists_dualFamily_of_isInterpolating {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ}
    (hΛ : IsInterpolating φ μ p Λ) :
    ∃ (M : ℝ) (f : ℂ → ℂ → ℂ), (∀ a ∈ Λ, Differentiable ℂ (f a)) ∧
      (∀ a ∈ Λ, ∀ b ∈ Λ, f a b = if a = b then 1 else 0) ∧
      ∀ a ∈ Λ, ∀ z, ‖f a z‖ ≤ M * Real.exp (φ z - φ a) := by
  classical
  obtain ⟨M, hM⟩ := hΛ.exists_isInterpolatingWith hφ hp
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨CR, hCR, hpt⟩ := norm_le_fockNorm Cd
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hex : ∀ a : ℂ, ∃ fa : ℂ → ℂ, a ∈ Λ → MemFock φ μ p fa ∧
      (∀ b ∈ Λ, fa b = if b = a then 1 else 0) ∧
      fockNorm φ μ p fa ≤ M * ENNReal.ofReal (Real.exp (-φ a)) := by
    intro a
    by_cases ha : a ∈ Λ
    · have hv := Incl.seqNorm_indicator (φ := φ) hp0 ha
      obtain ⟨fa, hfa, hfa1, hfa2⟩ := hM (fun b ↦ if b = a then 1 else 0)
        (by rw [hv]; exact ENNReal.ofReal_lt_top)
      exact ⟨fa, fun _ ↦ ⟨hfa, hfa1, hv ▸ hfa2⟩⟩
    · exact ⟨0, fun h ↦ (ha h).elim⟩
  choose f hf using hex
  refine ⟨CR * M, f, fun a ha ↦ (hf a ha).1.1, fun a ha b hb ↦ ?_, fun a ha z ↦ ?_⟩
  · rw [(hf a ha).2.1 b hb]
    by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h]
  · have h1 := hpt φ μ hφ hd p hp (f a) (hf a ha).1.1 z
    have h2 : ENNReal.ofReal (‖f a z‖ * Real.exp (-φ z)) ≤
        ENNReal.ofReal (CR * M * Real.exp (-φ a)) := by
      refine h1.trans ?_
      calc ENNReal.ofReal CR * fockNorm φ μ p (f a)
          ≤ ENNReal.ofReal CR * (M * ENNReal.ofReal (Real.exp (-φ a))) := by
            gcongr; exact (hf a ha).2.2
        _ = ENNReal.ofReal (CR * M * Real.exp (-φ a)) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hCR.le,
              ENNReal.ofReal_coe_nnreal, mul_assoc]
    have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
    calc ‖f a z‖ = ‖f a z‖ * Real.exp (-φ z) * Real.exp (φ z) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ CR * M * Real.exp (-φ a) * Real.exp (φ z) := by gcongr
      _ = CR * M * Real.exp (φ z - φ a) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- Lemma 34, tail estimate (numerical core): pointwise bound of the `p`-th power of a peak
function far from its centre. -/
private theorem lemma34_num {u w x R A C₁ q G : ℝ} {m' k : ℕ} (hq : 1 ≤ q) (hA0 : 0 < A)
    (hC₁ : 0 < C₁) (hx0 : 0 ≤ x) (hxR : R / A ≤ x) (hR0 : 0 < R) (hk' : k + 1 ≤ m')
    (hG0 : 0 ≤ G) (hG : G ≤ C₁ * A ^ m' * Real.exp (w - u) / (1 + x ^ m')) :
    ENNReal.ofReal (Real.exp (q * u)) * ENNReal.ofReal (G * Real.exp (-w)) ^ q ≤
      ENNReal.ofReal ((C₁ * A ^ m' * 2 ^ m') ^ q * (1 + R / A)⁻¹) *
        ENNReal.ofReal ((1 + x) ^ (-(k : ℝ))) := by
  set K₁ := C₁ * A ^ m' * 2 ^ m'
  have hK₁0 : 0 < K₁ := by positivity
  set y := (1 + x) ^ (-(m' : ℝ)) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simp)
  have hY : Real.exp u * (G * Real.exp (-w)) ≤ K₁ * y := by
    have hE := Incl.inv_one_add_pow_le hx0 m'
    have he : Real.exp u * Real.exp (w - u) * Real.exp (-w) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc Real.exp u * (G * Real.exp (-w))
        ≤ Real.exp u * (C₁ * A ^ m' * Real.exp (w - u) / (1 + x ^ m') * Real.exp (-w)) := by
          gcongr
      _ = C₁ * A ^ m' * (1 / (1 + x ^ m')) * (Real.exp u * Real.exp (w - u) * Real.exp (-w)) := by
          ring
      _ = C₁ * A ^ m' * (1 / (1 + x ^ m')) := by rw [he, mul_one]
      _ ≤ C₁ * A ^ m' * (2 ^ m' * y) := by gcongr
      _ = K₁ * y := by ring
  have hyk : y ≤ (1 + R / A)⁻¹ * (1 + x) ^ (-(k : ℝ)) := by
    rw [hy, Real.rpow_neg (by linarith), Real.rpow_neg (by linarith), Real.rpow_natCast,
      Real.rpow_natCast, ← mul_inv]
    apply inv_anti₀ (by positivity)
    calc (1 + R / A) * (1 + x) ^ k ≤ (1 + x) ^ (m' - k) * (1 + x) ^ k := by
          gcongr
          calc 1 + R / A ≤ 1 + x := by linarith
            _ = (1 + x) ^ 1 := (pow_one _).symm
            _ ≤ (1 + x) ^ (m' - k) := pow_le_pow_right₀ (by linarith) (by omega)
      _ = (1 + x) ^ m' := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hYq : (Real.exp u * (G * Real.exp (-w))) ^ q ≤
      K₁ ^ q * (1 + R / A)⁻¹ * (1 + x) ^ (-(k : ℝ)) := by
    calc (Real.exp u * (G * Real.exp (-w))) ^ q
        ≤ (K₁ * y) ^ q := Real.rpow_le_rpow (by positivity) hY (by linarith)
      _ = K₁ ^ q * y ^ q := Real.mul_rpow hK₁0.le hy0.le
      _ ≤ K₁ ^ q * y := by
          gcongr
          calc y ^ q ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hy0 hy1 hq
            _ = y := Real.rpow_one y
      _ ≤ K₁ ^ q * ((1 + R / A)⁻¹ * (1 + x) ^ (-(k : ℝ))) := by gcongr
      _ = _ := by ring
  have hexp : Real.exp (q * u) = Real.exp u ^ q := by
    rw [← Real.exp_mul, mul_comm]
  rw [← ENNReal.ofReal_mul (by positivity), hexp,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
    ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hYq

/-- Lemma 34(e): uniform smallness of the tails of the peak functions. -/
private theorem lemma34_tail {φ : ℂ → ℝ} {μ : Measure ℂ} {ε A C₁ C₅ : ℝ} {k m' : ℕ}
    {Λ : Set ℂ} {g : ℂ → ℂ → ℂ} {p : ℝ≥0∞} {Cd : ℝ≥0}
    (hν : IsDoublingMeasure (ENNReal.ofReal (1 + ε) • μ) Cd) (hA1 : 1 ≤ A)
    (hA : ∀ a, massRadius (ENNReal.ofReal (1 + ε) • μ) a ≤ A * massRadius μ a)
    (hC₁ : 0 < C₁) (hC₅ : 0 < C₅) (hk' : k + 1 ≤ m')
    (hgb' : ∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤ (C₁ * A ^ m') * Real.exp ((1 + ε) * φ z - (1 + ε) * φ a) /
      (1 + (dist z a / massRadius (ENNReal.ofReal (1 + ε) • μ) a) ^ m'))
    (h5m : ∀ a : ℂ, ∫⁻ z, ENNReal.ofReal ((1 + qdist (ENNReal.ofReal (1 + ε) • μ) a z) ^
      (-(k : ℝ))) ∂(sigmaMeasure (ENNReal.ofReal (1 + ε) • μ)) ≤ ENNReal.ofReal C₅)
    (hp : 1 ≤ p) (hpt : p ≠ ∞) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ a ∈ Λ,
      ENNReal.ofReal (Real.exp (p.toReal * ((1 + ε) * φ a))) *
        ∫⁻ z in (rhoBall μ a R)ᶜ,
          ENNReal.ofReal (‖g a z‖ * Real.exp (-((1 + ε) * φ z))) ^ p.toReal
            ∂(sigmaMeasure (ENNReal.ofReal (1 + ε) • μ)) ≤ ENNReal.ofReal η := by
  have hq : 1 ≤ p.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpt hp
  have hA0 : 0 < A := by linarith
  set ν := ENNReal.ofReal (1 + ε) • μ
  set q := p.toReal
  set K₁ := C₁ * A ^ m' * 2 ^ m'
  have hK₁0 : 0 < K₁ := by positivity
  set R := A * (K₁ ^ q * C₅) / η with hR
  have hR0 : 0 < R := by positivity
  refine ⟨R, hR0, fun a ha ↦ ?_⟩
  have hρν := hν.massRadius_pos a
  have hpw : ∀ z ∈ (rhoBall μ a R)ᶜ,
      ENNReal.ofReal (Real.exp (q * ((1 + ε) * φ a))) *
        ENNReal.ofReal (‖g a z‖ * Real.exp (-((1 + ε) * φ z))) ^ q ≤
      ENNReal.ofReal (K₁ ^ q * (1 + R / A)⁻¹) *
        ENNReal.ofReal ((1 + qdist ν a z) ^ (-(k : ℝ))) := by
    intro z hz
    have hx0 : 0 ≤ dist z a / massRadius ν a := div_nonneg dist_nonneg hρν.le
    have hqd : qdist ν a z = dist z a / massRadius ν a := by rw [qdist, dist_comm]
    have hdist : R * massRadius μ a ≤ dist z a := by
      simpa [rhoBall, mem_ball, not_lt] using hz
    have hxR : R / A ≤ dist z a / massRadius ν a := by
      rw [div_le_div_iff₀ hA0 hρν]
      calc R * massRadius ν a ≤ R * (A * massRadius μ a) := by gcongr; exact hA a
        _ = A * (R * massRadius μ a) := by ring
        _ ≤ A * dist z a := by gcongr
        _ = dist z a * A := mul_comm _ _
    rw [hqd]
    exact lemma34_num hq hA0 hC₁ hx0 hxR hR0 hk' (norm_nonneg _) (hgb' a ha z)
  have hfin : K₁ ^ q * (1 + R / A)⁻¹ * C₅ ≤ η := by
    have hRA : R / A = K₁ ^ q * C₅ / η := by rw [hR]; field_simp
    rw [mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity), hRA]
    have : 0 < K₁ ^ q * C₅ := by positivity
    calc K₁ ^ q * C₅ ≤ η + K₁ ^ q * C₅ := by linarith
      _ = η * (1 + K₁ ^ q * C₅ / η) := by field_simp
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ z in (rhoBall μ a R)ᶜ, ENNReal.ofReal (Real.exp (q * ((1 + ε) * φ a))) *
        ENNReal.ofReal (‖g a z‖ * Real.exp (-((1 + ε) * φ z))) ^ q ∂(sigmaMeasure ν)
      ≤ ∫⁻ z in (rhoBall μ a R)ᶜ, ENNReal.ofReal (K₁ ^ q * (1 + R / A)⁻¹) *
          ENNReal.ofReal ((1 + qdist ν a z) ^ (-(k : ℝ))) ∂(sigmaMeasure ν) :=
        setLIntegral_mono' measurableSet_ball.compl hpw
    _ ≤ ∫⁻ z, ENNReal.ofReal (K₁ ^ q * (1 + R / A)⁻¹) *
          ENNReal.ofReal ((1 + qdist ν a z) ^ (-(k : ℝ))) ∂(sigmaMeasure ν) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (K₁ ^ q * (1 + R / A)⁻¹) *
          ∫⁻ z, ENNReal.ofReal ((1 + qdist ν a z) ^ (-(k : ℝ))) ∂(sigmaMeasure ν) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (K₁ ^ q * (1 + R / A)⁻¹) * ENNReal.ofReal C₅ := by
        gcongr; exact h5m a
    _ = ENNReal.ofReal (K₁ ^ q * (1 + R / A)⁻¹ * C₅) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hfin

/-- **Lemma 34** (paper, p. 897): peak functions for an interpolating sequence.  Let
`Λ ∈ Int F^p_φ`, `1 ≤ p ≤ ∞`.  Given `ε > 0` and `m ∈ ℕ` there are `C > 0` and
`g_λ ∈ F^p_{(1+ε)φ}` with
(a) `g_λ(λ') = δ_λ^{λ'}`;
(b) `‖g_λ‖_{F^p_{(1+ε)φ}} ≃ e^{-(1+ε)φ(λ)}`;
(c) `|g_λ(z)| ≲ e^{(1+ε)(φ(z) - φ(λ))} / (1 + (|z - λ|/ρ(λ))^m)`;
(d) `‖v‖_{ℓ^p_{(1+ε)φ}} ≲ ‖∑ v_λ g_λ‖_{F^p_{(1+ε)φ}} ≲ ‖v‖_{ℓ^p_{(1+ε)φ}}` for
`v ∈ ℓ^p_{(1+ε)φ}(Λ)`;
(e) for `p < ∞`, `sup_λ e^{p(1+ε)φ(λ)} ∫_{ℂ ∖ D^r(λ)} |g_λ|^p e^{-p(1+ε)φ} dσ → 0` as `r → ∞`.
(The paper's `d_φ(z, λ)^m` is replaced by `(|z - λ|/ρ(λ))^m`; (e) is meaningful only for
`p < ∞`.) -/
theorem lemma34 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (Λ : Set ℂ) (hΛ : IsInterpolating φ μ p Λ) (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃ (C : ℝ) (g : ℂ → ℂ → ℂ), 0 < C ∧
      (∀ a ∈ Λ, MemFock (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p (g a)) ∧
      -- (a)
      (∀ a ∈ Λ, ∀ b ∈ Λ, g a b = if a = b then 1 else 0) ∧
      -- (b)
      (∀ a ∈ Λ, ENNReal.ofReal (C⁻¹ * Real.exp (-((1 + ε) * φ a))) ≤
          fockNorm (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p (g a) ∧
        fockNorm (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p (g a) ≤
          ENNReal.ofReal (C * Real.exp (-((1 + ε) * φ a)))) ∧
      -- (c)
      (∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤
        C * Real.exp ((1 + ε) * (φ z - φ a)) / (1 + (dist z a / massRadius μ a) ^ m)) ∧
      -- (d)
      (∀ v : ℂ → ℂ, seqNorm (fun z ↦ (1 + ε) * φ z) p Λ v < ∞ →
        (∀ z, Summable fun a : Λ ↦ v a * g a z) ∧
        MemFock (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p
          (fun z ↦ ∑' a : Λ, v a * g a z) ∧
        ENNReal.ofReal C⁻¹ * seqNorm (fun z ↦ (1 + ε) * φ z) p Λ v ≤
          fockNorm (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p
            (fun z ↦ ∑' a : Λ, v a * g a z) ∧
        fockNorm (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p
            (fun z ↦ ∑' a : Λ, v a * g a z) ≤
          ENNReal.ofReal C * seqNorm (fun z ↦ (1 + ε) * φ z) p Λ v) ∧
      -- (e)
      (p ≠ ∞ → ∀ η : ℝ, 0 < η → ∃ R : ℝ, 0 < R ∧ ∀ a ∈ Λ,
        ENNReal.ofReal (Real.exp (p.toReal * ((1 + ε) * φ a))) *
          ∫⁻ z in (rhoBall μ a R)ᶜ,
            ENNReal.ofReal (‖g a z‖ * Real.exp (-((1 + ε) * φ z))) ^ p.toReal
              ∂(sigmaMeasure (ENNReal.ofReal (1 + ε) • μ)) ≤ ENNReal.ofReal η) := by
  classical
  obtain ⟨M, f, hf, hδ, hM⟩ := exists_dualFamily_of_isInterpolating hφ hp hΛ
  have hsep := lemma27a hφ hp hΛ
  have hc : (0 : ℝ) < 1 + ε := by linarith
  have hφ' := hφ.const_mul hc
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hν : IsDoublingMeasure (ENNReal.ofReal (1 + ε) • μ) Cd :=
    hμ.smul (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top
  have hsep' : IsRhoSeparated (ENNReal.ofReal (1 + ε) • μ) Λ :=
    (isRhoSeparated_smul_iff hμ hc Λ).2 hsep
  obtain ⟨A, hA1, hA⟩ := massRadius_smul_comparison Cd (1 + ε) hc
  obtain ⟨m₀, hm₀⟩ := synthesis hφ' hsep'
  obtain ⟨m₅, -, h5⟩ := lemma5b_sigma Cd
  set k := ⌈m₅⌉₊
  obtain ⟨C₅, hC₅, h5m⟩ := h5 k (Nat.le_ceil _)
  set m' := max m (max m₀ (k + 1))
  have hmm' : m ≤ m' := le_max_left _ _
  have hm₀' : m₀ ≤ m' := (le_max_left _ _).trans (le_max_right _ _)
  have hk' : k + 1 ≤ m' := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C₁, g, hC₁, hgd, hgδ, hgb⟩ := exists_peakFamily_of_dualFamily hφ hf hδ hM hε m'
  have hgb' := peakBound_smul hA1 hμ.massRadius_pos hC₁.le (fun a ↦ (hA μ hμ a).1) hgb
  obtain ⟨Cs, hCs, hsyn⟩ := hm₀ m' hm₀' (C₁ * A ^ m') g hgd hgb' p hp
  obtain ⟨B, hB⟩ := bessel_inequality hφ' hp hsep'
  obtain ⟨CR, -, hpt⟩ := norm_le_fockNorm Cd
  set C := max (2 * C₁) (max Cs (max (B : ℝ) (max CR 1)))
  have hC2 : 2 * C₁ ≤ C := le_max_left _ _
  have hCs' : Cs ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCB : (B : ℝ) ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCR' : CR ≤ C :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC2
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hga_mem := lemma34_unit hp0 hsyn
  refine ⟨C, g, hC0, fun a ha ↦ (hga_mem a ha).1, hgδ, fun a ha ↦ ⟨?_, ?_⟩,
    lemma34_c hmm' hC₁.le hC2 hgb, fun v hv ↦ ?_, fun hpt' η hη ↦ ?_⟩
  · -- (b), lower bound
    have h1 := hpt _ _ hφ' hν.doublingWith p hp (g a) (hgd a ha) a
    simp only [hgδ a ha a ha, ↓reduceIte, norm_one, one_mul] at h1
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hC0.le)]
    exact ofReal_inv_mul_le hC0 hCR' h1
  · -- (b), upper bound
    refine (hga_mem a ha).2.trans ?_
    rw [← ENNReal.ofReal_mul hCs.le]
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  · -- (d)
    obtain ⟨hsum, hmem, hnorm⟩ := hsyn v hv
    refine ⟨hsum, hmem, ?_, hnorm.trans (by gcongr)⟩
    rw [seqNorm_congr fun b hb ↦ (tsum_dual_eval hgδ v hb).symm]
    exact ofReal_inv_mul_le hC0 hCB ((hB _ hmem).trans_eq (by rw [ENNReal.ofReal_coe_nnreal]))
  · -- (e)
    exact lemma34_tail hν hA1 (fun a ↦ (hA μ hμ a).2) hC₁ hC₅ hk' hgb' (fun a ↦ (h5m _ hν a).1)
      (le_rfl.trans hp) hpt' hη

/-- **Theorem 35** (paper, p. 898): `Int F^p_φ ⊆ Int F^{p'}_{(1+ε)φ}` for all `ε > 0` and
`1 ≤ p, p' ≤ ∞`.  The weight `(1+ε)φ` has Laplacian `(1+ε)μ`. -/
theorem theorem35 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (ε : ℝ) (hε : 0 < ε)
    (p p' : ℝ≥0∞) (hp : 1 ≤ p) (hp' : 1 ≤ p') (Λ : Set ℂ) (hΛ : IsInterpolating φ μ p Λ) :
    IsInterpolating (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p' Λ := by
  obtain ⟨M, f, hf, hδ, hM⟩ := exists_dualFamily_of_isInterpolating hφ hp hΛ
  exact isInterpolating_of_dualFamily hφ (lemma27a hφ hp hΛ) hf hδ hM hε hp'

/-! ## Sampling from a pointwise domination; uniqueness -/

/-- Helper for `isSampling_of_forall_le_tsum`: the kernels `β_a(z) = 1/(1 + (|a - z|/ρ(z))^m)`
satisfy the two Schur-type bounds. -/
private theorem isSampling_beta_bounds {μ : Measure ℂ} {Λ : Set ℂ} {m : ℕ} {C₆ C₅ : ℝ}
    {β : ℂ → ℂ → ℝ≥0∞} (hρ : ∀ z, 0 < massRadius μ z)
    (hβ : ∀ a z, β a z = ENNReal.ofReal (1 / (1 + (dist a z / massRadius μ z) ^ m)))
    (h6 : ∀ z, ∑' a : Λ, ENNReal.ofReal ((1 + qdist μ z a) ^ (-(m : ℝ))) ≤ ENNReal.ofReal C₆)
    (h5 : ∀ a : Λ, ∫⁻ z, ENNReal.ofReal ((1 + qdist μ z a) ^ (-(m : ℝ))) ∂(sigmaMeasure μ) ≤
      ENNReal.ofReal C₅) :
    (∀ z, ∑' a : Λ, β a z ≤ ENNReal.ofReal (2 ^ m * C₆)) ∧
      ∀ a : Λ, ∫⁻ z, β a z ∂(sigmaMeasure μ) ≤ ENNReal.ofReal (2 ^ m * C₅) := by
  have hβle : ∀ a z, β a z ≤
      ENNReal.ofReal (2 ^ m) * ENNReal.ofReal ((1 + qdist μ z a) ^ (-(m : ℝ))) := by
    intro a z
    rw [hβ, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [qdist, dist_comm z a]
    exact Incl.inv_one_add_pow_le (div_nonneg dist_nonneg (hρ z).le) m
  refine ⟨fun z ↦ ?_, fun a ↦ ?_⟩
  · calc ∑' a : Λ, β a z
        ≤ ∑' a : Λ, ENNReal.ofReal (2 ^ m) * ENNReal.ofReal ((1 + qdist μ z a) ^ (-(m : ℝ))) :=
          tsum_le_tsum fun a ↦ hβle a z
      _ = ENNReal.ofReal (2 ^ m) * ∑' a : Λ, ENNReal.ofReal ((1 + qdist μ z a) ^ (-(m : ℝ))) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (2 ^ m) * ENNReal.ofReal C₆ := by
          gcongr; exact h6 z
      _ = ENNReal.ofReal (2 ^ m * C₆) := (ENNReal.ofReal_mul (by positivity)).symm
  · calc ∫⁻ z, β a z ∂(sigmaMeasure μ)
        ≤ ∫⁻ z, ENNReal.ofReal (2 ^ m) * ENNReal.ofReal ((1 + qdist μ z a) ^ (-(m : ℝ)))
            ∂(sigmaMeasure μ) := lintegral_mono fun z ↦ hβle a z
      _ = ENNReal.ofReal (2 ^ m) * ∫⁻ z, ENNReal.ofReal ((1 + qdist μ z a) ^ (-(m : ℝ)))
            ∂(sigmaMeasure μ) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (2 ^ m) * ENNReal.ofReal C₅ := by
          gcongr; exact h5 a
      _ = ENNReal.ofReal (2 ^ m * C₅) := (ENNReal.ofReal_mul (by positivity)).symm

/-- **Sampling from a pointwise domination** (proofs of Theorem 36(c) and Lemma 38).  Let `Λ` be
`ρ`-separated and suppose that for every `m` there is `C` with
`|f(z)| e^{-φ(z)} ≤ C ∑_{a ∈ Λ} |f(a)| e^{-φ(a)} / (1 + (|a - z|/ρ(z))^m)` for all `f ∈ F^∞_φ`
and `z ∈ ℂ`.  Then `Λ ∈ Samp F^p_φ` for every `p ∈ [1, ∞]`.  (The sum is in `ℝ≥0∞`, so the
hypothesis is void for the small `m` for which it diverges.) -/
theorem isSampling_of_forall_le_tsum {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ)
    (hdom : ∀ m : ℕ, ∃ C : ℝ, ∀ f : ℂ → ℂ, MemFock φ μ ∞ f → ∀ z : ℂ,
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C *
        ∑' a : Λ, ENNReal.ofReal
          (‖f a‖ * Real.exp (-φ a) / (1 + (dist (a : ℂ) z / massRadius μ z) ^ m)))
    {p : ℝ≥0∞} (hp : 1 ≤ p) : IsSampling φ μ p Λ := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨δ, hδ, hΛ⟩ := (isRhoSeparated_iff μ Λ).1 hsep
  obtain ⟨m₆, -, h6⟩ := lemma6 Cd δ hδ
  obtain ⟨m₅, -, h5⟩ := lemma5b_sigma Cd
  set m : ℕ := ⌈max m₆ m₅⌉₊
  have hmr : max m₆ m₅ ≤ (m : ℝ) := Nat.le_ceil _
  obtain ⟨C₆, hC₆, h6m⟩ := h6 m ((le_max_left _ _).trans hmr)
  obtain ⟨C₅, -, h5m⟩ := h5 m ((le_max_right _ _).trans hmr)
  obtain ⟨C, hC⟩ := hdom m
  obtain ⟨B, hB⟩ := bessel_inequality hφ hp hsep
  have : Countable Λ := (hΛ.countable hμ hδ).to_subtype
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hρ : ∀ z, 0 < massRadius μ z := hμ.massRadius_pos
  have hpos : ∀ a z, 0 < 1 + (dist a z / massRadius μ z) ^ m := fun a z ↦ by
    have := pow_nonneg (div_nonneg (dist_nonneg (x := a) (y := z)) (hρ z).le) m; linarith
  set β : ℂ → ℂ → ℝ≥0∞ := fun a z ↦ ENNReal.ofReal (1 / (1 + (dist a z / massRadius μ z) ^ m))
    with hβ
  obtain ⟨hK₁, hK₂⟩ := isSampling_beta_bounds (β := β) hρ (fun _ _ ↦ rfl)
    (fun z ↦ (h6m μ hμ Λ hΛ z).1) (fun a ↦ (h5m μ hμ a).2)
  have hβm : ∀ a : Λ, Measurable (β a) := by
    intro a
    have hρc : Continuous (massRadius μ) := hμ.continuous_massRadius
    exact (continuous_const.div (continuous_const.add (((continuous_const.dist
      continuous_id).div hρc fun z ↦ (hρ z).ne').pow m)) fun z ↦ (hpos a
      z).ne').measurable.ennreal_ofReal
  set Cc := max C 1
  have hdom' : ∀ f : ℂ → ℂ, MemFock φ μ ∞ f → ∀ z,
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal Cc *
        ∑' a : Λ, ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) * β a z := by
    intro f hf z
    refine (hC f hf z).trans ?_
    gcongr with a
    · exact le_max_left _ _
    · rw [hβ, ← ENNReal.ofReal_mul (by positivity), mul_one_div]
  set Cu := Cc * max (2 ^ m * C₆) 1 * max (2 ^ m * C₅) 1 with hCu
  set L : ℝ≥0 := max (max B 1) Cu.toNNReal
  have hL1 : (1 : ℝ≥0) ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have hL0 : (L : ℝ≥0∞) ≠ 0 := by
    have : (0 : ℝ≥0) < L := lt_of_lt_of_le one_pos hL1
    exact_mod_cast this.ne'
  have hCuL : ENNReal.ofReal Cu ≤ L := by
    rw [ENNReal.ofReal]; exact_mod_cast le_max_right _ _
  refine ⟨L, lt_of_lt_of_le one_pos hL1, fun f hf ↦ ⟨fun _ ↦ ?_, ?_⟩⟩
  · -- lower inequality: Bessel
    calc (L : ℝ≥0∞)⁻¹ * seqNorm φ p Λ f ≤ (L : ℝ≥0∞)⁻¹ * (L * fockNorm φ μ p f) := by
          gcongr
          refine (hB f hf).trans ?_
          gcongr
          exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
      _ = fockNorm φ μ p f := ENNReal.inv_mul_cancel_left hL0 ENNReal.coe_ne_top
  · refine le_trans ?_ (mul_le_mul_left hCuL _)
    have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
    have hfi : MemFock φ μ ∞ f := hf.of_le hφ hp le_top
    set S := seqNorm φ p Λ f with hS
    rcases eq_or_ne p ∞ with rfl | hpt
    · rw [fockNorm_top]
      refine iSup_le fun z ↦ (hdom' f hfi z).trans ?_
      calc ENNReal.ofReal Cc * ∑' a : Λ, ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) * β a z
          ≤ ENNReal.ofReal Cc * ∑' a : Λ, S * β a z := by
            gcongr with a
            exact ofReal_le_seqNorm hp0 a.property f
        _ = ENNReal.ofReal Cc * S * ∑' a : Λ, β a z := by
            rw [ENNReal.tsum_mul_left, mul_assoc]
        _ ≤ ENNReal.ofReal Cc * S * ENNReal.ofReal (max (2 ^ m * C₆) 1 * max (2 ^ m * C₅) 1) := by
            gcongr
            refine (hK₁ z).trans (ENNReal.ofReal_le_ofReal ?_)
            calc 2 ^ m * C₆ ≤ max (2 ^ m * C₆) 1 * 1 := by rw [mul_one]; exact le_max_left _ _
              _ ≤ _ := by gcongr; exact le_max_right _ _
        _ = ENNReal.ofReal Cu * S := by
            have h1 : (0 : ℝ) ≤ Cc := by positivity
            have h2 : (0 : ℝ) ≤ max (2 ^ m * C₆) 1 := by positivity
            rw [hCu, ENNReal.ofReal_mul (mul_nonneg h1 h2), ENNReal.ofReal_mul h1,
              ENNReal.ofReal_mul h2]
            ring
    · rw [Incl.fockNorm_eq_lintegral_sigma hp0 hpt hf.1.continuous hφc]
      have hq : 1 ≤ p.toReal := by
        rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpt hp
      have key := Incl.lintegral_tsum_rpow_le (ν := sigmaMeasure μ) hq
        (fun a : Λ ↦ ENNReal.ofReal (‖f a‖ * Real.exp (-φ a))) (fun a : Λ ↦ β a) hβm
        (by positivity) hK₁ hK₂ _ (hdom' f hfi)
      refine key.trans (le_of_eq ?_)
      rw [hS]
      simp only [seqNorm, hpt, ↓reduceIte, hCu]

/-- Dividing out finitely many zeros one at a time (`dslope`): an entire `f` vanishing on `Λ`
is `∏_{s ∈ t} (z - s) · Q` with `Q` entire vanishing on `Λ ∖ t`, for every finite `t ⊆ Λ`. -/
private theorem exists_eq_prod_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) {Λ : Set ℂ}
    (hf0 : ∀ a ∈ Λ, f a = 0) (t : Finset ℂ) (ht : ↑t ⊆ Λ) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ (∀ z, f z = (∏ s ∈ t, (z - s)) * Q z) ∧
      ∀ b ∈ Λ, b ∉ t → Q b = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨f, hf, fun z ↦ by simp, fun b hb _ ↦ hf0 b hb⟩
  | insert a t hat ih =>
    obtain ⟨Q, hQd, hfQ, hQ0⟩ :=
      ih ((Finset.coe_subset.2 (Finset.subset_insert a t)).trans ht)
    have ha : a ∈ Λ := ht (by simp)
    have hQa : Q a = 0 := hQ0 a ha hat
    refine ⟨dslope Q a, differentiableOn_univ.1
      ((Complex.differentiableOn_dslope univ_mem).2 hQd.differentiableOn), fun z ↦ ?_,
      fun b hb hbt ↦ ?_⟩
    · have h := sub_smul_dslope Q a z
      rw [hQa, sub_zero, smul_eq_mul] at h
      rw [Finset.prod_insert hat, hfQ z, ← h]
      ring
    · have hba : b ≠ a := fun h ↦ hbt (h ▸ Finset.mem_insert_self _ _)
      have hbt' : b ∉ t := fun h ↦ hbt (Finset.mem_insert_of_mem h)
      rw [dslope_of_ne _ hba, slope_def_field, hQ0 b hb hbt', hQa]
      simp

/-- Helper for `IsSampling.isUniquenessSet_top`: decay of the quotient `Q = f/∏(z - s)`. -/
private theorem uniqueness_hstar {φ : ℂ → ℝ} {f Q : ℂ → ℂ} {t : Finset ℂ} {m : ℕ}
    {H Mp R₀ ρ₀ : ℝ} (htcard : t.card = m) (hfQ : ∀ z, f z = (∏ s ∈ t, (z - s)) * Q z)
    (hfH : ∀ z, ‖f z‖ ≤ H * Real.exp (φ z)) (hH0 : 0 ≤ H) (hMp0 : 0 ≤ Mp)
    (hR₀ : R₀ = 1 + 2 * ∑ s ∈ t, ‖s‖) (hρ₀0 : 0 < ρ₀)
    (hM : ∀ z, ‖z‖ ≤ R₀ → ‖Q z‖ * Real.exp (-φ z) ≤ Mp) (z : ℂ) :
    ‖Q z‖ * Real.exp (-φ z) ≤
      (Mp * (1 + R₀ / ρ₀) ^ (m : ℝ) + H * 2 ^ m * (1 + 1 / ρ₀) ^ (m : ℝ)) *
        (1 + ‖z‖ / ρ₀) ^ (-(m : ℝ)) := by
  have hR₀1 : 1 ≤ R₀ := by
    have : 0 ≤ ∑ s ∈ t, ‖s‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  set K := Mp * (1 + R₀ / ρ₀) ^ (m : ℝ) + H * 2 ^ m * (1 + 1 / ρ₀) ^ (m : ℝ) with hK
  have hv : 0 < 1 + ‖z‖ / ρ₀ := by positivity
  by_cases hz : ‖z‖ ≤ R₀
  · have h1 : ‖Q z‖ * Real.exp (-φ z) ≤ Mp := hM z hz
    have h2 : 1 ≤ (1 + R₀ / ρ₀) ^ (m : ℝ) * (1 + ‖z‖ / ρ₀) ^ (-(m : ℝ)) := by
      have h3 := rpow_neg_le_mul_rpow_neg (u := 1 + ‖z‖ / ρ₀) (v := 1 + R₀ / ρ₀) (L := 1)
        (m := m) hv (by positivity) one_pos (by
          rw [one_mul]; gcongr) (Nat.cast_nonneg m)
      rw [Real.one_rpow, one_mul] at h3
      calc (1 : ℝ) = (1 + R₀ / ρ₀) ^ (m : ℝ) * (1 + R₀ / ρ₀) ^ (-(m : ℝ)) := by
            rw [← Real.rpow_add (by positivity)]; simp
        _ ≤ _ := by gcongr
    calc ‖Q z‖ * Real.exp (-φ z) ≤ Mp * 1 := by rw [mul_one]; exact h1
      _ ≤ Mp * ((1 + R₀ / ρ₀) ^ (m : ℝ) * (1 + ‖z‖ / ρ₀) ^ (-(m : ℝ))) := by
          gcongr
      _ = Mp * (1 + R₀ / ρ₀) ^ (m : ℝ) * (1 + ‖z‖ / ρ₀) ^ (-(m : ℝ)) := by ring
      _ ≤ K * (1 + ‖z‖ / ρ₀) ^ (-(m : ℝ)) := by
          gcongr
          rw [hK]; exact le_add_of_nonneg_right (by positivity)
  · push Not at hz
    have hz1 : 1 ≤ ‖z‖ := hR₀1.trans hz.le
    have hz0 : 0 < ‖z‖ := by linarith
    -- `|∏ (z - s)| ≥ (|z|/2)^m`
    have hzs : ∀ s ∈ t, ‖z‖ / 2 ≤ ‖z - s‖ := by
      intro s hs
      have h1 : ‖s‖ ≤ ∑ s ∈ t, ‖s‖ :=
        Finset.single_le_sum (f := fun s ↦ ‖s‖) (fun _ _ ↦ norm_nonneg _) hs
      have h2 := norm_sub_norm_le z s
      linarith
    have hprod : (‖z‖ / 2) ^ m ≤ ‖∏ s ∈ t, (z - s)‖ := by
      rw [norm_prod, ← htcard, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hzs
    have hprod0 : 0 < (‖z‖ / 2) ^ m := by positivity
    have hQz : ‖Q z‖ ≤ H * Real.exp (φ z) * (2 ^ m * ‖z‖ ^ (-(m : ℝ))) := by
      have h1 : ‖f z‖ = ‖∏ s ∈ t, (z - s)‖ * ‖Q z‖ := by rw [hfQ z, norm_mul]
      have h2 : ‖Q z‖ ≤ ‖f z‖ / (‖z‖ / 2) ^ m := by
        rw [le_div_iff₀ hprod0, h1, mul_comm]
        exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
      refine h2.trans ?_
      rw [Real.rpow_neg hz0.le, Real.rpow_natCast, div_pow, div_div_eq_mul_div]
      calc ‖f z‖ * 2 ^ m / ‖z‖ ^ m ≤ H * Real.exp (φ z) * 2 ^ m / ‖z‖ ^ m := by
            gcongr; exact hfH z
        _ = _ := by ring
    have h3 : ‖z‖ ^ (-(m : ℝ)) ≤ (1 + 1 / ρ₀) ^ (m : ℝ) * (1 + ‖z‖ / ρ₀) ^ (-(m : ℝ)) :=
      rpow_neg_le_mul_rpow_neg (u := 1 + ‖z‖ / ρ₀) (v := ‖z‖) (L := 1 + 1 / ρ₀) hv hz0
        (by positivity) (by
          rw [add_mul, one_mul, one_div_mul_eq_div]
          have : 0 ≤ ‖z‖ / ρ₀ := by positivity
          linarith) (Nat.cast_nonneg m)
    calc ‖Q z‖ * Real.exp (-φ z)
        ≤ H * Real.exp (φ z) * (2 ^ m * ‖z‖ ^ (-(m : ℝ))) * Real.exp (-φ z) := by gcongr
      _ = H * 2 ^ m * ‖z‖ ^ (-(m : ℝ)) := by
          rw [show H * Real.exp (φ z) * (2 ^ m * ‖z‖ ^ (-(m : ℝ))) * Real.exp (-φ z) =
            H * 2 ^ m * ‖z‖ ^ (-(m : ℝ)) * (Real.exp (φ z) * Real.exp (-φ z)) by ring,
            ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ H * 2 ^ m * ((1 + 1 / ρ₀) ^ (m : ℝ) * (1 + ‖z‖ / ρ₀) ^ (-(m : ℝ))) := by gcongr
      _ = H * 2 ^ m * (1 + 1 / ρ₀) ^ (m : ℝ) * (1 + ‖z‖ / ρ₀) ^ (-(m : ℝ)) := by ring
      _ ≤ K * (1 + ‖z‖ / ρ₀) ^ (-(m : ℝ)) := by
          gcongr
          rw [hK]; exact le_add_of_nonneg_left (by positivity)

/-- Helper for `IsSampling.isUniquenessSet_top`: the `F^p_φ` integral of the quotient `Q`. -/
private theorem uniqueness_hint {φ : ℂ → ℝ} {μ : Measure ℂ} {Q : ℂ → ℂ} {p : ℝ≥0∞} {m : ℕ}
    {K C₅ : ℝ} (hq : 1 ≤ p.toReal) (hK0 : 0 ≤ K) (hρ₀ : 0 < massRadius μ 0)
    (hstar : ∀ z, ‖Q z‖ * Real.exp (-φ z) ≤ K * (1 + ‖z‖ / massRadius μ 0) ^ (-(m : ℝ)))
    (h5 : ∫⁻ z, ENNReal.ofReal ((1 + qdist μ 0 z) ^ (-(m : ℝ))) ∂(sigmaMeasure μ) ≤
      ENNReal.ofReal C₅) :
    ∫⁻ z, ENNReal.ofReal (‖Q z‖ * Real.exp (-φ z)) ^ p.toReal ∂(sigmaMeasure μ) ≤
      ENNReal.ofReal (K ^ p.toReal) * ENNReal.ofReal C₅ := by
  calc ∫⁻ z, ENNReal.ofReal (‖Q z‖ * Real.exp (-φ z)) ^ p.toReal ∂(sigmaMeasure μ)
      ≤ ∫⁻ z, ENNReal.ofReal (K ^ p.toReal) *
          ENNReal.ofReal ((1 + qdist μ 0 z) ^ (-(m : ℝ))) ∂(sigmaMeasure μ) := by
        refine lintegral_mono fun z ↦ ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hv : 1 ≤ 1 + ‖z‖ / massRadius μ 0 := le_add_of_nonneg_right (by positivity)
        have hqd : qdist μ 0 z = ‖z‖ / massRadius μ 0 := by rw [qdist, dist_zero_left]
        rw [hqd]
        calc (‖Q z‖ * Real.exp (-φ z)) ^ p.toReal
            ≤ (K * (1 + ‖z‖ / massRadius μ 0) ^ (-(m : ℝ))) ^ p.toReal :=
              Real.rpow_le_rpow (by positivity) (hstar z) (by linarith)
          _ = K ^ p.toReal * (1 + ‖z‖ / massRadius μ 0) ^ (-(m : ℝ) * p.toReal) := by
              rw [Real.mul_rpow hK0 (by positivity), ← Real.rpow_mul (by positivity)]
          _ ≤ K ^ p.toReal * (1 + ‖z‖ / massRadius μ 0) ^ (-(m : ℝ)) := by
              gcongr
              have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
              nlinarith
    _ = ENNReal.ofReal (K ^ p.toReal) *
          ∫⁻ z, ENNReal.ofReal ((1 + qdist μ 0 z) ^ (-(m : ℝ))) ∂(sigmaMeasure μ) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by gcongr


/-- A sampling set for `F^p_φ` is a uniqueness set for `F^∞_φ` (proof of Theorem 36(a); for
`p < ∞` it uses Corollary 32: `f/((z - λ₁)⋯(z - λ_m)) ∈ F^p_φ` vanishes on the sampling set
`Λ ∖ {λ₁, …, λ_m}`).  This is the form of the hypothesis of M13's `lemma29`. -/
theorem IsSampling.isUniquenessSet_top {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hΛ : IsSampling φ μ p Λ) :
    IsUniquenessSet φ μ ∞ Λ := by
  rcases eq_or_ne p ∞ with rfl | hpt
  · exact hΛ.isUniquenessSet hφ
  intro f hf hf0
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨m₅, -, h5⟩ := lemma5b_sigma Cd
  set m : ℕ := ⌈m₅⌉₊
  obtain ⟨C₅, -, h5m⟩ := h5 m (Nat.le_ceil _)
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  by_cases hfin : Λ.Finite
  · -- then `∅ ∈ Samp F^p_φ`, impossible
    exfalso
    have hS := corollary32 hφ hp hΛ hfin
    rw [sdiff_self] at hS
    obtain ⟨C, hC, hR⟩ := remark6 φ μ hφ p hp
    obtain ⟨g, hg, -, hg0⟩ := (hR 0).2
    have h0 := hS.isUniquenessSet hφ g hg (by simp)
    rw [h0, Pi.zero_apply, norm_zero] at hg0
    have : 0 < C⁻¹ * Real.exp (φ 0) := by positivity
    linarith
  obtain ⟨t, ht, htcard⟩ := Set.Infinite.exists_subset_card_eq hfin m
  obtain ⟨Q, hQd, hfQ, hQ0⟩ := exists_eq_prod_mul hf.1 hf0 t ht
  -- `Q ∈ F^p_φ`
  set H := (fockNorm φ μ ∞ f).toReal
  have hfH : ∀ z, ‖f z‖ ≤ H * Real.exp (φ z) := fun z ↦ by
    have h1 : ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ fockNorm φ μ ∞ f := by
      rw [fockNorm_top]; exact le_iSup (fun ζ ↦ ENNReal.ofReal (‖f ζ‖ * Real.exp (-φ ζ))) z
    have h2 := (ENNReal.ofReal_le_iff_le_toReal hf.2.ne).1 h1
    calc ‖f z‖ = ‖f z‖ * Real.exp (-φ z) * Real.exp (φ z) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ H * Real.exp (φ z) := by gcongr
  set R₀ := 1 + 2 * ∑ s ∈ t, ‖s‖
  set ρ₀ := massRadius μ 0
  have hρ₀0 : 0 < ρ₀ := hμ.massRadius_pos 0
  have hQc : Continuous fun z ↦ ‖Q z‖ * Real.exp (-φ z) :=
    hQd.continuous.norm.mul (Real.continuous_exp.comp hφc.neg)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
    hQc.continuousOn
  set Mp := max M 0
  set K := Mp * (1 + R₀ / ρ₀) ^ (m : ℝ) + H * 2 ^ m * (1 + 1 / ρ₀) ^ (m : ℝ)
  have hK0 : 0 ≤ K := by positivity
  have hstar := uniqueness_hstar htcard hfQ hfH ENNReal.toReal_nonneg (le_max_right _ _) rfl hρ₀0
    (fun z hz ↦ by
      have := hM z (by simpa using hz)
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_max_left _ _)))
  have hq : 1 ≤ p.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpt hp
  have hint := uniqueness_hint (K := K) hq hK0 hρ₀0 hstar (h5m μ hμ 0).1
  have hQmem : MemFock φ μ p Q := by
    refine ⟨hQd, ?_⟩
    rw [Incl.fockNorm_eq_lintegral_sigma hp0 hpt hQd.continuous hφc]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hint)
  have hS := corollary32 hφ hp hΛ t.finite_toSet
  have hQ := hS.isUniquenessSet hφ Q hQmem fun b hb ↦ hQ0 b hb.1 hb.2
  funext z
  rw [hfQ z, hQ]
  simp

/-! ## Theorem 36 -/

/-- **Theorem 36, step (c)** (paper, pp. 900–901), general doubling weights: if a `ρ`-separated
`Λ` is in `Samp F^∞_{(1+ε)φ}` for some `ε > 0`, then `Λ ∈ Samp F^p_φ` for every `p ∈ [1, ∞]`.
(Proved without duality: apply the `F^∞_{(1+ε)φ}` sampling inequality to `f P_z`.) -/
theorem theorem36c {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {ε : ℝ} (hε : 0 < ε)
    {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ)
    (hΛ : IsSampling (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) ∞ Λ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : IsSampling φ μ p Λ := by
  obtain ⟨L, -, hL⟩ := hΛ
  refine isSampling_of_forall_le_tsum hφ hsep (fun m ↦ ?_) hp
  obtain ⟨C₁₈, hP⟩ := theorem18 φ μ hφ ε hε m
  set Cp := max C₁₈ 0
  refine ⟨L * Cp, fun f hf z ↦ ?_⟩
  obtain ⟨P, hPd, hP1, hPb⟩ := hP z
  have hD : ∀ ζ, 1 ≤ 1 + (dist ζ z / massRadius μ z) ^ m := fun ζ ↦ by
    have := pow_nonneg (div_nonneg (dist_nonneg (x := ζ) (y := z)) (massRadius_nonneg μ z)) m
    linarith
  -- `|P(ζ)| ≤ C₊ e^{ε(φ(ζ) - φ(z))} / (1 + (|ζ - z|/ρ(z))^m)`
  have hPb' : ∀ ζ, ‖P ζ‖ ≤ Cp * Real.exp (ε * (φ ζ - φ z)) /
      (1 + (dist ζ z / massRadius μ z) ^ m) := fun ζ ↦
    (hPb ζ).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      (zero_le_one.trans (hD ζ)))
  have hpt : ∀ ζ, ENNReal.ofReal (‖f ζ‖ * Real.exp (-φ ζ)) ≤ fockNorm φ μ ∞ f := fun ζ ↦ by
    rw [fockNorm_top]; exact le_iSup (fun ζ ↦ ENNReal.ofReal (‖f ζ‖ * Real.exp (-φ ζ))) ζ
  set H := (fockNorm φ μ ∞ f).toReal
  have hfH : ∀ ζ, ‖f ζ‖ ≤ H * Real.exp (φ ζ) := fun ζ ↦ by
    have h1 := (ENNReal.ofReal_le_iff_le_toReal hf.2.ne).1 (hpt ζ)
    calc ‖f ζ‖ = ‖f ζ‖ * Real.exp (-φ ζ) * Real.exp (φ ζ) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ H * Real.exp (φ ζ) := by gcongr
  -- `f P ∈ F^∞_{(1+ε)φ}`
  have hmem : MemFock (fun ζ ↦ (1 + ε) * φ ζ) (ENNReal.ofReal (1 + ε) • μ) ∞
      (fun ζ ↦ f ζ * P ζ) := by
    refine ⟨hf.1.mul hPd, ?_⟩
    rw [fockNorm_top]
    refine lt_of_le_of_lt (iSup_le fun ζ ↦ ENNReal.ofReal_le_ofReal (q := H * Cp *
      Real.exp (-(ε * φ z))) ?_) ENNReal.ofReal_lt_top
    have hP' : ‖P ζ‖ ≤ Cp * Real.exp (ε * (φ ζ - φ z)) :=
      (hPb' ζ).trans (div_le_self (by positivity) (hD ζ))
    rw [norm_mul]
    calc ‖f ζ‖ * ‖P ζ‖ * Real.exp (-((1 + ε) * φ ζ))
        ≤ (H * Real.exp (φ ζ)) * (Cp * Real.exp (ε * (φ ζ - φ z))) *
            Real.exp (-((1 + ε) * φ ζ)) := by
          gcongr
          exact hfH ζ
      _ = H * Cp * (Real.exp (φ ζ) * Real.exp (ε * (φ ζ - φ z)) *
            Real.exp (-((1 + ε) * φ ζ))) := by ring
      _ = H * Cp * Real.exp (-(ε * φ z)) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hsamp := (hL _ hmem).2
  -- the sampling inequality at `z`
  set T := ∑' a : Λ, ENNReal.ofReal
    (‖f a‖ * Real.exp (-φ a) / (1 + (dist (a : ℂ) z / massRadius μ z) ^ m))
  have hseq : seqNorm (fun ζ ↦ (1 + ε) * φ ζ) ∞ Λ (fun ζ ↦ f ζ * P ζ) ≤
      ENNReal.ofReal (Cp * Real.exp (-(ε * φ z))) * T := by
    simp only [seqNorm, ↓reduceIte]
    refine iSup₂_le fun a ha ↦ ?_
    calc ENNReal.ofReal (‖f a * P a‖ * Real.exp (-((1 + ε) * φ a)))
        ≤ ENNReal.ofReal (Cp * Real.exp (-(ε * φ z)) *
            (‖f a‖ * Real.exp (-φ a) / (1 + (dist a z / massRadius μ z) ^ m))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul]
          calc ‖f a‖ * ‖P a‖ * Real.exp (-((1 + ε) * φ a))
              ≤ ‖f a‖ * (Cp * Real.exp (ε * (φ a - φ z)) /
                  (1 + (dist a z / massRadius μ z) ^ m)) * Real.exp (-((1 + ε) * φ a)) := by
                gcongr; exact hPb' a
            _ = Cp * (Real.exp (ε * (φ a - φ z)) * Real.exp (-((1 + ε) * φ a))) *
                (‖f a‖ / (1 + (dist a z / massRadius μ z) ^ m)) := by ring
            _ = Cp * (Real.exp (-(ε * φ z)) * Real.exp (-φ a)) *
                (‖f a‖ / (1 + (dist a z / massRadius μ z) ^ m)) := by
                rw [← Real.exp_add, ← Real.exp_add]; ring_nf
            _ = _ := by ring
      _ = ENNReal.ofReal (Cp * Real.exp (-(ε * φ z))) *
            ENNReal.ofReal (‖f a‖ * Real.exp (-φ a) / (1 + (dist a z / massRadius μ z) ^ m)) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ _ := by
          gcongr
          exact le_tsum (f := fun a : Λ ↦ ENNReal.ofReal
            (‖f a‖ * Real.exp (-φ a) / (1 + (dist (a : ℂ) z / massRadius μ z) ^ m))) ⟨a, ha⟩
  have hfz : ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) =
      ENNReal.ofReal (‖f z * P z‖ * Real.exp (-((1 + ε) * φ z))) *
        ENNReal.ofReal (Real.exp (ε * φ z)) := by
    rw [← ENNReal.ofReal_mul (by positivity), hP1, mul_one, mul_assoc, ← Real.exp_add]
    ring_nf
  have hfz' : ENNReal.ofReal (‖f z * P z‖ * Real.exp (-((1 + ε) * φ z))) ≤
      fockNorm (fun ζ ↦ (1 + ε) * φ ζ) (ENNReal.ofReal (1 + ε) • μ) ∞ (fun ζ ↦ f ζ * P ζ) := by
    rw [fockNorm_top]
    exact le_iSup (fun ζ ↦ ENNReal.ofReal (‖f ζ * P ζ‖ * Real.exp (-((1 + ε) * φ ζ)))) z
  have hone : ENNReal.ofReal (Cp * Real.exp (-(ε * φ z))) * ENNReal.ofReal (Real.exp (ε * φ z)) =
      ENNReal.ofReal Cp := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]; simp
  calc ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))
      ≤ L * (ENNReal.ofReal (Cp * Real.exp (-(ε * φ z))) * T) *
          ENNReal.ofReal (Real.exp (ε * φ z)) := by
        rw [hfz]; gcongr; exact hfz'.trans (hsamp.trans (by gcongr))
    _ = L * ENNReal.ofReal Cp * T := by rw [← hone]; ring
    _ = ENNReal.ofReal (L * Cp) * T := by
        rw [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- The hypothesis of M13's `lemma29` for a separated sampling sequence of a regular weight:
every weak limit is a uniqueness set for `F^∞` (Proposition 28(a) and
`IsSampling.isUniquenessSet_top`). -/
private theorem exists_isSampling_one_add {Cd : ℝ≥0} {K : ℝ} {φ w : ℂ → ℝ}
    (hφ : IsRegularWeight φ w Cd K) {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ}
    (hsep : IsRhoSeparated (densityMeasure w) Λ) (hΛ : IsSampling φ (densityMeasure w) p Λ) :
    ∃ ε : ℝ, 0 < ε ∧
      IsSampling (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • densityMeasure w) ∞ Λ :=
  lemma29 hφ fun _ _ _ hL ↦
    (proposition28a hφ hp hsep hΛ hL).isUniquenessSet_top (hL.isRegularWeight hφ).doublingWeight
      hp

/-- **Theorem 36, step (a)** (paper, p. 899), regular weights: a `ρ`-separated
`Λ ∈ Samp F^p_φ` is in `Samp F^∞_φ`. -/
theorem theorem36a {Cd : ℝ≥0} {K : ℝ} {φ w : ℂ → ℝ} (hφ : IsRegularWeight φ w Cd K)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ} (hsep : IsRhoSeparated (densityMeasure w) Λ)
    (hΛ : IsSampling φ (densityMeasure w) p Λ) : IsSampling φ (densityMeasure w) ∞ Λ := by
  obtain ⟨ε, hε, hS⟩ := exists_isSampling_one_add hφ hp hsep hΛ
  exact theorem36c hφ.doublingWeight hε hsep hS le_top

/-- **Theorem 36, step (b)** (paper, pp. 899–900), regular weights: a `ρ`-separated
`Λ ∈ Samp F^∞_φ` is in `Samp F^∞_{(1+ε)φ}` for some `ε > 0`. -/
theorem theorem36b {Cd : ℝ≥0} {K : ℝ} {φ w : ℂ → ℝ} (hφ : IsRegularWeight φ w Cd K)
    {Λ : Set ℂ} (hsep : IsRhoSeparated (densityMeasure w) Λ)
    (hΛ : IsSampling φ (densityMeasure w) ∞ Λ) :
    ∃ ε : ℝ, 0 < ε ∧
      IsSampling (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • densityMeasure w) ∞ Λ :=
  exists_isSampling_one_add hφ le_top hsep hΛ

/-- **Theorem 36 for regular weights**: if `Λ ∈ Samp F^p_φ` is `ρ`-separated, there is `ε > 0`
with `Λ ∈ Samp F^{p'}_{(1+ε)φ}` for all `p' ∈ [1, ∞]`. -/
theorem theorem36_regular {Cd : ℝ≥0} {K : ℝ} {φ w : ℂ → ℝ} (hφ : IsRegularWeight φ w Cd K)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ} (hΛ : IsSampling φ (densityMeasure w) p Λ)
    (hsep : IsRhoSeparated (densityMeasure w) Λ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p' : ℝ≥0∞, 1 ≤ p' →
      IsSampling (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • densityMeasure w) p' Λ := by
  obtain ⟨ε₀, hε₀, hS⟩ := exists_isSampling_one_add hφ hp hsep hΛ
  set ε := Real.sqrt (1 + ε₀) - 1 with hεdef
  have hsq : (1 + ε) * (1 + ε) = 1 + ε₀ := by
    rw [hεdef, add_sub_cancel, Real.mul_self_sqrt (by linarith)]
  have hε : 0 < ε := by
    rw [hεdef, sub_pos]
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  have hc : (0 : ℝ) < 1 + ε := by linarith
  have hμ := hφ.doublingWeight.isDoublingMeasure hφ.doublingWith
  have hψ := hφ.doublingWeight.const_mul hc
  have hsepν : IsRhoSeparated (ENNReal.ofReal (1 + ε) • densityMeasure w) Λ :=
    (isRhoSeparated_smul_iff hμ hc Λ).2 hsep
  have hSψ : IsSampling (fun z ↦ (1 + ε) * ((fun z ↦ (1 + ε) * φ z) z))
      (ENNReal.ofReal (1 + ε) • ENNReal.ofReal (1 + ε) • densityMeasure w) ∞ Λ := by
    have e1 : (fun z ↦ (1 + ε) * ((fun z ↦ (1 + ε) * φ z) z)) = fun z ↦ (1 + ε₀) * φ z :=
      funext fun z ↦ by simp only; rw [← mul_assoc, hsq]
    have e2 : ENNReal.ofReal (1 + ε) • ENNReal.ofReal (1 + ε) • densityMeasure w =
        ENNReal.ofReal (1 + ε₀) • densityMeasure w := by
      rw [smul_smul, ← ENNReal.ofReal_mul hc.le, hsq]
    rw [e1, e2]; exact hS
  exact ⟨ε, hε, fun p' hp' ↦ theorem36c hψ hε hsepν hSψ hp'⟩

/-- **Theorem 36** (paper, p. 899): if `Λ ∈ Samp F^p_φ` is `ρ`-separated, there is `ε > 0` such
that `Λ ∈ Samp F^{p'}_{(1+ε)φ}` for all `p' ∈ [1, ∞]`. -/
theorem theorem36 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (Λ : Set ℂ) (hΛ : IsSampling φ μ p Λ) (hsep : IsRhoSeparated μ Λ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p' : ℝ≥0∞, 1 ≤ p' →
      IsSampling (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p' Λ := by
  obtain ⟨ψ, w, Cd', K, C, hreg, hC, hψφ, hρ, -⟩ := exists_isRegularWeight_comparable hφ
  have hmφ : Measurable φ := (continuousOn_univ.1 hφ.weight.continuousOn).measurable
  have hmψ : Measurable ψ :=
    (continuousOn_univ.1 hreg.doublingWeight.weight.continuousOn).measurable
  have hφψ : ∀ z, |φ z - ψ z| ≤ C := fun z ↦ by rw [abs_sub_comm]; exact hψφ z
  have hΛ' := (isSampling_iff_of_comparable hC hφψ hρ hmφ hmψ p Λ).1 hΛ
  have hsep' := (isRhoSeparated_iff_of_comparable hρ hC Λ).1 hsep
  obtain ⟨ε, hε, hS⟩ := theorem36_regular hreg hp hΛ' hsep'
  refine ⟨ε, hε, fun p' hp' ↦ ?_⟩
  have hc : (0 : ℝ) < 1 + ε := by linarith
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hν := hreg.doublingWeight.isDoublingMeasure hreg.doublingWith
  obtain ⟨Aμ, hAμ1, hAμ⟩ := massRadius_smul_comparison Cd (1 + ε) hc
  obtain ⟨Aν, hAν1, hAν⟩ := massRadius_smul_comparison Cd' (1 + ε) hc
  set C' := max ((1 + ε) * C) (Aν * Aμ * C)
  have hC' : 0 < C' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hAμ0 : 0 < Aμ := by linarith
  have hAν0 : 0 < Aν := by linarith
  have hcmp : ∀ z, C'⁻¹ * massRadius (ENNReal.ofReal (1 + ε) • μ) z ≤
      massRadius (ENNReal.ofReal (1 + ε) • densityMeasure w) z ∧
      massRadius (ENNReal.ofReal (1 + ε) • densityMeasure w) z ≤
        C' * massRadius (ENNReal.ofReal (1 + ε) • μ) z := by
    intro z
    set ρ₁ := massRadius (ENNReal.ofReal (1 + ε) • μ) z
    set ρ₂ := massRadius (ENNReal.ofReal (1 + ε) • densityMeasure w) z
    have hρ₁ : 0 ≤ ρ₁ := massRadius_nonneg _ _
    have hρ₂ : 0 ≤ ρ₂ := massRadius_nonneg _ _
    have a1 : massRadius μ z ≤ Aμ * ρ₁ := (inv_mul_le_iff₀ hAμ0).1 (hAμ μ hμ z).1
    have a2 : massRadius (densityMeasure w) z ≤ Aν * ρ₂ :=
      (inv_mul_le_iff₀ hAν0).1 (hAν _ hν z).1
    have a3 : massRadius μ z ≤ C * massRadius (densityMeasure w) z :=
      (inv_mul_le_iff₀ hC).1 (hρ z).1
    have a4 := (hρ z).2
    have a5 := (hAμ μ hμ z).2
    have a6 := (hAν _ hν z).2
    have hK : Aν * Aμ * C ≤ C' := le_max_right _ _
    constructor
    · rw [inv_mul_le_iff₀ hC']
      calc ρ₁ ≤ Aμ * massRadius μ z := a5
        _ ≤ Aμ * (C * (Aν * ρ₂)) := by
            gcongr; exact a3.trans (mul_le_mul_of_nonneg_left a2 hC.le)
        _ = (Aν * Aμ * C) * ρ₂ := by ring
        _ ≤ C' * ρ₂ := mul_le_mul_of_nonneg_right hK hρ₂
    · calc ρ₂ ≤ Aν * massRadius (densityMeasure w) z := a6
        _ ≤ Aν * (C * (Aμ * ρ₁)) := by
            gcongr; exact a4.trans (mul_le_mul_of_nonneg_left a1 hC.le)
        _ = (Aν * Aμ * C) * ρ₁ := by ring
        _ ≤ C' * ρ₁ := mul_le_mul_of_nonneg_right hK hρ₁
  have hφ₁₂ : ∀ z, |(1 + ε) * φ z - (1 + ε) * ψ z| ≤ C' := by
    intro z
    rw [← mul_sub, abs_mul, abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left (hφψ z) hc.le).trans (le_max_left _ _)
  exact (isSampling_iff_of_comparable hC' hφ₁₂ hcmp (measurable_const.mul hmφ)
    (measurable_const.mul hmψ) p' Λ).2 (hS p' hp')

end MMO
