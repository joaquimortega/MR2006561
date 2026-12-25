/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.SampInt.Basic

/-!
# M13, auxiliary lemmas for Lemma 27(b)

Blueprint: `blueprint/M13_SampInt.md`, §4.7.

A sampling sequence contains a `ρ`-separated sampling subsequence: a maximal `θ`-separated
subset `Λ' ⊆ Λ` (`θ` small) works, by the oscillation estimate (M07 `oscillation`).  For `p < ∞`
the bounded fibres of the nearest-point map `Λ → Λ'` and the bounded overlap of the discs
`D^1(a)`, `a ∈ Λ`, are needed; they come from Lemma 27(c) (passed as hypotheses).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

namespace SampIntAux

/-- A sum of a constant over the points of `S` satisfying `P`. -/
theorem tsum_ite_eq_encard_mul (S : Set ℂ) (P : ℂ → Prop) [DecidablePred P] (x : ℝ≥0∞) :
    ∑' a : S, (if P a then x else 0) = (S ∩ {a | P a}).encard * x := by
  rw [← ENNReal.tsum_set_const, tsum_subtype (S ∩ {a | P a}) (fun _ ↦ x),
    tsum_subtype S (fun a ↦ if P a then x else 0)]
  congr 1
  funext z
  by_cases hS : z ∈ S <;> by_cases hP : P z <;> simp [indicator, hS, hP]

/-- **Bounded fibres.** If every `a ∈ Λ` lies in `D^r(b(a))`, `b(a) ∈ Λ'`, and `Λ` has at most
`N` points in every disc `D^r(z)`, then `∑_{a ∈ Λ} G(b(a)) ≤ N ∑_{b ∈ Λ'} G(b)`. -/
theorem tsum_comp_le_of_mem_rhoBall {μ : Measure ℂ} {Λ Λ' : Set ℂ} {r : ℝ} {N : ℕ}
    (hcount : ∀ z : ℂ, (Λ ∩ rhoBall μ z r).encard ≤ N) (b : ℂ → ℂ)
    (hb : ∀ a ∈ Λ, b a ∈ Λ' ∧ a ∈ rhoBall μ (b a) r) (G : ℂ → ℝ≥0∞) :
    ∑' a : Λ, G (b a) ≤ N * ∑' c : Λ', G c := by
  classical
  calc ∑' a : Λ, G (b a)
      ≤ ∑' a : Λ, ∑' c : Λ', (if (a : ℂ) ∈ rhoBall μ c r then G c else 0) := by
        refine tsum_le_tsum fun a ↦ ?_
        refine le_trans ?_ (le_tsum _ ⟨b a, (hb a a.property).1⟩)
        simp [(hb a a.property).2]
    _ = ∑' c : Λ', ∑' a : Λ, (if (a : ℂ) ∈ rhoBall μ c r then G c else 0) := tsum_comm
    _ = ∑' c : Λ', (Λ ∩ rhoBall μ c r).encard * G c := by
        refine tsum_congr fun c ↦ ?_
        rw [tsum_ite_eq_encard_mul Λ (fun a ↦ a ∈ rhoBall μ c r)]
        rfl
    _ ≤ ∑' c : Λ', (N : ℝ≥0∞) * G c := by
        refine tsum_le_tsum fun c ↦ ?_
        gcongr
        have h := ENat.toENNReal_le.2 (hcount c)
        simpa using h
    _ = N * ∑' c : Λ', G c := ENNReal.tsum_mul_left

/-- **Bounded overlap.** If `Λ = ⋃ Λ_i` (finitely many), each `Λ_i` countable and every point
lies in at most `N_i` discs `D^1(a)`, `a ∈ Λ_i`, then
`∑_{a ∈ Λ} ∫_{D^1(a)} g dν ≤ (∑ N_i) ∫ g dν`. -/
theorem tsum_setLIntegral_le {μ ν : Measure ℂ} {n : ℕ} (Λs : Fin n → Set ℂ)
    (hc : ∀ i, (Λs i).Countable) (N : Fin n → ℕ)
    (hN : ∀ i z, {a ∈ Λs i | z ∈ rhoBall μ a 1}.encard ≤ N i) {g : ℂ → ℝ≥0∞}
    (hg : Measurable g) :
    ∑' a : ↥(⋃ i, Λs i), ∫⁻ ζ in rhoBall μ a 1, g ζ ∂ν ≤ (∑ i, (N i : ℝ≥0∞)) * ∫⁻ ζ, g ζ ∂ν := by
  classical
  refine (tsum_iUnion_le (fun a ↦ ∫⁻ ζ in rhoBall μ a 1, g ζ ∂ν) Λs).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have := (hc i).to_subtype
  calc ∑' a : Λs i, ∫⁻ ζ in rhoBall μ a 1, g ζ ∂ν
      = ∑' a : Λs i, ∫⁻ ζ, (rhoBall μ a 1).indicator g ζ ∂ν := by
        refine tsum_congr fun a ↦ ?_
        rw [lintegral_indicator (s := rhoBall μ a 1) isOpen_ball.measurableSet]
    _ = ∫⁻ ζ, ∑' a : Λs i, (rhoBall μ a 1).indicator g ζ ∂ν :=
        (lintegral_tsum fun a ↦ (hg.indicator isOpen_ball.measurableSet).aemeasurable).symm
    _ ≤ ∫⁻ ζ, (N i : ℝ≥0∞) * g ζ ∂ν := by
        refine lintegral_mono fun ζ ↦ ?_
        have h1 : ∑' a : Λs i, (rhoBall μ a 1).indicator g ζ =
            ∑' a : Λs i, (if ζ ∈ rhoBall μ a 1 then g ζ else 0) :=
          tsum_congr fun a ↦ by simp [indicator]
        rw [h1, tsum_ite_eq_encard_mul (Λs i) (fun a ↦ ζ ∈ rhoBall μ a 1)]
        gcongr
        have h' : (Λs i ∩ {a | ζ ∈ rhoBall μ a 1}).encard ≤ N i := hN i ζ
        exact (ENat.toENNReal_le.2 h').trans_eq (by simp)
    _ = (N i : ℝ≥0∞) * ∫⁻ ζ, g ζ ∂ν := lintegral_const_mul _ hg

/-- Points of `Λ` are close to a maximal `θ`-separated subset (`θ ≤ 1/2`). -/
theorem exists_near_of_maximal {μ : Measure ℂ} {θ : ℝ} (hθ : 0 ≤ θ) (hθ2 : θ ≤ 1 / 2)
    {Λ Λ' : Set ℂ}
    (hmax : ∀ a ∈ Λ, a ∉ Λ' → ∃ b ∈ Λ', dist a b < θ * max (massRadius μ a) (massRadius μ b))
    {a : ℂ} (ha : a ∈ Λ) :
    ∃ b ∈ Λ', dist a b ≤ 2 * θ * massRadius μ a ∧ dist a b ≤ 2 * θ * massRadius μ b := by
  by_cases haΛ' : a ∈ Λ'
  · refine ⟨a, haΛ', ?_, ?_⟩ <;> rw [dist_self] <;>
      exact mul_nonneg (by linarith) (massRadius_nonneg μ a)
  obtain ⟨b, hb, hab⟩ := hmax a ha haΛ'
  have hla := massRadius_le_add_dist μ a b
  have hlb := massRadius_le_add_dist μ b a
  rw [dist_comm] at hlb
  have hd := dist_nonneg (x := a) (y := b)
  refine ⟨b, hb, ?_, ?_⟩
  · rcases le_total (massRadius μ a) (massRadius μ b) with h | h
    · rw [max_eq_right h] at hab
      have : dist a b * (1 - θ) ≤ θ * massRadius μ a := by nlinarith
      nlinarith
    · rw [max_eq_left h] at hab
      nlinarith [massRadius_nonneg μ a]
  · rcases le_total (massRadius μ a) (massRadius μ b) with h | h
    · rw [max_eq_right h] at hab
      nlinarith [massRadius_nonneg μ b]
    · rw [max_eq_left h] at hab
      have : dist a b * (1 - θ) ≤ θ * massRadius μ b := by nlinarith
      nlinarith

/-- `‖F‖_{L^p(ν)}^p = ∫ |F|^p dν` (`0 < p < ∞`). -/
theorem eLpNorm_rpow_toReal {F : ℂ → ℂ} {ν : Measure ℂ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞)
    (hF : AEStronglyMeasurable F ν) :
    eLpNorm F p ν ^ p.toReal = ∫⁻ ζ, ‖F ζ‖ₑ ^ p.toReal ∂ν := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hF, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one]

/-- From `X ≤ A + B X` with `B ≤ 1/2` and `X < ∞` to `X ≤ 2A`. -/
theorem le_two_mul_of_le_add_mul {X A B : ℝ≥0∞} (hX : X ≠ ∞) (hB : B ≤ 2⁻¹)
    (h : X ≤ A + B * X) : X ≤ 2 * A := by
  have h1 : X / 2 + X / 2 ≤ A + X / 2 := by
    rw [ENNReal.add_halves]
    refine h.trans (add_le_add_right ?_ _)
    calc B * X ≤ 2⁻¹ * X := by gcongr
      _ = X / 2 := by rw [div_eq_mul_inv, mul_comm]
  have h2 : X / 2 ≤ A :=
    (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hX (by norm_num))).1 h1
  calc X = 2 * (X / 2) := (ENNReal.mul_div_cancel (by norm_num) (by norm_num)).symm
    _ ≤ 2 * A := by gcongr


/-- Choice of the separation constant `θ` and of `c₀ = C (2θ)^κ` in Lemma 27(b). -/
private theorem lemma27b_aux_params {Cs : ℝ≥0} (hCs : 0 < Cs) {Co κ r : ℝ} (hCo : 0 < Co)
    (hκ : 0 < κ) (hr : 0 < r) (N'' : ℕ) :
    ∃ θ c₀ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ θ ≤ r / 4 ∧ 0 ≤ c₀ ∧ c₀ = Co * (2 * θ) ^ κ ∧
      (Cs : ℝ) * c₀ ≤ 1 / (2 * (N'' + 1)) := by
  set ε₀ : ℝ := 1 / (2 * Cs * (N'' + 1)) with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  set θ : ℝ := min (min (1 / 4) (r / 4)) ((ε₀ / Co) ^ (1 / κ) / 2)
  have hθ0 : 0 < θ := by positivity
  have hθ4 : θ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hθr : θ ≤ r / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hθε : 2 * θ ≤ (ε₀ / Co) ^ (1 / κ) := by
    have := min_le_right (min (1 / 4) (r / 4)) ((ε₀ / Co) ^ (1 / κ) / 2); linarith
  refine ⟨θ, Co * (2 * θ) ^ κ, hθ0, hθ4, hθr, by positivity, rfl, ?_⟩
  have h1 : (2 * θ) ^ κ ≤ ((ε₀ / Co) ^ (1 / κ)) ^ κ :=
    Real.rpow_le_rpow (by positivity) hθε hκ.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hκ.ne', Real.rpow_one] at h1
  have hc₀ε : Co * (2 * θ) ^ κ ≤ ε₀ :=
    calc Co * (2 * θ) ^ κ ≤ Co * (ε₀ / Co) := by gcongr
      _ = ε₀ := by field_simp
  calc (Cs : ℝ) * (Co * (2 * θ) ^ κ) ≤ Cs * ε₀ := by gcongr
    _ = 1 / (2 * (N'' + 1)) := by rw [hε₀]; field_simp

/-- Pointwise step of the oscillation argument. -/
private theorem lemma27b_aux_osc {x y c : ℝ} {L : ℝ≥0∞}
    (h : ENNReal.ofReal |y - x| ≤ ENNReal.ofReal c * L) :
    ENNReal.ofReal x ≤ ENNReal.ofReal y + ENNReal.ofReal c * L :=
  calc ENNReal.ofReal x ≤ ENNReal.ofReal (y + |y - x|) := by
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [neg_abs_le (y - x)]
    _ ≤ ENNReal.ofReal y + ENNReal.ofReal |y - x| := ENNReal.ofReal_add_le
    _ ≤ _ := by gcongr

/-- The absorption constant is at most `1/2`. -/
private theorem lemma27b_aux_B_le {Cs : ℝ≥0} {c₀ q : ℝ} {N'' : ℕ} (hCs : 0 < Cs)
    (hc₀0 : 0 ≤ c₀) (hq1 : 1 ≤ q) (hCsc₀ : (Cs : ℝ) * c₀ ≤ 1 / (2 * (N'' + 1))) :
    (Cs : ℝ≥0∞) ^ q * 2 ^ (q - 1) * ENNReal.ofReal c₀ ^ q * N'' ≤ 2⁻¹ := by
  have hCs' : (0 : ℝ) < Cs := hCs
  have hq : 0 < q := by linarith
  have e1 : (Cs : ℝ≥0∞) ^ q = ENNReal.ofReal ((Cs : ℝ) ^ q) := by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg Cs.coe_nonneg hq.le]
  have e2 : (2 : ℝ≥0∞) ^ (q - 1) = ENNReal.ofReal ((2 : ℝ) ^ (q - 1)) := by
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith)]
  have e3 : ENNReal.ofReal c₀ ^ q = ENNReal.ofReal (c₀ ^ q) :=
    ENNReal.ofReal_rpow_of_nonneg hc₀0 hq.le
  have e4 : (N'' : ℝ≥0∞) = ENNReal.ofReal N'' := (ENNReal.ofReal_natCast _).symm
  have hB' : (Cs : ℝ≥0∞) ^ q * 2 ^ (q - 1) * ENNReal.ofReal c₀ ^ q * N'' =
      ENNReal.ofReal ((Cs * c₀) ^ q * 2 ^ (q - 1) * N'') := by
    rw [e1, e2, e3, e4, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      Real.mul_rpow hCs'.le hc₀0]
    ring_nf
  rw [hB', ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  set t : ℝ := 1 / (N'' + 1) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg N'' : (0 : ℝ) ≤ N'')]
  have h1 : (Cs * c₀) ^ q ≤ (1 / 2) ^ q * t := by
    calc ((Cs : ℝ) * c₀) ^ q ≤ (1 / (2 * (N'' + 1))) ^ q :=
          Real.rpow_le_rpow (by positivity) hCsc₀ hq.le
      _ = (1 / 2) ^ q * t ^ q := by
          rw [← Real.mul_rpow (by norm_num) ht0.le, ht]; congr 1; field_simp
      _ ≤ (1 / 2) ^ q * t := by
          gcongr
          calc t ^ q ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hq1
            _ = t := Real.rpow_one t
  have h2 : (1 / 2 : ℝ) ^ q * 2 ^ (q - 1) = 1 / 2 := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.div_rpow (by norm_num) (by norm_num),
      Real.one_rpow]
    field_simp
  have h3 : t * N'' ≤ 1 := by
    rw [ht, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  calc (Cs * c₀) ^ q * 2 ^ (q - 1) * N'' ≤ (1 / 2) ^ q * t * 2 ^ (q - 1) * N'' := by gcongr
    _ = ((1 / 2) ^ q * 2 ^ (q - 1)) * (t * N'') := by ring
    _ ≤ 1 / 2 * 1 := by rw [h2]; gcongr
    _ = 2⁻¹ := by norm_num

/-- The new sampling constant `2 Cs (N + 1)` dominates `2 Cs^q 2^(q-1) N` after taking powers. -/
private theorem lemma27b_aux_Cq {Cs : ℝ≥0} {q : ℝ} {N : ℕ} (hCs : 0 < Cs) (hq1 : 1 ≤ q) :
    2 * ((Cs : ℝ≥0∞) ^ q * 2 ^ (q - 1) * N) ≤ ((2 * Cs * (N + 1) : ℝ≥0) : ℝ≥0∞) ^ q := by
  have hCs' : (0 : ℝ) < Cs := hCs
  have hq : 0 < q := by linarith
  have e1 : (Cs : ℝ≥0∞) ^ q = ENNReal.ofReal ((Cs : ℝ) ^ q) := by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg Cs.coe_nonneg hq.le]
  have e2 : (2 : ℝ≥0∞) ^ (q - 1) = ENNReal.ofReal ((2 : ℝ) ^ (q - 1)) := by
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith)]
  have hreal : 2 * ((Cs : ℝ) ^ q * 2 ^ (q - 1) * N) ≤ (((2 * Cs * (N + 1) : ℝ≥0)) : ℝ) ^ q := by
    have hN1 : (N : ℝ) ≤ (N + 1) ^ q := by
      calc (N : ℝ) ≤ N + 1 := by linarith
        _ = (N + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (N + 1) ^ q := Real.rpow_le_rpow_of_exponent_le (by linarith) hq1
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hCs'.le]
    have h2q : 2 * (2 : ℝ) ^ (q - 1) = 2 ^ q := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]; field_simp
    calc 2 * ((Cs : ℝ) ^ q * 2 ^ (q - 1) * N) = (2 * 2 ^ (q - 1)) * Cs ^ q * N := by ring
      _ ≤ 2 ^ q * Cs ^ q * (N + 1) ^ q := by rw [h2q]; gcongr
  have hl : 2 * ((Cs : ℝ≥0∞) ^ q * 2 ^ (q - 1) * N) =
      ENNReal.ofReal (2 * ((Cs : ℝ) ^ q * 2 ^ (q - 1) * N)) := by
    rw [e1, e2, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  rw [hl, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Lemma 27(b), right inequality for `p = ∞`. -/
private theorem lemma27b_aux_top {φ : ℂ → ℝ} {μ : Measure ℂ} {Λ Λ' : Set ℂ} {f : ℂ → ℂ}
    {Cs : ℝ≥0} {c₀ : ℝ} {N N'' : ℕ} (b : ℂ → ℂ) (hφc : Continuous φ)
    (hf : MemFock φ μ ∞ f) (hCsc₀ : (Cs : ℝ) * c₀ ≤ 1 / (2 * (N'' + 1)))
    (hS2 : fockNorm φ μ ∞ f ≤ Cs * seqNorm φ ∞ Λ f) (hbΛ' : ∀ a ∈ Λ, b a ∈ Λ')
    (hosc : ∀ a ∈ Λ, ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ≤
      ENNReal.ofReal (‖f (b a)‖ * Real.exp (-φ (b a))) + ENNReal.ofReal c₀ *
        eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) ∞
          ((sigmaMeasure μ).restrict (rhoBall μ a 1))) :
    fockNorm φ μ ∞ f ≤ ((2 * Cs * (N + 1) : ℝ≥0) : ℝ≥0∞) * seqNorm φ ∞ Λ' f := by
  have hFfin := hf.2
  have hseq : seqNorm φ ∞ Λ f ≤ seqNorm φ ∞ Λ' f + ENNReal.ofReal c₀ * fockNorm φ μ ∞ f := by
    simp only [seqNorm, ↓reduceIte]
    refine iSup₂_le fun a ha ↦ (hosc a ha).trans ?_
    gcongr
    · exact le_iSup₂ (f := fun a (_ : a ∈ Λ') ↦ ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)))
        (b a) (hbΛ' a ha)
    · exact eLpNorm_restrict_le_fockNorm hφc μ ∞ hf.1.continuous _
  have h1 : fockNorm φ μ ∞ f ≤ Cs * seqNorm φ ∞ Λ' f +
      ENNReal.ofReal (Cs * c₀) * fockNorm φ μ ∞ f := by
    calc fockNorm φ μ ∞ f ≤ Cs * seqNorm φ ∞ Λ f := hS2
      _ ≤ Cs * (seqNorm φ ∞ Λ' f + ENNReal.ofReal c₀ * fockNorm φ μ ∞ f) := by gcongr
      _ = _ := by
          rw [mul_add, ← mul_assoc, ENNReal.ofReal_mul (p := (Cs : ℝ)) (q := c₀) Cs.coe_nonneg,
            ENNReal.ofReal_coe_nnreal]
  have hB : ENNReal.ofReal (Cs * c₀) ≤ 2⁻¹ := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (hCsc₀.trans ?_)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg N'' : (0 : ℝ) ≤ N'')]
  calc fockNorm φ μ ∞ f ≤ 2 * (Cs * seqNorm φ ∞ Λ' f) :=
        le_two_mul_of_le_add_mul hFfin.ne hB h1
    _ ≤ ((2 * Cs * (N + 1) : ℝ≥0) : ℝ≥0∞) * seqNorm φ ∞ Λ' f := by
        rw [← mul_assoc]
        gcongr
        push_cast
        calc (2 : ℝ≥0∞) * Cs = 2 * Cs * 1 := by ring
          _ ≤ 2 * Cs * (N + 1) := by gcongr; exact le_add_self

/-- Lemma 27(b), right inequality for `p < ∞`. -/
private theorem lemma27b_aux_fin {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ}
    {f : ℂ → ℂ} {Cs : ℝ≥0} {c₀ r : ℝ} {N N'' : ℕ} (b : ℂ → ℂ) {n : ℕ} (Λs : Fin n → Set ℂ)
    (Ns : Fin n → ℕ) (hφc : Continuous φ) (hp : 1 ≤ p) (hpt : p ≠ ∞) (hCs : 0 < Cs)
    (hc₀0 : 0 ≤ c₀) (hf : MemFock φ μ p f) (hCsc₀ : (Cs : ℝ) * c₀ ≤ 1 / (2 * (N'' + 1)))
    (hN'' : N'' = ∑ i, Ns i) (hS2 : fockNorm φ μ p f ≤ Cs * seqNorm φ p Λ f)
    (hbΛ' : ∀ a ∈ Λ, b a ∈ Λ') (hbr : ∀ a ∈ Λ, dist a (b a) < r * massRadius μ (b a))
    (hcnt : ∀ z : ℂ, (Λ ∩ rhoBall μ z r).encard ≤ N) (hΛU : Λ = ⋃ i, Λs i)
    (hcount' : ∀ i, (Λs i).Countable)
    (hNs : ∀ i z, {a ∈ Λs i | z ∈ rhoBall μ a 1}.encard ≤ Ns i)
    (hosc : ∀ a ∈ Λ, ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ≤
      ENNReal.ofReal (‖f (b a)‖ * Real.exp (-φ (b a))) + ENNReal.ofReal c₀ *
        eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
          ((sigmaMeasure μ).restrict (rhoBall μ a 1))) :
    fockNorm φ μ p f ≤ ((2 * Cs * (N + 1) : ℝ≥0) : ℝ≥0∞) * seqNorm φ p Λ' f := by
  classical
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hexp : Continuous fun z ↦ (Real.exp (-φ z) : ℂ) :=
    continuous_ofReal.comp (Real.continuous_exp.comp hφc.neg)
  have hFfin := hf.2
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  set q := p.toReal
  set Fe : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))
  set L : ℂ → ℝ≥0∞ := fun a ↦ eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
    ((sigmaMeasure μ).restrict (rhoBall μ a 1))
  set X := fockNorm φ μ p f ^ q with hX
  set g : ℂ → ℝ≥0∞ := fun ζ ↦ ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ q
  have hgm : Measurable g :=
    ((hf.1.continuous.mul hexp).measurable.eNorm).pow_const q
  have hXg : X = ∫⁻ ζ, g ζ ∂(sigmaMeasure μ) := by
    rw [hX, fockNorm_of_ne_top hpt, eLpNorm_rpow_toReal (F := fun z ↦ f z * (Real.exp (-φ z) : ℂ))
      hp0 hpt (hf.1.continuous.mul hexp).aestronglyMeasurable]
  -- (a) splitting with the oscillation estimate
  have ha : seqNorm φ p Λ f ^ q ≤
      2 ^ (q - 1) * (∑' a : Λ, Fe (b a) ^ q + ENNReal.ofReal c₀ ^ q * ∑' a : Λ, L a ^ q) := by
    rw [seqNorm_rpow hp0 hpt]
    calc ∑' a : Λ, Fe a ^ q
        ≤ ∑' a : Λ, 2 ^ (q - 1) * (Fe (b a) ^ q + ENNReal.ofReal c₀ ^ q * L a ^ q) := by
          refine tsum_le_tsum fun a ↦ ?_
          calc Fe a ^ q ≤ (Fe (b a) + ENNReal.ofReal c₀ * L a) ^ q := by
                gcongr; exact hosc a a.property
            _ ≤ 2 ^ (q - 1) * (Fe (b a) ^ q + (ENNReal.ofReal c₀ * L a) ^ q) :=
                ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq1
            _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
      _ = 2 ^ (q - 1) * (∑' a : Λ, Fe (b a) ^ q + ENNReal.ofReal c₀ ^ q * ∑' a : Λ, L a ^ q) :=
          by
          rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left]
  -- (b) fibres
  have hb : ∑' a : Λ, Fe (b a) ^ q ≤ N * seqNorm φ p Λ' f ^ q := by
    rw [seqNorm_rpow hp0 hpt]
    refine tsum_comp_le_of_mem_rhoBall hcnt b (fun a ha ↦ ⟨hbΛ' a ha, ?_⟩)
      (fun z ↦ Fe z ^ q)
    exact hbr a ha
  -- (c) overlap
  have hc : ∑' a : Λ, L a ^ q ≤ N'' * X := by
    have h1 : ∀ a : ℂ, L a ^ q = ∫⁻ ζ in rhoBall μ a 1, g ζ ∂(sigmaMeasure μ) := fun a ↦
      eLpNorm_rpow_toReal (F := fun z ↦ f z * (Real.exp (-φ z) : ℂ)) hp0 hpt
        (hf.1.continuous.mul hexp).aestronglyMeasurable
    simp_rw [h1]
    have h2 := tsum_setLIntegral_le (μ := μ) (ν := sigmaMeasure μ) Λs hcount' Ns hNs hgm
    rw [← hΛU, ← hXg] at h2
    refine h2.trans_eq ?_
    rw [hN'']
    push_cast
    rfl
  -- (d) sampling
  have hd' : X ≤ (Cs : ℝ≥0∞) ^ q * seqNorm φ p Λ f ^ q := by
    rw [hX, ← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    gcongr
  -- (e) the absorption
  set A : ℝ≥0∞ := (Cs : ℝ≥0∞) ^ q * 2 ^ (q - 1) * N * seqNorm φ p Λ' f ^ q with hA
  set B : ℝ≥0∞ := (Cs : ℝ≥0∞) ^ q * 2 ^ (q - 1) * ENNReal.ofReal c₀ ^ q * N'' with hB
  have he : X ≤ A + B * X := by
    calc X ≤ (Cs : ℝ≥0∞) ^ q * seqNorm φ p Λ f ^ q := hd'
      _ ≤ (Cs : ℝ≥0∞) ^ q * (2 ^ (q - 1) * (N * seqNorm φ p Λ' f ^ q +
            ENNReal.ofReal c₀ ^ q * (N'' * X))) := by
          gcongr
          refine ha.trans ?_
          gcongr
      _ = A + B * X := by rw [hA, hB]; ring
  have hXfin : X ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hq.le hFfin.ne).ne
  have hf' := le_two_mul_of_le_add_mul hXfin (lemma27b_aux_B_le hCs hc₀0 hq1 hCsc₀) he
  -- (f) back to the norms
  have hfin : X ≤ (((2 * Cs * (N + 1) : ℝ≥0) : ℝ≥0∞) * seqNorm φ p Λ' f) ^ q := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    calc X ≤ 2 * A := hf'
      _ = 2 * ((Cs : ℝ≥0∞) ^ q * 2 ^ (q - 1) * N) * seqNorm φ p Λ' f ^ q := by rw [hA]; ring
      _ ≤ _ := by gcongr; exact lemma27b_aux_Cq hCs hq1
  exact (ENNReal.rpow_le_rpow_iff hq).1 hfin

/-- **Lemma 27(b)**, with the two consequences of Lemma 27(c) that the case `p < ∞` needs
passed as hypotheses (blueprint §4.7). -/
theorem lemma27b_aux {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsSampling φ μ p Λ)
    (hcount : p ≠ ∞ → ∃ (r : ℝ) (N : ℕ), 0 < r ∧ ∀ z : ℂ, (Λ ∩ rhoBall μ z r).encard ≤ N)
    (hdec : p ≠ ∞ → IsFiniteUnionRhoSeparated μ Λ) :
    ∃ Λ' ⊆ Λ, IsRhoSeparated μ Λ' ∧ IsSampling φ μ p Λ' := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ := hφ.isDoublingMeasure hd
  have hφc := continuous_of_isDoublingWeight hφ
  obtain ⟨Cs, hCs, hS⟩ := h
  obtain ⟨Co, κ, hCo, hκ, -, hosc⟩ := oscillation Cd 1 one_pos
  -- the parameters coming from Lemma 27(c) (dummy values for `p = ∞`)
  obtain ⟨r, N, hr, hcnt⟩ : ∃ (r : ℝ) (N : ℕ), 0 < r ∧
      (p ≠ ∞ → ∀ z : ℂ, (Λ ∩ rhoBall μ z r).encard ≤ N) := by
    rcases eq_or_ne p ∞ with hpt | hpt
    · exact ⟨1, 0, one_pos, fun h ↦ absurd hpt h⟩
    · obtain ⟨r, N, hr, h⟩ := hcount hpt
      exact ⟨r, N, hr, fun _ ↦ h⟩
  obtain ⟨n, Λs, Ns, hΛs⟩ : ∃ (n : ℕ) (Λs : Fin n → Set ℂ) (Ns : Fin n → ℕ),
      p ≠ ∞ → Λ = ⋃ i, Λs i ∧ (∀ i, (Λs i).Countable) ∧
        ∀ i z, {a ∈ Λs i | z ∈ rhoBall μ a 1}.encard ≤ Ns i := by
    rcases eq_or_ne p ∞ with hpt | hpt
    · exact ⟨0, fun _ ↦ ∅, fun _ ↦ 0, fun h ↦ absurd hpt h⟩
    · obtain ⟨n, Λs, hsep, hΛ⟩ := hdec hpt
      choose δs hδs hsepδ using hsep
      choose Ns hNs using fun i ↦ encard_setOf_mem_rhoBall_le Cd (δs i) (hδs i) 1
      exact ⟨n, Λs, Ns, fun _ ↦ ⟨hΛ, fun i ↦ IsRhoSeparatedWith.countable hμ (hδs i) (hsepδ i),
        fun i z ↦ hNs i μ hμ (Λs i) (hsepδ i) z⟩⟩
  -- the separation constant `θ`
  obtain ⟨θ, c₀, hθ0, hθ4, hθr, hc₀0, hc₀, hCsc₀⟩ :=
    lemma27b_aux_params hCs hCo hκ hr (∑ i, Ns i)
  -- the maximal separated subset and the nearest-point map
  obtain ⟨Λ', hΛ'Λ, hΛ'sep, hmax⟩ := exists_maximal_rhoSeparated μ θ Λ
  choose! b hbΛ' hb1 hb2 using fun a (ha : a ∈ Λ) ↦
    exists_near_of_maximal (by linarith : 0 ≤ θ) (by linarith : θ ≤ 1 / 2) hmax ha
  -- the oscillation estimate at the points of `Λ`
  have hpt_osc : ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ a ∈ Λ,
      ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ≤
        ENNReal.ofReal (‖f (b a)‖ * Real.exp (-φ (b a))) + ENNReal.ofReal c₀ *
          eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ a 1)) := by
    intro f hf a ha
    have hρa := hμ.massRadius_pos a
    have hdist : dist (b a) a ≤ 1 / 2 * massRadius μ a := by
      rw [dist_comm]; nlinarith [hb1 a ha]
    have h1 := hosc φ μ hφ hd p hp f a hf.differentiableOn (b a) hdist
    have h2 : ENNReal.ofReal (Co * (dist (b a) a / massRadius μ a) ^ κ) ≤ ENNReal.ofReal c₀ := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hc₀]
      gcongr
      rw [div_le_iff₀ hρa, dist_comm]
      exact hb1 a ha
    exact lemma27b_aux_osc (h1.trans (by gcongr))
  -- the new sampling constant
  have hC'0 : (0 : ℝ≥0) < 2 * Cs * (N + 1) := by positivity
  have hCsC' : Cs ≤ 2 * Cs * (N + 1) :=
    calc Cs = 1 * Cs * 1 := by ring
      _ ≤ 2 * Cs * (N + 1) := by gcongr <;> norm_num
  refine ⟨Λ', hΛ'Λ, ⟨θ, hθ0, hΛ'sep⟩, 2 * Cs * (N + 1), hC'0, fun f hf ↦ ⟨fun hpt ↦ ?_, ?_⟩⟩
  · -- left inequality
    have hC'ne : ((2 * Cs * (N + 1) : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC'0.ne'
    have hCsne : (Cs : ℝ≥0∞) ≠ 0 := by exact_mod_cast hCs.ne'
    have h1 := (hS f hf).1 hpt
    have h2 : seqNorm φ p Λ' f ≤ Cs * fockNorm φ μ p f := by
      calc seqNorm φ p Λ' f ≤ seqNorm φ p Λ f := seqNorm_mono hΛ'Λ f
        _ = Cs * ((Cs : ℝ≥0∞)⁻¹ * seqNorm φ p Λ f) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hCsne ENNReal.coe_ne_top, one_mul]
        _ ≤ Cs * fockNorm φ μ p f := by gcongr
    calc ((2 * Cs * (N + 1) : ℝ≥0) : ℝ≥0∞)⁻¹ * seqNorm φ p Λ' f
        ≤ ((2 * Cs * (N + 1) : ℝ≥0) : ℝ≥0∞)⁻¹ *
          (((2 * Cs * (N + 1) : ℝ≥0) : ℝ≥0∞) * fockNorm φ μ p f) := by
          gcongr; exact h2.trans (by gcongr)
      _ = fockNorm φ μ p f := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hC'ne ENNReal.coe_ne_top, one_mul]
  -- right inequality
  rcases eq_or_ne p ∞ with rfl | hpt
  · exact lemma27b_aux_top b hφc hf hCsc₀ (hS f hf).2 hbΛ' (hpt_osc f hf.1)
  · obtain ⟨hΛU, hcount', hNs⟩ := hΛs hpt
    refine lemma27b_aux_fin b Λs Ns hφc hp hpt hCs hc₀0 hf hCsc₀ rfl (hS f hf).2 hbΛ' ?_
      (hcnt hpt) hΛU hcount' hNs (hpt_osc f hf.1)
    intro a ha
    have hρb := hμ.massRadius_pos (b a)
    have := hb2 a ha
    nlinarith

end SampIntAux

end MMO
