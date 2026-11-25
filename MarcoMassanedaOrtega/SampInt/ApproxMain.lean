/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.SampInt.Approx

/-!
# M13, `exists_approx_of_tendstoWeak` (the construction of Proposition 28(a))

Blueprint: `blueprint/M13_SampInt.md`, §4.10.  See `SampInt/Approx.lean` for the ingredients.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

namespace SampIntAux


/-- Geometry of the discs `D^ρ(a, δ'/2)` when `ρ(a) ≤ b₀ + |a|`. -/
theorem approx_values_fin_disc {ν : Measure ℂ} {a w : ℂ} {δ' b₀ : ℝ} (hδ'1 : δ' ≤ 1)
    (hρa : massRadius ν a ≤ b₀ + ‖a‖) (hw : w ∈ rhoBall ν a (δ' / 2)) :
    ‖a‖ - (b₀ + ‖a‖) / 2 < ‖w‖ ∧ ‖w‖ < ‖a‖ + (b₀ + ‖a‖) / 2 := by
  have hw' : ‖w - a‖ < δ' / 2 * massRadius ν a := by rw [← dist_eq_norm]; exact hw
  have hρa0 := massRadius_nonneg ν a
  have h1 : δ' / 2 * massRadius ν a ≤ (b₀ + ‖a‖) / 2 := by
    have := mul_le_mul_of_nonneg_right hδ'1 hρa0
    linarith only [this, hρa]
  have h2 := norm_le_norm_add_norm_sub' w a
  have h3 := norm_le_norm_add_norm_sub' a w
  rw [norm_sub_rev] at h3
  constructor
  · linarith only [hw', h1, h3]
  · linarith only [hw', h1, h2]

/-- Estimate for `f` on the inner points `Λ_i ∩ D̄(0, R₁/2)` (weights `ψ` close to `φ'`). -/
theorem approx_values_fin_inner {ψ φ' : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    {Λi Λ' : Set ℂ} {f : ℂ → ℂ} {R₁ θ ε : ℝ} (hR₁0 : 0 < R₁) (hε : 0 < ε)
    (hexpθε : Real.exp θ ≤ 1 + ε)
    (hexpcmp : ∀ z, ‖z‖ ≤ 10 * R₁ → Real.exp (-ψ z) ≤ Real.exp θ * Real.exp (-φ' z))
    (hsum : ∑' a : ↥(Λi ∩ closedBall 0 (R₁ / 2)),
        ENNReal.ofReal ((‖f a‖ * Real.exp (-φ' a)) ^ p.toReal) ≤
      ∑' z : ↥(Λ' ∩ closedBall 0 (R₁ / 2 + 1)),
        ENNReal.ofReal ((‖f z‖ * Real.exp (-φ' z)) ^ p.toReal) + ENNReal.ofReal (ε ^ p.toReal)) :
    seqNorm ψ p (Λi ∩ closedBall (0 : ℂ) (R₁ / 2)) f ≤
      ENNReal.ofReal (1 + ε) * (seqNorm φ' p Λ' f + ENNReal.ofReal ε) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  set S' := seqNorm φ' p Λ' f with hS'def
  set g' : ℂ → ℝ := fun z ↦ (‖f z‖ * Real.exp (-φ' z)) ^ p.toReal with hg'
  set Sin := Λi ∩ closedBall (0 : ℂ) (R₁ / 2)
  have hpow : seqNorm ψ p Sin f ^ p.toReal ≤ ENNReal.ofReal (Real.exp θ) ^ p.toReal *
      (S' ^ p.toReal + ENNReal.ofReal ε ^ p.toReal) := by
    rw [seqNorm_rpow hp0 hpt]
    calc ∑' a : Sin, ENNReal.ofReal (‖f a‖ * Real.exp (-ψ a)) ^ p.toReal
        ≤ ∑' a : Sin, ENNReal.ofReal (Real.exp θ) ^ p.toReal * ENNReal.ofReal (g' a) := by
          refine tsum_le_tsum fun a ↦ ?_
          have haK : ‖(a : ℂ)‖ ≤ 10 * R₁ := by
            have := a.2.2; rw [mem_closedBall, dist_zero_right] at this
            linarith only [this, hR₁0]
          rw [hg', ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
            ← ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hq.le
          have := mul_le_mul_of_nonneg_left (hexpcmp a haK) (norm_nonneg (f a))
          linarith only [this]
      _ = ENNReal.ofReal (Real.exp θ) ^ p.toReal * ∑' a : Sin, ENNReal.ofReal (g' a) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (Real.exp θ) ^ p.toReal *
            (S' ^ p.toReal + ENNReal.ofReal ε ^ p.toReal) := by
          refine mul_le_mul' le_rfl (hsum.trans (add_le_add ?_ ?_))
          · rw [hS'def, seqNorm_rpow hp0 hpt]
            refine (tsum_mono_subtype (fun z ↦ ENNReal.ofReal (g' z))
              inter_subset_left).trans (le_of_eq (tsum_congr fun z ↦ ?_))
            rw [hg', ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le]
          · rw [ENNReal.ofReal_rpow_of_nonneg hε.le hq.le]
  calc seqNorm ψ p Sin f = (seqNorm ψ p Sin f ^ p.toReal) ^ (1 / p.toReal) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal (Real.exp θ) ^ p.toReal *
          (S' ^ p.toReal + ENNReal.ofReal ε ^ p.toReal)) ^ (1 / p.toReal) := by gcongr
    _ = ENNReal.ofReal (Real.exp θ) *
          (S' ^ p.toReal + ENNReal.ofReal ε ^ p.toReal) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal (Real.exp θ) * ((S' ^ p.toReal) ^ (1 / p.toReal) +
          (ENNReal.ofReal ε ^ p.toReal) ^ (1 / p.toReal)) := by
        gcongr
        exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity)
          (by rw [div_le_one hq]; exact hq1)
    _ = ENNReal.ofReal (Real.exp θ) * (S' + ENNReal.ofReal ε) := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne',
          ENNReal.rpow_one, ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal (1 + ε) * (S' + ENNReal.ofReal ε) := by
        gcongr

/-- Estimate on the annulus points `Λ_i ∩ {R₁/2 < |a| < 6 R₁}`, via the local Bessel inequality
on `Uann`. -/
theorem approx_values_fin_ann {ψ φ' : ℂ → ℝ} {ν μ' : Measure ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hψc : Continuous ψ) {δ' CBL : ℝ} {Λi Sann Uann : Set ℂ}
    (hBL : ∀ (U : Set ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g U →
      seqNorm ψ p {a ∈ Λi | rhoBall ν a (δ' / 2) ⊆ U} g ≤
        ENNReal.ofReal CBL * eLpNorm (fun z ↦ g z * (Real.exp (-ψ z) : ℂ)) p
          ((sigmaMeasure ν).restrict U))
    {f G ũ : ℂ → ℂ} (hG : Differentiable ℂ G) {X : ℂ → ℝ} {R₁ θ ε : ℝ}
    (hSannU : Sann ⊆ {a ∈ Λi | rhoBall ν a (δ' / 2) ⊆ Uann}) (hUm : MeasurableSet Uann)
    (hUz : ∀ z ∈ Uann, ‖z‖ ≤ 10 * R₁) (hUsub : Uann ⊆ (closedBall (0 : ℂ) (R₁ / 8))ᶜ)
    (hGeq : ∀ z, G z = f z * (X z : ℂ) - ũ z)
    (hfc : Continuous f) (hXc : Continuous X) (hX01 : ∀ z, 0 ≤ X z ∧ X z ≤ 1)
    (hexpcmp : ∀ z, ‖z‖ ≤ 10 * R₁ → Real.exp (-ψ z) ≤ Real.exp θ * Real.exp (-φ' z))
    (hρcl : ∀ z : ℂ, ‖z‖ ≤ 10 * R₁ →
      (massRadius ν z ^ 2)⁻¹ ≤ (1 + θ) * (massRadius μ' z ^ 2)⁻¹)
    (hκ : Real.exp θ * (1 + θ) ≤ 1 + ε) (hθ : 0 < θ) (hε : 0 < ε)
    (htail : eLpNorm (fun z ↦ f z * (Real.exp (-φ' z) : ℂ)) p
      ((sigmaMeasure μ').restrict (closedBall 0 (R₁ / 8))ᶜ) ≤ ENNReal.ofReal ε) :
    seqNorm ψ p Sann G ≤ ENNReal.ofReal CBL * (ENNReal.ofReal ((1 + ε) * ε) +
      eLpNorm (fun z ↦ ũ z * (Real.exp (-ψ z) : ℂ)) p (sigmaMeasure ν)) := by
  refine (seqNorm_mono hSannU G).trans ((hBL Uann G
    hG.differentiableOn).trans (mul_le_mul' le_rfl ?_))
  have heq : (fun z ↦ G z * (Real.exp (-ψ z) : ℂ)) =
      (fun z ↦ f z * (X z : ℂ) * (Real.exp (-ψ z) : ℂ)) +
        (fun z ↦ -(ũ z * (Real.exp (-ψ z) : ℂ))) := by
    funext z; simp only [Pi.add_apply]; rw [hGeq]; ring
  rw [heq]
  have hnX : ∀ z, ‖f z * (X z : ℂ)‖ ≤ ‖f z‖ := fun z ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hX01 z).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (hX01 z).2
  have hfXc : Continuous fun z ↦ f z * (X z : ℂ) := hfc.mul (continuous_ofReal.comp hXc)
  refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
  · refine (eLpNorm_compare hp hfXc hψc hUm (u₂ := f) (φ₂ := φ') (μ₂ := μ')
      (a := Real.exp θ) (b := 1 + θ) (by linarith) (fun z hz ↦ ?_) (fun z hz ↦ ?_)).trans ?_
    · have hzK : ‖z‖ ≤ 10 * R₁ := hUz z hz
      calc ‖f z * (X z : ℂ)‖ * Real.exp (-ψ z) ≤ ‖f z‖ * (Real.exp θ * Real.exp (-φ' z)) :=
            mul_le_mul (hnX z) (hexpcmp z hzK) (Real.exp_pos _).le (norm_nonneg _)
        _ = Real.exp θ * (‖f z‖ * Real.exp (-φ' z)) := by ring
    · exact hρcl z (hUz z hz)
    · calc ENNReal.ofReal (Real.exp θ * (1 + θ)) * eLpNorm (fun z ↦ f z *
            (Real.exp (-φ' z) : ℂ)) p ((sigmaMeasure μ').restrict Uann)
          ≤ ENNReal.ofReal (1 + ε) * ENNReal.ofReal ε :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hκ)
              ((eLpNorm_mono_measure _ (Measure.restrict_mono hUsub le_rfl)).trans
                htail)
        _ = ENNReal.ofReal ((1 + ε) * ε) := (ENNReal.ofReal_mul (by positivity)).symm
  · have hneg : eLpNorm (fun z ↦ -(ũ z * (Real.exp (-ψ z) : ℂ))) p
        ((sigmaMeasure ν).restrict Uann) =
        eLpNorm (fun z ↦ ũ z * (Real.exp (-ψ z) : ℂ)) p ((sigmaMeasure ν).restrict Uann) :=
      eLpNorm_neg (fun z ↦ ũ z * (Real.exp (-ψ z) : ℂ)) p _
    rw [hneg]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- Final bookkeeping of the three pieces of `approx_values_fin`. -/
theorem approx_values_fin_total {ψ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Λi Sin Sann Sout : Set ℂ}
    {G : ℂ → ℂ} {S' E : ℝ≥0∞} {CBL ε e₀ Sr η : ℝ} (hCBL : 0 < CBL) (hε : 0 < ε) (he₀ : 0 < e₀)
    (hSr0 : 0 ≤ Sr) (hη : 0 < η) (hcover : Λi ⊆ Sin ∪ (Sann ∪ Sout))
    (hpin : seqNorm ψ p Sin G ≤
      ENNReal.ofReal (1 + ε) * (S' + ENNReal.ofReal ε) + ENNReal.ofReal CBL * E)
    (hpann : seqNorm ψ p Sann G ≤ ENNReal.ofReal CBL * (ENNReal.ofReal ((1 + ε) * ε) + E))
    (hpout : seqNorm ψ p Sout G ≤ ENNReal.ofReal CBL * E) (hS'Sr : S' = ENNReal.ofReal Sr)
    (hE : E ≤ ENNReal.ofReal e₀)
    (hreal : (1 + ε) * (Sr + ε) + CBL * e₀ + (CBL * ((1 + ε) * ε + e₀) + CBL * e₀) ≤ Sr + η) :
    seqNorm ψ p Λi G ≤ ENNReal.ofReal Sr + ENNReal.ofReal η := by
  have hT1 : ENNReal.ofReal (1 + ε) * (S' + ENNReal.ofReal ε) =
      ENNReal.ofReal ((1 + ε) * (Sr + ε)) := by
    rw [hS'Sr, ← ENNReal.ofReal_add hSr0 hε.le, ← ENNReal.ofReal_mul (by positivity)]
  have hT2 : ENNReal.ofReal CBL * E ≤ ENNReal.ofReal (CBL * e₀) := by
    rw [ENNReal.ofReal_mul hCBL.le]; exact mul_le_mul' le_rfl hE
  have hT3 : ENNReal.ofReal CBL * (ENNReal.ofReal ((1 + ε) * ε) + E) ≤
      ENNReal.ofReal (CBL * ((1 + ε) * ε + e₀)) := by
    rw [ENNReal.ofReal_mul hCBL.le, ENNReal.ofReal_add (by positivity) he₀.le]
    exact mul_le_mul' le_rfl (add_le_add le_rfl hE)
  calc seqNorm ψ p Λi G ≤ seqNorm ψ p Sin G + (seqNorm ψ p Sann G + seqNorm ψ p Sout G) :=
        (seqNorm_mono hcover G).trans ((seqNorm_union_le hp _ _ G).trans
          (add_le_add le_rfl (seqNorm_union_le hp _ _ G)))
    _ ≤ (ENNReal.ofReal (1 + ε) * (S' + ENNReal.ofReal ε) + ENNReal.ofReal CBL * E) +
          (ENNReal.ofReal CBL * (ENNReal.ofReal ((1 + ε) * ε) + E) +
            ENNReal.ofReal CBL * E) := add_le_add hpin (add_le_add hpann hpout)
    _ ≤ (ENNReal.ofReal ((1 + ε) * (Sr + ε)) + ENNReal.ofReal (CBL * e₀)) +
          (ENNReal.ofReal (CBL * ((1 + ε) * ε + e₀)) + ENNReal.ofReal (CBL * e₀)) := by
        rw [hT1]
        exact add_le_add (add_le_add le_rfl hT2) (add_le_add hT3 hT2)
    _ = ENNReal.ofReal ((1 + ε) * (Sr + ε) + CBL * e₀ +
          (CBL * ((1 + ε) * ε + e₀) + CBL * e₀)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (Sr + η) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal Sr + ENNReal.ofReal η := ENNReal.ofReal_add hSr0 hη.le

/-- Estimate (c) of §4.10 for `p < ∞` (values of the approximant on `Λ_i`), extracted from
`exists_approx_of_tendstoWeak_aux`. -/
theorem approx_values_fin {ψ φ' : ℂ → ℝ} {ν μ' : Measure ℂ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞) (hψc : Continuous ψ) {δ' CBL : ℝ} (hδ'1 : δ' ≤ 1)
    (hCBL : 0 < CBL) {Λi Λ' : Set ℂ}
    (hBL : ∀ (U : Set ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g U →
      seqNorm ψ p {a ∈ Λi | rhoBall ν a (δ' / 2) ⊆ U} g ≤
        ENNReal.ofReal CBL * eLpNorm (fun z ↦ g z * (Real.exp (-ψ z) : ℂ)) p
          ((sigmaMeasure ν).restrict U))
    {f G : ℂ → ℂ} (hfc : Continuous f) (hG : Differentiable ℂ G) {X : ℂ → ℝ}
    (hXc : Continuous X) (hX01 : ∀ z, 0 ≤ X z ∧ X z ≤ 1) {R₁ R₂ b₀ θ ε e₀ Sr η : ℝ}
    (hX1 : ∀ z, ‖z‖ ≤ R₁ → X z = 1) (hX0 : ∀ z, R₂ ≤ ‖z‖ → X z = 0)
    (hũd : DifferentiableOn ℂ (fun z ↦ f z * (X z : ℂ) - G z) {z | ‖z‖ < R₁ ∨ R₂ < ‖z‖})
    (hE : eLpNorm (fun z ↦ (f z * (X z : ℂ) - G z) * (Real.exp (-ψ z) : ℂ)) p
      (sigmaMeasure ν) ≤ ENNReal.ofReal e₀)
    (hcl : ∀ z : ℂ, ‖z‖ ≤ 10 * R₁ → |ψ z - φ' z| ≤ θ ∧
      (massRadius ν z ^ 2)⁻¹ ≤ (1 + θ) * (massRadius μ' z ^ 2)⁻¹)
    (hρle : ∀ z, massRadius ν z ≤ b₀ + ‖z‖)
    (hsum : ∑' a : ↥(Λi ∩ closedBall 0 (R₁ / 2)),
        ENNReal.ofReal ((‖f a‖ * Real.exp (-φ' a)) ^ p.toReal) ≤
      ∑' z : ↥(Λ' ∩ closedBall 0 (R₁ / 2 + 1)),
        ENNReal.ofReal ((‖f z‖ * Real.exp (-φ' z)) ^ p.toReal) + ENNReal.ofReal (ε ^ p.toReal))
    (htail : eLpNorm (fun z ↦ f z * (Real.exp (-φ' z) : ℂ)) p
      ((sigmaMeasure μ').restrict (closedBall 0 (R₁ / 8))ᶜ) ≤ ENNReal.ofReal ε)
    (hS'Sr : seqNorm φ' p Λ' f = ENNReal.ofReal Sr)
    (hR₁0 : 0 < R₁) (hR₂def : R₂ = 2 * R₁) (hR₁b : 8 * b₀ ≤ R₁) (hb₀ : 1 ≤ b₀)
    (hκ : Real.exp θ * (1 + θ) ≤ 1 + ε) (hexpθε : Real.exp θ ≤ 1 + ε) (hθ : 0 < θ) (hε : 0 < ε)
    (he₀ : 0 < e₀) (hSr0 : 0 ≤ Sr) (hη : 0 < η)
    (hreal : (1 + ε) * (Sr + ε) + CBL * e₀ + (CBL * ((1 + ε) * ε + e₀) + CBL * e₀) ≤ Sr + η) :
    seqNorm ψ p Λi G ≤ ENNReal.ofReal Sr + ENNReal.ofReal η := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  set S' := seqNorm φ' p Λ' f
  set ũ : ℂ → ℂ := fun z ↦ f z * X z - G z with hũdef
  set E := eLpNorm (fun z ↦ ũ z * (Real.exp (-ψ z) : ℂ)) p (sigmaMeasure ν)
  have hGeq : ∀ z, G z = f z * (X z : ℂ) - ũ z := fun z ↦ by simp [hũdef]
  have hGin : ∀ z, ‖z‖ ≤ R₁ → G z = f z - ũ z := fun z hz ↦ by
    rw [hGeq, hX1 z hz]; push_cast; ring
  have hGout : ∀ z, R₂ ≤ ‖z‖ → G z = -ũ z := fun z hz ↦ by
    rw [hGeq, hX0 z hz]; push_cast; ring
  have hexpcmp : ∀ z, ‖z‖ ≤ 10 * R₁ → Real.exp (-ψ z) ≤ Real.exp θ * Real.exp (-φ' z) :=
    fun z hz ↦ by
      have h := (hcl z hz).1
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [abs_le.1 h])
  set Sin := Λi ∩ closedBall (0 : ℂ) (R₁ / 2)
  set Sann := Λi ∩ {a : ℂ | R₁ / 2 < ‖a‖ ∧ ‖a‖ < 6 * R₁}
  set Sout := Λi ∩ {a : ℂ | 6 * R₁ ≤ ‖a‖}
  have hcover : Λi ⊆ Sin ∪ (Sann ∪ Sout) := by
    intro a ha
    by_cases h1 : ‖a‖ ≤ R₁ / 2
    · exact Or.inl ⟨ha, by rwa [mem_closedBall, dist_zero_right]⟩
    · by_cases h2 : ‖a‖ < 6 * R₁
      · exact Or.inr (Or.inl ⟨ha, not_le.1 h1, h2⟩)
      · exact Or.inr (Or.inr ⟨ha, not_lt.1 h2⟩)
  set Uhol := {z : ℂ | ‖z‖ < R₁ ∨ R₂ < ‖z‖}
  set Uann := {z : ℂ | R₁ / 8 < ‖z‖ ∧ ‖z‖ < 10 * R₁}
  have hdisc := fun a w (hw : w ∈ rhoBall ν a (δ' / 2)) ↦
    approx_values_fin_disc hδ'1 (hρle a) hw
  have hSinU : Sin ⊆ {a ∈ Λi | rhoBall ν a (δ' / 2) ⊆ Uhol} := fun a ha ↦ ⟨ha.1, fun w hw ↦ by
    have ha' : ‖a‖ ≤ R₁ / 2 := by
      have := ha.2; rwa [mem_closedBall, dist_zero_right] at this
    have := (hdisc a w hw).2
    exact Or.inl (by linarith only [this, ha', hR₁b, hb₀])⟩
  have hSoutU : Sout ⊆ {a ∈ Λi | rhoBall ν a (δ' / 2) ⊆ Uhol} := fun a ha ↦ ⟨ha.1, fun w hw ↦ by
    have ha' : 6 * R₁ ≤ ‖a‖ := ha.2
    have := (hdisc a w hw).1
    exact Or.inr (by linarith only [this, ha', hR₁b, hR₂def, hR₁0])⟩
  have hSannU : Sann ⊆ {a ∈ Λi | rhoBall ν a (δ' / 2) ⊆ Uann} := fun a ha ↦ ⟨ha.1,
    fun w hw ↦ by
      obtain ⟨h1, h2⟩ := ha.2
      have := hdisc a w hw
      exact ⟨by linarith only [this.1, h1, hR₁b, hb₀], by linarith only [this.2, h2, hR₁b, hb₀]⟩⟩
  have hBu : seqNorm ψ p {a ∈ Λi | rhoBall ν a (δ' / 2) ⊆ Uhol} ũ ≤ ENNReal.ofReal CBL * E :=
    (hBL Uhol ũ hũd).trans
      (mul_le_mul' le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self))
  have hfin := approx_values_fin_inner hp hpt hR₁0 hε hexpθε hexpcmp hsum
  -- the three pieces
  have hpin : seqNorm ψ p Sin G ≤
      ENNReal.ofReal (1 + ε) * (S' + ENNReal.ofReal ε) + ENNReal.ofReal CBL * E := by
    refine (seqNorm_le_add hp (v := f) (w := ũ) fun a ha ↦ ?_).trans
      (add_le_add hfin ((seqNorm_mono hSinU ũ).trans hBu))
    have ha' : ‖a‖ ≤ R₁ := by
      have := ha.2; rw [mem_closedBall, dist_zero_right] at this
      linarith only [this, hR₁0]
    rw [hGin a ha']; exact norm_sub_le _ _
  have hpout : seqNorm ψ p Sout G ≤ ENNReal.ofReal CBL * E := by
    refine (seqNorm_le_add hp (v := ũ) (w := fun _ ↦ (0 : ℂ)) fun a ha ↦ ?_).trans ?_
    · have ha' : R₂ ≤ ‖a‖ := by
        have : 6 * R₁ ≤ ‖a‖ := ha.2
        linarith only [this, hR₂def, hR₁0]
      rw [hGout a ha', norm_neg, norm_zero, add_zero]
    · rw [(seqNorm_eq_zero_iff hp0).2 fun _ _ ↦ rfl, add_zero]
      exact (seqNorm_mono hSoutU ũ).trans hBu
  have hUsub : Uann ⊆ (closedBall (0 : ℂ) (R₁ / 8))ᶜ := fun z hz hz' ↦ by
    rw [mem_closedBall, dist_zero_right] at hz'
    linarith only [hz.1, hz']
  have hpann := approx_values_fin_ann hp hψc hBL hG hSannU
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet (fun z hz ↦ hz.2.le) hUsub hGeq
    hfc hXc hX01 hexpcmp (fun z hz ↦ (hcl z hz).2) hκ hθ hε htail
  exact approx_values_fin_total hp hCBL hε he₀ hSr0 hη hcover hpin hpann hpout hS'Sr
    hE hreal

/-- Value of the correction `ũ` at the points of `D̄(0, R)` (Lemma 19(a) and the bound on `ψ`). -/
theorem approx_small_on_ball {ψ φ' : ℂ → ℝ} {ν : Measure ℂ} {p : ℝ≥0∞}
    {ũ : ℂ → ℂ} {C₁₉ e₀ θ MR R R₁ R₂ b₀ η : ℝ} (hC₁₉ : 0 < C₁₉) (he₀ : 0 < e₀) (hθ12 : θ ≤ 1 / 2)
    (hb₀ : 1 ≤ b₀) (hR₁0 : 0 < R₁) (hR₁R : 2 * max R 0 + 2 * b₀ + 2 < R₁)
    (he₀η : C₁₉ * Real.exp (MR + 1) * e₀ ≤ η)
    (h19 : ∀ (g : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ g (rhoBall ν z 1) →
      ENNReal.ofReal (‖g z‖ * Real.exp (-ψ z)) ≤ ENNReal.ofReal C₁₉ *
        eLpNorm (fun w ↦ g w * (Real.exp (-ψ w) : ℂ)) p
          ((sigmaMeasure ν).restrict (rhoBall ν z 1)))
    (hũd : DifferentiableOn ℂ ũ {z | ‖z‖ < R₁ ∨ R₂ < ‖z‖})
    (hE : eLpNorm (fun z ↦ ũ z * (Real.exp (-ψ z) : ℂ)) p (sigmaMeasure ν) ≤ ENNReal.ofReal e₀)
    (hρle : ∀ z, massRadius ν z ≤ b₀ + ‖z‖)
    (hψφ : ∀ z, ‖z‖ ≤ 10 * R₁ → |ψ z - φ' z| ≤ θ)
    (hMR : ∀ z ∈ closedBall (0 : ℂ) R, φ' z ≤ MR) {z : ℂ} (hz : ‖z‖ ≤ R) : ‖ũ z‖ ≤ η := by
  have hzR : ‖z‖ ≤ max R 0 := hz.trans (le_max_left _ _)
  have hR0 := le_max_right R 0
  have hzR₁ : ‖z‖ ≤ R₁ := by linarith
  have hball : rhoBall ν z 1 ⊆ {w | ‖w‖ < R₁ ∨ R₂ < ‖w‖} := by
    intro w hw
    have hw' : ‖w - z‖ < 1 * massRadius ν z := by rw [← dist_eq_norm]; exact hw
    have h1 := hρle z
    have h2 := norm_le_norm_add_norm_sub' w z
    have h3 : ‖w‖ < R₁ := by linarith only [hw', h1, h2, hzR, hR₁R, hR0, hb₀]
    exact Or.inl h3
  have h1 := h19 ũ z (hũd.mono hball)
  have h2 : ENNReal.ofReal (‖ũ z‖ * Real.exp (-ψ z)) ≤ ENNReal.ofReal (C₁₉ * e₀) := by
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul hC₁₉.le]
    exact mul_le_mul' le_rfl ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hE)
  have hCe : 0 ≤ C₁₉ * e₀ := mul_nonneg hC₁₉.le he₀.le
  have h3 := (ENNReal.ofReal_le_ofReal_iff hCe).1 h2
  have hzK : ‖z‖ ≤ 10 * R₁ := by linarith only [hzR₁, hR₁0]
  have hψz : ψ z ≤ MR + 1 := by
    have e1 := hψφ z hzK
    have e2 := hMR z (by rwa [mem_closedBall, dist_zero_right])
    linarith only [(abs_le.1 e1).2, e2, hθ12]
  have h4 : ‖ũ z‖ ≤ C₁₉ * e₀ * Real.exp (ψ z) := by
    have := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (ψ z)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  have h5 : C₁₉ * e₀ * Real.exp (ψ z) ≤ C₁₉ * e₀ * Real.exp (MR + 1) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hψz) (by positivity)
  have h6 : C₁₉ * e₀ * Real.exp (MR + 1) = C₁₉ * Real.exp (MR + 1) * e₀ := by ring
  linarith only [h4, h5, h6, he₀η]

/-- Estimate (c) of §4.10 for `p = ∞` (values of the approximant on `Λ_i`). -/
theorem approx_values_top {ψ φ' : ℂ → ℝ} {Λi Λ' : Set ℂ} {f G ũ : ℂ → ℂ} {X : ℂ → ℝ}
    {R₁ R₂ θ ε e₀ Sr η δu Fr CBL : ℝ} (hSr0 : 0 ≤ Sr) (hη : 0 < η) (hε : 0 < ε) (he₀ε : e₀ ≤ ε)
    (hR₂def : R₂ = 2 * R₁) (hR₁0 : 0 < R₁) (hexpθε : Real.exp θ ≤ 1 + ε)
    (hS'Sr : seqNorm φ' ∞ Λ' f = ENNReal.ofReal Sr)
    (hũ : ∀ z, ‖ũ z‖ * Real.exp (-ψ z) ≤ e₀)
    (hGeq : ∀ z, G z = f z * (X z : ℂ) - ũ z) (hGout : ∀ z, R₂ ≤ ‖z‖ → G z = -ũ z)
    (hnX : ∀ z, ‖f z * (X z : ℂ)‖ ≤ ‖f z‖)
    (hi3 : ∀ a ∈ Λi, ‖a‖ ≤ R₂ → ∃ z ∈ Λ', dist a z < min δu 1)
    (huc : ∀ a ∈ closedBall (0 : ℂ) (R₂ + 1), ∀ z ∈ closedBall (0 : ℂ) (R₂ + 1), dist a z < δu →
      dist (‖f a‖ * Real.exp (-φ' a)) (‖f z‖ * Real.exp (-φ' z)) < ε)
    (hfS : ∀ z ∈ Λ', ‖f z‖ * Real.exp (-φ' z) ≤ Sr)
    (hexpcmp : ∀ z, ‖z‖ ≤ 10 * R₁ → Real.exp (-ψ z) ≤ Real.exp θ * Real.exp (-φ' z))
    (hεε : ε * ε ≤ ε * 1) (hεFr : ε * Fr + ε ≤ η) (hεFr0 : 0 ≤ ε * Fr) (hεC0 : 0 ≤ ε * CBL)
    (hεexp : 2 * (ε * Fr) + 5 * ε + ε * Sr + 5 * (ε * CBL) ≤ η) :
    seqNorm ψ ∞ Λi G ≤ seqNorm φ' ∞ Λ' f + ENNReal.ofReal η := by
  have hseq : seqNorm ψ ∞ Λi G = ⨆ a ∈ Λi, ENNReal.ofReal (‖G a‖ * Real.exp (-ψ a)) := by
    simp only [seqNorm, ↓reduceIte]
  rw [hseq, hS'Sr, ← ENNReal.ofReal_add hSr0 hη.le]
  refine iSup₂_le fun a ha ↦ ENNReal.ofReal_le_ofReal ?_
  by_cases haR : R₂ ≤ ‖a‖
  · rw [hGout a haR, norm_neg]
    linarith only [hũ a, he₀ε, hεFr, hSr0, hεFr0]
  · rw [not_le] at haR
    obtain ⟨z, hz, hdist⟩ := hi3 a ha haR.le
    have haB : a ∈ closedBall (0 : ℂ) (R₂ + 1) := by
      rw [mem_closedBall, dist_zero_right]; linarith only [haR]
    have hza : ‖z - a‖ < 1 := by
      rw [← dist_eq_norm, dist_comm]; exact hdist.trans_le (min_le_right _ _)
    have hzB : z ∈ closedBall (0 : ℂ) (R₂ + 1) := by
      rw [mem_closedBall, dist_zero_right]
      have h1 := norm_le_norm_add_norm_sub' z a
      linarith only [h1, hza, haR]
    have huc' := huc a haB z hzB (hdist.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at huc'
    have hFa : ‖f a‖ * Real.exp (-φ' a) ≤ Sr + ε := by
      have h1 := hfS z hz
      have h2 := le_abs_self (‖f a‖ * Real.exp (-φ' a) - ‖f z‖ * Real.exp (-φ' z))
      linarith only [h1, h2, huc']
    have haK : ‖a‖ ≤ 10 * R₁ := by linarith only [haR, hR₂def, hR₁0]
    have hGa : ‖G a‖ ≤ ‖f a‖ + ‖ũ a‖ := by
      rw [hGeq]; exact (norm_sub_le _ _).trans (by linarith only [hnX a])
    have e1 : ‖f a‖ * Real.exp (-ψ a) ≤ Real.exp θ * (‖f a‖ * Real.exp (-φ' a)) := by
      have := mul_le_mul_of_nonneg_left (hexpcmp a haK) (norm_nonneg (f a))
      linarith only [this]
    have e2 : Real.exp θ * (‖f a‖ * Real.exp (-φ' a)) ≤ (1 + ε) * (Sr + ε) :=
      mul_le_mul hexpθε hFa (by positivity) (by linarith only [hε])
    have e3 : ‖G a‖ * Real.exp (-ψ a) ≤ ‖f a‖ * Real.exp (-ψ a) + ‖ũ a‖ * Real.exp (-ψ a) := by
      have := mul_le_mul_of_nonneg_right hGa (Real.exp_pos (-ψ a)).le
      linarith only [this]
    have e4 : (1 + ε) * (Sr + ε) = Sr + ε * Sr + ε + ε * ε := by ring
    linarith only [e1, e2, e3, e4, hũ a, he₀ε, hεε, hεexp, hεFr0, hεC0, hε]

/-- Numerical bookkeeping for the case `p < ∞` of estimate (c). -/
theorem approx_hreal {ε e₀ Sr η Fr CBL : ℝ} (hε : 0 < ε) (hCBL : 0 < CBL) (he₀ε : e₀ ≤ ε)
    (hεε : ε * ε ≤ ε * 1) (hεFr0 : 0 ≤ ε * Fr) (hεC0 : 0 ≤ ε * CBL)
    (hεexp : 2 * (ε * Fr) + 5 * ε + ε * Sr + 5 * (ε * CBL) ≤ η) :
    (1 + ε) * (Sr + ε) + CBL * e₀ + (CBL * ((1 + ε) * ε + e₀) + CBL * e₀) ≤ Sr + η := by
  have e1 : CBL * e₀ ≤ CBL * ε := mul_le_mul_of_nonneg_left he₀ε hCBL.le
  have e2 : CBL * (ε * ε) ≤ CBL * (ε * 1) := mul_le_mul_of_nonneg_left hεε hCBL.le
  have e3 : (1 + ε) * (Sr + ε) + CBL * e₀ + (CBL * ((1 + ε) * ε + e₀) + CBL * e₀) =
      Sr + ε * Sr + ε + ε * ε + CBL * e₀ + CBL * ε + CBL * (ε * ε) + CBL * e₀ +
        CBL * e₀ := by ring
  have e4 : CBL * (ε * 1) = ε * CBL := by ring
  have e5 : CBL * ε = ε * CBL := by ring
  linarith only [e1, e2, e3, e4, e5, hεε, hεexp, hεFr0, hεC0, hε, he₀ε]

/-- Key estimate for the lower bound on `‖G‖`: `F ≤ (1 + ε)(‖G‖ + ‖ũ‖) + ε`. -/
theorem approx_common {ψ φ' : ℂ → ℝ} {ν μ' : Measure ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f G ũ : ℂ → ℂ} {E : ℝ≥0∞} {R₁ r₀ θ ε : ℝ} (hR₁0 : 0 < R₁) (hR₁r : 8 * r₀ ≤ R₁)
    (hψc : Continuous ψ) (hφ'c : Continuous φ') (hfc : Continuous f) (hGc : Continuous G)
    (hũE : fockNorm ψ ν p ũ = E)
    (hEdef : E = eLpNorm (fun z ↦ ũ z * (Real.exp (-ψ z) : ℂ)) p (sigmaMeasure ν))
    (hGin : ∀ z, ‖z‖ ≤ R₁ → G z = f z - ũ z)
    (hpeak : p = ∞ → ∃ z₀ : ℂ, ‖z₀‖ ≤ r₀ ∧ fockNorm φ' μ' p f ≤
      ENNReal.ofReal (‖f z₀‖ * Real.exp (-φ' z₀)) + ENNReal.ofReal ε)
    (htail : p ≠ ∞ → ∀ r' : ℝ, r₀ ≤ r' → eLpNorm (fun z ↦ f z * (Real.exp (-φ' z) : ℂ)) p
      ((sigmaMeasure μ').restrict (closedBall 0 r')ᶜ) ≤ ENNReal.ofReal ε)
    (hexpcmp : ∀ z, ‖z‖ ≤ 10 * R₁ → Real.exp (-ψ z) ≤ Real.exp θ * Real.exp (-φ' z) ∧
      Real.exp (-φ' z) ≤ Real.exp θ * Real.exp (-ψ z))
    (hcl : ∀ z, ‖z‖ ≤ 10 * R₁ → (massRadius μ' z ^ 2)⁻¹ ≤ (1 + θ) * (massRadius ν z ^ 2)⁻¹)
    (hκ : Real.exp θ * (1 + θ) ≤ 1 + ε) (hexpθε : Real.exp θ ≤ 1 + ε) (hθ : 0 < θ) :
    fockNorm φ' μ' p f ≤ ENNReal.ofReal (1 + ε) * (fockNorm ψ ν p G + E) + ENNReal.ofReal ε := by
  set F := fockNorm φ' μ' p f with hFdef
  set Gn := fockNorm ψ ν p G with hGndef
  rcases eq_or_ne p ∞ with hpt | hpt
  · obtain ⟨z₀, hz₀, hFz₀⟩ := hpeak hpt
    have hz₀R : ‖z₀‖ ≤ R₁ := by linarith
    have hz₀K : ‖z₀‖ ≤ 10 * R₁ := by linarith
    refine hFz₀.trans (add_le_add ?_ le_rfl)
    have hf₀ : f z₀ = G z₀ + ũ z₀ := by rw [hGin z₀ hz₀R]; ring
    have e1 : ‖f z₀‖ * Real.exp (-φ' z₀) ≤ Real.exp θ *
        (‖G z₀‖ * Real.exp (-ψ z₀) + ‖ũ z₀‖ * Real.exp (-ψ z₀)) := by
      rw [hf₀]
      calc ‖G z₀ + ũ z₀‖ * Real.exp (-φ' z₀)
          ≤ (‖G z₀‖ + ‖ũ z₀‖) * (Real.exp θ * Real.exp (-ψ z₀)) := by
            gcongr
            · exact norm_add_le _ _
            · exact (hexpcmp z₀ hz₀K).2
        _ = _ := by ring
    have hG₀ : ENNReal.ofReal (‖G z₀‖ * Real.exp (-ψ z₀)) ≤ Gn := by
      rw [hGndef, hpt, fockNorm_top]
      exact le_iSup (fun z ↦ ENNReal.ofReal (‖G z‖ * Real.exp (-ψ z))) z₀
    have hũ₀ : ENNReal.ofReal (‖ũ z₀‖ * Real.exp (-ψ z₀)) ≤ E := by
      rw [← hũE, hpt, fockNorm_top]
      exact le_iSup (fun z ↦ ENNReal.ofReal (‖ũ z‖ * Real.exp (-ψ z))) z₀
    calc ENNReal.ofReal (‖f z₀‖ * Real.exp (-φ' z₀))
        ≤ ENNReal.ofReal (Real.exp θ *
            (‖G z₀‖ * Real.exp (-ψ z₀) + ‖ũ z₀‖ * Real.exp (-ψ z₀))) :=
          ENNReal.ofReal_le_ofReal e1
      _ = ENNReal.ofReal (Real.exp θ) * (ENNReal.ofReal (‖G z₀‖ * Real.exp (-ψ z₀)) +
            ENNReal.ofReal (‖ũ z₀‖ * Real.exp (-ψ z₀))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity)
            (by positivity)]
      _ ≤ ENNReal.ofReal (1 + ε) * (Gn + E) := by
          gcongr
  · set B₀ := closedBall (0 : ℂ) (R₁ / 8)
    have hB₀ : MeasurableSet B₀ := isClosed_closedBall.measurableSet
    have hB₀R : ∀ z ∈ B₀, ‖z‖ ≤ R₁ := fun z hz ↦ by
      have := mem_closedBall.1 hz; rw [dist_zero_right] at this; linarith
    have h1 : F ≤ eLpNorm (fun z ↦ f z * (Real.exp (-φ' z) : ℂ)) p
        ((sigmaMeasure μ').restrict B₀) + ENNReal.ofReal ε := by
      rw [hFdef, fockNorm_of_ne_top hpt]
      exact (eLpNorm_le_restrict_add_compl hp hB₀).trans
        (add_le_add_right (htail hpt _ (by linarith)) _)
    have h2 : eLpNorm (fun z ↦ f z * (Real.exp (-φ' z) : ℂ)) p
        ((sigmaMeasure μ').restrict B₀) ≤
        ENNReal.ofReal (Real.exp θ * (1 + θ)) *
          eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p ((sigmaMeasure ν).restrict B₀) :=
      eLpNorm_compare hp hfc hφ'c hB₀ (u₂ := f) (φ₂ := ψ) (μ₂ := ν) (by linarith)
        (fun z hz ↦ by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hexpcmp z (by linarith [hB₀R z hz])).2
            (norm_nonneg _))
        (fun z hz ↦ hcl z (by linarith [hB₀R z hz]))
    have h3 : eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p ((sigmaMeasure ν).restrict B₀) ≤
        Gn + E := by
      have hae : (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) =ᵐ[(sigmaMeasure ν).restrict B₀]
          (fun z ↦ G z * (Real.exp (-ψ z) : ℂ)) + (fun z ↦ ũ z * (Real.exp (-ψ z) : ℂ)) := by
        refine (ae_restrict_iff' hB₀).2 (Eventually.of_forall fun z hz ↦ ?_)
        simp only [Pi.add_apply]
        rw [hGin z (hB₀R z hz)]
        ring
      rw [eLpNorm_congr_ae hae]
      exact (eLpNorm_add_le hp).trans (add_le_add
        (eLpNorm_restrict_le_fockNorm hψc ν p hGc B₀)
        (by rw [hEdef]; exact eLpNorm_mono_measure _ Measure.restrict_le_self))
    calc F ≤ _ := h1
      _ ≤ ENNReal.ofReal (Real.exp θ * (1 + θ)) * (Gn + E) + ENNReal.ofReal ε :=
          add_le_add (h2.trans (by gcongr)) le_rfl
      _ ≤ ENNReal.ofReal (1 + ε) * (Gn + E) + ENNReal.ofReal ε := by
          gcongr

/-- Numerical end of the lower bound for `‖G‖`. -/
theorem approx_lower_final {F Gn E : ℝ≥0∞} {Fr Gr e₀ ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (he₀ : 0 < e₀) (he₀ε : e₀ ≤ ε) (hη : 0 < η) (hFr0 : 0 ≤ Fr) (hGr0 : 0 ≤ Gr)
    (hGnGr : Gn = ENNReal.ofReal Gr) (hE : E ≤ ENNReal.ofReal e₀)
    (hGr : Gr ≤ (1 + ε) * Fr + e₀) (hεη : 2 * (ε * Fr) + 4 * ε ≤ η)
    (hcommon : F ≤ ENNReal.ofReal (1 + ε) * (Gn + E) + ENNReal.ofReal ε) :
    F ≤ Gn + ENNReal.ofReal η := by
  have hGr' : Gr ≤ 2 * Fr + 1 := by
    have := mul_le_mul_of_nonneg_right (show 1 + ε ≤ 2 by linarith) hFr0
    linarith
  calc F ≤ ENNReal.ofReal (1 + ε) * (Gn + E) + ENNReal.ofReal ε := hcommon
    _ ≤ ENNReal.ofReal (1 + ε) * (ENNReal.ofReal Gr + ENNReal.ofReal e₀) +
          ENNReal.ofReal ε := by
        rw [← hGnGr]; gcongr
    _ = ENNReal.ofReal ((1 + ε) * (Gr + e₀) + ε) := by
        rw [← ENNReal.ofReal_add hGr0 he₀.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) hε.le]
    _ ≤ ENNReal.ofReal (Gr + η) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : ε * Gr ≤ ε * (2 * Fr + 1) := mul_le_mul_of_nonneg_left hGr' hε.le
        have e2 : ε * e₀ ≤ ε * 1 := mul_le_mul_of_nonneg_left (he₀ε.trans hε1) hε.le
        linarith
    _ = Gn + ENNReal.ofReal η := by rw [ENNReal.ofReal_add hGr0 hη.le, ← hGnGr]

/-- Smallness of the correction `ũ = f X - G`: `‖ũ‖_{L^p(σ_ν; e^{-ψ})} ≤ e₀`
(Theorem C applied to the datum `f ∂̄X`). -/
theorem approx_correction_small {ψ φ' : ℂ → ℝ} {ν μ' : Measure ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℂ → ℂ} {X : ℂ → ℝ} {E : ℝ≥0∞} {Ccor : ℝ≥0}
    {R₁ R₂ θ ε e₀ lam Fr C₀ Bg β : ℝ} (hfc : Continuous f) (hXs : ContDiff ℝ (⊤ : ℕ∞) X)
    (hψc : Continuous ψ) (hφ'c : Continuous φ') (hcm : Continuous (massRadius ν))
    (hXd0 : ∀ z, R₂ < ‖z‖ → dbar (fun ζ ↦ (X ζ : ℂ)) z = 0)
    (hXd' : ∀ z, ‖dbar (fun ζ ↦ (X ζ : ℂ)) z‖ ≤ C₀ / R₁)
    (hC₀ : 0 < C₀) (hBg : 0 < Bg) (hR₁0 : 0 < R₁) (hR₁1 : 1 ≤ R₁) (hR₂def : R₂ = 2 * R₁)
    (hgrowth : ∀ R : ℝ, 1 ≤ R → ∀ z : ℂ, ‖z‖ ≤ R → massRadius μ' z ≤ Bg * R ^ β)
    (hlamdef : lam = C₀ / R₁ * (Bg * R₂ ^ β + 1)) (hlam0 : 0 ≤ lam)
    (hlam : (Ccor : ℝ) * lam * 2 * Fr ≤ e₀) (hFr0 : 0 ≤ Fr)
    (hFFr : fockNorm φ' μ' p f = ENNReal.ofReal Fr) (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ : 0 < θ)
    (hκ : Real.exp θ * (1 + θ) ≤ 1 + ε)
    (hexp1 : ∀ z, ‖z‖ ≤ 10 * R₁ → Real.exp (-ψ z) ≤ Real.exp θ * Real.exp (-φ' z))
    (hρ1 : ∀ z, ‖z‖ ≤ 10 * R₁ → (massRadius ν z ^ 2)⁻¹ ≤ (1 + θ) * (massRadius μ' z ^ 2)⁻¹)
    (hρ2 : ∀ z, ‖z‖ ≤ 10 * R₁ → massRadius ν z ≤ massRadius μ' z + 1)
    (hEst : E ≤ Ccor * eLpNorm (fun z ↦ (f z * dbar (fun ζ ↦ (X ζ : ℂ)) z) *
      ((Real.exp (-ψ z) * massRadius ν z : ℝ) : ℂ)) p (sigmaMeasure ν)) :
    E ≤ ENNReal.ofReal e₀ := by
  have hD : eLpNorm (fun z ↦ (f z * dbar (fun ζ ↦ (X ζ : ℂ)) z) *
      ((Real.exp (-ψ z) * massRadius ν z : ℝ) : ℂ)) p (sigmaMeasure ν) ≤
      ENNReal.ofReal (lam * (1 + ε) * Fr) := by
    set u₁ : ℂ → ℂ := fun z ↦ f z * dbar (fun ζ ↦ (X ζ : ℂ)) z * (massRadius ν z : ℂ) with hu₁
    have hu₁c : Continuous u₁ := by
      have hX1' : ContDiff ℝ 1 (fun ζ ↦ (X ζ : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (hXs.of_le (by exact_mod_cast le_top))
      exact (hfc.mul (continuousOn_univ.1 (OC.continuousOn_dbar isOpen_univ
        hX1'.contDiffOn))).mul (continuous_ofReal.comp hcm)
    have heq : (fun z ↦ (f z * dbar (fun ζ ↦ (X ζ : ℂ)) z) *
        ((Real.exp (-ψ z) * massRadius ν z : ℝ) : ℂ)) =
        fun z ↦ u₁ z * (Real.exp (-ψ z) : ℂ) := by
      funext z; simp only [hu₁]; push_cast; ring
    rw [heq]
    have hsupp : Function.support (fun z ↦ u₁ z * (Real.exp (-ψ z) : ℂ)) ⊆ closedBall 0 R₂ := by
      intro z hz
      by_contra hz'
      rw [mem_closedBall, dist_zero_right, not_le] at hz'
      exact hz (by simp [hu₁, hXd0 z hz'])
    rw [← eLpNorm_restrict_eq_of_support_subset (f := fun z ↦ u₁ z * (Real.exp (-ψ z) : ℂ))
      (hu₁c.mul (continuous_ofReal.comp (Real.continuous_exp.comp hψc.neg))).aestronglyMeasurable
      hsupp]
    refine (eLpNorm_compare hp hu₁c hψc isClosed_closedBall.measurableSet
      (u₂ := f) (φ₂ := φ') (μ₂ := μ') (a := lam * Real.exp θ) (b := 1 + θ)
      (by linarith) (fun z hz ↦ ?_) (fun z hz ↦ ?_)).trans ?_
    · have hz' : ‖z‖ ≤ R₂ := by rwa [mem_closedBall, dist_zero_right] at hz
      have hzK : ‖z‖ ≤ 10 * R₁ := by linarith
      have hρz : massRadius ν z ≤ Bg * R₂ ^ β + 1 :=
        (hρ2 z hzK).trans (by linarith [hgrowth R₂ (by linarith) z hz'])
      have hρz0 : 0 ≤ massRadius ν z := massRadius_nonneg ν z
      rw [hu₁, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρz0]
      have e1 := hexp1 z hzK
      calc ‖f z‖ * ‖dbar (fun ζ ↦ (X ζ : ℂ)) z‖ * massRadius ν z * Real.exp (-ψ z)
          ≤ ‖f z‖ * (C₀ / R₁) * (Bg * R₂ ^ β + 1) * (Real.exp θ * Real.exp (-φ' z)) := by
            have hR₂0 : 0 ≤ R₂ := by linarith
            have hA : 0 ≤ ‖f z‖ * (C₀ / R₁) :=
              mul_nonneg (norm_nonneg _) (div_nonneg hC₀.le hR₁0.le)
            have hB0 : 0 ≤ Bg * R₂ ^ β + 1 :=
              add_nonneg (mul_nonneg hBg.le (Real.rpow_nonneg hR₂0 β)) zero_le_one
            exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hXd' z) (norm_nonneg _))
              hρz hρz0 hA) e1 (Real.exp_pos _).le (mul_nonneg hA hB0)
        _ = lam * Real.exp θ * (‖f z‖ * Real.exp (-φ' z)) := by rw [hlamdef]; ring
    · have hzK : ‖z‖ ≤ 10 * R₁ := by
        have := mem_closedBall.1 hz; rw [dist_zero_right] at this; linarith
      exact hρ1 z hzK
    · calc ENNReal.ofReal (lam * Real.exp θ * (1 + θ)) * eLpNorm (fun z ↦ f z *
            (Real.exp (-φ' z) : ℂ)) p ((sigmaMeasure μ').restrict (closedBall 0
                R₂))
          ≤ ENNReal.ofReal (lam * (1 + ε)) * fockNorm φ' μ' p f := by
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
              (eLpNorm_restrict_le_fockNorm hφ'c _ p hfc _)
            calc lam * Real.exp θ * (1 + θ) = lam * (Real.exp θ * (1 + θ)) := by ring
              _ ≤ lam * (1 + ε) := mul_le_mul_of_nonneg_left hκ hlam0
        _ = ENNReal.ofReal (lam * (1 + ε) * Fr) := by
            rw [hFFr, ← ENNReal.ofReal_mul (by positivity)]
  -- (ii) the size of the correction
  have hE : E ≤ ENNReal.ofReal e₀ := by
    refine hEst.trans ?_
    calc (Ccor : ℝ≥0∞) * _ ≤ Ccor * ENNReal.ofReal (lam * (1 + ε) * Fr) := by gcongr
      _ = ENNReal.ofReal (Ccor * (lam * (1 + ε) * Fr)) := by
          rw [ENNReal.ofReal_mul (p := (Ccor : ℝ)) (q := lam * (1 + ε) * Fr) Ccor.coe_nonneg,
            ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal e₀ := by
          refine ENNReal.ofReal_le_ofReal (le_trans ?_ hlam)
          have h0 : 0 ≤ (Ccor : ℝ) * lam * Fr := by positivity
          calc (Ccor : ℝ) * (lam * (1 + ε) * Fr) = (Ccor * lam * Fr) * (1 + ε) := by ring
            _ ≤ (Ccor * lam * Fr) * 2 := mul_le_mul_of_nonneg_left (by linarith) h0
            _ = Ccor * lam * 2 * Fr := by ring
  exact hE

/-- The norm of `f X` for the weight `ψ`. -/
theorem approx_fX_norm {ψ φ' : ℂ → ℝ} {ν μ' : Measure ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hψ : IsDoublingWeight ψ ν) {f : ℂ → ℂ} {X : ℂ → ℝ} {R₁ R₂ θ ε Fr : ℝ}
    (hfc : Continuous f) (hfXc : Continuous fun z ↦ f z * (X z : ℂ)) (hψc : Continuous ψ)
    (hφ'c : Continuous φ') (hX0 : ∀ z, R₂ ≤ ‖z‖ → X z = 0)
    (hnX : ∀ z, ‖f z * (X z : ℂ)‖ ≤ ‖f z‖) (hR₁0 : 0 < R₁) (hR₂def : R₂ = 2 * R₁)
    (hε : 0 < ε) (hθ : 0 < θ) (hκ : Real.exp θ * (1 + θ) ≤ 1 + ε)
    (hFFr : fockNorm φ' μ' p f = ENNReal.ofReal Fr)
    (hexp1 : ∀ z, ‖z‖ ≤ 10 * R₁ → Real.exp (-ψ z) ≤ Real.exp θ * Real.exp (-φ' z))
    (hρ1 : ∀ z, ‖z‖ ≤ 10 * R₁ → (massRadius ν z ^ 2)⁻¹ ≤ (1 + θ) * (massRadius μ' z ^ 2)⁻¹) :
    fockNorm ψ ν p (fun z ↦ f z * (X z : ℂ)) ≤ ENNReal.ofReal ((1 + ε) * Fr) := by
  rw [fockNorm_eq_eLpNorm_of_continuous hψ hfXc p]
  have hsupp : Function.support (fun z ↦ f z * (X z : ℂ) * (Real.exp (-ψ z) : ℂ)) ⊆
      closedBall 0 R₂ := by
    intro z hz
    by_contra hz'
    rw [mem_closedBall, dist_zero_right, not_le] at hz'
    exact hz (by simp [hX0 z hz'.le])
  rw [← eLpNorm_restrict_eq_of_support_subset
    (f := fun z ↦ f z * (X z : ℂ) * (Real.exp (-ψ z) : ℂ))
    (hfXc.mul (continuous_ofReal.comp (Real.continuous_exp.comp hψc.neg))).aestronglyMeasurable
    hsupp]
  refine (eLpNorm_compare hp hfXc hψc isClosed_closedBall.measurableSet (u₂ := f) (φ₂ := φ')
    (μ₂ := μ') (a := Real.exp θ) (b := 1 + θ) (by linarith)
    (fun z hz ↦ ?_) (fun z hz ↦ ?_)).trans ?_
  · have hzK : ‖z‖ ≤ 10 * R₁ := by
      have := mem_closedBall.1 hz; rw [dist_zero_right] at this; linarith
    calc ‖f z * (X z : ℂ)‖ * Real.exp (-ψ z) ≤ ‖f z‖ * (Real.exp θ * Real.exp (-φ' z)) := by
          gcongr
          · exact hnX z
          · exact hexp1 z hzK
      _ = Real.exp θ * (‖f z‖ * Real.exp (-φ' z)) := by ring
  · have hzK : ‖z‖ ≤ 10 * R₁ := by
      have := mem_closedBall.1 hz; rw [dist_zero_right] at this; linarith
    exact hρ1 z hzK
  · calc ENNReal.ofReal (Real.exp θ * (1 + θ)) * eLpNorm (fun z ↦ f z *
          (Real.exp (-φ' z) : ℂ)) p ((sigmaMeasure μ').restrict (closedBall 0
              R₂))
        ≤ ENNReal.ofReal (1 + ε) * fockNorm φ' μ' p f :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hκ) (eLpNorm_restrict_le_fockNorm hφ'c _ p hfc _)
      _ = ENNReal.ofReal ((1 + ε) * Fr) := by
          rw [hFFr, ← ENNReal.ofReal_mul (by positivity)]

/-- The error budget: `ε`, `e₀`, `θ` small compared with `η`. -/
theorem approx_budget {Fr Sr CBL C₁₉ MR η : ℝ} (hη : 0 < η) (hFr0 : 0 ≤ Fr) (hSr0 : 0 ≤ Sr)
    (hCBL : 0 < CBL) (hC₁₉ : 0 < C₁₉) :
    ∃ ε e₀ θ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * (2 * Fr + 5 + Sr + 5 * CBL) ≤ η ∧ 0 < e₀ ∧ e₀ ≤ ε ∧
      C₁₉ * Real.exp (MR + 1) * e₀ ≤ η ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧ Real.exp θ * (1 + θ) ≤ 1 + ε ∧
      Real.exp θ ≤ 1 + ε := by
  set ε : ℝ := min 1 (η / (2 * Fr + 5 + Sr + 5 * CBL)) with hεdef
  have hden : 0 < 2 * Fr + 5 + Sr + 5 * CBL := by positivity
  have hε : 0 < ε := lt_min one_pos (div_pos hη hden)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεη : ε * (2 * Fr + 5 + Sr + 5 * CBL) ≤ η := by
    have := min_le_right 1 (η / (2 * Fr + 5 + Sr + 5 * CBL))
    rwa [← hεdef, le_div_iff₀ hden] at this
  set e₀ : ℝ := min ε (η / (C₁₉ * Real.exp (MR + 1))) with he₀def
  have he₀ : 0 < e₀ := lt_min hε (div_pos hη (by positivity))
  have he₀ε : e₀ ≤ ε := min_le_left _ _
  have he₀η : C₁₉ * Real.exp (MR + 1) * e₀ ≤ η := by
    have := min_le_right ε (η / (C₁₉ * Real.exp (MR + 1)))
    rw [← he₀def, le_div_iff₀ (by positivity)] at this
    linarith
  set θ : ℝ := min (1 / 2) (ε / 4)
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ12 : θ ≤ 1 / 2 := min_le_left _ _
  have hθε : θ ≤ ε / 4 := min_le_right _ _
  have hexpθ : Real.exp θ ≤ 1 + 2 * θ := by
    have h := Real.abs_exp_sub_one_le (x := θ) (by rw [abs_of_pos hθ]; linarith)
    rw [abs_of_pos hθ] at h
    linarith [le_abs_self (Real.exp θ - 1)]
  have hκ : Real.exp θ * (1 + θ) ≤ 1 + ε := by nlinarith
  have hexpθε : Real.exp θ ≤ 1 + ε := by linarith
  exact ⟨ε, e₀, θ, hε, hε1, hεη, he₀, he₀ε, he₀η, hθ, hθ12, hκ, hexpθε⟩

/-- A radius `R₁` larger than all the constraints of the construction. -/
theorem approx_radius (Rd r₀ b₀ R : ℝ) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ Rd ≤ R₁ ∧ 8 * b₀ ≤ R₁ ∧ 8 * r₀ ≤ R₁ ∧ 2 * max R 0 + 2 * b₀ + 2 < R₁ := by
  set R₁ : ℝ := max (max (max Rd 1) (8 * b₀)) (max (8 * r₀) (2 * max R 0 + 2 * b₀ + 2)) + 1
  have hR₁1 : 1 ≤ R₁ := by
    have := le_max_right Rd 1
    have := le_max_left (max Rd 1) (8 * b₀)
    have := le_max_left (max (max Rd 1) (8 * b₀)) (max (8 * r₀) (2 * max R 0 + 2 * b₀ + 2))
    linarith
  have hR₁d : Rd ≤ R₁ := by
    have := le_max_left Rd 1
    have := le_max_left (max Rd 1) (8 * b₀)
    have := le_max_left (max (max Rd 1) (8 * b₀)) (max (8 * r₀) (2 * max R 0 + 2 * b₀ + 2))
    linarith
  have hR₁b : 8 * b₀ ≤ R₁ := by
    have := le_max_right (max Rd 1) (8 * b₀)
    have := le_max_left (max (max Rd 1) (8 * b₀)) (max (8 * r₀) (2 * max R 0 + 2 * b₀ + 2))
    linarith
  have hR₁r : 8 * r₀ ≤ R₁ := by
    have := le_max_left (8 * r₀) (2 * max R 0 + 2 * b₀ + 2)
    have := le_max_right (max (max Rd 1) (8 * b₀)) (max (8 * r₀) (2 * max R 0 + 2 * b₀ + 2))
    linarith
  have hR₁R : 2 * max R 0 + 2 * b₀ + 2 < R₁ := by
    have := le_max_right (8 * r₀) (2 * max R 0 + 2 * b₀ + 2)
    have := le_max_right (max (max Rd 1) (8 * b₀)) (max (8 * r₀) (2 * max R 0 + 2 * b₀ + 2))
    linarith
  exact ⟨R₁, hR₁1, hR₁d, hR₁b, hR₁r, hR₁R⟩

/-- The decay factor `λ = (C₀/R₁)(B R₂^β + 1)` satisfies `Ccor λ · 2 Fr ≤ e₀`. -/
theorem approx_lam {Ccor : ℝ≥0} {lam R₁ R₂ Rd β Bg C₀ A₀ Fr e₀ : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hR₁0 : 0 < R₁) (hR₁1 : 1 ≤ R₁) (hR₂def : R₂ = 2 * R₁) (hR₁d : Rd ≤ R₁)
    (hlamdef : lam = C₀ / R₁ * (Bg * R₂ ^ β + 1))
    (hA₀ : A₀ = Ccor * C₀ * (2 * Bg + 1) * 2 * (Fr + 1))
    (hA₀0 : 0 ≤ A₀) (he₀ : 0 < e₀) (hFr0 : 0 ≤ Fr) (hC₀ : 0 < C₀) (hBg : 0 < Bg)
    (hRd : ∀ b : ℝ, Rd ≤ b → b ^ (-(1 - β)) ≤ e₀ / (A₀ + 1)) :
    (Ccor : ℝ) * lam * 2 * Fr ≤ e₀ := by
  have h1 : R₂ ^ β ≤ 2 * R₁ ^ β := by
    rw [hR₂def, Real.mul_rpow (by norm_num) hR₁0.le]
    gcongr
    calc (2 : ℝ) ^ β ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1.le
      _ = 2 := Real.rpow_one 2
  have h2 : 1 ≤ R₁ ^ β := Real.one_le_rpow hR₁1 hβ.le
  have h3 : lam ≤ C₀ * (2 * Bg + 1) * R₁ ^ (-(1 - β)) := by
    have e : R₁ ^ (-(1 - β)) = R₁ ^ β / R₁ := by
      rw [show -(1 - β) = β - 1 by ring, Real.rpow_sub hR₁0, Real.rpow_one]
    rw [e, hlamdef]
    calc C₀ / R₁ * (Bg * R₂ ^ β + 1) ≤ C₀ / R₁ * (Bg * (2 * R₁ ^ β) + R₁ ^ β) := by gcongr
      _ = C₀ * (2 * Bg + 1) * (R₁ ^ β / R₁) := by ring
  have h4 := hRd R₁ hR₁d
  have h5 : A₀ * R₁ ^ (-(1 - β)) ≤ e₀ := by
    calc A₀ * R₁ ^ (-(1 - β)) ≤ (A₀ + 1) * (e₀ / (A₀ + 1)) := by
          gcongr; linarith
      _ = e₀ := by field_simp
  calc Ccor * lam * 2 * Fr ≤ Ccor * (C₀ * (2 * Bg + 1) * R₁ ^ (-(1 - β))) * 2 * (Fr + 1) := by
        gcongr; linarith
    _ = A₀ * R₁ ^ (-(1 - β)) := by rw [hA₀]; ring
    _ ≤ e₀ := h5

/-- A radius `r₀`: tails of `f` are small (`p < ∞`), or a near-maximum point (`p = ∞`). -/
theorem approx_tail_radius {φ' : ℂ → ℝ} {μ' : Measure ℂ} {p : ℝ≥0∞} (hp0 : p ≠ 0) {f : ℂ → ℂ}
    (hfc : Continuous f) (hφ'c : Continuous φ') (hf : fockNorm φ' μ' p f < ∞) {ε : ℝ}
    (hε : 0 < ε) : ∃ r₀ : ℝ, 0 < r₀ ∧
      (p ≠ ∞ → ∀ r' : ℝ, r₀ ≤ r' → eLpNorm (fun z ↦ f z * (Real.exp (-φ' z) : ℂ)) p
        ((sigmaMeasure μ').restrict (closedBall 0 r')ᶜ) ≤ ENNReal.ofReal ε) ∧
      (p = ∞ → ∃ z₀ : ℂ, ‖z₀‖ ≤ r₀ ∧
        fockNorm φ' μ' p f ≤ ENNReal.ofReal (‖f z₀‖ * Real.exp (-φ' z₀)) + ENNReal.ofReal ε) := by
  set F := fockNorm φ' μ' p f with hFdef
  have hFtop : F ≠ ∞ := hf.ne
  rcases eq_or_ne p ∞ with hpt | hpt
  · have hz : ∃ z₀ : ℂ, F ≤ ENNReal.ofReal (‖f z₀‖ * Real.exp (-φ' z₀)) + ENNReal.ofReal ε := by
      by_cases hF0 : F = 0
      · exact ⟨0, by rw [hF0]; exact bot_le⟩
      have hlt : F - ENNReal.ofReal ε < F :=
        ENNReal.sub_lt_self hFtop hF0 (by simpa using hε)
      have hF' : F = ⨆ z : ℂ, ENNReal.ofReal (‖f z‖ * Real.exp (-φ' z)) := by
        rw [hFdef, hpt, fockNorm_top]
      obtain ⟨z₀, hz₀⟩ := lt_iSup_iff.1 (lt_of_lt_of_eq hlt hF')
      exact ⟨z₀, tsub_le_iff_right.1 hz₀.le⟩
    obtain ⟨z₀, hz₀⟩ := hz
    exact ⟨‖z₀‖ + 1, by positivity, fun h ↦ absurd hpt h, fun _ ↦ ⟨z₀, by linarith, hz₀⟩⟩
  · obtain ⟨r, hr, h⟩ := exists_tail_le hp0 hpt hf
      (hfc.mul (continuous_ofReal.comp (Real.continuous_exp.comp hφ'c.neg))).aestronglyMeasurable
      hε
    exact ⟨r, hr, fun _ ↦ h, fun h' ↦ absurd h' hpt⟩

/-- Eventually the sums of `g'` over `Λ_i ∩ D̄(0, R₁/2)` are controlled by those over `Λ'`. -/
theorem approx_sums {ι : Type*} {l : Filter ι} {Λs : ι → Set ℂ} {φs ws : ι → ℂ → ℝ}
    {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {δ δ' R₁ ε : ℝ} {p : ℝ≥0∞} {f : ℂ → ℂ}
    (hδ : 0 < δ) (hδ' : 0 < δ') (hε : 0 < ε)
    (hμ : ∀ i, IsDoublingMeasure (densityMeasure (ws i)) Cd)
    (hμ' : IsDoublingMeasure (densityMeasure w') Cd)
    (hsep' : IsRhoSeparatedWith (densityMeasure w') δ Λ')
    (hsepi : ∀ i, IsRhoSeparatedWith (densityMeasure (ws i)) δ' (Λs i))
    (hlim : TendstoWeak Λs φs ws l Λ' φ' w') (hfc : Continuous f) (hφ'c : Continuous φ') :
    ∀ᶠ i in l, p ≠ ∞ →
      ∑' a : ↥(Λs i ∩ closedBall 0 (R₁ / 2)),
          ENNReal.ofReal ((‖f a‖ * Real.exp (-φ' a)) ^ p.toReal) ≤
        ∑' z : ↥(Λ' ∩ closedBall 0 (R₁ / 2 + 1)),
          ENNReal.ofReal ((‖f z‖ * Real.exp (-φ' z)) ^ p.toReal) +
            ENNReal.ofReal (ε ^ p.toReal) := by
  have hρ := tendstoLocallyUniformly_massRadius hμ hμ' hlim.density
  set g' : ℂ → ℝ := fun z ↦ (‖f z‖ * Real.exp (-φ' z)) ^ p.toReal with hg'
  obtain ⟨c, hc, -, hcev⟩ := exists_pos_eventually_le hρ hμ'.continuous_massRadius
    hμ'.massRadius_pos (isCompact_closedBall (0 : ℂ) (R₁ / 2 + 1))
  have hsepE : ∀ᶠ i in l, ∀ a ∈ Λs i, ∀ b ∈ Λs i, a ≠ b → ‖a‖ ≤ R₁ / 2 + 1 →
      ‖b‖ ≤ R₁ / 2 + 1 → δ' * c / 2 ≤ dist a b := by
    filter_upwards [hcev] with i hi a ha b hb hab hna _
    have h1 := hsepi i a ha b hb hab
    have h2 := hi a (by rwa [mem_closedBall, dist_zero_right])
    have h3 : δ' * (c / 2) ≤ δ' * max (massRadius (densityMeasure (ws i)) a)
        (massRadius (densityMeasure (ws i)) b) :=
      mul_le_mul_of_nonneg_left (h2.trans (le_max_left _ _)) hδ'.le
    linarith
  have hg'c : Continuous g' := by
    rw [hg']
    exact (hfc.norm.mul (Real.continuous_exp.comp hφ'c.neg)).rpow_const fun _ ↦
      Or.inr ENNReal.toReal_nonneg
  have huni : TendstoUniformlyOn (fun _ : ι ↦ g') g' l (closedBall 0 (R₁ / 2 + 1)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε' hε'
    exact Eventually.of_forall fun _ z _ ↦ by rw [dist_self]; exact hε'
  have := hlim.sets.eventually_tsum_le (R := R₁ / 2) (by positivity) hsepE
    (finite_inter_closedBall_zero hδ hμ' hsep' _) hg'c.continuousOn huni
    (η := ε ^ p.toReal) (by positivity)
  exact this.mono fun _ hi _ ↦ hi

/-- The data of one step of the construction of Proposition 28(a): the constants and their
inequalities, the correction `G` provided by Theorem C, and the closeness of the weights `ψ ≈ φ'`
(the index `i` is fixed). -/
structure ApproxCtx (ψ φ' : ℂ → ℝ) (ν μ' : Measure ℂ) (Λi Λ' : Set ℂ) (Cd : ℝ≥0) (p : ℝ≥0∞)
    (f : ℂ → ℂ) (Ccor : ℝ≥0) (X : ℂ → ℝ)
    (C₀ C₁₉ CBL Bg β R R₁ R₂ b₀ θ ε e₀ lam Fr Sr η r₀ δ' δu MR : ℝ) : Prop where
  hp : 1 ≤ p
  hψ : IsDoublingWeight ψ ν
  hd : IsDoublingWith ν Cd
  hf : MemFock φ' μ' p f
  hφ'c : Continuous φ'
  hη : 0 < η
  hXs : ContDiff ℝ (⊤ : ℕ∞) X
  hX01 : ∀ z, 0 ≤ X z ∧ X z ≤ 1
  hX1 : ∀ z, ‖z‖ ≤ R₁ → X z = 1
  hX0 : ∀ z, R₂ ≤ ‖z‖ → X z = 0
  hXd0 : ∀ z, R₂ < ‖z‖ → dbar (fun ζ ↦ (X ζ : ℂ)) z = 0
  hXd' : ∀ z, ‖dbar (fun ζ ↦ (X ζ : ℂ)) z‖ ≤ C₀ / R₁
  hcor : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ Continuous (fun z ↦ f z * X z - G z) ∧
      DifferentiableOn ℂ (fun z ↦ f z * X z - G z) {z | ‖z‖ < R₁ ∨ R₂ < ‖z‖} ∧
      ∀ p : ℝ≥0∞, 1 ≤ p →
        eLpNorm (fun z ↦ (f z * X z - G z) * (Real.exp (-ψ z) : ℂ)) p (sigmaMeasure ν) ≤
          Ccor * eLpNorm (fun z ↦ (f z * dbar (fun ζ ↦ (X ζ : ℂ)) z) *
            ((Real.exp (-ψ z) * massRadius ν z : ℝ) : ℂ)) p (sigmaMeasure ν)
  hBL : ∀ (U : Set ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g U →
      seqNorm ψ p {a ∈ Λi | rhoBall ν a (δ' / 2) ⊆ U} g ≤
        ENNReal.ofReal CBL * eLpNorm (fun z ↦ g z * (Real.exp (-ψ z) : ℂ)) p
          ((sigmaMeasure ν).restrict U)
  h19 : ∀ (g : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ g (rhoBall ν z 1) →
      ENNReal.ofReal (‖g z‖ * Real.exp (-ψ z)) ≤ ENNReal.ofReal C₁₉ *
        eLpNorm (fun w ↦ g w * (Real.exp (-ψ w) : ℂ)) p
          ((sigmaMeasure ν).restrict (rhoBall ν z 1))
  hC₀ : 0 < C₀
  hC₁₉ : 0 < C₁₉
  hCBL : 0 < CBL
  hBg : 0 < Bg
  hgrowth : ∀ R : ℝ, 1 ≤ R → ∀ z : ℂ, ‖z‖ ≤ R → massRadius μ' z ≤ Bg * R ^ β
  hR₁0 : 0 < R₁
  hR₁1 : 1 ≤ R₁
  hR₁b : 8 * b₀ ≤ R₁
  hR₁r : 8 * r₀ ≤ R₁
  hR₁R : 2 * max R 0 + 2 * b₀ + 2 < R₁
  hR₂def : R₂ = 2 * R₁
  hb₀def : b₀ = massRadius μ' 0 + 1
  hb₀ : 1 ≤ b₀
  hMR : ∀ z ∈ closedBall (0 : ℂ) R, φ' z ≤ MR
  hε : 0 < ε
  hε1 : ε ≤ 1
  hεη : ε * (2 * Fr + 5 + Sr + 5 * CBL) ≤ η
  he₀ : 0 < e₀
  he₀ε : e₀ ≤ ε
  he₀η : C₁₉ * Real.exp (MR + 1) * e₀ ≤ η
  hθ : 0 < θ
  hθ12 : θ ≤ 1 / 2
  hκ : Real.exp θ * (1 + θ) ≤ 1 + ε
  hexpθε : Real.exp θ ≤ 1 + ε
  hlamdef : lam = C₀ / R₁ * (Bg * R₂ ^ β + 1)
  hlam0 : 0 ≤ lam
  hlam : (Ccor : ℝ) * lam * 2 * Fr ≤ e₀
  hFFr : fockNorm φ' μ' p f = ENNReal.ofReal Fr
  hFr0 : 0 ≤ Fr
  hSr0 : 0 ≤ Sr
  hSr : Sr = (seqNorm φ' p Λ' f).toReal
  hpeak : p = ∞ → ∃ z₀ : ℂ, ‖z₀‖ ≤ r₀ ∧ fockNorm φ' μ' p f ≤
      ENNReal.ofReal (‖f z₀‖ * Real.exp (-φ' z₀)) + ENNReal.ofReal ε
  htail : p ≠ ∞ → ∀ r' : ℝ, r₀ ≤ r' → eLpNorm (fun z ↦ f z * (Real.exp (-φ' z) : ℂ)) p
      ((sigmaMeasure μ').restrict (closedBall 0 r')ᶜ) ≤ ENNReal.ofReal ε
  hδ'1 : δ' ≤ 1
  hi : ∀ z ∈ closedBall (0 : ℂ) (10 * R₁), |ψ z - φ' z| ≤ θ ∧
      (massRadius ν z ^ 2)⁻¹ ≤ (1 + θ) * (massRadius μ' z ^ 2)⁻¹ ∧
      (massRadius μ' z ^ 2)⁻¹ ≤ (1 + θ) * (massRadius ν z ^ 2)⁻¹ ∧
      massRadius ν z ≤ massRadius μ' z + 1 ∧ 0 < massRadius ν z
  hi2 : p ≠ ∞ →
      ∑' a : ↥(Λi ∩ closedBall 0 (R₁ / 2)),
          ENNReal.ofReal ((‖f a‖ * Real.exp (-φ' a)) ^ p.toReal) ≤
        ∑' z : ↥(Λ' ∩ closedBall 0 (R₁ / 2 + 1)),
          ENNReal.ofReal ((‖f z‖ * Real.exp (-φ' z)) ^ p.toReal) +
            ENNReal.ofReal (ε ^ p.toReal)
  hi3 : ∀ a ∈ Λi, ‖a‖ ≤ R₂ → ∃ z ∈ Λ', dist a z < min δu 1
  huc : ∀ a ∈ closedBall (0 : ℂ) (R₂ + 1), ∀ z ∈ closedBall (0 : ℂ) (R₂ + 1), dist a z < δu →
      dist (‖f a‖ * Real.exp (-φ' a)) (‖f z‖ * Real.exp (-φ' z)) < ε

/-- Estimate (c) of §4.10: the values of `G` on `Λ_i`. -/
theorem approx_step_values {ψ φ' : ℂ → ℝ} {ν μ' : Measure ℂ} {Λi Λ' : Set ℂ} {Cd : ℝ≥0} {p : ℝ≥0∞}
    {f : ℂ → ℂ} {Ccor : ℝ≥0} {X : ℂ → ℝ}
    {C₀ C₁₉ CBL Bg β R R₁ R₂ b₀ θ ε e₀ lam Fr Sr η r₀ δ' δu MR : ℝ} {G ũ : ℂ → ℂ}
    (C : ApproxCtx ψ φ' ν μ' Λi Λ' Cd p f Ccor X C₀ C₁₉ CBL Bg β R R₁ R₂ b₀ θ ε e₀ lam Fr Sr η r₀ δ'
      δu MR)
    (hũd : DifferentiableOn ℂ ũ {z | ‖z‖ < R₁ ∨ R₂ < ‖z‖})
    (hE : eLpNorm (fun z ↦ ũ z * (Real.exp (-ψ z) : ℂ)) p (sigmaMeasure ν) ≤ ENNReal.ofReal e₀)
    (hρle : ∀ z, massRadius ν z ≤ b₀ + ‖z‖)
    (hG : Differentiable ℂ G) (hũdef : ũ = fun z ↦ f z * (X z : ℂ) - G z)
    (hGeq : ∀ z, G z = f z * (X z : ℂ) - ũ z)
    (hGout : ∀ z, R₂ ≤ ‖z‖ → G z = -ũ z) (hnX : ∀ z, ‖f z * (X z : ℂ)‖ ≤ ‖f z‖)
    (hexp1 : ∀ z, ‖z‖ ≤ 10 * R₁ → Real.exp (-ψ z) ≤ Real.exp θ * Real.exp (-φ' z))
    (hũpt : p = ∞ → ∀ z, ‖ũ z‖ * Real.exp (-ψ z) ≤ e₀) :
    seqNorm ψ p Λi G ≤ seqNorm φ' p Λ' f + ENNReal.ofReal η := by
  obtain ⟨hp, hψ, -, hf, -, hη, hXs, hX01, hX1, hX0, -, -, -, hBL, h19, -, -,
    hCBL, -, -, hR₁0, -, hR₁b, hR₁r, -, hR₂def, -, hb₀, -, hε, hε1, hεη,
    he₀, he₀ε, -, hθ, -, hκ, hexpθε, -, -, -, hFFr, hFr0, hSr0, hSr, hpeak,
    htail, hδ'1, hi, hi2, hi3, huc⟩ := C
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hψc : Continuous ψ := continuous_of_isDoublingWeight hψ
  have hfc : Continuous f := hf.1.continuous
  have hK : ∀ z : ℂ, ‖z‖ ≤ 10 * R₁ → z ∈ closedBall (0 : ℂ) (10 * R₁) := fun z hz ↦ by
    rwa [mem_closedBall, dist_zero_right]
  set S' := seqNorm φ' p Λ' f with hS'def
  have hεFr0 := mul_nonneg hε.le hFr0
  have hεSr0 := mul_nonneg hε.le hSr0
  have hεC0 := mul_nonneg hε.le hCBL.le
  have hεexp : 2 * (ε * Fr) + 5 * ε + ε * Sr + 5 * (ε * CBL) ≤ η := by
    linarith
  have hεFr : ε * Fr + ε ≤ η := by linarith
  by_cases hS'top : S' = ∞
  · rw [hS'top, top_add]; exact le_top
  have hS'Sr : S' = ENNReal.ofReal Sr := by rw [hSr]; exact (ENNReal.ofReal_toReal hS'top).symm
  have hfS : ∀ z ∈ Λ', ‖f z‖ * Real.exp (-φ' z) ≤ Sr := fun z hz ↦ by
    have h1 : ENNReal.ofReal (‖f z‖ * Real.exp (-φ' z)) ≤ S' := ofReal_le_seqNorm hp0 hz f
    rw [hS'Sr] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hSr0).1 h1
  have hεε : ε * ε ≤ ε * 1 := mul_le_mul_of_nonneg_left hε1 hε.le
  rcases eq_or_ne p ∞ with hpt | hpt
  · -- `p = ∞`
    subst hpt
    exact approx_values_top hSr0 hη hε he₀ε hR₂def hR₁0 hexpθε hS'Sr (hũpt rfl) hGeq hGout hnX
      (fun a ha haR ↦ hi3 a ha haR) (fun a ha z hz hd ↦ huc a ha z hz hd) hfS
      hexp1 hεε hεFr hεFr0 hεC0 hεexp
  · -- `p < ∞`
    have hreal := approx_hreal hε hCBL he₀ε hεε hεFr0 hεC0 hεexp
    rw [hS'Sr]
    exact approx_values_fin hp hpt hψc hδ'1 hCBL
      hBL hfc hG hXs.continuous hX01 hX1
      hX0 (by subst hũdef; exact hũd) (by subst hũdef; exact hE)
      (fun z hz ↦ ⟨(hi z (hK z hz)).1, (hi z (hK z hz)).2.1⟩) hρle (hi2 hpt)
      (htail hpt _ (by linarith only [hR₁r])) hS'Sr hR₁0 hR₂def hR₁b hb₀ hκ hexpθε hθ hε he₀
      hSr0 hη hreal

/-- Estimate (d) of §4.10: `G` is close to `f` on `D̄(0, R)`. -/
theorem approx_step_small {ψ φ' : ℂ → ℝ} {ν μ' : Measure ℂ} {Λi Λ' : Set ℂ} {Cd : ℝ≥0} {p : ℝ≥0∞}
    {f : ℂ → ℂ} {Ccor : ℝ≥0} {X : ℂ → ℝ}
    {C₀ C₁₉ CBL Bg β R R₁ R₂ b₀ θ ε e₀ lam Fr Sr η r₀ δ' δu MR : ℝ} {G ũ : ℂ → ℂ}
    (C : ApproxCtx ψ φ' ν μ' Λi Λ' Cd p f Ccor X C₀ C₁₉ CBL Bg β R R₁ R₂ b₀ θ ε e₀ lam Fr Sr η r₀ δ'
      δu MR)
    (hũd : DifferentiableOn ℂ ũ {z | ‖z‖ < R₁ ∨ R₂ < ‖z‖})
    (hE : eLpNorm (fun z ↦ ũ z * (Real.exp (-ψ z) : ℂ)) p (sigmaMeasure ν) ≤ ENNReal.ofReal e₀)
    (hρle : ∀ z, massRadius ν z ≤ b₀ + ‖z‖)
    (hGin : ∀ z, ‖z‖ ≤ R₁ → G z = f z - ũ z) :
    ∀ z, ‖z‖ ≤ R → ‖G z - f z‖ ≤ η := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h19, -, hC₁₉,
    -, -, -, hR₁0, -, hR₁b, -, hR₁R, -, -, hb₀, hMR, -, -, -,
    he₀, -, he₀η, hθ, hθ12, -, -, -, -, -, -, -, -, -, -,
    -, -, hi, -, -, -⟩ := C
  have hK : ∀ z : ℂ, ‖z‖ ≤ 10 * R₁ → z ∈ closedBall (0 : ℂ) (10 * R₁) := fun z hz ↦ by
    rwa [mem_closedBall, dist_zero_right]
  intro z hz
  have hzR₁ : ‖z‖ ≤ R₁ := by
    have := le_max_left R 0
    have := le_max_right R 0
    linarith [hz.trans (le_max_left R 0)]
  rw [hGin z hzR₁, show f z - ũ z - f z = -ũ z by ring, norm_neg]
  exact approx_small_on_ball hC₁₉ he₀ hθ12 hb₀ hR₁0 hR₁R he₀η
    h19 hũd hE hρle
    (fun z' hz' ↦ (hi z' (hK z' hz')).1) hMR hz

/-- The approximant `G` of `f` for one index `i` (construction of Proposition 28(a)): the four
estimates. -/
theorem approx_step {ψ φ' : ℂ → ℝ} {ν μ' : Measure ℂ} {Λi Λ' : Set ℂ} {Cd : ℝ≥0} {p : ℝ≥0∞}
    {f : ℂ → ℂ} {Ccor : ℝ≥0} {X : ℂ → ℝ}
    {C₀ C₁₉ CBL Bg β R R₁ R₂ b₀ θ ε e₀ lam Fr Sr η r₀ δ' δu MR : ℝ}
    (C : ApproxCtx ψ φ' ν μ' Λi Λ' Cd p f Ccor X C₀ C₁₉ CBL Bg β R R₁ R₂ b₀ θ ε e₀ lam Fr Sr η r₀ δ'
      δu MR) :
    ∃ G : ℂ → ℂ, MemFock ψ ν p G ∧ fockNorm φ' μ' p f ≤ fockNorm ψ ν p G + ENNReal.ofReal η ∧
      fockNorm ψ ν p G ≤ fockNorm φ' μ' p f + ENNReal.ofReal η ∧
      seqNorm ψ p Λi G ≤ seqNorm φ' p Λ' f + ENNReal.ofReal η ∧
      ∀ z, ‖z‖ ≤ R → ‖G z - f z‖ ≤ η := by
  obtain ⟨hp, hψ, hd, hf, hφ'c, hη, hXs, hX01, hX1, hX0, hXd0, hXd', hcor, -, -, hC₀, -,
    hCBL, hBg, hgrowth, hR₁0, hR₁1, hR₁b, hR₁r, -, hR₂def, hb₀def, hb₀, -, hε, hε1, hεη,
    he₀, he₀ε, -, hθ, hθ12, hκ, hexpθε, hlamdef, hlam0, hlam, hFFr, hFr0, hSr0, hSr, hpeak,
    htail, -, hi, -, -, -⟩ := id C
  have hψc : Continuous ψ := continuous_of_isDoublingWeight hψ
  have hfc : Continuous f := hf.1.continuous
  have hcm : Continuous (massRadius ν) := (hψ.isDoublingMeasure hd).continuous_massRadius
  set F := fockNorm φ' μ' p f
  set S' := seqNorm φ' p Λ' f
  obtain ⟨G, hG, hũc, hũd, hEst⟩ := hcor
  set ũ : ℂ → ℂ := fun z ↦ f z * X z - G z with hũdef
  set E := eLpNorm (fun z ↦ ũ z * (Real.exp (-ψ z) : ℂ)) p (sigmaMeasure ν)
  have hK : ∀ z : ℂ, ‖z‖ ≤ 10 * R₁ → z ∈ closedBall (0 : ℂ) (10 * R₁) := fun z hz ↦ by
    rwa [mem_closedBall, dist_zero_right]
  have hρ0 : massRadius ν 0 ≤ b₀ := by
    rw [hb₀def]; exact (hi 0 (hK 0 (by simp; linarith))).2.2.2.1
  have hρle : ∀ z, massRadius ν z ≤ b₀ + ‖z‖ := fun z ↦ by
    have := massRadius_le_add_dist ν z 0
    rw [dist_zero_right] at this
    linarith
  have hexpcmp : ∀ z, ‖z‖ ≤ 10 * R₁ → Real.exp (-ψ z) ≤ Real.exp θ * Real.exp (-φ' z) ∧
      Real.exp (-φ' z) ≤ Real.exp θ * Real.exp (-ψ z) := fun z hz ↦ by
    have h := (hi z (hK z hz)).1
    rw [← Real.exp_add, ← Real.exp_add]
    constructor <;> refine Real.exp_le_exp.2 ?_ <;> linarith [abs_le.1 h]
  -- (i), (ii) the size of the correction
  have hE : E ≤ ENNReal.ofReal e₀ :=
    approx_correction_small hp hfc hXs hψc hφ'c hcm hXd0 hXd' hC₀ hBg
      hR₁0 hR₁1 hR₂def hgrowth hlamdef hlam0 hlam hFr0 hFFr hε hε1 hθ hκ
      (fun z hz ↦ (hexpcmp z hz).1) (fun z hz ↦ (hi z (hK z hz)).2.1)
      (fun z hz ↦ (hi z (hK z hz)).2.2.2.1) (hEst p hp)
  have hũE : fockNorm ψ ν p ũ = E := fockNorm_eq_eLpNorm_of_continuous hψ hũc p
  -- pointwise identities
  have hGeq : ∀ z, G z = f z * (X z : ℂ) - ũ z := fun z ↦ by simp [hũdef]
  have hGin : ∀ z, ‖z‖ ≤ R₁ → G z = f z - ũ z := fun z hz ↦ by
    rw [hGeq, hX1 z hz]; push_cast; ring
  have hGout : ∀ z, R₂ ≤ ‖z‖ → G z = -ũ z := fun z hz ↦ by
    rw [hGeq, hX0 z hz]; push_cast; ring
  have hnX : ∀ z, ‖f z * (X z : ℂ)‖ ≤ ‖f z‖ := fun z ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hX01 z).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (hX01 z).2
  have hfXc : Continuous fun z ↦ f z * (X z : ℂ) := hfc.mul (continuous_ofReal.comp hXs.continuous)
  -- (a) the norm of `G`
  have hfX := approx_fX_norm hp hψ hfc hfXc hψc hφ'c hX0 hnX hR₁0 hR₂def hε hθ hκ hFFr
    (fun z hz ↦ (hexpcmp z hz).1) fun z hz ↦ (hi z (hK z hz)).2.1
  have hGnorm : fockNorm ψ ν p G ≤ ENNReal.ofReal ((1 + ε) * Fr + e₀) := by
    have h1 : G = fun z ↦ f z * (X z : ℂ) + (-1 : ℂ) * ũ z := by
      funext z; rw [hGeq]; ring
    rw [h1]
    refine (fockNorm_add_le ν hp _ _).trans ?_
    rw [fockNorm_const_mul, hũE]
    simp only [eNorm_neg, eNorm_one, one_mul]
    rw [ENNReal.ofReal_add (by positivity) he₀.le]
    exact add_le_add hfX hE
  have hGmem : MemFock ψ ν p G := ⟨hG, hGnorm.trans_lt ENNReal.ofReal_lt_top⟩
  set Gn := fockNorm ψ ν p G
  have hGntop : Gn ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hGnorm
  set Gr := Gn.toReal with hGrdef
  have hGnGr : Gn = ENNReal.ofReal Gr := (ENNReal.ofReal_toReal hGntop).symm
  have hGr0 : 0 ≤ Gr := ENNReal.toReal_nonneg
  have hGr : Gr ≤ (1 + ε) * Fr + e₀ := by
    rw [hGnGr] at hGnorm
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hGnorm
  -- the pointwise bound for `ũ` when `p = ∞`
  have hũpt : p = ∞ → ∀ z, ‖ũ z‖ * Real.exp (-ψ z) ≤ e₀ := by
    intro hpt z
    have h1 : ENNReal.ofReal (‖ũ z‖ * Real.exp (-ψ z)) ≤ fockNorm ψ ν p ũ := by
      rw [hpt, fockNorm_top]
      exact le_iSup (fun z ↦ ENNReal.ofReal (‖ũ z‖ * Real.exp (-ψ z))) z
    rw [hũE] at h1
    exact (ENNReal.ofReal_le_ofReal_iff he₀.le).1 (h1.trans hE)
  have hεFr0 := mul_nonneg hε.le hFr0
  have hεSr0 := mul_nonneg hε.le hSr0
  have hεC0 := mul_nonneg hε.le hCBL.le
  refine ⟨G, hGmem, ?_, ?_, ?_, ?_⟩
  · -- (b) the lower bound for the norm of `G`
    refine approx_lower_final hε hε1 he₀ he₀ε hη hFr0 hGr0 hGnGr hE hGr (by linarith) ?_
    exact approx_common hp hR₁0 hR₁r hψc hφ'c hfc hG.continuous hũE rfl hGin hpeak htail hexpcmp
      (fun z hz ↦ (hi z (hK z hz)).2.2.1) hκ hexpθε hθ
  · -- (a)
    calc Gn ≤ ENNReal.ofReal ((1 + ε) * Fr + e₀) := hGnorm
      _ ≤ ENNReal.ofReal (Fr + η) := ENNReal.ofReal_le_ofReal (by
          have : (1 + ε) * Fr = Fr + ε * Fr := by ring
          linarith)
      _ = F + ENNReal.ofReal η := by rw [ENNReal.ofReal_add hFr0 hη.le, ← hFFr]
  · -- (c) values on `Λ_i`
    exact approx_step_values C hũd hE hρle hG rfl hGeq hGout hnX (fun z hz ↦ (hexpcmp z hz).1) hũpt
  · -- (d) values on `D̄(0, R)`
    exact approx_step_small C hũd hE hρle hGin

/-- **Transfer from the limit to the approximants** (statement of
`MMO.exists_approx_of_tendstoWeak`). -/
theorem exists_approx_of_tendstoWeak_aux {ι : Type*} {l : Filter ι} {Λs : ι → Set ℂ}
    {φs ws : ι → ℂ → ℝ} {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K δ : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hreg : ∀ i, IsRegularWeight (φs i) (ws i) Cd K)
    (hreg' : IsRegularWeight φ' w' Cd K) (hδ : 0 < δ)
    (hsep : ∀ i, IsRhoSeparatedWith (densityMeasure (ws i)) δ (Λs i))
    (hlim : TendstoWeak Λs φs ws l Λ' φ' w') {f : ℂ → ℂ}
    (hf : MemFock φ' (densityMeasure w') p f) {η : ℝ} (hη : 0 < η) (R : ℝ) :
    ∀ᶠ i in l, ∃ G : ℂ → ℂ, MemFock (φs i) (densityMeasure (ws i)) p G ∧
      fockNorm φ' (densityMeasure w') p f ≤
        fockNorm (φs i) (densityMeasure (ws i)) p G + ENNReal.ofReal η ∧
      fockNorm (φs i) (densityMeasure (ws i)) p G ≤
        fockNorm φ' (densityMeasure w') p f + ENNReal.ofReal η ∧
      seqNorm (φs i) p (Λs i) G ≤ seqNorm φ' p Λ' f + ENNReal.ofReal η ∧
      ∀ z, ‖z‖ ≤ R → ‖G z - f z‖ ≤ η := by
  rcases l.eq_or_neBot with rfl | hne
  · exact Filter.eventually_bot
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  -- basic facts
  have hμ : ∀ i, IsDoublingMeasure (densityMeasure (ws i)) Cd := fun i ↦
    (hreg i).doublingWeight.isDoublingMeasure (hreg i).doublingWith
  have hμ' := hreg'.doublingWeight.isDoublingMeasure hreg'.doublingWith
  have hφ'c := continuous_of_isDoublingWeight hreg'.doublingWeight
  have hρ := tendstoLocallyUniformly_massRadius hμ hμ' hlim.density
  have hsep' := isRhoSeparatedWith_of_tendstoWeak hreg hreg' hsep hlim
  have hfc : Continuous f := hf.1.continuous
  set δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  have hsepi : ∀ i, IsRhoSeparatedWith (densityMeasure (ws i)) δ' (Λs i) := fun i ↦
    (hsep i).mono (min_le_left _ _) subset_rfl
  -- constants
  obtain ⟨Ccor, hcor⟩ := exists_correction Cd
  obtain ⟨C₀, hC₀, hcut⟩ := exists_cutoff_aux
  obtain ⟨C₁₉, hC₁₉, h19⟩ := lemma19a Cd 1 one_pos
  obtain ⟨CBL, hCBL, hBL⟩ := bessel_local Cd δ' hδ'
  obtain ⟨Bg, β, hBg, hβ, hβ1, hgrowth⟩ := exists_massRadius_le_rpow hμ'
  set F := fockNorm φ' (densityMeasure w') p f
  have hFtop : F ≠ ∞ := hf.2.ne
  set Fr := F.toReal with hFr
  have hFFr : F = ENNReal.ofReal Fr := (ENNReal.ofReal_toReal hFtop).symm
  have hFr0 : 0 ≤ Fr := ENNReal.toReal_nonneg
  set S' := seqNorm φ' p Λ' f with hS'def
  set Sr := S'.toReal with hSr
  have hSr0 : 0 ≤ Sr := ENNReal.toReal_nonneg
  obtain ⟨MR₀, hMR₀⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hφ'c.continuousOn
  set MR := max MR₀ 0 with hMR
  have hMR : ∀ z ∈ closedBall (0 : ℂ) R, φ' z ≤ MR := fun z hz ↦ by
    have := hMR₀ z hz
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  -- the error budget
  obtain ⟨ε, e₀, θ, hε, hε1, hεη, he₀, he₀ε, he₀η, hθ, hθ12, hκ, hexpθε⟩ :=
    approx_budget (MR := MR) hη hFr0 hSr0 hCBL hC₁₉
  clear_value MR Sr Fr
  -- the radius `r₀`: tails (`p < ∞`) or a near-maximum point (`p = ∞`)
  obtain ⟨r₀, -, htail, hpeak⟩ := approx_tail_radius hp0 hfc hφ'c hf.2 hε
  -- the radii
  set b₀ : ℝ := massRadius (densityMeasure w') 0 + 1 with hb₀def
  have hb₀ : 1 ≤ b₀ := by have := massRadius_nonneg (densityMeasure w') 0; linarith
  set A₀ : ℝ := Ccor * C₀ * (2 * Bg + 1) * 2 * (Fr + 1) with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  obtain ⟨Rd, hRd⟩ := ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - β)).eventually
    (ge_mem_nhds (by positivity : (0 : ℝ) < e₀ / (A₀ + 1)))).exists_forall_of_atTop
  obtain ⟨R₁, hR₁1, hR₁d, hR₁b, hR₁r, hR₁R⟩ := approx_radius Rd r₀ b₀ R
  have hR₁0 : 0 < R₁ := by linarith
  set R₂ : ℝ := 2 * R₁ with hR₂def
  obtain ⟨X, hXs, hX01, hX1, hX0, hXd⟩ := hcut R₁ R₂ hR₁0 (by linarith)
  have hXd' : ∀ z, ‖dbar (fun ζ ↦ (X ζ : ℂ)) z‖ ≤ C₀ / R₁ := fun z ↦
    (hXd z).trans_eq (by rw [hR₂def]; ring_nf)
  have hXd0 : ∀ z, R₂ < ‖z‖ → dbar (fun ζ ↦ (X ζ : ℂ)) z = 0 := by
    intro z hz
    refine dbar_eq_zero_of_eventuallyEq ?_
    have : {w : ℂ | R₂ < ‖w‖} ∈ 𝓝 z := (isOpen_lt continuous_const continuous_norm).mem_nhds hz
    exact Filter.eventually_of_mem this fun w hw ↦ hX0 w (le_of_lt hw)
  -- the decay factor
  set lam : ℝ := C₀ / R₁ * (Bg * R₂ ^ β + 1) with hlamdef
  have hlam0 : 0 ≤ lam := by positivity
  have hlam := approx_lam hβ hβ1 hR₁0 hR₁1 hR₂def hR₁d hlamdef hA₀ hA₀0 he₀ hFr0 hC₀ hBg hRd
  clear_value lam R₂ b₀ A₀
  -- eventual facts
  have hE1 := eventually_close hlim.weight hρ hμ'.continuous_massRadius hμ'.massRadius_pos
    (isCompact_closedBall (0 : ℂ) (10 * R₁)) hθ hθ12
  have hE2 := approx_sums (R₁ := R₁) hδ hδ' hε hμ hμ' hsep' hsepi hlim hfc hφ'c (p := p)
  have hF'c : Continuous fun z ↦ ‖f z‖ * Real.exp (-φ' z) :=
    hfc.norm.mul (Real.continuous_exp.comp hφ'c.neg)
  obtain ⟨δu, hδu, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℂ) (R₂ + 1)).uniformContinuousOn_of_continuous
      hF'c.continuousOn) ε hε
  have hE3 := hlim.sets.2 R₂ (min δu 1) (lt_min hδu one_pos)
  filter_upwards [hE1, hE2, hE3] with i hi hi2 hi3
  have hψ := (hreg i).doublingWeight
  have hd := (hreg i).doublingWith
  exact approx_step ⟨hp, hψ, hd, hf, hφ'c, hη, hXs, hX01, hX1, hX0, hXd0, hXd',
    hcor _ _ hψ hd f hf.1 X hXs R₁ R₂ hX1 hX0,
    (fun U g hg ↦ hBL _ _ hψ hd (Λs i) (hsepi i) p hp U g hg),
    (fun g z hg ↦ h19 _ _ hψ hd p hp g z hg), hC₀, hC₁₉, hCBL, hBg, hgrowth, hR₁0, hR₁1, hR₁b,
    hR₁r, hR₁R, hR₂def, hb₀def, hb₀, hMR, hε, hε1, hεη, he₀, he₀ε, he₀η, hθ, hθ12, hκ, hexpθε,
    hlamdef, hlam0, hlam, hFFr, hFr0, hSr0, hSr, hpeak, htail, hδ'1, hi, hi2, hi3, huc⟩

end SampIntAux

end MMO
