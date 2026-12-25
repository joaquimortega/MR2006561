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
  set a : ℝ → ℝ≥0∞ := fun r ↦ ⨆ z, densityQuot μ Λ r z with ha
  set b : ℝ → ℝ≥0∞ := fun r ↦ ⨅ z, densityQuot μ Γ r z with hb
  set u : ℝ → ℝ≥0∞ := fun r ↦ ⨆ z, densityQuot μ (Λ ∪ Γ) r z with hu
  have hq : ∀ r z, densityQuot μ (Λ ∪ Γ) r z = densityQuot μ Λ r z + densityQuot μ Γ r z := by
    intro r z
    simp only [densityQuot]
    rw [union_inter_distrib_right,
      Set.encard_union_eq (h.mono inter_subset_left inter_subset_left), ENat.toENNReal_add,
      ENNReal.add_div]
  have hab : ∀ r, a r + b r ≤ u r := by
    intro r
    rw [ha, hb, hu, ENNReal.iSup_add]
    exact iSup_mono fun z ↦ (hq r z).symm ▸ add_le_add le_rfl (iInf_le _ z)
  change limsup a atTop + liminf b atTop ≤ limsup u atTop
  refine (le_limsup_iff (by isBoundedDefault) (by isBoundedDefault)).2 fun y hy ↦ ?_
  rcases eq_or_ne (limsup a atTop) 0 with h0 | h0
  · rw [h0, zero_add] at hy
    exact ((eventually_lt_of_lt_liminf hy).mono fun r hr ↦
      hr.trans_le (le_add_self.trans (hab r))).frequently
  rcases eq_or_ne (liminf b atTop) 0 with h1 | h1
  · rw [h1, add_zero] at hy
    exact (frequently_lt_of_lt_limsup (h := hy)).mono fun r hr ↦
      hr.trans_le (le_self_add.trans (hab r))
  obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := ENNReal.exists_lt_add_of_lt_add hy h0 h1
  exact ((frequently_lt_of_lt_limsup (h := hy₁)).and_eventually
    (eventually_lt_of_lt_liminf hy₂)).mono fun r hr ↦
      hy.trans ((ENNReal.add_lt_add hr.1 hr.2).trans_le (hab r))

/-- A sufficiently separated set has at most one point in each disc `D̄^R(z)`. -/
theorem encard_inter_rhoClosedBall_le_one (Cd : ℝ≥0) (R : ℝ) :
    ∃ R' : ℝ, 0 < R' ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ Γ : Set ℂ,
      IsRhoSeparatedWith μ R' Γ → ∀ z : ℂ, (Γ ∩ rhoClosedBall μ z R).encard ≤ 1 := by
  obtain ⟨A, δ, η, hA, -, -, hη, hcomp⟩ := massRadius_comparison Cd
  set Rp := max R 0
  set K := 2 * Rp * A * (1 + Rp) ^ η with hKdef
  refine ⟨K + 1, by positivity, fun μ hμ Γ hΓ z ↦ ?_⟩
  rw [Set.encard_le_one_iff]
  intro a b ha hb
  by_contra hab
  have hρz := hμ.massRadius_pos z
  have hρa := hμ.massRadius_pos a
  have hda : dist a z ≤ R * massRadius μ z := ha.2
  have hdb : dist b z ≤ R * massRadius μ z := hb.2
  have hRR : R * massRadius μ z ≤ Rp * massRadius μ z :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hρz.le
  have hq : qdist μ z a ≤ Rp := by
    rw [qdist, div_le_iff₀ hρz, dist_comm]
    exact hda.trans hRR
  have h1 : massRadius μ z ≤ A * massRadius μ a * (1 + Rp) ^ η :=
    (hcomp μ hμ z a).2.trans (by
      have hq0 : 0 ≤ qdist μ z a := div_nonneg dist_nonneg hρz.le
      gcongr)
  have hab' : dist a b ≤ 2 * Rp * massRadius μ z := by
    have := dist_triangle a z b
    rw [dist_comm z b] at this
    linarith
  have h2 : dist a b ≤ K * massRadius μ a := by
    calc dist a b ≤ 2 * Rp * massRadius μ z := hab'
      _ ≤ 2 * Rp * (A * massRadius μ a * (1 + Rp) ^ η) := by gcongr
      _ = K * massRadius μ a := by rw [hKdef]; ring
  have h3 : (K + 1) * massRadius μ a ≤ dist a b :=
    ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))).trans (hΓ a ha.1 b hb.1 hab)
  nlinarith

/-- Near every point `z` there is a point `z'`, `|z' - z| ≤ (c/2) ρ(z)`, at distance
`≥ (c/4) ρ(z)` from a `δ`-separated `Λ`, if `4c ≤ δ` and `c ≤ 1` (two candidates, `z` and
`z + (c/2) ρ(z)`, and a disc `D(z, c ρ(z))` contains at most one point of `Λ`). -/
private theorem exists_far_point {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} {δ c : ℝ} (hc : 0 < c) (hcδ : 4 * c ≤ δ) (hc1 : c ≤ 1)
    (hΛ : IsRhoSeparatedWith μ δ Λ) (z : ℂ) :
    ∃ z', dist z' z ≤ c / 2 * massRadius μ z ∧
      ∀ a ∈ Λ, c / 4 * massRadius μ z ≤ dist z' a := by
  have hρ := hμ.massRadius_pos z
  by_contra hcon
  push Not at hcon
  set z₂ : ℂ := z + ((c / 2 * massRadius μ z : ℝ) : ℂ) with hz₂def
  have hz₂ : dist z₂ z = c / 2 * massRadius μ z := by
    rw [hz₂def, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  obtain ⟨a₁, ha₁, h₁⟩ := hcon z (by rw [dist_self]; positivity)
  obtain ⟨a₂, ha₂, h₂⟩ := hcon z₂ hz₂.le
  have hne : a₁ ≠ a₂ := by
    rintro rfl
    have := dist_triangle z₂ a₁ z
    rw [dist_comm a₁ z] at this
    linarith
  have hsep : δ * massRadius μ a₁ ≤ dist a₁ a₂ :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)).trans (hΛ a₁ ha₁ a₂ ha₂ hne)
  have hρa : massRadius μ z ≤ massRadius μ a₁ + dist z a₁ := massRadius_le_add_dist μ z a₁
  have hcρ : c * massRadius μ z ≤ massRadius μ z := mul_le_of_le_one_left hρ.le hc1
  have hρa' : 3 / 4 * massRadius μ z ≤ massRadius μ a₁ := by linarith
  have h3 : 4 * c * (3 / 4 * massRadius μ z) ≤ δ * massRadius μ a₁ :=
    mul_le_mul hcδ hρa' (by positivity) (by linarith)
  have hd : dist a₁ a₂ ≤ dist a₁ z + dist z z₂ + dist z₂ a₂ := dist_triangle4 a₁ z z₂ a₂
  rw [dist_comm a₁ z, dist_comm z z₂, hz₂] at hd
  have hcρ0 : 0 < c * massRadius μ z := mul_pos hc hρ
  nlinarith

/-- Separation with respect to `max ρ` at scale `R` gives a bound at the scale of the first
point: `|x - y| < R max(ρ(x), ρ(y)) ⇒ |x - y| ≤ T ρ(x)` (sublinear growth of `ρ`). -/
private theorem dist_le_of_lt_mul_max (Cd : ℝ≥0) {R : ℝ} (hR : 0 ≤ R) :
    ∃ T : ℝ, 0 < T ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ x y : ℂ,
      dist x y < R * max (massRadius μ x) (massRadius μ y) → dist x y ≤ T * massRadius μ x := by
  obtain ⟨A, δ, η, hA, hδ, hδ1, -, hcomp⟩ := massRadius_comparison Cd
  refine ⟨(1 + R * A) ^ δ⁻¹, by positivity, fun μ hμ x y hxy ↦ ?_⟩
  have hρx := hμ.massRadius_pos x
  set s := qdist μ x y with hs
  have hs0 : 0 ≤ s := div_nonneg dist_nonneg hρx.le
  set P := (1 + s) ^ (1 - δ) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow (by linarith) (by linarith)
  have hmax : max (massRadius μ x) (massRadius μ y) ≤ A * massRadius μ x * P := by
    refine max_le ?_ (hcomp μ hμ x y).1
    calc massRadius μ x = 1 * massRadius μ x * 1 := by ring
      _ ≤ A * massRadius μ x * P := by gcongr
  have hdist : dist x y = s * massRadius μ x := by
    rw [hs, qdist]
    field_simp
  have h1 : s < R * A * P := by
    have h := hxy.trans_le (mul_le_mul_of_nonneg_left hmax hR)
    rw [hdist] at h
    have h' : s * massRadius μ x < (R * A * P) * massRadius μ x := by linarith
    exact lt_of_mul_lt_mul_right h' hρx.le
  have h2 : (1 + s) ^ δ * P < (1 + R * A) * P := by
    rw [hP, ← Real.rpow_add (by linarith), add_sub_cancel, Real.rpow_one]
    have : (1 + R * A) * P = P + R * A * P := by ring
    rw [← hP]
    linarith
  have h3 : (1 + s) ^ δ < 1 + R * A := lt_of_mul_lt_mul_right h2 (by linarith)
  have h4 : 1 + s < (1 + R * A) ^ δ⁻¹ := by
    have := Real.rpow_lt_rpow (by positivity) h3 (inv_pos.2 hδ)
    rwa [Real.rpow_rpow_inv (by linarith) hδ.ne'] at this
  rw [hdist]
  exact mul_le_mul_of_nonneg_right (by linarith) hρx.le

/-- A countable set `Γ` with a point within `T ρ(w)` of every `w` has positive lower density
(each `D^t(z)` is covered by the discs `D^{T'}(γ)`, `γ ∈ Γ ∩ D̄^{Lt}(z)`, of bounded mass). -/
private theorem lowerDensity_pos_of_covering {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {Γ : Set ℂ} (hΓ : Γ.Countable) {T : ℝ} (hT : 0 ≤ T)
    (hcov : ∀ w, ∃ γ ∈ Γ, dist w γ ≤ T * massRadius μ w) : 0 < lowerDensity μ Γ := by
  obtain ⟨A, δ, η, hA, -, -, hη, hcomp⟩ := massRadius_comparison Cd
  obtain ⟨γ', A₁, -, -, hA₁, hball⟩ := measure_rhoBall_bounds Cd
  set T₄ := T * A * (1 + T) ^ η + 1 with hT₄def
  have hT₄ : 0 < T₄ := by positivity
  set K := A₁ * max (T₄ ^ γ') (T₄ ^ (1 / γ'))
  have hK : 0 < K := mul_pos hA₁ (lt_max_of_lt_left (Real.rpow_pos_of_pos hT₄ _))
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * T + 1 < 2 ^ k := pow_unbounded_of_one_lt _ (by norm_num)
  set L : ℝ := 2 ^ k with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hCd0 : (Cd : ℝ≥0∞) ≠ 0 := by
    have := hμ.one_le_const
    exact ENNReal.coe_ne_zero.2 (ne_of_gt (lt_of_lt_of_le one_pos this))
  have hD0 : (Cd : ℝ≥0∞) ^ k * ENNReal.ofReal K ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hCd0) (ENNReal.ofReal_pos.2 hK).ne'
  have hDtop : (Cd : ℝ≥0∞) ^ k * ENNReal.ofReal K ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) ENNReal.ofReal_ne_top
  refine (ENNReal.inv_pos.2 hDtop).trans_le (le_liminf_of_le (by isBoundedDefault)
    (eventually_atTop.2 ⟨L, fun r hr ↦ le_iInf fun z ↦ ?_⟩))
  set t := r / L with htdef
  have hL0 : 0 < L := by positivity
  have ht1 : 1 ≤ t := (one_le_div hL0).2 hr
  have hrt : r = L * t := by rw [htdef]; field_simp
  have hρz := hμ.massRadius_pos z
  have hsub : ball z (t * massRadius μ z) ⊆
      ⋃ γ ∈ Γ ∩ closedBall z (r * massRadius μ z), rhoBall μ γ T₄ := by
    intro w hw
    rw [mem_ball] at hw
    obtain ⟨γ, hγΓ, hwγ⟩ := hcov w
    have hρw : massRadius μ w ≤ 2 * t * massRadius μ z := by
      have := massRadius_le_add_dist μ w z
      nlinarith
    have hργ := hμ.massRadius_pos γ
    have hρw0 := hμ.massRadius_pos w
    have hγz : dist γ z ≤ r * massRadius μ z := by
      have h1 := dist_triangle γ w z
      rw [dist_comm γ w] at h1
      have h2 : T * massRadius μ w ≤ T * (2 * t * massRadius μ z) :=
        mul_le_mul_of_nonneg_left hρw hT
      have h3 : (2 * T + 1) * (t * massRadius μ z) ≤ L * (t * massRadius μ z) :=
        mul_le_mul_of_nonneg_right hk.le (by positivity)
      rw [hrt]
      nlinarith
    have hq : qdist μ w γ ≤ T := by
      rw [qdist, div_le_iff₀ hρw0]
      exact hwγ
    have hρwγ : massRadius μ w ≤ A * massRadius μ γ * (1 + T) ^ η :=
      (hcomp μ hμ w γ).2.trans (by
        have : 0 ≤ qdist μ w γ := div_nonneg dist_nonneg hρw0.le
        gcongr)
    have hwγ' : dist w γ < T₄ * massRadius μ γ := by
      calc dist w γ ≤ T * massRadius μ w := hwγ
        _ ≤ T * (A * massRadius μ γ * (1 + T) ^ η) := mul_le_mul_of_nonneg_left hρwγ hT
        _ < T₄ * massRadius μ γ := by rw [hT₄def]; nlinarith
    exact mem_iUnion₂.2 ⟨γ, ⟨hγΓ, hγz⟩, mem_ball.2 hwγ'⟩
  have hμt : μ (ball z (t * massRadius μ z)) ≤
      ((Γ ∩ closedBall z (r * massRadius μ z)).encard : ℝ≥0∞) * ENNReal.ofReal K := by
    calc μ (ball z (t * massRadius μ z))
        ≤ μ (⋃ γ ∈ Γ ∩ closedBall z (r * massRadius μ z), rhoBall μ γ T₄) := measure_mono hsub
      _ ≤ ∑' γ : ↥(Γ ∩ closedBall z (r * massRadius μ z)), μ (rhoBall μ γ T₄) :=
        measure_biUnion_le μ (hΓ.mono inter_subset_left) _
      _ ≤ ∑' _ : ↥(Γ ∩ closedBall z (r * massRadius μ z)), ENNReal.ofReal K :=
        tsum_le_tsum fun γ ↦ (hball μ hμ γ T₄ hT₄).2
      _ = _ := ENNReal.tsum_set_const _ _
  have hμr : μ (ball z (r * massRadius μ z)) ≤
      (Cd : ℝ≥0∞) ^ k * μ (ball z (t * massRadius μ z)) := by
    have := hμ.measure_ball_two_pow_le z (t * massRadius μ z) k
    rwa [← mul_assoc, ← hLdef, ← hrt] at this
  unfold densityQuot
  rw [ENNReal.le_div_iff_mul_le (Or.inl (hμ.measure_ball_pos z (mul_pos (by linarith) hρz)).ne')
    (Or.inl (hμ.measure_ball_lt_top _ _).ne)]
  calc ((Cd : ℝ≥0∞) ^ k * ENNReal.ofReal K)⁻¹ * μ (ball z (r * massRadius μ z))
      ≤ ((Cd : ℝ≥0∞) ^ k * ENNReal.ofReal K)⁻¹ * ((Cd : ℝ≥0∞) ^ k * ENNReal.ofReal K *
          ((Γ ∩ closedBall z (r * massRadius μ z)).encard : ℝ≥0∞)) := by
        gcongr
        calc μ (ball z (r * massRadius μ z))
            ≤ (Cd : ℝ≥0∞) ^ k * μ (ball z (t * massRadius μ z)) := hμr
          _ ≤ (Cd : ℝ≥0∞) ^ k * (((Γ ∩ closedBall z (r * massRadius μ z)).encard : ℝ≥0∞) *
              ENNReal.ofReal K) := by gcongr
          _ = _ := by ring
    _ = ((Γ ∩ closedBall z (r * massRadius μ z)).encard : ℝ≥0∞) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hD0 hDtop, one_mul]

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
  set c : ℝ := min δ 1 / 4 with hcdef
  have hc : 0 < c := by rw [hcdef]; exact div_pos (lt_min hδ one_pos) four_pos
  have hcδ : 4 * c ≤ δ := by rw [hcdef]; linarith [min_le_left δ 1]
  have hc1 : c ≤ 1 := by rw [hcdef]; linarith [min_le_right δ 1]
  set h : ℝ := c / 8 with hhdef
  have hh : 0 < h := by positivity
  -- the points far from `Λ`
  set Ω : Set ℂ := {x | ∀ a ∈ Λ, h * massRadius μ x ≤ dist x a}
  have hfar : ∀ w, ∃ x ∈ Ω, dist x w ≤ c / 2 * massRadius μ w := by
    intro w
    obtain ⟨x, hxw, hxa⟩ := exists_far_point hμ hc hcδ hc1 hΛ w
    refine ⟨x, fun a ha ↦ ?_, hxw⟩
    have h1 := massRadius_le_add_dist μ x w
    have h2 := hxa a ha
    have hρw := hμ.massRadius_pos w
    have h3 : c * massRadius μ w ≤ massRadius μ w := mul_le_of_le_one_left hρw.le hc1
    have h4 : massRadius μ x ≤ 2 * massRadius μ w := by linarith
    calc h * massRadius μ x ≤ h * (2 * massRadius μ w) := mul_le_mul_of_nonneg_left h4 hh.le
      _ = c / 4 * massRadius μ w := by rw [hhdef]; ring
      _ ≤ dist x a := h2
  refine ⟨min δ (h / (1 + h)), lt_min hδ (by positivity), fun R ↦ ?_⟩
  set R₁ := max R 1
  have hR₁ : 1 ≤ R₁ := le_max_right _ _
  obtain ⟨Γ, hΓΩ, hΓsep, hΓmax'⟩ := SampIntAux.exists_maximal_rhoSeparated μ R₁ Ω
  have hΓmax : ∀ x ∈ Ω, x ∈ Γ ∨ ∃ γ ∈ Γ, dist x γ < R₁ * max (massRadius μ x) (massRadius μ γ) :=
    fun x hx ↦ (em (x ∈ Γ)).imp_right fun h ↦ hΓmax' x hx h
  obtain ⟨T₁, hT₁, hT₁le⟩ := dist_le_of_lt_mul_max Cd (R := R₁) (by linarith)
  refine ⟨Γ, ?_, ?_, hΓsep.mono (le_max_left _ _) subset_rfl, ?_⟩
  · rw [Set.disjoint_left]
    intro a haΛ haΓ
    have h1 := hΓΩ haΓ a haΛ
    rw [dist_self] at h1
    have h2 := mul_pos hh (hμ.massRadius_pos a)
    linarith
  · have hcross : ∀ a ∈ Λ, ∀ b ∈ Γ,
        h / (1 + h) * max (massRadius μ a) (massRadius μ b) ≤ dist a b := by
      intro a ha b hb
      have hb' : h * massRadius μ b ≤ dist a b := by
        rw [dist_comm]
        exact hΓΩ hb a ha
      have hmax : max (massRadius μ a) (massRadius μ b) ≤ massRadius μ b + dist a b :=
        max_le (massRadius_le_add_dist μ a b) (le_add_of_nonneg_right dist_nonneg)
      have h1 : h * max (massRadius μ a) (massRadius μ b) ≤ (1 + h) * dist a b := by
        nlinarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    have hmax0 : ∀ a b, 0 ≤ max (massRadius μ a) (massRadius μ b) := fun a b ↦
      (massRadius_nonneg μ a).trans (le_max_left _ _)
    have hδ'h : min δ (h / (1 + h)) ≤ h / (1 + h) := min_le_right _ _
    rintro a (ha | ha) b (hb | hb) hab
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hmax0 a b)).trans
        (hΛ a ha b hb hab)
    · exact (mul_le_mul_of_nonneg_right hδ'h (hmax0 a b)).trans (hcross a ha b hb)
    · rw [max_comm, dist_comm]
      exact (mul_le_mul_of_nonneg_right hδ'h (hmax0 b a)).trans (hcross b hb a ha)
    · have h1 : h / (1 + h) ≤ R₁ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact (mul_le_mul_of_nonneg_right (hδ'h.trans h1) (hmax0 a b)).trans
        (hΓsep a ha b hb hab)
  · refine lowerDensity_pos_of_covering hμ (hΓsep.countable hμ (by linarith))
      (T := c / 2 + 2 * T₁) (by positivity) fun w ↦ ?_
    obtain ⟨x, hxΩ, hxw⟩ := hfar w
    have hρw := hμ.massRadius_pos w
    have hρx : massRadius μ x ≤ 2 * massRadius μ w := by
      have h1 := massRadius_le_add_dist μ x w
      have h3 : c * massRadius μ w ≤ massRadius μ w := mul_le_of_le_one_left hρw.le hc1
      linarith
    rcases hΓmax x hxΩ with hxΓ | ⟨γ, hγ, hxγ⟩
    · refine ⟨x, hxΓ, ?_⟩
      rw [dist_comm]
      nlinarith
    · refine ⟨γ, hγ, ?_⟩
      have h1 := hT₁le μ hμ x γ hxγ
      have h2 := dist_triangle w x γ
      rw [dist_comm w x] at h2
      nlinarith

/-! ## The non-strict inequality -/

/-- `(1 + c) · (1/2π) = 1/2π + c/2π`. -/
private theorem ofReal_one_add_mul_criticalDensity {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal (1 + c) * criticalDensity =
      criticalDensity + ENNReal.ofReal (c / (2 * Real.pi)) := by
  unfold criticalDensity
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- **Theorem 44** (p. 908): if `Λ ∈ Int F²_φ` then `D⁺_{Δφ}(Λ) ≤ 1/2π` (general doubling
weights). -/
theorem theorem44 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hΛ : IsInterpolating φ μ 2 Λ) : upperDensity μ Λ ≤ criticalDensity := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  set ε : ℝ := Real.pi * η with hεdef
  have hε : 0 < ε := mul_pos Real.pi_pos (by exact_mod_cast hη)
  have h₂ : (0 : ℝ) < 1 + 2 * ε := by linarith
  have hφ₂ := hφ.const_mul h₂
  have hμ₂ : IsDoublingMeasure (ENNReal.ofReal (1 + 2 * ε) • μ) Cd :=
    hμ.smul (ENNReal.ofReal_pos.2 h₂).ne' ENNReal.ofReal_ne_top
  -- the net `S` for `(1 + 2ε)φ`
  obtain ⟨S, hS⟩ := exists_isNet hφ₂
  have hSd := (lemma37 hφ₂ hS).1
  obtain ⟨g, C, R, δ, -, hδ, hg, hgS⟩ := hS.exists_multiplier
  have hSsep : IsRhoSeparated (ENNReal.ofReal (1 + 2 * ε) • μ) S := hgS ▸ hg.isRhoSeparated hδ
  -- `S` is sampling for `(1 - ε')(1 + 2ε)φ = (1 + ε)φ`
  set ε' : ℝ := ε / (1 + 2 * ε) with hε'def
  have hε' : 0 < ε' := div_pos hε h₂
  have hε'1 : ε' < 1 := (div_lt_one h₂).2 (by linarith)
  have h1ε' : 0 < 1 - ε' := by linarith
  have hsamp := (lemma38 hφ₂ hS hε' one_le_two).2 hε'1
  have hsep' : IsRhoSeparated (ENNReal.ofReal (1 - ε') • ENNReal.ofReal (1 + 2 * ε) • μ) S :=
    (isRhoSeparated_smul_iff hμ₂ h1ε' S).2 hSsep
  have hkey : (1 - ε') * (1 + 2 * ε) = 1 + ε := by
    rw [hε'def]
    field_simp
    ring
  have hc : (1 : ℝ) < 1 + ε := by linarith
  obtain ⟨A, δ', -, hδ', -, hcount⟩ := lemma40_general hφ hc
    (fun z ↦ by rw [← mul_assoc, hkey])
    (by rw [smul_smul, ← ENNReal.ofReal_mul h1ε'.le, hkey]) hΛ hsamp hsep'
  have hle := (density_le_of_countRho_le hμ hδ' fun z t ht ↦ (hcount z t ht).1).2
  -- `D⁺_μ(S) = (1 + 2ε) / 2π`
  rw [upperDensity_smul hμ h₂ S] at hSd
  have hD : upperDensity μ S = ENNReal.ofReal (1 + 2 * ε) * criticalDensity := by
    rw [← hSd, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 h₂).ne'
      ENNReal.ofReal_ne_top, one_mul]
  rw [hD, ofReal_one_add_mul_criticalDensity (by positivity)] at hle
  refine hle.trans_eq ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 2
  rw [hεdef]
  field_simp

/-- **Theorem 44 for every `p`** (p. 908, "by Theorem 35 it is enough to consider `p = 2`"):
`Λ ∈ Int F^p_φ ⇒ D⁺_{Δφ}(Λ) ≤ 1/2π`, `1 ≤ p ≤ ∞` (general doubling weights). -/
theorem upperDensity_le_of_isInterpolating {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ}
    (hΛ : IsInterpolating φ μ p Λ) : upperDensity μ Λ ≤ criticalDensity := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  set ε : ℝ := 2 * Real.pi * η with hεdef
  have hε : 0 < ε := mul_pos (by positivity) (by exact_mod_cast hη)
  have h₁ : (0 : ℝ) < 1 + ε := by linarith
  have h44 := theorem44 (hφ.const_mul h₁) (theorem35 φ μ hφ ε hε p 2 hp one_le_two Λ hΛ)
  rw [upperDensity_smul hμ h₁, ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.2 h₁).ne'
    ENNReal.ofReal_ne_top, ofReal_one_add_mul_criticalDensity hε.le] at h44
  refine h44.trans_eq ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 2
  rw [hεdef]
  field_simp

/-! ## Lemmas 45 and 46 (corrected) -/

/-- `q` points on the segment from `z + r` to `z + 2r`, pairwise at distance `≥ r/(q+1)` (they
replace the paper's points `c_j` on a circle: only distinctness and separation matter). -/
private theorem exists_cluster (q : ℕ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset ℂ, S.card = q ∧ (∀ c ∈ S, r ≤ dist c z ∧ dist c z ≤ 2 * r) ∧
      ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → r / (q + 1) ≤ dist c c' := by
  set f : ℕ → ℂ := fun j ↦ z + ((r * (1 + j / (q + 1)) : ℝ) : ℂ) with hf
  have hd : ∀ i j : ℕ, dist (f i) (f j) = r / (q + 1) * |(i : ℝ) - j| := by
    intro i j
    rw [hf, dist_add_left, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, show r * (1 + i / (q + 1)) - r * (1 + j / (q + 1)) =
        r / (q + 1) * ((i : ℝ) - j) by ring, abs_mul, abs_of_pos (by positivity)]
  have hdz : ∀ j : ℕ, dist (f j) z = r * (1 + j / (q + 1)) := by
    intro j
    rw [hf, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hone : ∀ i j : ℕ, i ≠ j → (1 : ℝ) ≤ |(i : ℝ) - j| := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hinj : Set.InjOn f (Finset.range q) := by
    intro i _ j _ hij
    by_contra hne
    have h1 := hd i j
    rw [hij, dist_self] at h1
    have h2 := hone i j hne
    have h3 : 0 < r / (q + 1) := by positivity
    nlinarith
  refine ⟨(Finset.range q).image f, by rw [Finset.card_image_of_injOn hinj, Finset.card_range],
    ?_, ?_⟩
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hc
    rw [hdz]
    have hj' : (j : ℝ) < q + 1 := by
      have : j < q := Finset.mem_range.1 hj
      have : (j : ℝ) < q := by exact_mod_cast this
      linarith
    have h1 : (j : ℝ) / (q + 1) < 1 := (div_lt_one (by positivity)).2 hj'
    have h0 : 0 ≤ (j : ℝ) / (q + 1) := by positivity
    constructor <;> nlinarith
  · intro c hc c' hc' hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc'
    rw [hd]
    have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
    have h3 : 0 < r / (q + 1) := by positivity
    nlinarith [hone i j hij]

/-- `g · Π_{c ∈ S} (z_k - c)/(z - c)` as an entire function, for `g` vanishing on `S`. -/
private theorem exists_divided {g : ℂ → ℂ} (hg : Differentiable ℂ g) (S : Finset ℂ)
    (hS : ∀ c ∈ S, g c = 0) (zk : ℂ) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      ∀ z, G z * ∏ c ∈ S, (z - c) = g z * ∏ c ∈ S, (zk - c) := by
  obtain ⟨Q, hQ, hgQ⟩ := exists_eq_prod_mul_of_eq_zero hg S hS
  refine ⟨fun z ↦ (∏ c ∈ S, (zk - c)) * Q z, (differentiable_const _).mul hQ, fun z ↦ ?_⟩
  rw [hgQ z]
  ring

/-- Far from the cluster `S ⊆ D̄(z_k, 2sρ)`, i.e. for `|z - z_k| ≥ 4sρ`, the factor
`Π_{c ∈ S} (z_k - c)/(z - c)` is `≤ ((1 + 4s)/(1 + |z - z_k|/ρ))^{#S}`. -/
private theorem norm_mul_pow_le_of_far {G g : ℂ → ℂ} {S : Finset ℂ} {zk z : ℂ} {ρ s : ℝ}
    (hρ : 0 < ρ) (hs : 0 < s) (hS : ∀ c ∈ S, dist c zk ≤ 2 * s * ρ)
    (hz : 4 * s * ρ ≤ dist zk z)
    (hG : G z * ∏ c ∈ S, (z - c) = g z * ∏ c ∈ S, (zk - c)) :
    ‖G z‖ * (1 + dist zk z / ρ) ^ S.card ≤ ‖g z‖ * (1 + 4 * s) ^ S.card := by
  set t := dist zk z / ρ with htdef
  have htρ : t * ρ = dist zk z := by rw [htdef]; field_simp
  have ht : 4 * s ≤ t := by rw [htdef, le_div_iff₀ hρ]; linarith
  have hfar : ∀ c ∈ S, t * ρ - 2 * s * ρ ≤ ‖z - c‖ := by
    intro c hc
    rw [← dist_eq_norm]
    have := dist_triangle zk c z
    rw [dist_comm zk c, dist_comm c z] at this
    linarith [hS c hc]
  have hfac : ∀ c ∈ S, ‖zk - c‖ * (1 + t) ≤ (1 + 4 * s) * ‖z - c‖ := by
    intro c hc
    have h1 : ‖zk - c‖ ≤ 2 * s * ρ := by
      rw [← dist_eq_norm, dist_comm]
      exact hS c hc
    have h3 : 2 * s * ρ * (1 + t) ≤ (1 + 4 * s) * (t * ρ - 2 * s * ρ) := by
      have : 0 ≤ (t - 4 * s) * (1 + 2 * s) * ρ := by
        have := mul_nonneg (sub_nonneg.2 ht) (by linarith : (0 : ℝ) ≤ 1 + 2 * s)
        exact mul_nonneg this hρ.le
      nlinarith
    calc ‖zk - c‖ * (1 + t) ≤ 2 * s * ρ * (1 + t) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ (1 + 4 * s) * (t * ρ - 2 * s * ρ) := h3
      _ ≤ (1 + 4 * s) * ‖z - c‖ := mul_le_mul_of_nonneg_left (hfar c hc) (by linarith)
  have hpos : 0 < ∏ c ∈ S, ‖z - c‖ := Finset.prod_pos fun c hc ↦ by
    have := hfar c hc
    nlinarith
  have hprod : ∏ c ∈ S, (‖zk - c‖ * (1 + t)) ≤ ∏ c ∈ S, ((1 + 4 * s) * ‖z - c‖) :=
    Finset.prod_le_prod₀ (fun c _ ↦ mul_nonneg (norm_nonneg _) (by linarith)) hfac
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_const] at hprod
  have hn : ‖G z‖ * ∏ c ∈ S, ‖z - c‖ = ‖g z‖ * ∏ c ∈ S, ‖zk - c‖ := by
    have := congrArg norm hG
    simpa only [norm_mul, norm_prod] using this
  have h : ‖G z‖ * (1 + t) ^ S.card * ∏ c ∈ S, ‖z - c‖ ≤
      ‖g z‖ * (1 + 4 * s) ^ S.card * ∏ c ∈ S, ‖z - c‖ := by
    calc ‖G z‖ * (1 + t) ^ S.card * ∏ c ∈ S, ‖z - c‖
        = ‖g z‖ * ((∏ c ∈ S, ‖zk - c‖) * (1 + t) ^ S.card) := by rw [mul_right_comm, hn, mul_assoc]
      _ ≤ ‖g z‖ * ((1 + 4 * s) ^ S.card * ∏ c ∈ S, ‖z - c‖) :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = _ := by ring
  exact le_of_mul_le_mul_right h hpos

/-- The factors killing the points `σ` of `Γ` near `z_k`:
`|Π_σ (z - σ)/(z_k - σ)| ≤ (δ₀⁻¹ (1 + |z - z_k|/ρ))^{#T}` if `|σ - z_k| ≥ δ₀ ρ`, `δ₀ ≤ 1`. -/
private theorem norm_prod_div_le {T : Finset ℂ} {zk z : ℂ} {ρ δ₀ : ℝ} (hρ : 0 < ρ)
    (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1) (hT : ∀ σ ∈ T, δ₀ * ρ ≤ dist zk σ) :
    ‖∏ σ ∈ T, (z - σ) / (zk - σ)‖ ≤ (δ₀⁻¹ * (1 + dist zk z / ρ)) ^ T.card := by
  rw [norm_prod, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun σ hσ ↦ ?_
  have h1 := hT σ hσ
  rw [dist_eq_norm] at h1
  have hpos : 0 < ‖zk - σ‖ := lt_of_lt_of_le (by positivity) h1
  rw [norm_div, div_le_iff₀ hpos]
  have h2 : ‖z - σ‖ ≤ ‖z - zk‖ + ‖zk - σ‖ := norm_sub_le_norm_sub_add_norm_sub z zk σ
  set t := dist zk z / ρ with htdef
  have ht0 : 0 ≤ t := by positivity
  have htρ : ‖z - zk‖ = t * ρ := by rw [htdef, ← dist_eq_norm, dist_comm]; field_simp
  have hinv : 1 ≤ δ₀⁻¹ := one_le_inv₀ hδ₀ |>.2 hδ₀1
  have hA : ‖zk - σ‖ ≤ δ₀⁻¹ * ‖zk - σ‖ := le_mul_of_one_le_left hpos.le hinv
  have hB : ρ ≤ δ₀⁻¹ * ‖zk - σ‖ := by
    rw [← div_eq_inv_mul, le_div_iff₀ hδ₀]
    linarith
  have hC : t * ρ ≤ t * (δ₀⁻¹ * ‖zk - σ‖) := mul_le_mul_of_nonneg_left hB ht0
  nlinarith

/-- The `ℓ^p_φ` norm of the datum `δ_{a}` is `≤ e^{-φ(a)}`. -/
private theorem seqNorm_ite_le {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (Λ : Set ℂ) (a : ℂ) :
    seqNorm φ p Λ (fun z ↦ if z = a then 1 else 0) ≤ ENNReal.ofReal (Real.exp (-φ a)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  refine (NSI.seqNorm_le_of_eq_zero (S := {a}) hp fun b _ hb ↦ by
    simp only [mem_singleton_iff] at hb
    simp [hb]).trans (le_of_eq ?_)
  rw [seqNorm]
  split_ifs with hpt
  · rw [iSup_singleton]
    simp
  · have hq : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hpt).ne'
    rw [tsum_singleton (f := fun b ↦ ENNReal.ofReal
        (‖(if b = a then (1 : ℂ) else 0)‖ * Real.exp (-φ b)) ^ p.toReal),
      one_div, ENNReal.rpow_rpow_inv hq]
    simp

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
  set ρk := massRadius μ zk with hρkdef
  have hsρ : 0 < s * ρk := mul_pos hs hρk
  obtain ⟨S, hScard, hSd, hSsep⟩ := exists_cluster q zk hsρ
  have hzkS : zk ∉ S := fun h ↦ by
    have := (hSd zk h).1
    rw [dist_self] at this
    linarith
  have hD3 : ∀ x ∈ Λ ∪ Γ, x ≠ zk → ∀ c ∈ S, 2 * (s * ρk) ≤ dist x c := by
    intro x hx hne c hc
    have h1 := hD1 x hx hne
    have h2 := (hSd c hc).2
    have h3 := dist_triangle x c zk
    have h4 : δ₀ * ρk = 4 * (s * ρk) := by rw [hsdef]; ring
    linarith
  have hxS : ∀ x ∈ Λ ∪ Γ, x ≠ zk → x ∉ S := fun x hx hne hxS ↦ by
    have := hD3 x hx hne x hxS
    rw [dist_self] at this
    linarith
  have hρF : ∀ b ∈ insert zk S, massRadius μ b ≤ 2 * ρk := by
    intro b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · linarith
    · have h1 := massRadius_le_add_dist μ b zk
      have h2 := (hSd b hb).2
      nlinarith
  have hq1' : s / (q + 1) * ρk = s * ρk / (q + 1) := by ring
  have hdF : ∀ b ∈ insert zk S, ∀ a ∈ Λ ∪ ((insert zk S : Finset ℂ) : Set ℂ), a ≠ b →
      s / (q + 1) * ρk ≤ dist a b := by
    have hq1 : s / (q + 1) * ρk ≤ s * ρk := by
      have : s / (q + 1) ≤ s :=
        div_le_self hs.le (by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])
      exact mul_le_mul_of_nonneg_right this hρk.le
    intro b hb a ha hab
    have hδ4 : δ₀ * ρk = 4 * (s * ρk) := by rw [hsdef]; ring
    rcases Finset.mem_insert.1 hb with rfl | hbS
    · rcases ha with ha | ha
      · have := hD1 a (Or.inl ha) hab
        linarith
      · rcases Finset.mem_insert.1 (Finset.mem_coe.1 ha) with rfl | haS
        · exact absurd rfl hab
        · linarith [(hSd a haS).1]
    · rcases ha with ha | ha
      · by_cases hazk : a = zk
        · subst hazk
          rw [dist_comm]
          linarith [(hSd b hbS).1]
        · linarith [hD3 a (Or.inl ha) hazk b hbS]
      · rcases Finset.mem_insert.1 (Finset.mem_coe.1 ha) with rfl | haS
        · rw [dist_comm]
          linarith [(hSd b hbS).1]
        · rw [hq1']
          exact hSsep a haS b hbS hab
  refine ⟨S, hScard, hzkS, fun c hc ↦ ?_, hxS, fun b hb a ha hab ↦ ?_⟩
  · have := (hSd c hc).2
    linarith
  · calc ε₀ * massRadius μ b ≤ ε₀ * (2 * ρk) :=
        mul_le_mul_of_nonneg_left (hρF b hb) (by rw [hε₀def]; positivity)
      _ = s / (q + 1) * ρk := by rw [hε₀def]; field_simp
      _ ≤ dist a b := hdF b hb a ha hab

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
  set v : ℂ → ℂ := fun z ↦ if z = zk then 1 else 0 with hvdef
  obtain ⟨g, hgF, hgv, hgn⟩ := hIF v ((seqNorm_ite_le hp _ zk).trans_lt ENNReal.ofReal_lt_top)
  have hg : Differentiable ℂ g := hgF.1
  have hB : 0 ≤ Ci * Ms * Real.exp (-φ zk) := by positivity
  refine ⟨g, hg, ?_, fun a ha hne ↦ ?_, fun c hc hne ↦ ?_, fun z ↦ ?_⟩
  · rw [hgv zk (Or.inr (Finset.mem_coe.2 hzk))]
    simp [hvdef]
  · rw [hgv a (Or.inl ha)]
    simp [hvdef, hne]
  · rw [hgv c (Or.inr (Finset.mem_coe.2 hc))]
    simp [hvdef, hne]
  · have h1 := hCi' g hg z
    have h2 : ENNReal.ofReal Ci * fockNorm φ μ p g ≤
        ENNReal.ofReal (Ci * Ms * Real.exp (-φ zk)) := by
      calc ENNReal.ofReal Ci * fockNorm φ μ p g
          ≤ ENNReal.ofReal Ci * ((Ms : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-φ zk))) := by
            gcongr
            exact hgn.trans (by gcongr; exact seqNorm_ite_le hp _ zk)
        _ = ENNReal.ofReal (Ci * Ms * Real.exp (-φ zk)) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hCi.le,
              ENNReal.ofReal_coe_nnreal, mul_assoc]
    exact (ENNReal.ofReal_le_ofReal_iff hB).1 (h1.trans h2)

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
  set ρk := massRadius μ zk with hρkdef
  have hfar : ∀ z, 4 * s * ρk ≤ dist zk z →
      ‖G z‖ * (1 + qdist μ zk z) ^ q ≤ ‖g z‖ * (1 + 4 * s) ^ q := by
    intro z hz
    have := norm_mul_pow_le_of_far hρk hs hS2 hz (hGeq z)
    rwa [hScard] at this
  have ht0 : 0 ≤ qdist μ zk z := div_nonneg dist_nonneg hρk.le
  have he := Real.exp_pos (-φ z)
  rcases le_or_gt (4 * s * ρk) (dist zk z) with hz | hz
  · have h1 := hfar z hz
    calc ‖G z‖ * Real.exp (-φ z) * (1 + qdist μ zk z) ^ q
        = ‖G z‖ * (1 + qdist μ zk z) ^ q * Real.exp (-φ z) := by ring
      _ ≤ ‖g z‖ * (1 + 4 * s) ^ q * Real.exp (-φ z) := mul_le_mul_of_nonneg_right h1 he.le
      _ = ‖g z‖ * Real.exp (-φ z) * (1 + 4 * s) ^ q := by ring
      _ ≤ B * (1 + 4 * s) ^ q := mul_le_mul_of_nonneg_right (hgbound z) (by positivity)
      _ ≤ C₁ * B * (1 + 4 * s) ^ q := by
          have : B ≤ C₁ * B := le_mul_of_one_le_left hB hC₁
          exact mul_le_mul_of_nonneg_right this (by positivity)
  · -- near `z_k`: weighted maximum principle on the circle `|w - z_k| = δ₀ ρ(z_k)`
    have hsph : ∀ w ∈ sphere zk (δ₀ * ρk), ‖G w‖ * Real.exp (-φ w) ≤ B := by
      intro w hw
      rw [mem_sphere] at hw
      have hw' : 4 * s * ρk ≤ dist zk w := by rw [dist_comm, hw, hsdef]; linarith
      have h1 := hfar w hw'
      have hqw : qdist μ zk w = 4 * s := by
        rw [qdist, dist_comm, hw, hsdef, ← hρkdef]
        field_simp
      rw [hqw] at h1
      have hGg : ‖G w‖ ≤ ‖g w‖ := le_of_mul_le_mul_right h1 (by positivity)
      exact (mul_le_mul_of_nonneg_right hGg (Real.exp_pos _).le).trans (hgbound w)
    have hzb : z ∈ closedBall zk (δ₀ * ρk) := by
      rw [mem_closedBall, dist_comm]
      have : δ₀ * ρk = 4 * s * ρk := by rw [hsdef]; ring
      linarith
    have h1 := hmp G hG δ₀ B hδ₀ hδ₀1 hsph z hzb
    have hq : qdist μ zk z ≤ 4 * s := by
      rw [qdist, div_le_iff₀ hρk]
      linarith
    calc ‖G z‖ * Real.exp (-φ z) * (1 + qdist μ zk z) ^ q
        ≤ (C₁ * B) * (1 + 4 * s) ^ q := by
          apply mul_le_mul _ _ (by positivity) (by positivity)
          · exact h1.trans (mul_le_mul_of_nonneg_right hCm hB)
          · exact pow_le_pow_left₀ (by linarith) (by linarith) q
      _ = C₁ * B * (1 + 4 * s) ^ q := rfl

/-- The polynomial factor `P = Π_{σ ∈ Γ ∩ D̄^R(z_k) ∖ {z_k}} (z - σ)/(z_k - σ)` killing the
points of `Γ` near `z_k`. -/
private lemma lemma45_P {μ : Measure ℂ} {Γ : Set ℂ} {zk : ℂ} {δ₀ R : ℝ} {N : ℕ}
    (hρk : 0 < massRadius μ zk) (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1)
    (hcard : (Γ ∩ rhoClosedBall μ zk R).encard ≤ N)
    (hD1 : ∀ x ∈ Γ, x ≠ zk → δ₀ * massRadius μ zk ≤ dist x zk) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P zk = 1 ∧
      (∀ a ∈ Γ ∩ rhoClosedBall μ zk R, a ≠ zk → P a = 0) ∧
      ∀ z, ‖P z‖ ≤ δ₀⁻¹ ^ N * (1 + qdist μ zk z) ^ N := by
  set ρk := massRadius μ zk
  set Sk : Set ℂ := (Γ ∩ rhoClosedBall μ zk R) \ {zk}
  have hSk : Sk.encard ≤ N := (encard_mono sdiff_subset).trans hcard
  have hSkfin : Sk.Finite := Set.finite_of_encard_le_coe hSk
  set T := hSkfin.toFinset with hTdef
  have hTcard : T.card ≤ N := by
    rw [hSkfin.encard_eq_coe_toFinset_card] at hSk
    exact_mod_cast hSk
  have hTd : ∀ σ ∈ T, δ₀ * ρk ≤ dist zk σ := fun σ hσ ↦ by
    rw [hTdef, Set.Finite.mem_toFinset] at hσ
    rw [dist_comm]
    exact hD1 σ hσ.1.1 hσ.2
  have hTne : ∀ σ ∈ T, zk - σ ≠ 0 := fun σ hσ ↦ by
    have := hTd σ hσ
    rw [dist_eq_norm] at this
    exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) this)
  refine ⟨fun z ↦ ∏ σ ∈ T, (z - σ) / (zk - σ),
    Differentiable.fun_finsetProd fun σ _ ↦ (differentiable_id.sub_const σ).div_const _,
    Finset.prod_eq_one fun σ hσ ↦ div_self (hTne σ hσ), fun a ha hne ↦ ?_, fun z ↦ ?_⟩
  · have haT : a ∈ T := by
      rw [hTdef, Set.Finite.mem_toFinset]
      exact ⟨ha, hne⟩
    exact Finset.prod_eq_zero haT (by rw [sub_self, zero_div])
  · calc ‖∏ σ ∈ T, (z - σ) / (zk - σ)‖ ≤ (δ₀⁻¹ * (1 + dist zk z / ρk)) ^ T.card :=
        norm_prod_div_le hρk hδ₀ hδ₀1 hTd
      _ ≤ (δ₀⁻¹ * (1 + qdist μ zk z)) ^ N := by
          refine pow_le_pow_right₀ ?_ hTcard
          have : 1 ≤ δ₀⁻¹ := (one_le_inv₀ hδ₀).2 hδ₀1
          have : 0 ≤ dist zk z / ρk := div_nonneg dist_nonneg hρk.le
          nlinarith
      _ = δ₀⁻¹ ^ N * (1 + qdist μ zk z) ^ N := mul_pow _ _ _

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
  have hkey : ∀ z, ‖G z * P z‖ * Real.exp (-φ z) * (1 + qdist μ zk z) ^ m ≤
      C * Real.exp (-φ zk) := by
    intro z
    have ht0 : 0 ≤ qdist μ zk z := div_nonneg dist_nonneg hρk.le
    have h1 := hGb z
    have h2 := hPb z
    calc ‖G z * P z‖ * Real.exp (-φ z) * (1 + qdist μ zk z) ^ m
        = ‖G z‖ * Real.exp (-φ z) * (1 + qdist μ zk z) ^ m * ‖P z‖ := by
          rw [norm_mul]
          ring
      _ ≤ ‖G z‖ * Real.exp (-φ z) * (1 + qdist μ zk z) ^ m *
            (D * (1 + qdist μ zk z) ^ N) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = D * (‖G z‖ * Real.exp (-φ z) * (1 + qdist μ zk z) ^ q) := by
          rw [hq, pow_add]
          ring
      _ ≤ D * Cg := mul_le_mul_of_nonneg_left h1 hD
      _ ≤ C * Real.exp (-φ zk) := hDC
  have hpt : ∀ z, ‖G z * P z‖ * Real.exp (-φ z) ≤ C * Real.exp (-φ zk) := by
    intro z
    have ht0 : 0 ≤ qdist μ zk z := div_nonneg dist_nonneg hρk.le
    have h1 : 1 ≤ (1 + qdist μ zk z) ^ m := one_le_pow₀ (by linarith)
    have h2 : 0 ≤ ‖G z * P z‖ * Real.exp (-φ z) := by positivity
    exact (le_mul_of_one_le_right h2 h1).trans (hkey z)
  refine ⟨hG.mul hP, ?_, fun z ↦ ?_⟩
  · rw [fockNorm_top]
    exact iSup_le fun z ↦ ENNReal.ofReal_le_ofReal (hpt z)
  · have ht0 : 0 ≤ qdist μ zk z := div_nonneg dist_nonneg hρk.le
    have h1 := hkey z
    have hpos : 0 < Real.exp (-φ z) * (1 + qdist μ zk z) ^ m := by positivity
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast, sub_eq_add_neg, Real.exp_add,
      show C * (Real.exp (φ z) * Real.exp (-φ zk)) * ((1 + qdist μ zk z) ^ m)⁻¹ =
        C * Real.exp (-φ zk) / (Real.exp (-φ z) * (1 + qdist μ zk z) ^ m) by
          rw [Real.exp_neg (φ z)]
          field_simp,
      le_div_iff₀ hpos]
    linarith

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
  set μ := densityMeasure w
  have hμ : IsDoublingMeasure μ Cd := hφ.doublingWeight.isDoublingMeasure hφ.doublingWith
  set δ₀ := min δ 1
  have hδ₀ : 0 < δ₀ := lt_min hδ one_pos
  have hδ₀1 : δ₀ ≤ 1 := min_le_right _ _
  have hδ₀δ : δ₀ ≤ δ := min_le_left _ _
  set s := δ₀ / 4 with hsdef
  have hs : 0 < s := by positivity
  set q := m + N with hqdef
  set ε₀ : ℝ := s / (2 * (q + 1)) with hε₀def
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨M₀, hM₀⟩ := IsInterpolating.exists_isInterpolatingWith hφ.doublingWeight hp hΛ
  obtain ⟨C₃₃, hC₃₃⟩ := lemma33_uniform hφ hp hΛ (q + 1) hε₀
  set Ms : ℝ≥0 := C₃₃ * (1 + M₀)
  obtain ⟨Ci, hCi, hCi'⟩ := norm_le_fockNorm Cd
  obtain ⟨Cm, hCm, hCm'⟩ := norm_mul_exp_le_of_sphere Cd
  set C₁ := max Cm 1
  have hC₁ : 1 ≤ C₁ := le_max_right _ _
  set C : ℝ := C₁ * Ci * ((Ms : ℝ) + 1) * (1 + 4 * s) ^ q * δ₀⁻¹ ^ N with hCdef
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun Γ R hsep zk hzk hcard ↦ ?_⟩
  set ρk := massRadius μ zk
  have hρk : 0 < ρk := hμ.massRadius_pos zk
  -- (D1) the other points of `Λ ∪ Γ` are at distance `≥ δ₀ ρ(z_k) = 4 s ρ(z_k)`
  have hD1 : ∀ x ∈ Λ ∪ Γ, x ≠ zk → δ₀ * ρk ≤ dist x zk := fun x hx hne ↦
    (mul_le_mul hδ₀δ (le_max_right _ _) hρk.le hδ.le).trans (hsep x hx zk hzk hne)
  obtain ⟨S, hScard, hzkS, hS2, hxS, hsepF⟩ := lemma45_cluster hs hρk hδ₀1 hsdef hε₀def hD1
  have hIF := hC₃₃ M₀ hM₀ (insert zk S) ((Finset.card_insert_le _ _).trans (by rw [hScard]))
    hsepF
  obtain ⟨g, hg, hgzk, hgΛ, hgF, hgbound⟩ := lemma45_g hp (Finset.mem_insert_self zk S) hCi
    (fun g hg z ↦ hCi' φ μ hφ.doublingWeight hφ.doublingWith p hp g hg z) hIF
  have hgS : ∀ c ∈ S, g c = 0 := fun c hc ↦
    hgF c (Finset.mem_insert_of_mem hc) fun h ↦ hzkS (h ▸ hc)
  -- `G = g_k Π (z_k - c_j)/(z - c_j)`
  obtain ⟨G, hG, hGeq⟩ := exists_divided hg S hgS zk
  have hprod_ne : ∀ x, x ∉ S → ∏ c ∈ S, (x - c) ≠ 0 := fun x hx ↦
    Finset.prod_ne_zero_iff.2 fun c hc ↦ sub_ne_zero.2 fun h ↦ hx (h ▸ hc)
  have hGzk : G zk = 1 := by
    have := hGeq zk
    rw [hgzk, one_mul] at this
    exact (mul_eq_right₀ (hprod_ne zk hzkS)).1 this
  have hGΛ : ∀ a ∈ Λ, a ≠ zk → G a = 0 := fun a ha hne ↦ by
    have := hGeq a
    rw [hgΛ a ha hne, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_right (hprod_ne a (hxS a (Or.inl ha) hne))
  have hB : 0 ≤ Ci * Ms * Real.exp (-φ zk) := by positivity
  have hGbound := lemma45_G_bound hρk hδ₀ hδ₀1 hsdef hs hB hC₁ (le_max_left _ _)
    (fun G hG r B hr hr1 h z hz ↦ hCm' φ μ hφ.doublingWeight hφ.doublingWith G hG zk r B hr hr1
      h z hz) hG hScard hS2 hGeq hgbound
  -- killing the points of `Γ ∩ D̄^R(z_k)`
  obtain ⟨P, hPd, hPzk, hPzero, hPbound⟩ :=
    lemma45_P hρk hδ₀ hδ₀1 hcard fun x hx hne ↦ hD1 x (Or.inr hx) hne
  have hDC : δ₀⁻¹ ^ N * (C₁ * (Ci * Ms * Real.exp (-φ zk)) * (1 + 4 * s) ^ q) ≤
      C * Real.exp (-φ zk) := by
    rw [hCdef]
    have : (Ms : ℝ) ≤ Ms + 1 := by linarith
    have hpos : 0 ≤ δ₀⁻¹ ^ N * C₁ * Ci * (1 + 4 * s) ^ q * Real.exp (-φ zk) := by positivity
    nlinarith
  obtain ⟨hf, hfn, hfpt⟩ := lemma45_combine hqdef hρk (by positivity) hG hPd hGbound hPbound hDC
  refine ⟨_, ⟨hf, hfn.trans_lt ENNReal.ofReal_lt_top⟩, ?_, fun a ha hne ↦ ?_,
    fun a ha hne ↦ ?_, hfn, hfpt⟩
  · simp only [hGzk, hPzk, mul_one]
  · simp only [hGΛ a ha hne, zero_mul]
  · simp only [hPzero a ha hne, mul_zero]

/-- A nonnegative family whose `ofReal`-sum is `≤ ofReal c` is summable with sum `≤ c`. -/
private theorem summable_of_tsum_ofReal_le {ι : Type*} {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) {c : ℝ}
    (hc : 0 ≤ c) (h : ∑' i, ENNReal.ofReal (g i) ≤ ENNReal.ofReal c) :
    Summable g ∧ ∑' i, g i ≤ c := by
  have hne : ∑' i, ENNReal.ofReal (g i) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hs : Summable g :=
    (ENNReal.summable_toReal hne).congr fun i ↦ ENNReal.toReal_ofReal (hg i)
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hc, ENNReal.ofReal_tsum_of_nonneg hg hs]
  exact h

/-- The kernel weights `((1 + |a - z|/ρ(a))^m)⁻¹` are comparable at nearby points. -/
private lemma iTF_hcomp {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) (m : ℕ)
    (a z₀ w : ℂ) (hw : w ∈ ball z₀ (massRadius μ z₀ / 2)) :
    ((1 + qdist μ a w) ^ m)⁻¹ ≤ 2 ^ m * ((1 + qdist μ a z₀) ^ m)⁻¹ := by
  have hq0 : ∀ a z, 0 ≤ qdist μ a z := fun a z ↦ div_nonneg dist_nonneg (massRadius_nonneg μ a)
  have hρa := hμ.massRadius_pos a
  rw [mem_ball] at hw
  have h2 := dist_triangle a w z₀
  have h3 := massRadius_le_add_dist μ z₀ a
  rw [dist_comm z₀ a] at h3
  have h4 : qdist μ a z₀ ≤ 2 * qdist μ a w + 1 := by
    simp only [qdist]
    rw [div_le_iff₀ hρa, add_mul, mul_assoc, div_mul_cancel₀ _ hρa.ne', one_mul]
    linarith
  have h1 : 1 + qdist μ a z₀ ≤ 2 * (1 + qdist μ a w) := by linarith
  have h5 : (1 + qdist μ a z₀) ^ m ≤ 2 ^ m * (1 + qdist μ a w) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith [hq0 a z₀]) h1 m
  have hpos : 0 < (1 + qdist μ a z₀) ^ m := by
    have := hq0 a z₀
    positivity
  have hpos' : 0 < (1 + qdist μ a w) ^ m := by
    have := hq0 a w
    positivity
  calc ((1 + qdist μ a w) ^ m)⁻¹ = 2 ^ m * (2 ^ m * (1 + qdist μ a w) ^ m)⁻¹ := by
        field_simp
    _ ≤ 2 ^ m * ((1 + qdist μ a z₀) ^ m)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hpos h5) (by positivity)

/-- The terms of the pseudo-extension `E(v) = Σ_k v(k) f_k` are dominated, and the sum is
summable and bounded by `C C₆ B e^{φ(z)}`. -/
private lemma iTF_Esum {φ : ℂ → ℝ} {Z : Set ℂ} {ω : ℂ → ℂ → ℝ} {C C₆ : ℝ} (hC : 0 < C)
    (hωs : ∀ z, Summable (fun a : Z ↦ ω a z) ∧ ∑' a : Z, ω a z ≤ C₆) {f : ℂ → ℂ → ℂ}
    (hfb : ∀ k ∈ Z, ∀ z, ‖f k z‖ ≤ C * Real.exp (φ z - φ k) * ω k z) (v : ℂ → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ k ∈ Z, ‖v k‖ * Real.exp (-φ k) ≤ B) :
    (∀ (k : Z) (z : ℂ), ‖v k * f k z‖ ≤ C * B * Real.exp (φ z) * ω k z) ∧ ∀ z,
      Summable (fun k : Z ↦ ‖v k * f k z‖) ∧
        ‖∑' k : Z, v k * f k z‖ ≤ C * C₆ * B * Real.exp (φ z) := by
  have hterm : ∀ (k : Z) (z : ℂ), ‖v k * f k z‖ ≤ C * B * Real.exp (φ z) * ω k z := by
    intro k z
    have hvk : ‖v k‖ ≤ B * Real.exp (φ k) := by
      calc ‖v k‖ = ‖v k‖ * Real.exp (-φ k) * Real.exp (φ k) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ B * Real.exp (φ k) := mul_le_mul_of_nonneg_right (hv k k.property) (Real.exp_pos _).le
    rw [norm_mul]
    calc ‖v k‖ * ‖f k z‖ ≤ (B * Real.exp (φ k)) * (C * Real.exp (φ z - φ k) * ω k z) :=
          mul_le_mul hvk (hfb k k.property z) (norm_nonneg _) ((norm_nonneg _).trans hvk)
      _ = C * B * Real.exp (φ z) * ω k z := by
          rw [Real.exp_sub]
          field_simp
  refine ⟨hterm, fun z ↦ ?_⟩
  have hs : Summable (fun k : Z ↦ C * B * Real.exp (φ z) * ω k z) := (hωs z).1.mul_left _
  have hs' : Summable (fun k : Z ↦ ‖v k * f k z‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hterm k z) hs
  refine ⟨hs', ?_⟩
  calc ‖∑' k : Z, v k * f k z‖ ≤ ∑' k : Z, ‖v k * f k z‖ := norm_tsum_le_tsum_norm hs'
    _ ≤ ∑' k : Z, C * B * Real.exp (φ z) * ω k z :=
        Summable.tsum_le_tsum (fun k ↦ hterm k z) hs' hs
    _ = C * B * Real.exp (φ z) * ∑' k : Z, ω k z := tsum_mul_left
    _ ≤ C * B * Real.exp (φ z) * C₆ := mul_le_mul_of_nonneg_left (hωs z).2 (by positivity)
    _ = C * C₆ * B * Real.exp (φ z) := by ring

/-- `E v` is entire: locally uniform domination on `D(z₀, ρ(z₀)/2)`. -/
private lemma iTF_Ediff {φ : ℂ → ℝ} {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    (hφc : Continuous φ) {Z : Set ℂ} {m : ℕ} {ω : ℂ → ℂ → ℝ} {C : ℝ} (hC : 0 < C)
    (hωs : ∀ z, Summable (fun a : Z ↦ ω a z)) (hω0 : ∀ a z, 0 ≤ ω a z)
    (hcomp : ∀ a z₀ w, w ∈ ball z₀ (massRadius μ z₀ / 2) → ω a w ≤ 2 ^ m * ω a z₀)
    {f : ℂ → ℂ → ℂ} (hfd : ∀ k ∈ Z, Differentiable ℂ (f k)) {v : ℂ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hterm : ∀ (k : Z) (z : ℂ), ‖v k * f k z‖ ≤ C * B * Real.exp (φ z) * ω k z) :
    Differentiable ℂ (fun z ↦ ∑' k : Z, v k * f k z) := by
  intro z₀
  have hρ₀ := hμ.massRadius_pos z₀
  obtain ⟨MU, hMU⟩ := (isCompact_closedBall z₀ (massRadius μ z₀ / 2)).exists_bound_of_continuousOn
    (Real.continuous_exp.comp hφc).continuousOn
  have hMU' : ∀ w ∈ ball z₀ (massRadius μ z₀ / 2), Real.exp (φ w) ≤ MU := fun w hw ↦ by
    have := hMU w (ball_subset_closedBall hw)
    rwa [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
  have hMU0 : 0 ≤ MU := (Real.exp_pos _).le.trans (hMU' z₀ (mem_ball_self (by positivity)))
  have hU : DifferentiableOn ℂ (fun z ↦ ∑' k : Z, v k * f k z) (ball z₀ (massRadius μ z₀ / 2)) := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun k : Z ↦ C * B * MU * 2 ^ m * ω k z₀) ((hωs z₀).mul_left _)
      (fun k ↦ ((differentiable_const _).mul (hfd k k.property)).differentiableOn) isOpen_ball
      fun k w hw ↦ ?_
    calc ‖v k * f k w‖ ≤ C * B * Real.exp (φ w) * ω k w := hterm k w
      _ ≤ C * B * MU * (2 ^ m * ω k z₀) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hMU' w hw) (by positivity)) (hcomp k z₀ w hw)
            (hω0 _ _) (by positivity)
      _ = C * B * MU * 2 ^ m * ω k z₀ := by ring
  exact hU.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))

/-- The error `v - E(v)` on `Z` is at most `B/2` (weighted). -/
private lemma iTF_Eerr {φ : ℂ → ℝ} {Z : Set ℂ} {f : ℂ → ℂ → ℂ} (hf1 : ∀ k ∈ Z, f k k = 1)
    (herr : ∀ j ∈ Z, ∑' k : Z, ENNReal.ofReal
        (if (k : ℂ) = j then 0 else ‖f k j‖ * Real.exp (φ k - φ j)) ≤ ENNReal.ofReal (1 / 2))
    (v : ℂ → ℂ) {B : ℝ} (hB : 0 ≤ B) (hv : ∀ k ∈ Z, ‖v k‖ * Real.exp (-φ k) ≤ B) {j : ℂ}
    (hj : j ∈ Z) (hs : Summable (fun k : Z ↦ ‖v k * f k j‖)) :
    ‖v j - ∑' k : Z, v k * f k j‖ * Real.exp (-φ j) ≤ B / 2 := by
  classical
  set T : Z → ℂ := fun k ↦ v k * f k j with hTdef
  have hTs : Summable T := Summable.of_norm hs
  have hsplit := hTs.tsum_eq_add_tsum_ite ⟨j, hj⟩
  have hTj : T ⟨j, hj⟩ = v j := by simp [hTdef, hf1 j hj]
  have h1 : v j - ∑' k : Z, v k * f k j = -∑' k : Z, (if k = ⟨j, hj⟩ then 0 else T k) := by
    rw [show ∑' k : Z, v k * f k j = ∑' k, T k from rfl, hsplit, hTj]
    ring
  set e : Z → ℝ := fun k ↦ if (k : ℂ) = j then 0 else ‖f k j‖ * Real.exp (φ k - φ j)
    with hedef
  have he0 : ∀ k, 0 ≤ e k := fun k ↦ by
    simp only [hedef]
    split_ifs <;> positivity
  obtain ⟨hes, hesum⟩ := summable_of_tsum_ofReal_le he0 (by norm_num) (herr j hj)
  have hbound : ∀ k : Z, ‖(if k = ⟨j, hj⟩ then 0 else T k)‖ ≤ B * Real.exp (φ j) * e k := by
    intro k
    by_cases hk : (k : ℂ) = j
    · have : k = ⟨j, hj⟩ := Subtype.ext hk
      simp [this, hedef]
    · have hk' : k ≠ ⟨j, hj⟩ := fun h ↦ hk (by rw [h])
      simp only [hk', ite_false, hedef, hk, hTdef, norm_mul]
      have hvk : ‖v k‖ ≤ B * Real.exp (φ k) := by
        calc ‖v k‖ = ‖v k‖ * Real.exp (-φ k) * Real.exp (φ k) := by
              rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          _ ≤ B * Real.exp (φ k) := mul_le_mul_of_nonneg_right (hv k k.property) (Real.exp_pos _).le
      calc ‖v k‖ * ‖f k j‖ ≤ B * Real.exp (φ k) * ‖f k j‖ :=
            mul_le_mul_of_nonneg_right hvk (norm_nonneg _)
        _ = B * Real.exp (φ j) * (‖f k j‖ * Real.exp (φ k - φ j)) := by
            rw [Real.exp_sub]
            field_simp
  have hs2 : Summable (fun k : Z ↦ B * Real.exp (φ j) * e k) := hes.mul_left _
  have hs1 : Summable (fun k : Z ↦ ‖(if k = ⟨j, hj⟩ then 0 else T k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hs2
  have hn : ‖∑' k : Z, (if k = ⟨j, hj⟩ then 0 else T k)‖ ≤ B * Real.exp (φ j) * ∑' k, e k := by
    calc ‖∑' k : Z, (if k = ⟨j, hj⟩ then 0 else T k)‖
        ≤ ∑' k : Z, ‖(if k = ⟨j, hj⟩ then 0 else T k)‖ := norm_tsum_le_tsum_norm hs1
      _ ≤ ∑' k : Z, B * Real.exp (φ j) * e k := Summable.tsum_le_tsum hbound hs1 hs2
      _ = B * Real.exp (φ j) * ∑' k, e k := tsum_mul_left
  rw [h1, norm_neg]
  calc ‖∑' k : Z, (if k = ⟨j, hj⟩ then 0 else T k)‖ * Real.exp (-φ j)
      ≤ B * Real.exp (φ j) * (∑' k, e k) * Real.exp (-φ j) :=
        mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
    _ = B * ∑' k, e k := by
        rw [mul_right_comm, mul_assoc B, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ B * (1 / 2) := mul_le_mul_of_nonneg_left hesum hB
    _ = B / 2 := by ring

/-- A series of entire functions dominated by `K e^{φ} 2⁻ⁿ` is entire. -/
private lemma iTF_diff_tsum {φ : ℂ → ℝ} (hφc : Continuous φ) {e : ℕ → ℂ → ℂ} {K : ℝ}
    (hK : 0 ≤ K) (hd : ∀ n, Differentiable ℂ (e n))
    (hb : ∀ n z, ‖e n z‖ ≤ K * Real.exp (φ z) * (1 / 2) ^ n) :
    Differentiable ℂ (fun z ↦ ∑' n, e n z) := by
  intro z₀
  obtain ⟨MU, hMU⟩ := (isCompact_closedBall z₀ 1).exists_bound_of_continuousOn
    (Real.continuous_exp.comp hφc).continuousOn
  have hMU' : ∀ w ∈ ball z₀ 1, Real.exp (φ w) ≤ MU := fun w hw ↦ by
    have := hMU w (ball_subset_closedBall hw)
    rwa [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
  have hU : DifferentiableOn ℂ (fun z ↦ ∑' n, e n z) (ball z₀ 1) := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun n ↦ K * MU * (1 / 2) ^ n) (summable_geometric_two.mul_left _)
      (fun n ↦ (hd n).differentiableOn) isOpen_ball fun n w hw ↦ ?_
    calc ‖e n w‖ ≤ K * Real.exp (φ w) * (1 / 2) ^ n := hb n w
      _ ≤ K * MU * (1 / 2) ^ n := by
          gcongr
          exact hMU' w hw
  exact hU.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))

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
  set B := (seqNorm φ ∞ Z v).toReal
  have hvB : ∀ k ∈ Z, ‖v k‖ * Real.exp (-φ k) ≤ B := fun k hk ↦ by
    have : ENNReal.ofReal (‖v k‖ * Real.exp (-φ k)) ≤ seqNorm φ ∞ Z v := by
      simp only [seqNorm, ↓reduceIte]
      exact le_iSup₂ (f := fun a (_ : a ∈ Z) ↦ ENNReal.ofReal (‖v a‖ * Real.exp (-φ a))) k hk
    exact (ENNReal.ofReal_le_iff_le_toReal hv.ne).1 this
  set u : ℕ → ℂ → ℂ := fun n ↦ Nat.rec (motive := fun _ ↦ ℂ → ℂ) v
    (fun _ w ↦ fun z ↦ w z - E w z) n
  have hu0 : u 0 = v := rfl
  have husucc : ∀ n, u (n + 1) = fun z ↦ u n z - E (u n) z := fun n ↦ rfl
  have hub : ∀ n, ∀ k ∈ Z, ‖u n k‖ * Real.exp (-φ k) ≤ B * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simpa [hu0] using hvB
    | succ n ih =>
      intro k hk
      rw [husucc]
      calc ‖u n k - E (u n) k‖ * Real.exp (-φ k) ≤ B * (1 / 2) ^ n / 2 :=
            hEe (u n) (B * (1 / 2) ^ n) (by positivity) ih k hk
        _ = B * (1 / 2) ^ (n + 1) := by ring
  have hEn : ∀ n z, ‖E (u n) z‖ ≤ K * B * Real.exp (φ z) * (1 / 2) ^ n := fun n z ↦ by
    have := hEb (u n) (B * (1 / 2) ^ n) (by positivity) (hub n) z
    calc ‖E (u n) z‖ ≤ K * (B * (1 / 2) ^ n) * Real.exp (φ z) := this
      _ = K * B * Real.exp (φ z) * (1 / 2) ^ n := by ring
  have hFs : ∀ z, Summable (fun n ↦ ‖E (u n) z‖) := fun z ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hEn · z)
      (summable_geometric_two.mul_left (K * B * Real.exp (φ z)))
  refine ⟨fun z ↦ ∑' n, E (u n) z, iTF_diff_tsum hφc (by positivity)
    (fun n ↦ hEd (u n) _ (by positivity) (hub n)) hEn, fun z ↦ ?_, fun j hj ↦ ?_⟩
  · have h1 : ‖∑' n, E (u n) z‖ ≤ K * B * Real.exp (φ z) * 2 := by
      calc ‖∑' n, E (u n) z‖ ≤ ∑' n, ‖E (u n) z‖ := norm_tsum_le_tsum_norm (hFs z)
        _ ≤ ∑' n, K * B * Real.exp (φ z) * (1 / 2) ^ n :=
            Summable.tsum_le_tsum (hEn · z) (hFs z)
              (summable_geometric_two.mul_left (K * B * Real.exp (φ z)))
        _ = K * B * Real.exp (φ z) * 2 := by rw [tsum_mul_left, tsum_geometric_two]
    calc ‖∑' n, E (u n) z‖ * Real.exp (-φ z) ≤ K * B * Real.exp (φ z) * 2 * Real.exp (-φ z) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 2 * K * B := by
          rw [show K * B * Real.exp (φ z) * 2 * Real.exp (-φ z) =
            2 * K * B * (Real.exp (φ z) * Real.exp (-φ z)) by ring, ← Real.exp_add,
            add_neg_cancel, Real.exp_zero, mul_one]
  · have htel : ∀ n, E (u n) j = u n j - u (n + 1) j := fun n ↦ by
      rw [husucc]
      ring
    have h1 : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, E (u i) j) atTop
        (𝓝 (∑' n, E (u n) j)) := (Summable.of_norm (hFs j)).hasSum.tendsto_sum_nat
    have hu : Tendsto (fun n ↦ u n j) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n ↦ B * Real.exp (φ j) * (1 / 2) ^ n) (fun n ↦ ?_) ?_
      · have := hub n j hj
        calc ‖u n j‖ = ‖u n j‖ * Real.exp (-φ j) * Real.exp (φ j) := by
              rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          _ ≤ B * (1 / 2) ^ n * Real.exp (φ j) :=
              mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
          _ = B * Real.exp (φ j) * (1 / 2) ^ n := by ring
      · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).const_mul (B * Real.exp (φ j))
        simpa using this
    have h2 : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, E (u i) j) atTop (𝓝 (v j)) := by
      simp_rw [htel, Finset.sum_range_sub' (fun i ↦ u i j)]
      simpa [hu0] using tendsto_const_nhds.sub hu
    exact tendsto_nhds_unique h1 h2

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
  classical
  set ω : ℂ → ℂ → ℝ := fun a z ↦ ((1 + qdist μ a z) ^ m)⁻¹
  have hq0 : ∀ a z, 0 ≤ qdist μ a z := fun a z ↦ div_nonneg dist_nonneg (massRadius_nonneg μ a)
  have hω0 : ∀ a z, 0 ≤ ω a z := fun a z ↦ by
    have := hq0 a z
    positivity
  have hωs : ∀ z, Summable (fun a : Z ↦ ω a z) ∧ ∑' a : Z, ω a z ≤ C₆ := fun z ↦
    summable_of_tsum_ofReal_le (g := fun a : Z ↦ ω a z) (fun a ↦ hω0 a z) hC₆ (h6 z)
  have hE := fun (v : ℂ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hvB : ∀ k ∈ Z, ‖v k‖ * Real.exp (-φ k) ≤ B) ↦
    iTF_Esum hC hωs hfb v hB hvB
  intro v hv
  obtain ⟨F, hFd, hFb, hFv⟩ := iTF_iterate hφc (K := C * C₆) (by positivity)
    (fun v z ↦ ∑' k : Z, v k * f k z)
    (fun v B hB hvB ↦ iTF_Ediff hμ hφc hC (fun z ↦ (hωs z).1) hω0
      (fun a z₀ w hw ↦ iTF_hcomp hμ m a z₀ w hw) hfd hB (hE v B hB hvB).1)
    (fun v B hB hvB z ↦ ((hE v B hB hvB).2 z).2)
    (fun v B hB hvB j hj ↦ iTF_Eerr hf1 herr v hB hvB hj ((hE v B hB hvB).2 j).1) v hv
  refine ⟨F, ⟨hFd, ?_⟩, hFv⟩
  rw [fockNorm_top]
  exact (iSup_le fun z ↦ ENNReal.ofReal_le_ofReal (hFb z)).trans_lt ENNReal.ofReal_lt_top

/-- **Lemma 46** (p. 909), corrected: `Z = Λ ∪ Γ ∈ Int F^∞_φ` (same `φ`, NOTEBOOK) as soon as
`Z` is `δ`-separated and `Γ` is sparse at a scale `R` that depends only on `Λ`, `δ`, `N`. -/
theorem lemma46 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {Λ : Set ℂ} (hΛ : IsInterpolating φ (densityMeasure w) p Λ) {δ : ℝ}
    (hδ : 0 < δ) (N : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ Γ : Set ℂ, IsRhoSeparatedWith (densityMeasure w) δ (Λ ∪ Γ) →
      (∀ z ∈ Λ ∪ Γ, (Γ ∩ rhoClosedBall (densityMeasure w) z R).encard ≤ N) →
      IsInterpolating φ (densityMeasure w) ∞ (Λ ∪ Γ) := by
  set μ := densityMeasure w
  have hμ : IsDoublingMeasure μ Cd := hφ.doublingWeight.isDoublingMeasure hφ.doublingWith
  have hφc : Continuous φ := continuousOn_univ.1 hφ.doublingWeight.weight.continuousOn
  obtain ⟨m₆, -, h6⟩ := lemma6 Cd δ hδ
  obtain ⟨m₇, -, h7⟩ := corollary7' Cd δ hδ
  set m : ℕ := ⌈max m₆ m₇⌉₊
  have hm : max m₆ m₇ ≤ m := Nat.le_ceil _
  obtain ⟨C₆, hC₆, hC6⟩ := h6 m (le_of_max_le_left hm)
  -- `C` (Lemma 45) before `R` (Corollary 7)
  obtain ⟨C, hC, h45⟩ := lemma45 hφ hp hΛ hδ m N
  obtain ⟨R, hR, hR7⟩ := h7 m (le_of_max_le_right hm) (1 / (2 * C)) (by positivity)
  refine ⟨R, hR, fun Γ hsep hsparse ↦ ?_⟩
  have hex : ∀ zk ∈ Λ ∪ Γ, ∃ g : ℂ → ℂ, MemFock φ μ ∞ g ∧ g zk = 1 ∧
      (∀ a ∈ Λ, a ≠ zk → g a = 0) ∧ (∀ a ∈ Γ ∩ rhoClosedBall μ zk R, a ≠ zk → g a = 0) ∧
      ∀ z, ‖g z‖ ≤ C * Real.exp (φ z - φ zk) * (1 + qdist μ zk z) ^ (-(m : ℝ)) :=
    fun zk hzk ↦ (h45 Γ R hsep zk hzk (hsparse zk hzk)).imp
      fun _ hf ↦ ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.2⟩
  choose! f hfF hf1 hfΛ hfΓ hfb using hex
  have hq0 : ∀ a z, 0 ≤ qdist μ a z := fun a z ↦ div_nonneg dist_nonneg (massRadius_nonneg μ a)
  have hrpow : ∀ a z, (1 + qdist μ a z) ^ (-(m : ℝ)) = ((1 + qdist μ a z) ^ m)⁻¹ := fun a z ↦ by
    rw [Real.rpow_neg (by linarith [hq0 a z]), Real.rpow_natCast]
  refine isInterpolating_top_of_family (m := m) hφc hμ hC hC₆.le (fun z ↦ ?_) f
    (fun k hk ↦ (hfF k hk).1) hf1 (fun k hk z ↦ ?_) (fun j hj ↦ ?_)
  · calc ∑' a : ↥(Λ ∪ Γ), ENNReal.ofReal (((1 + qdist μ a z) ^ m)⁻¹)
        = ∑' a : ↥(Λ ∪ Γ), ENNReal.ofReal ((1 + qdist μ a z) ^ (-(m : ℝ))) :=
          tsum_congr fun a ↦ by rw [hrpow]
      _ ≤ ENNReal.ofReal C₆ := (hC6 μ hμ (Λ ∪ Γ) hsep z).2
  · rw [← hrpow]
    exact hfb k hk z
  · -- the error at `j`: only the `k` with `R ρ(k) ≤ |j - k|` contribute (Lemma 45(b))
    set P : Set ℂ := {a ∈ Λ ∪ Γ | R * massRadius μ a ≤ dist j a}
    set g : ℂ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal
      (if k = j then 0 else ‖f k j‖ * Real.exp (φ k - φ j)) with hgdef
    set h : ℂ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal C *
      ENNReal.ofReal ((1 + qdist μ k j) ^ (-(m : ℝ))) with hhdef
    have hpt : ∀ x, (Λ ∪ Γ).indicator g x ≤ P.indicator h x := by
      intro x
      by_cases hx : x ∈ Λ ∪ Γ
      · rw [indicator_of_mem hx]
        by_cases hxj : x = j
        · simp [hgdef, hxj]
        by_cases hfx : f x j = 0
        · simp [hgdef, hxj, hfx]
        have hxP : x ∈ P := by
          refine ⟨hx, ?_⟩
          by_contra hlt
          rw [not_le] at hlt
          have hjb : j ∈ rhoClosedBall μ x R := by
            rw [rhoClosedBall, mem_closedBall]
            exact hlt.le
          rcases hj with hjΛ | hjΓ
          · exact hfx (hfΛ x hx j hjΛ (Ne.symm hxj))
          · exact hfx (hfΓ x hx j ⟨hjΓ, hjb⟩ (Ne.symm hxj))
        rw [indicator_of_mem hxP]
        simp only [hgdef, hhdef, hxj, ↓reduceIte]
        rw [← ENNReal.ofReal_mul hC.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have := hfb x hx j
        calc ‖f x j‖ * Real.exp (φ x - φ j)
            ≤ C * Real.exp (φ j - φ x) * (1 + qdist μ x j) ^ (-(m : ℝ)) *
                Real.exp (φ x - φ j) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
          _ = C * (1 + qdist μ x j) ^ (-(m : ℝ)) := by
              rw [mul_right_comm, mul_assoc C, ← Real.exp_add,
                show φ j - φ x + (φ x - φ j) = 0 by ring, Real.exp_zero, mul_one]
      · rw [indicator_of_notMem hx]
        exact zero_le
    calc ∑' k : ↥(Λ ∪ Γ), ENNReal.ofReal
          (if (k : ℂ) = j then 0 else ‖f k j‖ * Real.exp (φ k - φ j))
        = ∑' x : ℂ, (Λ ∪ Γ).indicator g x := tsum_subtype (Λ ∪ Γ) g
      _ ≤ ∑' x : ℂ, P.indicator h x := tsum_le_tsum hpt
      _ = ∑' a : ↥P, h a := (tsum_subtype P h).symm
      _ = ENNReal.ofReal C *
            ∑' a : ↥P, ENNReal.ofReal ((1 + qdist μ a j) ^ (-(m : ℝ))) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (1 / (2 * C)) := by
          gcongr
          exact hR7 μ hμ (Λ ∪ Γ) hsep j
      _ = ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul hC.le]
          congr 1
          field_simp

/-! ## The strict inequality -/

/-- **Necessity in Theorem B** for regular weights (pp. 908–910): if `Λ ∈ Int F^p_φ`,
`1 ≤ p ≤ ∞`, then `D⁺_{Δφ}(Λ) < 1/2π`. -/
theorem interpolation_necessity {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ}
    (hΛ : IsInterpolating φ (densityMeasure w) p Λ) :
    upperDensity (densityMeasure w) Λ < criticalDensity := by
  have hμ : IsDoublingMeasure (densityMeasure w) Cd :=
    hφ.doublingWeight.isDoublingMeasure hφ.doublingWith
  obtain ⟨δΛ, hδΛ, hΛsep⟩ := (isRhoSeparated_iff _ _).1 (lemma27a hφ.doublingWeight hp hΛ)
  obtain ⟨δ', hδ', hsparse⟩ := exists_sparse_avoiding hμ hδΛ hΛsep
  obtain ⟨R, -, h46⟩ := lemma46 hφ hp hΛ hδ' 1
  obtain ⟨R', -, hR'⟩ := encard_inter_rhoClosedBall_le_one Cd R
  obtain ⟨Γ, hdisj, hsepZ, hsepΓ, hlow⟩ := hsparse R'
  have hZ := h46 Γ hsepZ fun z _ ↦ by exact_mod_cast hR' _ hμ Γ hsepΓ z
  have hadd := (upperDensity_add_lowerDensity_le _ hdisj).trans
    (upperDensity_le_of_isInterpolating hφ.doublingWeight le_top hZ)
  by_contra hcon
  have hlt := ENNReal.lt_add_right (a := criticalDensity) ENNReal.ofReal_ne_top hlow.ne'
  exact absurd (hlt.trans_le ((add_le_add (not_lt.1 hcon) le_rfl).trans hadd)) (lt_irrefl _)

end MMO
