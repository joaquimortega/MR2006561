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

All statements are proved in the blueprint; proofs here are `sorry`.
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
  set Rp := max R 0 with hRpdef
  have hRp : 0 ≤ Rp := le_max_right _ _
  set K := 2 * Rp * A * (1 + Rp) ^ η with hKdef
  have hK : 0 ≤ K := by positivity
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

/-- A maximal `R`-separated subset of `Ω` (Zorn): every point of `Ω` is in it or
`R max ρ`-close to one of its points. -/
private theorem exists_maximal_rhoSeparated (μ : Measure ℂ) (Ω : Set ℂ) (R : ℝ) :
    ∃ Γ ⊆ Ω, IsRhoSeparatedWith μ R Γ ∧
      ∀ x ∈ Ω, x ∈ Γ ∨ ∃ γ ∈ Γ, dist x γ < R * max (massRadius μ x) (massRadius μ γ) := by
  set S : Set (Set ℂ) := {T | T ⊆ Ω ∧ IsRhoSeparatedWith μ R T}
  obtain ⟨M, hM⟩ := zorn_subset S fun c hcS hc ↦ by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    · rintro x ⟨T, hT, hx⟩
      exact (hcS hT).1 hx
    · rintro a ⟨T₁, hT₁, ha⟩ b ⟨T₂, hT₂, hb⟩ hab
      rcases hc.total hT₁ hT₂ with h | h
      · exact (hcS hT₂).2 a (h ha) b hb hab
      · exact (hcS hT₁).2 a ha b (h hb) hab
  refine ⟨M, hM.prop.1, hM.prop.2, fun x hx ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hxM, hfar⟩ := hcon
  have hins : insert x M ∈ S := by
    refine ⟨insert_subset hx hM.prop.1, ?_⟩
    rintro a (rfl | ha) b (rfl | hb) hab
    · exact absurd rfl hab
    · exact hfar b hb
    · rw [max_comm, dist_comm]
      exact hfar a ha
    · exact hM.prop.2 a ha b hb hab
  exact hxM (hM.eq_of_subset hins (subset_insert x M) ▸ mem_insert x M)

/-- A countable set `Γ` with a point within `T ρ(w)` of every `w` has positive lower density
(each `D^t(z)` is covered by the discs `D^{T'}(γ)`, `γ ∈ Γ ∩ D̄^{Lt}(z)`, of bounded mass). -/
private theorem lowerDensity_pos_of_covering {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {Γ : Set ℂ} (hΓ : Γ.Countable) {T : ℝ} (hT : 0 ≤ T)
    (hcov : ∀ w, ∃ γ ∈ Γ, dist w γ ≤ T * massRadius μ w) : 0 < lowerDensity μ Γ := by
  obtain ⟨A, δ, η, hA, -, -, hη, hcomp⟩ := massRadius_comparison Cd
  obtain ⟨γ', A₁, hγ', -, hA₁, hball⟩ := measure_rhoBall_bounds Cd
  set T₄ := T * A * (1 + T) ^ η + 1 with hT₄def
  have hT₄ : 0 < T₄ := by positivity
  set K := A₁ * max (T₄ ^ γ') (T₄ ^ (1 / γ')) with hKdef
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
        ENNReal.tsum_le_tsum fun γ ↦ (hball μ hμ γ T₄ hT₄).2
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
  set Ω : Set ℂ := {x | ∀ a ∈ Λ, h * massRadius μ x ≤ dist x a} with hΩdef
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
  set R₁ := max R 1 with hR₁def
  have hR₁ : 1 ≤ R₁ := le_max_right _ _
  obtain ⟨Γ, hΓΩ, hΓsep, hΓmax⟩ := exists_maximal_rhoSeparated μ Ω R₁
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
            C * Real.exp (φ z - φ zk) * (1 + qdist (densityMeasure w) zk z) ^ (-(m : ℝ)) := sorry

/-- **Lemma 46** (p. 909), corrected: `Z = Λ ∪ Γ ∈ Int F^∞_φ` (same `φ`, NOTEBOOK) as soon as
`Z` is `δ`-separated and `Γ` is sparse at a scale `R` that depends only on `Λ`, `δ`, `N`. -/
theorem lemma46 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {Λ : Set ℂ} (hΛ : IsInterpolating φ (densityMeasure w) p Λ) {δ : ℝ}
    (hδ : 0 < δ) (N : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ Γ : Set ℂ, IsRhoSeparatedWith (densityMeasure w) δ (Λ ∪ Γ) →
      (∀ z ∈ Λ ∪ Γ, (Γ ∩ rhoClosedBall (densityMeasure w) z R).encard ≤ N) →
      IsInterpolating φ (densityMeasure w) ∞ (Λ ∪ Γ) := sorry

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
