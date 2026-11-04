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

/-- **Division by finitely many zeros**: an entire function vanishing on a finite set `S` is
`Π_{σ ∈ S} (z - σ)` times an entire function.  (Copied from `Peak.lean`, where it is private.) -/
private theorem exists_eq_prod_mul_of_eq_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (S : Finset ℂ) (hS : ∀ σ ∈ S, F σ = 0) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ ∀ z, F z = (∏ σ ∈ S, (z - σ)) * Q z := by
  induction S using Finset.induction_on generalizing F with
  | empty => exact ⟨F, hF, fun z ↦ by simp⟩
  | insert σ S hσ ih =>
    have hFσ : F σ = 0 := hS σ (Finset.mem_insert_self σ S)
    obtain ⟨Q, hQ, hFQ⟩ := ih (M09.differentiable_dslope hF σ) (fun τ hτ ↦ by
      have hτσ : τ ≠ σ := fun h ↦ hσ (h ▸ hτ)
      have h := M09.eq_sub_mul_dslope hFσ τ
      rw [hS τ (Finset.mem_insert_of_mem hτ)] at h
      exact (mul_eq_zero.1 h.symm).resolve_left (sub_ne_zero.2 hτσ))
    refine ⟨Q, hQ, fun z ↦ ?_⟩
    rw [M09.eq_sub_mul_dslope hFσ z, hFQ z, Finset.prod_insert hσ, mul_assoc]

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

/-- `‖v|Λ‖ ≤ ‖v|S‖` when `v` vanishes on `Λ ∖ S` (copied from `NoSampInt.lean`, where it is
private). -/
private theorem seqNorm_le_of_eq_zero' {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ S : Set ℂ}
    {v : ℂ → ℂ} (hv : ∀ a ∈ Λ, a ∉ S → v a = 0) : seqNorm φ p Λ v ≤ seqNorm φ p S v := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  calc seqNorm φ p Λ v ≤ seqNorm φ p (S ∪ Λ \ S) v :=
        seqNorm_mono (fun a ha ↦ by
          by_cases h : a ∈ S
          · exact Or.inl h
          · exact Or.inr ⟨ha, h⟩) v
    _ ≤ seqNorm φ p S v + seqNorm φ p (Λ \ S) v := seqNorm_union_le hp _ _ v
    _ = seqNorm φ p S v := by
        rw [(seqNorm_eq_zero_iff (Λ := Λ \ S) hp0).2 fun a ha ↦ hv a ha.1 ha.2, add_zero]

/-- The `ℓ^p_φ` norm of the datum `δ_{a}` is `≤ e^{-φ(a)}`. -/
private theorem seqNorm_ite_le {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (Λ : Set ℂ) (a : ℂ) :
    seqNorm φ p Λ (fun z ↦ if z = a then 1 else 0) ≤ ENNReal.ofReal (Real.exp (-φ a)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  refine (seqNorm_le_of_eq_zero' (S := {a}) hp fun b _ hb ↦ by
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
  set μ := densityMeasure w with hμdef
  have hμ : IsDoublingMeasure μ Cd := hφ.doublingWeight.isDoublingMeasure hφ.doublingWith
  set δ₀ := min δ 1 with hδ₀def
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
  set Ms : ℝ≥0 := C₃₃ * (1 + M₀) with hMs
  obtain ⟨Ci, hCi, hCi'⟩ := norm_le_fockNorm Cd
  obtain ⟨Cm, hCm, hCm'⟩ := norm_mul_exp_le_of_sphere Cd
  set C₁ := max Cm 1 with hC₁def
  have hC₁ : 1 ≤ C₁ := le_max_right _ _
  set C : ℝ := C₁ * Ci * ((Ms : ℝ) + 1) * (1 + 4 * s) ^ q * δ₀⁻¹ ^ N with hCdef
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun Γ R hsep zk hzk hcard ↦ ?_⟩
  set ρk := massRadius μ zk with hρkdef
  have hρk : 0 < ρk := hμ.massRadius_pos zk
  have hsρ : 0 < s * ρk := mul_pos hs hρk
  -- (D1) the other points of `Λ ∪ Γ` are at distance `≥ δ₀ ρ(z_k) = 4 s ρ(z_k)`
  have hD1 : ∀ x ∈ Λ ∪ Γ, x ≠ zk → δ₀ * ρk ≤ dist x zk := fun x hx hne ↦
    (mul_le_mul hδ₀δ (le_max_right _ _) hρk.le hδ.le).trans (hsep x hx zk hzk hne)
  -- the cluster points `c_j`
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
  -- Lemma 33 for `Λ ∪ {z_k} ∪ {c_j}`
  set F : Finset ℂ := insert zk S with hFdef
  have hFcard : F.card ≤ q + 1 := (Finset.card_insert_le _ _).trans (by rw [hScard])
  have hρF : ∀ b ∈ F, massRadius μ b ≤ 2 * ρk := by
    intro b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · linarith
    · have h1 := massRadius_le_add_dist μ b zk
      have h2 := (hSd b hb).2
      have h3 : s ≤ 1 / 4 := by rw [hsdef]; linarith
      nlinarith
  have hq1 : s / (q + 1) * ρk ≤ s * ρk := by
    have : s / (q + 1) ≤ s := div_le_self hs.le (by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])
    exact mul_le_mul_of_nonneg_right this hρk.le
  have hq1' : s / (q + 1) * ρk = s * ρk / (q + 1) := by ring
  have hdF : ∀ b ∈ F, ∀ a ∈ Λ ∪ (F : Set ℂ), a ≠ b → s / (q + 1) * ρk ≤ dist a b := by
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
  have hsepF : ∀ b ∈ F, ∀ a ∈ Λ ∪ (F : Set ℂ), a ≠ b →
      ε₀ * massRadius μ b ≤ dist a b := fun b hb a ha hab ↦ by
    calc ε₀ * massRadius μ b ≤ ε₀ * (2 * ρk) := mul_le_mul_of_nonneg_left (hρF b hb) hε₀.le
      _ = s / (q + 1) * ρk := by rw [hε₀def]; field_simp
      _ ≤ dist a b := hdF b hb a ha hab
  have hIF := hC₃₃ M₀ hM₀ F hFcard hsepF
  -- `g_k`: `1` at `z_k`, `0` on `Λ ∪ F ∖ {z_k}`
  set v : ℂ → ℂ := fun z ↦ if z = zk then 1 else 0 with hvdef
  obtain ⟨g, hgF, hgv, hgn⟩ := hIF v ((seqNorm_ite_le hp _ zk).trans_lt ENNReal.ofReal_lt_top)
  have hg : Differentiable ℂ g := hgF.1
  set B : ℝ := Ci * Ms * Real.exp (-φ zk) with hBdef
  have hB : 0 ≤ B := by positivity
  have hgbound : ∀ z, ‖g z‖ * Real.exp (-φ z) ≤ B := by
    intro z
    have h1 := hCi' φ μ hφ.doublingWeight hφ.doublingWith p hp g hg z
    have h2 : ENNReal.ofReal Ci * fockNorm φ μ p g ≤ ENNReal.ofReal B := by
      calc ENNReal.ofReal Ci * fockNorm φ μ p g
          ≤ ENNReal.ofReal Ci * ((Ms : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-φ zk))) := by
            gcongr
            exact hgn.trans (by gcongr; exact seqNorm_ite_le hp _ zk)
        _ = ENNReal.ofReal B := by
            rw [hBdef, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hCi.le,
              ENNReal.ofReal_coe_nnreal, mul_assoc]
    exact (ENNReal.ofReal_le_ofReal_iff hB).1 (h1.trans h2)
  have hgzk : g zk = 1 := by
    rw [hgv zk (Or.inr (Finset.mem_coe.2 (Finset.mem_insert_self _ _)))]
    simp [hvdef]
  have hgΛ : ∀ a ∈ Λ, a ≠ zk → g a = 0 := fun a ha hne ↦ by
    rw [hgv a (Or.inl ha)]
    simp [hvdef, hne]
  have hgS : ∀ c ∈ S, g c = 0 := fun c hc ↦ by
    rw [hgv c (Or.inr (Finset.mem_coe.2 (Finset.mem_insert_of_mem hc)))]
    simp [hvdef, show c ≠ zk from fun h ↦ hzkS (h ▸ hc)]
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
  have hS2 : ∀ c ∈ S, dist c zk ≤ 2 * s * ρk := fun c hc ↦ by
    have := (hSd c hc).2
    linarith
  have hfar : ∀ z, 4 * s * ρk ≤ dist zk z →
      ‖G z‖ * (1 + qdist μ zk z) ^ q ≤ ‖g z‖ * (1 + 4 * s) ^ q := by
    intro z hz
    have := norm_mul_pow_le_of_far hρk hs hS2 hz (hGeq z)
    rwa [hScard] at this
  have hGbound : ∀ z, ‖G z‖ * Real.exp (-φ z) * (1 + qdist μ zk z) ^ q ≤
      C₁ * B * (1 + 4 * s) ^ q := by
    intro z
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
      have h1 := hCm' φ μ hφ.doublingWeight hφ.doublingWith G hG zk δ₀ B hδ₀ hδ₀1 hsph z hzb
      have hq : qdist μ zk z ≤ 4 * s := by
        rw [qdist, div_le_iff₀ hρk]
        linarith
      calc ‖G z‖ * Real.exp (-φ z) * (1 + qdist μ zk z) ^ q
          ≤ (C₁ * B) * (1 + 4 * s) ^ q := by
            apply mul_le_mul _ _ (by positivity) (by positivity)
            · exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
            · exact pow_le_pow_left₀ (by linarith) (by linarith) q
        _ = C₁ * B * (1 + 4 * s) ^ q := rfl
  -- killing the points of `Γ ∩ D̄^R(z_k)`
  set Sk : Set ℂ := (Γ ∩ rhoClosedBall μ zk R) \ {zk} with hSkdef
  have hSk : Sk.encard ≤ N := (encard_mono sdiff_subset).trans hcard
  have hSkfin : Sk.Finite := Set.finite_of_encard_le_coe hSk
  set T := hSkfin.toFinset with hTdef
  have hTcard : T.card ≤ N := by
    rw [hSkfin.encard_eq_coe_toFinset_card] at hSk
    exact_mod_cast hSk
  have hTd : ∀ σ ∈ T, δ₀ * ρk ≤ dist zk σ := fun σ hσ ↦ by
    rw [hTdef, Set.Finite.mem_toFinset] at hσ
    rw [dist_comm]
    exact hD1 σ (Or.inr hσ.1.1) hσ.2
  have hTne : ∀ σ ∈ T, zk - σ ≠ 0 := fun σ hσ ↦ by
    have := hTd σ hσ
    rw [dist_eq_norm] at this
    exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) this)
  set P : ℂ → ℂ := fun z ↦ ∏ σ ∈ T, (z - σ) / (zk - σ) with hPdef
  have hPd : Differentiable ℂ P :=
    Differentiable.fun_finsetProd fun σ _ ↦ (differentiable_id.sub_const σ).div_const _
  have hPzk : P zk = 1 := Finset.prod_eq_one fun σ hσ ↦ div_self (hTne σ hσ)
  have hPbound : ∀ z, ‖P z‖ ≤ δ₀⁻¹ ^ N * (1 + qdist μ zk z) ^ N := by
    intro z
    have ht0 : 0 ≤ qdist μ zk z := div_nonneg dist_nonneg hρk.le
    calc ‖P z‖ ≤ (δ₀⁻¹ * (1 + dist zk z / ρk)) ^ T.card := norm_prod_div_le hρk hδ₀ hδ₀1 hTd
      _ ≤ (δ₀⁻¹ * (1 + qdist μ zk z)) ^ N := by
          refine pow_le_pow_right₀ ?_ hTcard
          have : 1 ≤ δ₀⁻¹ := (one_le_inv₀ hδ₀).2 hδ₀1
          have : 0 ≤ dist zk z / ρk := div_nonneg dist_nonneg hρk.le
          nlinarith
      _ = δ₀⁻¹ ^ N * (1 + qdist μ zk z) ^ N := mul_pow _ _ _
  -- `f_k = G P`
  set f : ℂ → ℂ := fun z ↦ G z * P z with hfdef
  have hf : Differentiable ℂ f := hG.mul hPd
  have hkey : ∀ z, ‖f z‖ * Real.exp (-φ z) * (1 + qdist μ zk z) ^ m ≤
      C * Real.exp (-φ zk) := by
    intro z
    have ht0 : 0 ≤ qdist μ zk z := div_nonneg dist_nonneg hρk.le
    have h1 := hGbound z
    have h2 := hPbound z
    have hGe : 0 ≤ ‖G z‖ * Real.exp (-φ z) := by positivity
    calc ‖f z‖ * Real.exp (-φ z) * (1 + qdist μ zk z) ^ m
        = ‖G z‖ * Real.exp (-φ z) * (1 + qdist μ zk z) ^ m * ‖P z‖ := by
          rw [hfdef, norm_mul]
          ring
      _ ≤ ‖G z‖ * Real.exp (-φ z) * (1 + qdist μ zk z) ^ m *
            (δ₀⁻¹ ^ N * (1 + qdist μ zk z) ^ N) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = δ₀⁻¹ ^ N * (‖G z‖ * Real.exp (-φ z) * (1 + qdist μ zk z) ^ q) := by
          rw [hqdef, pow_add]
          ring
      _ ≤ δ₀⁻¹ ^ N * (C₁ * B * (1 + 4 * s) ^ q) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ C * Real.exp (-φ zk) := by
          rw [hBdef, hCdef]
          have : (Ms : ℝ) ≤ Ms + 1 := by linarith
          have hpos : 0 ≤ δ₀⁻¹ ^ N * C₁ * Ci * (1 + 4 * s) ^ q * Real.exp (-φ zk) := by
            positivity
          nlinarith
  have hpt : ∀ z, ‖f z‖ * Real.exp (-φ z) ≤ C * Real.exp (-φ zk) := by
    intro z
    have ht0 : 0 ≤ qdist μ zk z := div_nonneg dist_nonneg hρk.le
    have h1 : 1 ≤ (1 + qdist μ zk z) ^ m := one_le_pow₀ (by linarith)
    have h2 : 0 ≤ ‖f z‖ * Real.exp (-φ z) := by positivity
    exact (le_mul_of_one_le_right h2 h1).trans (hkey z)
  have hfn : fockNorm φ μ ∞ f ≤ ENNReal.ofReal (C * Real.exp (-φ zk)) := by
    rw [fockNorm_top]
    exact iSup_le fun z ↦ ENNReal.ofReal_le_ofReal (hpt z)
  refine ⟨f, ⟨hf, hfn.trans_lt ENNReal.ofReal_lt_top⟩, ?_, ?_, ?_, hfn, ?_⟩
  · simp only [hfdef, hGzk, hPzk, mul_one]
  · intro a ha hne
    simp only [hfdef, hGΛ a ha hne, zero_mul]
  · intro a ha hne
    have haT : a ∈ T := by
      rw [hTdef, Set.Finite.mem_toFinset]
      exact ⟨ha, hne⟩
    simp only [hfdef, hPdef]
    rw [Finset.prod_eq_zero haT (by rw [sub_self, zero_div]), mul_zero]
  · intro z
    have ht0 : 0 ≤ qdist μ zk z := div_nonneg dist_nonneg hρk.le
    have h1 := hkey z
    have hpos : 0 < Real.exp (-φ z) * (1 + qdist μ zk z) ^ m := by positivity
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast, sub_eq_add_neg, Real.exp_add,
      show C * (Real.exp (φ z) * Real.exp (-φ zk)) * ((1 + qdist μ zk z) ^ m)⁻¹ =
        C * Real.exp (-φ zk) / (Real.exp (-φ z) * (1 + qdist μ zk z) ^ m) by
          rw [Real.exp_neg (φ z)]
          field_simp,
      le_div_iff₀ hpos]
    linarith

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
