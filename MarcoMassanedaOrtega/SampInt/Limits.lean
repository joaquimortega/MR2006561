/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.SampInt.Basic

/-!
# M13, auxiliary lemmas on limits

Blueprint: `blueprint/M13_SampInt.md`, §4.10–4.14.

Generic facts on locally uniform convergence, positivity of limits of `ρ` on compacts,
finiteness of separated sets on discs, and a comparison of `ℓ^p_φ` norms along an injective
map; used for Proposition 28 and Lemma 29.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

namespace SampIntAux

variable {ι : Type*}

/-- Reindexing a locally uniform convergence. -/
theorem tlu_reindex {ι' : Type*} {F : ι → ℂ → ℝ} {f : ℂ → ℝ} {l : Filter ι}
    (h : TendstoLocallyUniformly F f l) {k : ι' → ι} {l' : Filter ι'} (hk : Tendsto k l' l) :
    TendstoLocallyUniformly (F ∘ k) f l' := fun u hu x ↦
  let ⟨t, ht, h'⟩ := h u hu x
  ⟨t, ht, hk.eventually h'⟩

/-- Locally uniform convergence is preserved by multiplying by scalars tending to `1`
(the limit being continuous). -/
theorem tlu_mul_of_tendsto_one {F : ι → ℂ → ℝ} {f : ℂ → ℝ} {l : Filter ι}
    (hF : TendstoLocallyUniformly F f l) (hf : Continuous f) {a : ι → ℝ}
    (ha : Tendsto a l (𝓝 1)) : TendstoLocallyUniformly (fun i z ↦ a i * F i z) f l := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hF ⊢
  intro K hK
  have hFK := hF K hK
  rw [Metric.tendstoUniformlyOn_iff] at hFK ⊢
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  intro ε hε
  set B' := |B| + 1
  have hB'0 : 0 < B' := by positivity
  have ha1 : ∀ᶠ i in l, |a i - 1| < min 1 (ε / (3 * B')) := by
    have := (Metric.tendsto_nhds.1 ha) (min 1 (ε / (3 * B'))) (by positivity)
    simpa [Real.dist_eq] using this
  filter_upwards [ha1, hFK (ε / 3) (by positivity)] with i hai hFi
  intro z hz
  have h1 : |a i - 1| < 1 := hai.trans_le (min_le_left _ _)
  have h2 : |a i - 1| < ε / (3 * B') := hai.trans_le (min_le_right _ _)
  have hfz : |f z| ≤ B' := by
    have := hB z hz
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self B]
  have hFz : |f z - F i z| < ε / 3 := by
    have := hFi z hz
    rwa [Real.dist_eq] at this
  have hai2 : |a i| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (a i) 1
    rw [abs_one] at this
    linarith
  rw [Real.dist_eq]
  have key : f z - a i * F i z = a i * (f z - F i z) - (a i - 1) * f z := by ring
  rw [key]
  have e0 : |a i * (f z - F i z) - (a i - 1) * f z| ≤
      |a i| * |f z - F i z| + |a i - 1| * |f z| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
  have e1 : |a i| * |f z - F i z| ≤ 2 * |f z - F i z| := by gcongr
  have e2 : |a i - 1| * |f z| ≤ ε / (3 * B') * B' := by gcongr
  have e3 : ε / (3 * B') * B' = ε / 3 := by field_simp
  linarith

/-- A positive continuous limit stays bounded below on compacts, uniformly along the
approximants. -/
theorem exists_pos_eventually_le {F : ι → ℂ → ℝ} {f : ℂ → ℝ} {l : Filter ι}
    (hF : TendstoLocallyUniformly F f l) (hf : Continuous f) (hpos : ∀ z, 0 < f z)
    {K : Set ℂ} (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ (∀ z ∈ K, c ≤ f z) ∧ ∀ᶠ i in l, ∀ z ∈ K, c / 2 ≤ F i z := by
  obtain ⟨c, hc, hcK⟩ : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, c ≤ f z := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun z hz ↦ absurd hz (notMem_empty z)⟩
    · obtain ⟨z₀, -, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
      exact ⟨f z₀, hpos z₀, fun z hz ↦ hmin hz⟩
  refine ⟨c, hc, hcK, ?_⟩
  have hFK := (tendstoLocallyUniformly_iff_forall_isCompact.1 hF) K hK
  rw [Metric.tendstoUniformlyOn_iff] at hFK
  filter_upwards [hFK (c / 2) (half_pos hc)] with i hi z hz
  have h1 := hi z hz
  rw [Real.dist_eq] at h1
  have h2 := hcK z hz
  linarith [le_abs_self (f z - F i z)]

/-- A `ρ`-separated set has finitely many points in every disc `D̄(z, rρ(z))`. -/
theorem finite_inter_closedBall_of_sep {μ : Measure ℂ} {Cd : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ} (hΛ : IsRhoSeparatedWith μ δ Λ) (z : ℂ) (r : ℝ) :
    (Λ ∩ closedBall z (r * massRadius μ z)).Finite := by
  obtain ⟨C, s, -, -, hcnt⟩ := countRho_le Cd δ hδ
  have h := hcnt μ hμ Λ hΛ z (max r 1) (le_max_right _ _)
  have h' : (countRho μ Λ z (max r 1) : ℝ≥0∞) < ∞ := h.trans_lt ENNReal.ofReal_lt_top
  rw [ENat.toENNReal_lt_top, countRho, rhoClosedBall, Set.encard_lt_top_iff] at h'
  refine h'.subset (inter_subset_inter_right _ (closedBall_subset_closedBall ?_))
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (massRadius_nonneg _ _)

/-- A `ρ`-separated set has finitely many points in every Euclidean disc. -/
theorem finite_inter_closedBall_zero {μ : Measure ℂ} {Cd : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ} (hΛ : IsRhoSeparatedWith μ δ Λ) (R : ℝ) :
    (Λ ∩ closedBall 0 R).Finite := by
  have hρ := hμ.massRadius_pos 0
  refine (finite_inter_closedBall_of_sep hδ hμ hΛ 0 (R / massRadius μ 0)).subset ?_
  rw [div_mul_cancel₀ R hρ.ne']

/-- Comparison of `ℓ^p_φ` norms along a map which is injective on the support. -/
theorem seqNorm_le_of_injOn {p : ℝ≥0∞} (hp : p ≠ 0) {φ₁ φ₂ : ℂ → ℝ} {Λ₁ Λ₂ : Set ℂ}
    {v₁ v₂ : ℂ → ℂ} (g : ℂ → ℂ) (hmap : ∀ a ∈ Λ₁, v₁ a ≠ 0 → g a ∈ Λ₂ ∧
      ‖v₁ a‖ * Real.exp (-φ₁ a) ≤ ‖v₂ (g a)‖ * Real.exp (-φ₂ (g a)))
    (hinj : ∀ a ∈ Λ₁, ∀ b ∈ Λ₁, v₁ a ≠ 0 → v₁ b ≠ 0 → g a = g b → a = b) :
    seqNorm φ₁ p Λ₁ v₁ ≤ seqNorm φ₂ p Λ₂ v₂ := by
  unfold seqNorm
  split_ifs with htop
  · refine iSup₂_le fun a ha ↦ ?_
    by_cases hv : v₁ a = 0
    · rw [hv, norm_zero, zero_mul, ENNReal.ofReal_zero]; exact bot_le
    · obtain ⟨hga, hle⟩ := hmap a ha hv
      exact (ENNReal.ofReal_le_ofReal hle).trans
        (le_iSup₂ (f := fun z (_ : z ∈ Λ₂) ↦ ENNReal.ofReal (‖v₂ z‖ * Real.exp (-φ₂ z))) _ hga)
  · have hq : 0 < p.toReal := ENNReal.toReal_pos hp htop
    gcongr
    set G : ℂ → ℝ≥0∞ := fun a ↦ ENNReal.ofReal (‖v₁ a‖ * Real.exp (-φ₁ a)) ^ p.toReal
    set S : Set ℂ := {a ∈ Λ₁ | v₁ a ≠ 0}
    have h1 : ∑' a : Λ₁, G a = ∑' a : S, G a := by
      rw [tsum_subtype Λ₁ G, tsum_subtype S G]
      congr 1
      funext z
      by_cases hz : z ∈ Λ₁ <;> by_cases hv : v₁ z = 0 <;>
        simp [indicator, S, G, hz, hv, ENNReal.zero_rpow_of_pos hq]
    rw [h1]
    let e : S → Λ₂ := fun a ↦ ⟨g a, (hmap a a.2.1 a.2.2).1⟩
    have he : Function.Injective e := fun a b hab ↦
      Subtype.ext (hinj a a.2.1 b b.2.1 a.2.2 b.2.2 (congrArg Subtype.val hab))
    calc ∑' a : S, G a
        ≤ ∑' a : S, ENNReal.ofReal (‖v₂ (e a)‖ * Real.exp (-φ₂ (e a))) ^ p.toReal :=
          tsum_le_tsum fun a ↦ by
            change ENNReal.ofReal (‖v₁ a‖ * Real.exp (-φ₁ a)) ^ p.toReal ≤ _
            exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hmap a a.2.1 a.2.2).2) hq.le
      _ ≤ ∑' b : Λ₂, ENNReal.ofReal (‖v₂ b‖ * Real.exp (-φ₂ b)) ^ p.toReal :=
          tsum_comp_le_tsum_of_injective he
            (fun b : Λ₂ ↦ ENNReal.ofReal (‖v₂ b‖ * Real.exp (-φ₂ b)) ^ p.toReal)

end SampIntAux

end MMO
