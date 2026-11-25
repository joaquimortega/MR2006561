/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.SampInt.Limits

/-!
# M13, Proposition 28(b) in abstract form (approximants → limit)

Blueprint: `blueprint/M13_SampInt.md`, §4.12.

The data on `Λ'` are transported to `Λ_{n_k}` (near each point of `Λ' ∩ D̄(0, k)` there is
exactly one point of `Λ_{n_k}`), multiplied by `e^{φ_{n_k}(a) - φ'(z)}` so that the
`ℓ^p` norms match exactly; the interpolants converge (normal families and Fatou, M12
`exists_subseq_tendsto_of_fockNorm_le`) to an interpolant on `Λ'` with the same bound.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

namespace SampIntAux

/-- **Proposition 28(b), abstract form**, with the uniform separation of the `Λ_n` as a
hypothesis (it follows from Lemma 27(a)). -/
theorem isInterpolatingWith_of_tendstoWeak_aux {Λs : ℕ → Set ℂ} {φs ws : ℕ → ℂ → ℝ}
    {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {M : ℝ≥0} (hp : 1 ≤ p)
    (hreg : ∀ n, IsRegularWeight (φs n) (ws n) Cd K) (hreg' : IsRegularWeight φ' w' Cd K)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ n, IsRhoSeparatedWith (densityMeasure (ws n)) δ (Λs n))
    (hI : ∀ n, IsInterpolatingWith (φs n) (densityMeasure (ws n)) p (Λs n) M)
    (hlim : TendstoWeak Λs φs ws atTop Λ' φ' w') :
    IsInterpolatingWith φ' (densityMeasure w') p Λ' M := by
  classical
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hμ : ∀ n, IsDoublingMeasure (densityMeasure (ws n)) Cd := fun n ↦
    (hreg n).doublingWeight.isDoublingMeasure (hreg n).doublingWith
  have hμ' := hreg'.doublingWeight.isDoublingMeasure hreg'.doublingWith
  have hsep' : IsRhoSeparatedWith (densityMeasure w') δ Λ' :=
    isRhoSeparatedWith_of_tendstoWeak hreg hreg' hsep hlim
  have hρ := tendstoLocallyUniformly_massRadius hμ hμ' hlim.density
  have hφ'c : Continuous φ' := continuous_of_isDoublingWeight hreg'.doublingWeight
  intro v hv
  set V := seqNorm φ' p Λ' v
  -- lower bounds for `ρ` on the discs `D̄(0, k + 1)`
  have hc : ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧
      (∀ z ∈ closedBall (0 : ℂ) (k + 1), c ≤ massRadius (densityMeasure w') z) ∧
      ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) (k + 1),
        c / 2 ≤ massRadius (densityMeasure (ws n)) z := fun k ↦
    exists_pos_eventually_le hρ hμ'.continuous_massRadius hμ'.massRadius_pos
      (isCompact_closedBall 0 _)
  choose c hcpos hc' hcn using hc
  set s : ℕ → ℝ := fun k ↦ δ * c k / 2 with hs
  have hspos : ∀ k, 0 < s k := fun k ↦ by have := hcpos k; positivity
  set θ : ℕ → ℝ := fun k ↦ min (s k / 3) (1 / ((k : ℝ) + 1))
  have hθpos : ∀ k, 0 < θ k := fun k ↦ by have := hspos k; positivity
  have hθs : ∀ k, θ k ≤ s k / 3 := fun k ↦ min_le_left _ _
  have hθ1 : ∀ k, θ k ≤ 1 / ((k : ℝ) + 1) := fun k ↦ min_le_right _ _
  have hθle1 : ∀ k, θ k ≤ 1 := fun k ↦ (hθ1 k).trans (by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  set Z : ℕ → Set ℂ := fun k ↦ Λ' ∩ closedBall 0 k
  have hZfin : ∀ k, (Z k).Finite := fun k ↦ finite_inter_closedBall_zero hδ hμ' hsep' k
  -- `Λ'` is `2 s_k`-separated on `D̄(0, k + 1)`
  have hsepZ : ∀ k : ℕ, ∀ z ∈ Λ', ∀ z' ∈ Λ', ‖z‖ ≤ k + 1 → ‖z'‖ ≤ k + 1 → z ≠ z' →
      2 * s k ≤ dist z z' := by
    intro k z hz z' hz' hzk _ hne
    have h1 := hsep' z hz z' hz' hne
    have h2 := hc' k z (by rwa [mem_closedBall, dist_zero_right])
    have h3 : c k ≤ max (massRadius (densityMeasure w') z) (massRadius (densityMeasure w') z') :=
      h2.trans (le_max_left _ _)
    calc 2 * s k = δ * c k := by rw [hs]; ring
      _ ≤ _ := by gcongr
      _ ≤ dist z z' := h1
  -- the eventual properties of `Λ_n`
  have hev : ∀ k : ℕ, ∀ᶠ n in atTop, (∀ z ∈ Z k, ∃ a ∈ Λs n, dist a z < θ k) ∧
      ∀ a ∈ Λs n, ∀ b ∈ Λs n, ‖a‖ ≤ k + 1 → ‖b‖ ≤ k + 1 → a ≠ b → s k ≤ dist a b := by
    intro k
    refine Eventually.and ?_ ?_
    · refine ((hZfin k).eventually_all).2 fun z hz ↦ ?_
      exact hlim.sets.1 z hz.1 (θ k) (hθpos k)
    · filter_upwards [hcn k] with n hn a ha b hb hak _ hab
      have h1 := hsep n a ha b hb hab
      have h2 := hn a (by rwa [mem_closedBall, dist_zero_right])
      have h3 : c k / 2 ≤ max (massRadius (densityMeasure (ws n)) a)
          (massRadius (densityMeasure (ws n)) b) := h2.trans (le_max_left _ _)
      calc s k = δ * (c k / 2) := by rw [hs]; ring
        _ ≤ _ := by gcongr
        _ ≤ dist a b := h1
  obtain ⟨ns, hns, hP⟩ := Filter.extraction_forall_of_eventually hev
  -- the transported data
  set C : ℕ → ℂ → Prop := fun k a ↦ ∃ z ∈ Z k, dist a z < θ k
  set zf : ℕ → ℂ → ℂ := fun k a ↦ if h : C k a then h.choose else 0 with hzf
  have hzf_spec : ∀ k a, C k a → zf k a ∈ Z k ∧ dist a (zf k a) < θ k := by
    intro k a h
    simp only [hzf, h, ↓reduceDIte]
    exact h.choose_spec
  set vk : ℕ → ℂ → ℂ := fun k a ↦
    if C k a then v (zf k a) * (Real.exp (φs (ns k) a - φ' (zf k a)) : ℂ) else 0 with hvk
  have hvk_norm : ∀ k a, C k a → ‖vk k a‖ * Real.exp (-φs (ns k) a) =
      ‖v (zf k a)‖ * Real.exp (-φ' (zf k a)) := by
    intro k a h
    simp only [hvk, h, ↓reduceIte]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc,
      ← Real.exp_add]
    congr 2
    ring
  have hvk_le : ∀ k, seqNorm (φs (ns k)) p (Λs (ns k)) (vk k) ≤ V := by
    intro k
    refine seqNorm_le_of_injOn hp0 (zf k) (fun a _ hva ↦ ?_) (fun a ha b hb hva hvb hab ↦ ?_)
    · have hCa : C k a := by
        by_contra hn
        exact hva (by simp only [hvk, hn, ↓reduceIte])
      exact ⟨(hzf_spec k a hCa).1.1, (hvk_norm k a hCa).le⟩
    · have hCa : C k a := by
        by_contra hn
        exact hva (by simp only [hvk, hn, ↓reduceIte])
      have hCb : C k b := by
        by_contra hn
        exact hvb (by simp only [hvk, hn, ↓reduceIte])
      obtain ⟨hza, hda⟩ := hzf_spec k a hCa
      obtain ⟨hzb, hdb⟩ := hzf_spec k b hCb
      by_contra hne
      have hz : ‖zf k a‖ ≤ k := by
        have := hza.2; rwa [mem_closedBall, dist_zero_right] at this
      have hnorm : ∀ x, dist x (zf k a) < θ k → ‖x‖ ≤ k + 1 := fun x hx ↦ by
        have := norm_le_norm_add_norm_sub' x (zf k a)
        rw [← dist_eq_norm] at this
        linarith [hθle1 k]
      have h1 := (hP k).2 a ha b hb (hnorm a hda) (hnorm b (hab ▸ hdb)) hne
      have h2 : dist a b < 2 * θ k := by
        have := dist_triangle_right a b (zf k a)
        rw [hab] at hda
        rw [hab] at this
        linarith
      linarith [hθs k, hspos k]
  -- the interpolants
  choose fk hfk hfki hfkb using fun k ↦ hI (ns k) (vk k) ((hvk_le k).trans_lt hv)
  have hfkb' : ∀ k, fockNorm (φs (ns k)) (densityMeasure (ws (ns k))) p (fk k) ≤ M * V :=
    fun k ↦ (hfkb k).trans (by gcongr; exact hvk_le k)
  have hlim' := hlim.comp hns.tendsto_atTop
  obtain ⟨ks, g, hks, hg, hconv, hgle⟩ := exists_subseq_tendsto_of_fockNorm_le hp
    (φs := fun k ↦ φs (ns k)) (ws := fun k ↦ ws (ns k)) (fun k ↦ hreg (ns k)) hreg'
    hlim'.weight hlim'.density hfk (ENNReal.mul_ne_top ENNReal.coe_ne_top hv.ne) hfkb'
  refine ⟨g, hg, fun z hz ↦ ?_, hgle.trans (liminf_le_of_frequently_le'
    (Frequently.of_forall hfkb'))⟩
  -- interpolation at `z ∈ Λ'`
  have hks_top := hks.tendsto_atTop
  have hJ : ∀ᶠ j in atTop, z ∈ Z (ks j) := by
    filter_upwards [hks_top.eventually_ge_atTop ⌈‖z‖⌉₊] with j hj
    refine ⟨hz, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hj)
  set a : ℕ → ℂ := fun j ↦
    if h : ∃ a ∈ Λs (ns (ks j)), dist a z < θ (ks j) then h.choose else z with ha
  have ha_spec : ∀ᶠ j in atTop, a j ∈ Λs (ns (ks j)) ∧ dist (a j) z < θ (ks j) := by
    filter_upwards [hJ] with j hj
    have h := (hP (ks j)).1 z hj
    simp only [ha, h, ↓reduceDIte]
    exact h.choose_spec
  have hzf_eq : ∀ᶠ j in atTop, zf (ks j) (a j) = z := by
    filter_upwards [hJ, ha_spec] with j hj haj
    have hCa : C (ks j) (a j) := ⟨z, hj, haj.2⟩
    obtain ⟨hz', hd'⟩ := hzf_spec (ks j) (a j) hCa
    by_contra hne
    have hzk : ‖z‖ ≤ (ks j : ℝ) + 1 := by
      have := hj.2; rw [mem_closedBall, dist_zero_right] at this; linarith
    have hz'k : ‖zf (ks j) (a j)‖ ≤ (ks j : ℝ) + 1 := by
      have := hz'.2; rw [mem_closedBall, dist_zero_right] at this; linarith
    have h1 := hsepZ (ks j) _ hz'.1 z hz hz'k hzk hne
    have h2 : dist (zf (ks j) (a j)) z < 2 * θ (ks j) := by
      have := dist_triangle_left (zf (ks j) (a j)) z (a j)
      linarith [haj.2]
    linarith [hθs (ks j), hspos (ks j)]
  have hat : Tendsto a atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h0 : Tendsto (fun j ↦ 1 / ((ks j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hks_top
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ h0
    filter_upwards [ha_spec] with j hj
    exact hj.2.le.trans (hθ1 _)
  have hval : ∀ᶠ j in atTop, fk (ks j) (a j) =
      v z * (Real.exp (φs (ns (ks j)) (a j) - φ' z) : ℂ) := by
    filter_upwards [ha_spec, hzf_eq, hJ] with j hj hzj hJj
    rw [hfki (ks j) (a j) hj.1]
    have hCa : C (ks j) (a j) := ⟨z, hJj, hj.2⟩
    simp only [hvk, hCa, ↓reduceIte, hzj]
  have hφconv : Tendsto (fun j ↦ φs (ns (ks j)) (a j)) atTop (𝓝 (φ' z)) :=
    (hlim'.comp hks_top).weight.tendsto_comp hφ'c.continuousAt hat
  have h1 : Tendsto (fun j ↦ fk (ks j) (a j)) atTop (𝓝 (v z)) := by
    have h2 : Tendsto (fun j ↦ v z * (Real.exp (φs (ns (ks j)) (a j) - φ' z) : ℂ)) atTop
        (𝓝 (v z * (Real.exp (φ' z - φ' z) : ℂ))) :=
      tendsto_const_nhds.mul (continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_exp.continuousAt.tendsto.comp (hφconv.sub_const _)))
    rw [sub_self, Real.exp_zero, ofReal_one, mul_one] at h2
    exact h2.congr' (hval.mono fun j hj ↦ hj.symm)
  have h3 : Tendsto (fun j ↦ fk (ks j) (a j)) atTop (𝓝 (g z)) :=
    hconv.tendsto_comp hg.1.continuous.continuousAt hat
  exact tendsto_nhds_unique h3 h1

end SampIntAux

end MMO
