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

/-- The transported data `vk` (supported where `C a` holds, with `zf a ∈ Z` within `θ` of `a`)
have `ℓ^p` norm at most that of `v` on `Λ'`, if `Λ_n` is `s`-separated on `D̄(0, k + 1)`. -/
private theorem isInterpolatingWith_of_tendstoWeak_aux_norm_le {p : ℝ≥0∞} (hp0 : p ≠ 0)
    {φn φ' : ℂ → ℝ} {Λn Λ' Z : Set ℂ} {v vk zf : ℂ → ℂ} {C : ℂ → Prop} {θ s : ℝ} {k : ℕ}
    (hs : 0 < s) (hθs : θ ≤ s / 3) (hθ1 : θ ≤ 1) (hZ : Z ⊆ Λ' ∩ closedBall 0 k)
    (hzf : ∀ a, C a → zf a ∈ Z ∧ dist a (zf a) < θ) (hC : ∀ a, vk a ≠ 0 → C a)
    (hnorm : ∀ a, C a → ‖vk a‖ * Real.exp (-φn a) = ‖v (zf a)‖ * Real.exp (-φ' (zf a)))
    (hsepn : ∀ a ∈ Λn, ∀ b ∈ Λn, ‖a‖ ≤ k + 1 → ‖b‖ ≤ k + 1 → a ≠ b → s ≤ dist a b) :
    seqNorm φn p Λn vk ≤ seqNorm φ' p Λ' v := by
  refine seqNorm_le_of_injOn hp0 zf (fun a _ hva ↦ ?_) (fun a ha b hb hva hvb hab ↦ ?_)
  · have hCa := hC a hva
    exact ⟨(hZ (hzf a hCa).1).1, (hnorm a hCa).le⟩
  · have hCa := hC a hva
    have hCb := hC b hvb
    obtain ⟨hza, hda⟩ := hzf a hCa
    obtain ⟨hzb, hdb⟩ := hzf b hCb
    by_contra hne
    have hz : ‖zf a‖ ≤ k := by
      have := (hZ hza).2; rwa [mem_closedBall, dist_zero_right] at this
    have hnorm' : ∀ x, dist x (zf a) < θ → ‖x‖ ≤ k + 1 := fun x hx ↦ by
      have := norm_le_norm_add_norm_sub' x (zf a)
      rw [← dist_eq_norm] at this
      linarith
    have h1 := hsepn a ha b hb (hnorm' a hda) (hnorm' b (hab ▸ hdb)) hne
    have h2 : dist a b < 2 * θ := by
      have := dist_triangle_right a b (zf a)
      rw [hab] at hda
      rw [hab] at this
      linarith
    linarith

/-- If `a` is `θ`-close to `z ∈ Z` and `C a` holds, then `zf a = z` (separation of `Λ'`). -/
private theorem isInterpolatingWith_of_tendstoWeak_aux_zf_eq {Λ' Z : Set ℂ} {zf : ℂ → ℂ}
    {C : ℂ → Prop} {θ s : ℝ} {k : ℕ} {a z : ℂ} (hs : 0 < s) (hθs : θ ≤ s / 3)
    (hZ : Z ⊆ Λ' ∩ closedBall 0 k) (hz : z ∈ Z) (haz : dist a z < θ) (hCa : C a)
    (hzf : ∀ a, C a → zf a ∈ Z ∧ dist a (zf a) < θ)
    (hsepZ : ∀ z ∈ Λ', ∀ z' ∈ Λ', ‖z‖ ≤ k + 1 → ‖z'‖ ≤ k + 1 → z ≠ z' → 2 * s ≤ dist z z') :
    zf a = z := by
  obtain ⟨hz', hd'⟩ := hzf a hCa
  by_contra hne
  have hzk : ‖z‖ ≤ (k : ℝ) + 1 := by
    have := (hZ hz).2; rw [mem_closedBall, dist_zero_right] at this; linarith
  have hz'k : ‖zf a‖ ≤ (k : ℝ) + 1 := by
    have := (hZ hz').2; rw [mem_closedBall, dist_zero_right] at this; linarith
  have h1 := hsepZ _ (hZ hz').1 z (hZ hz).1 hz'k hzk hne
  have h2 : dist (zf a) z < 2 * θ := by
    have := dist_triangle_left (zf a) z a
    linarith
  linarith

/-- Uniqueness of the limit of `u j = w e^{ψ_j - c}` when `ψ_j → c`. -/
private theorem isInterpolatingWith_of_tendstoWeak_aux_limit {u : ℕ → ℂ} {ψ : ℕ → ℝ}
    {w L : ℂ} {c : ℝ} (hψ : Tendsto ψ atTop (𝓝 c))
    (hval : ∀ᶠ j in atTop, u j = w * (Real.exp (ψ j - c) : ℂ))
    (hu : Tendsto u atTop (𝓝 L)) : L = w := by
  have h2 : Tendsto (fun j ↦ w * (Real.exp (ψ j - c) : ℂ)) atTop
      (𝓝 (w * (Real.exp (c - c) : ℂ))) :=
    tendsto_const_nhds.mul (continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp (hψ.sub_const _)))
  rw [sub_self, Real.exp_zero, ofReal_one, mul_one] at h2
  exact tendsto_nhds_unique hu (h2.congr' (hval.mono fun j hj ↦ hj.symm))

/-- A lower bound `c ≤ ρ` on a disc gives separation `δ c` of a `δ`-`ρ`-separated set there. -/
private theorem isInterpolatingWith_of_tendstoWeak_aux_sep {μ : Measure ℂ} {Λ : Set ℂ}
    {δ c R : ℝ} (hδ : 0 < δ) (hsep : IsRhoSeparatedWith μ δ Λ)
    (hc : ∀ z ∈ closedBall (0 : ℂ) R, c ≤ massRadius μ z) {z z' : ℂ} (hz : z ∈ Λ) (hz' : z' ∈ Λ)
    (hzR : ‖z‖ ≤ R) (hne : z ≠ z') : δ * c ≤ dist z z' :=
  calc δ * c ≤ δ * max (massRadius μ z) (massRadius μ z') := by
        gcongr
        exact (hc z (by rwa [mem_closedBall, dist_zero_right])).trans (le_max_left _ _)
    _ ≤ dist z z' := hsep z hz z' hz' hne

/-- Choose a sequence `a j ∈ S j` within `θ j` of `z`, when this is possible eventually. -/
private theorem isInterpolatingWith_of_tendstoWeak_aux_seq {S : ℕ → Set ℂ} {θ : ℕ → ℝ} {z : ℂ}
    (h : ∀ᶠ j in atTop, ∃ a ∈ S j, dist a z < θ j) :
    ∃ a : ℕ → ℂ, ∀ᶠ j in atTop, a j ∈ S j ∧ dist (a j) z < θ j := by
  classical
  refine ⟨fun j ↦ if h : ∃ a ∈ S j, dist a z < θ j then h.choose else z, ?_⟩
  filter_upwards [h] with j hj
  simp only [hj, ↓reduceDIte]
  exact hj.choose_spec

/-- A sequence within `θ_{k_j} ≤ 1 / (k_j + 1)` of `z` converges to `z`. -/
private theorem isInterpolatingWith_of_tendstoWeak_aux_tendsto {a : ℕ → ℂ} {z : ℂ}
    {θ : ℕ → ℝ} {ks : ℕ → ℕ} (hks : Tendsto ks atTop atTop)
    (hθ1 : ∀ k, θ k ≤ 1 / ((k : ℝ) + 1)) (ha : ∀ᶠ j in atTop, dist (a j) z < θ (ks j)) :
    Tendsto a atTop (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 : Tendsto (fun j ↦ 1 / ((ks j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hks
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ h0
  filter_upwards [ha] with j hj
  exact hj.le.trans (hθ1 _)

/-- Rescaling identity for the transported data. -/
private theorem isInterpolatingWith_of_tendstoWeak_aux_norm {w : ℂ} {a b : ℝ} :
    ‖w * (Real.exp (a - b) : ℂ)‖ * Real.exp (-a) = ‖w‖ * Real.exp (-b) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc,
    ← Real.exp_add]
  congr 2
  ring

/-- Eventually `z ∈ Λ' ∩ D̄(0, k_j)` along a sequence `k_j → ∞`. -/
private theorem isInterpolatingWith_of_tendstoWeak_aux_mem {Λ' : Set ℂ} {z : ℂ} {ks : ℕ → ℕ}
    (hks : Tendsto ks atTop atTop) (hz : z ∈ Λ') :
    ∀ᶠ j in atTop, z ∈ Λ' ∩ closedBall (0 : ℂ) (ks j) := by
  filter_upwards [hks.eventually_ge_atTop ⌈‖z‖⌉₊] with j hj
  refine ⟨hz, ?_⟩
  rw [mem_closedBall, dist_zero_right]
  exact (Nat.le_ceil _).trans (by exact_mod_cast hj)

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
  have hθs : ∀ k, θ k ≤ s k / 3 := fun k ↦ min_le_left _ _
  have hθ1 : ∀ k, θ k ≤ 1 / ((k : ℝ) + 1) := fun k ↦ min_le_right _ _
  set Z : ℕ → Set ℂ := fun k ↦ Λ' ∩ closedBall 0 k
  -- `Λ'` is `2 s_k`-separated on `D̄(0, k + 1)`
  have hsepZ : ∀ k : ℕ, ∀ z ∈ Λ', ∀ z' ∈ Λ', ‖z‖ ≤ k + 1 → ‖z'‖ ≤ k + 1 → z ≠ z' →
      2 * s k ≤ dist z z' := by
    intro k z hz z' hz' hzk _ hne
    have := isInterpolatingWith_of_tendstoWeak_aux_sep hδ hsep' (hc' k) hz hz' hzk hne
    rw [hs]; linarith
  -- the eventual properties of `Λ_n`
  have hev : ∀ k : ℕ, ∀ᶠ n in atTop, (∀ z ∈ Z k, ∃ a ∈ Λs n, dist a z < θ k) ∧
      ∀ a ∈ Λs n, ∀ b ∈ Λs n, ‖a‖ ≤ k + 1 → ‖b‖ ≤ k + 1 → a ≠ b → s k ≤ dist a b := by
    intro k
    refine Eventually.and ?_ ?_
    · refine ((finite_inter_closedBall_zero hδ hμ' hsep' k).eventually_all).2 fun z hz ↦ ?_
      exact hlim.sets.1 z hz.1 (θ k) (by have := hspos k; positivity)
    · filter_upwards [hcn k] with n hn a ha b hb hak _ hab
      have := isInterpolatingWith_of_tendstoWeak_aux_sep hδ (hsep n) hn ha hb hak hab
      rw [hs]; linarith
  obtain ⟨ns, hns, hP⟩ := Filter.extraction_forall_of_eventually hev
  -- the transported data
  set C : ℕ → ℂ → Prop := fun k a ↦ ∃ z ∈ Z k, dist a z < θ k
  have hCex : ∀ k a, C k a → ∃ z, z ∈ Z k ∧ dist a z < θ k := fun k a ⟨z, hz, hd⟩ ↦ ⟨z, hz, hd⟩
  choose! zf hzfZ hzfd using hCex
  have hzf_spec : ∀ k a, C k a → zf k a ∈ Z k ∧ dist a (zf k a) < θ k := fun k a h ↦
    ⟨hzfZ k a h, hzfd k a h⟩
  set vk : ℕ → ℂ → ℂ := fun k a ↦
    if C k a then v (zf k a) * (Real.exp (φs (ns k) a - φ' (zf k a)) : ℂ) else 0 with hvk
  have hvk_norm : ∀ k a, C k a → ‖vk k a‖ * Real.exp (-φs (ns k) a) =
      ‖v (zf k a)‖ * Real.exp (-φ' (zf k a)) := fun k a h ↦ by
    simp only [hvk, h, ↓reduceIte]
    exact isInterpolatingWith_of_tendstoWeak_aux_norm
  have hCof : ∀ k a, vk k a ≠ 0 → C k a := fun k a hva ↦ by
    by_contra hn
    exact hva (by simp only [hvk, hn, ↓reduceIte])
  have hvk_le : ∀ k, seqNorm (φs (ns k)) p (Λs (ns k)) (vk k) ≤ V := fun k ↦
    isInterpolatingWith_of_tendstoWeak_aux_norm_le hp0 (hspos k) (hθs k) ((hθ1 k).trans (by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
      (Z := Z k) (fun z hz ↦ hz) (hzf_spec k) (hCof k) (hvk_norm k) (hP k).2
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
  have hJ : ∀ᶠ j in atTop, z ∈ Z (ks j) :=
    isInterpolatingWith_of_tendstoWeak_aux_mem hks_top hz
  obtain ⟨a, ha_spec⟩ := isInterpolatingWith_of_tendstoWeak_aux_seq
    (hJ.mono fun j hj ↦ (hP (ks j)).1 z hj)
  have hzf_eq : ∀ᶠ j in atTop, zf (ks j) (a j) = z := by
    filter_upwards [hJ, ha_spec] with j hj haj
    exact isInterpolatingWith_of_tendstoWeak_aux_zf_eq (hspos _) (hθs _) (fun z hz ↦ hz) hj
      haj.2 ⟨z, hj, haj.2⟩ (hzf_spec (ks j)) (hsepZ (ks j))
  have hat : Tendsto a atTop (𝓝 z) := isInterpolatingWith_of_tendstoWeak_aux_tendsto hks_top hθ1
    (ha_spec.mono fun j hj ↦ hj.2)
  have hval : ∀ᶠ j in atTop, fk (ks j) (a j) =
      v z * (Real.exp (φs (ns (ks j)) (a j) - φ' z) : ℂ) := by
    filter_upwards [ha_spec, hzf_eq, hJ] with j hj hzj hJj
    rw [hfki (ks j) (a j) hj.1]
    have hCa : C (ks j) (a j) := ⟨z, hJj, hj.2⟩
    simp only [hvk, hCa, ↓reduceIte, hzj]
  have hφconv : Tendsto (fun j ↦ φs (ns (ks j)) (a j)) atTop (𝓝 (φ' z)) :=
    (hlim'.comp hks_top).weight.tendsto_comp
      (continuous_of_isDoublingWeight hreg'.doublingWeight).continuousAt hat
  exact isInterpolatingWith_of_tendstoWeak_aux_limit hφconv hval
    (hconv.tendsto_comp hg.1.continuous.continuousAt hat)

end SampIntAux

end MMO
