/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Defs

/-!
# M01 (Foundations) — Normal families (Montel) and Arzelà–Ascoli

See `blueprint/M01_Foundations.md`, §8.  All proofs in this file are complete.  The file imports
`Defs.lean` only to inherit `Mathlib` (it uses none of the project definitions).

* `tendstoLocallyUniformlyOn_of_tendsto_of_lipschitz`: pointwise convergence plus local
  equi-Lipschitz bounds give locally uniform convergence (the common core of Montel and
  Arzelà–Ascoli).
* **Montel**: `exists_tendstoLocallyUniformlyOn_of_ultrafilter` (ultrafilter form, on an open
  set), `exists_holomorphic_clusterPt` (cluster point along any non-trivial filter),
  `exists_subseq_tendstoLocallyUniformly_of_differentiable` (sequences of entire functions), all
  with a continuous majorant; and the **locally bounded** forms (uniform bounds on compact sets,
  no majorant): `exists_tendstoLocallyUniformlyOn_of_ultrafilter_of_locallyBounded` (ultrafilter
  form, on an open set), `exists_subseq_tendstoLocallyUniformly_of_locallyBounded` (sequences of
  entire functions) and `exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall` (bounds on
  the discs `D̄(0, R)`).
* **Arzelà–Ascoli** for maps `ℂ → E` (`E` a proper normed group, e.g. `ℝ` or `ℂ`), pointwise
  bounded and locally equi-Lipschitz: `exists_tendstoLocallyUniformly_of_ultrafilter_of_lipschitz`
  (ultrafilter form) and `exists_subseq_tendstoLocallyUniformly_of_lipschitz` (sequences).

**Provenance.** `exists_tendstoLocallyUniformlyOn_of_ultrafilter` and
`exists_holomorphic_clusterPt` are copied from `OrtegaCerdaSeip/Bernstein/NormalFamily.lean` of
the companion project `../MR1682065` (commit `3ac0194`, same author, Apache-2.0; itself a copy of
`BOC.exists_holomorphic_clusterPt` of `../MR1340337`), namespace `OCS` → `MMO`.  The second half
of the original proof (pointwise limits + Lipschitz bounds ⇒ locally uniform limits) is factored
out as `tendstoLocallyUniformlyOn_of_tendsto_of_lipschitz`; the subsequence lemmas follow the
pattern of `OCS.MemBernstein.exists_subseq_tendstoLocallyUniformly`.
-/

open Metric Set Filter Topology

noncomputable section

namespace MMO

/-- A function that is Lipschitz on a ball around every point is continuous. -/
theorem continuous_of_forall_lipschitz_ball {E : Type*} [PseudoMetricSpace E] {f : ℂ → E}
    (h : ∀ x : ℂ, ∃ r > 0, ∃ L : ℝ, ∀ y ∈ ball x r, ∀ y' ∈ ball x r,
      dist (f y) (f y') ≤ L * dist y y') :
    Continuous f := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨r, hr, L, hL⟩ := h x
  have hLip : LipschitzOnWith L.toNNReal f (ball x r) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' ↦ (hL y hy y' hy').trans ?_
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) dist_nonneg
  exact hLip.continuousOn.continuousAt (ball_mem_nhds x hr)

/-- **Pointwise limits with local equi-Lipschitz bounds are locally uniform.**  If `F i → H`
pointwise on the open set `U` along a non-trivial filter, and every point of `U` has a ball on
which all the `F i` are `L`-Lipschitz (same `L`), then `F i → H` locally uniformly on `U`. -/
theorem tendstoLocallyUniformlyOn_of_tendsto_of_lipschitz {ι E : Type*} [PseudoMetricSpace E]
    {l : Filter ι} [l.NeBot] {U : Set ℂ} (hU : IsOpen U) {F : ι → ℂ → E} {H : ℂ → E}
    (hlim : ∀ z ∈ U, Tendsto (fun i ↦ F i z) l (𝓝 (H z)))
    (hlip : ∀ x ∈ U, ∃ r > 0, ∃ L : ℝ, ∀ i, ∀ y ∈ ball x r, ∀ y' ∈ ball x r,
      dist (F i y) (F i y') ≤ L * dist y y') :
    TendstoLocallyUniformlyOn F H l U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨r₁, hr₁, L, hL⟩ := hlip x hx
  obtain ⟨r₂, hr₂, hr₂U⟩ := Metric.isOpen_iff.1 hU x hx
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hbr : ball x r ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hr₂U
  have hbr₁ : ball x r ⊆ ball x r₁ := ball_subset_ball (min_le_left _ _)
  set L' := max L 0
  have hL'0 : 0 ≤ L' := le_max_right _ _
  -- uniform Lipschitz bounds on `ball x r`, for the `F i` and for the limit `H`
  have hlipF : ∀ i, ∀ y ∈ ball x r, ∀ y' ∈ ball x r, dist (F i y) (F i y') ≤ L' * dist y y' :=
    fun i y hy y' hy' ↦ (hL i y (hbr₁ hy) y' (hbr₁ hy')).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  have hlipH : ∀ y ∈ ball x r, ∀ y' ∈ ball x r, dist (H y) (H y') ≤ L' * dist y y' := by
    intro y hy y' hy'
    have ht := (hlim y (hbr hy)).dist (hlim y' (hbr hy'))
    exact le_of_tendsto ht (Filter.Eventually.of_forall fun i ↦ hlipF i y hy y' hy')
  -- a finite `δ`-net of `closedBall x (r / 2)`
  set δ := ε / (3 * (L' + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hLδ : L' * δ ≤ ε / 3 := by
    have e : L' * δ = ε / 3 * (L' / (L' + 1)) := by
      rw [hδdef]; field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  obtain ⟨T, hTs, hTf, hcover⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall x (r / 2)) hδ
  have hTr : ∀ y ∈ T, y ∈ ball x r := fun y hy ↦
    closedBall_subset_ball (by linarith) (hTs hy)
  have hev : ∀ᶠ i in l, ∀ y ∈ T, dist (H y) (F i y) < ε / 3 := by
    rw [hTf.eventually_all]
    intro y hy
    filter_upwards [Metric.tendsto_nhds.1 (hlim y (hbr (hTr y hy))) (ε / 3) (by positivity)]
      with i hi
    rwa [dist_comm]
  refine ⟨ball x (r / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity)), ?_⟩
  filter_upwards [hev] with i hi y hy
  obtain ⟨y₀, hy₀T, hyy₀⟩ : ∃ y₀ ∈ T, y ∈ ball y₀ δ := by
    simpa using hcover (ball_subset_closedBall hy)
  have hyr : y ∈ ball x r := ball_subset_ball (by linarith) hy
  have hy₀r := hTr y₀ hy₀T
  have hd : dist y y₀ < δ := hyy₀
  have hd' : dist y₀ y < δ := by rw [dist_comm]; exact hyy₀
  have e1 : dist (H y) (H y₀) ≤ ε / 3 :=
    calc dist (H y) (H y₀) ≤ L' * dist y y₀ := hlipH y hyr y₀ hy₀r
      _ ≤ L' * δ := by gcongr
      _ ≤ ε / 3 := hLδ
  have e3 : dist (F i y₀) (F i y) ≤ ε / 3 :=
    calc dist (F i y₀) (F i y) ≤ L' * dist y₀ y := hlipF i y₀ hy₀r y hyr
      _ ≤ L' * δ := by gcongr
      _ ≤ ε / 3 := hLδ
  have e2 := hi y₀ hy₀T
  calc dist (H y) (F i y) ≤ dist (H y) (H y₀) + dist (H y₀) (F i y₀) + dist (F i y₀) (F i y) :=
        dist_triangle4 _ _ _ _
    _ < ε := by linarith

/-! ## Montel's theorem -/

/-- **Montel, ultrafilter form** (copied from
`OCS.exists_tendstoLocallyUniformlyOn_of_ultrafilter`):
a family of holomorphic functions on `U` bounded by a continuous function converges locally
uniformly on `U` along any ultrafilter, to a holomorphic function with the same bound. -/
theorem exists_tendstoLocallyUniformlyOn_of_ultrafilter {ι : Type*} (𝒰 : Ultrafilter ι)
    {U : Set ℂ} (hU : IsOpen U) {F : ι → ℂ → ℂ} (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    {M : ℂ → ℝ} (hM : ContinuousOn M U) (hFM : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ M z) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧ (∀ z ∈ U, ‖H z‖ ≤ M z) ∧
      TendstoLocallyUniformlyOn F H (𝒰 : Filter ι) U := by
  classical
  -- pointwise limits along the ultrafilter
  have hlim : ∀ z ∈ U, ∃ x : ℂ, ‖x‖ ≤ M z ∧ Tendsto (fun i ↦ F i z) (𝒰 : Filter ι) (𝓝 x) := by
    intro z hz
    obtain ⟨x, hx, hle⟩ := (isCompact_closedBall (0 : ℂ) (M z)).ultrafilter_le_nhds'
      (Ultrafilter.map (fun i ↦ F i z) 𝒰)
      (Ultrafilter.mem_map.2 (Filter.univ_mem' fun i ↦ by
        simpa [mem_closedBall_zero_iff] using hFM i z hz))
    exact ⟨x, by simpa [mem_closedBall_zero_iff] using hx, hle⟩
  choose! H hHM hHt using hlim
  -- local equi-Lipschitz bounds from the Cauchy estimates
  have hlip : ∀ x ∈ U, ∃ r > 0, ∃ L : ℝ, ∀ i, ∀ y ∈ ball x r, ∀ y' ∈ ball x r,
      dist (F i y) (F i y') ≤ L * dist y y' := by
    intro x hx
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x hx
    set r := R / 3 with hrdef
    have hr : 0 < r := by positivity
    have hcl : closedBall x (2 * r) ⊆ U :=
      (closedBall_subset_ball (by rw [hrdef]; linarith)).trans hRU
    have hbr : ball x r ⊆ U := (ball_subset_ball (by rw [hrdef]; linarith)).trans hRU
    obtain ⟨C, hC⟩ := (isCompact_closedBall x (2 * r)).exists_bound_of_continuousOn (hM.mono hcl)
    have hderiv : ∀ i, ∀ y ∈ ball x r, ‖deriv (F i) y‖ ≤ C / r := by
      intro i y hy
      have hsub : closedBall y r ⊆ closedBall x (2 * r) := by
        intro w hw
        rw [mem_closedBall] at hw ⊢
        rw [mem_ball] at hy
        linarith [dist_triangle w y x]
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
        ((hF i).diffContOnCl_ball (hsub.trans hcl)) (fun w hw ↦ ?_)
      have hw' : w ∈ closedBall x (2 * r) := hsub (sphere_subset_closedBall hw)
      have h1 := hC w hw'
      rw [Real.norm_eq_abs] at h1
      exact (hFM i w (hcl hw')).trans ((le_abs_self _).trans h1)
    refine ⟨r, hr, C / r, fun i y hy y' hy' ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_ball x r).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ (hF i).differentiableAt (hU.mem_nhds (hbr hz))) (hderiv i) hy' hy
  have hTLU : TendstoLocallyUniformlyOn F H (𝒰 : Filter ι) U :=
    tendstoLocallyUniformlyOn_of_tendsto_of_lipschitz hU hHt hlip
  exact ⟨H, hTLU.differentiableOn (Filter.Eventually.of_forall hF) hU, hHM, hTLU⟩

/-- **Normal families** (Montel; copied from `OCS.exists_holomorphic_clusterPt`): a family of
holomorphic functions on `U` bounded by a continuous function has, along any non-trivial filter, a
holomorphic cluster point (pointwise), with the same bound. -/
theorem exists_holomorphic_clusterPt {ι : Type*} {l : Filter ι} [l.NeBot] {U : Set ℂ}
    (hU : IsOpen U) {F : ι → ℂ → ℂ} (hF : ∀ i, DifferentiableOn ℂ (F i) U) {M : ℂ → ℝ}
    (hM : ContinuousOn M U) (hFM : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ M z) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧ (∀ z ∈ U, ‖H z‖ ≤ M z) ∧
      ∀ z ∈ U, ∀ ε > 0, ∃ᶠ i in l, ‖F i z - H z‖ < ε := by
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le l
  obtain ⟨H, hHd, hHM, hTLU⟩ := exists_tendstoLocallyUniformlyOn_of_ultrafilter 𝒰 hU hF hM hFM
  refine ⟨H, hHd, hHM, fun z hz ε hε ↦ ?_⟩
  have h1 : ∀ᶠ i in (𝒰 : Filter ι), ‖F i z - H z‖ < ε := by
    filter_upwards [Metric.tendsto_nhds.1 (hTLU.tendsto_at hz) ε hε] with i hi
    rwa [dist_eq_norm] at hi
  exact h1.frequently.filter_mono h𝒰

/-- **Montel, sequential form, entire functions**: a sequence of entire functions bounded by a
continuous function has a subsequence converging locally uniformly on `ℂ` to an entire function
with the same bound. -/
theorem exists_subseq_tendstoLocallyUniformly_of_differentiable {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n)) {M : ℂ → ℝ} (hM : Continuous M)
    (hFM : ∀ n z, ‖F n z‖ ≤ M z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z, ‖f z‖ ≤ M z) ∧
      TendstoLocallyUniformly (fun n ↦ F (φ n)) f atTop := by
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨f, hfd, hfM, hT⟩ := exists_tendstoLocallyUniformlyOn_of_ultrafilter 𝒰 isOpen_univ
    (fun n ↦ (hF n).differentiableOn) hM.continuousOn (fun n z _ ↦ hFM n z)
  have hfd' : Differentiable ℂ f := differentiableOn_univ.1 hfd
  let u : ℕ → C(ℂ, ℂ) := fun n ↦ ⟨F n, (hF n).continuous⟩
  let f' : C(ℂ, ℂ) := ⟨f, hfd'.continuous⟩
  have hu : Tendsto u (𝒰 : Filter ℕ) (𝓝 f') :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 (tendstoLocallyUniformlyOn_univ.1 hT)
  have hcl : MapClusterPt f' atTop u := (ClusterPt.of_le_nhds hu).mono (map_mono h𝒰)
  obtain ⟨ψ, hψ, hψt⟩ := hcl.tendsto_subseq
  exact ⟨ψ, hψ, f, hfd', fun z ↦ hfM z (mem_univ z),
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hψt⟩

/-- **Montel, locally bounded form, ultrafilter version**: a family of holomorphic functions on
the open set `U` that is uniformly bounded on every compact subset of `U` converges locally
uniformly on `U` along any ultrafilter, to a holomorphic function.  (No continuous majorant is
needed: this is the form used for weak limits with varying weights, `|f_n| ≤ C e^{φ_n}`.) -/
theorem exists_tendstoLocallyUniformlyOn_of_ultrafilter_of_locallyBounded {ι : Type*}
    (𝒰 : Ultrafilter ι) {U : Set ℂ} (hU : IsOpen U) {F : ι → ℂ → ℂ}
    (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    (hbd : ∀ K ⊆ U, IsCompact K → ∃ B : ℝ, ∀ i, ∀ z ∈ K, ‖F i z‖ ≤ B) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧ TendstoLocallyUniformlyOn F H (𝒰 : Filter ι) U := by
  classical
  -- pointwise limits along the ultrafilter (bound on the compact set `{z}`)
  have hlim : ∀ z ∈ U, ∃ x : ℂ, Tendsto (fun i ↦ F i z) (𝒰 : Filter ι) (𝓝 x) := by
    intro z hz
    obtain ⟨B, hB⟩ := hbd {z} (singleton_subset_iff.2 hz) isCompact_singleton
    obtain ⟨x, -, hle⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds'
      (Ultrafilter.map (fun i ↦ F i z) 𝒰)
      (Ultrafilter.mem_map.2 (Filter.univ_mem' fun i ↦ by
        simpa [mem_closedBall_zero_iff] using hB i z (mem_singleton z)))
    exact ⟨x, hle⟩
  choose! H hHt using hlim
  -- local equi-Lipschitz bounds from the Cauchy estimates (bound on a compact disc in `U`)
  have hlip : ∀ x ∈ U, ∃ r > 0, ∃ L : ℝ, ∀ i, ∀ y ∈ ball x r, ∀ y' ∈ ball x r,
      dist (F i y) (F i y') ≤ L * dist y y' := by
    intro x hx
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x hx
    set r := R / 3 with hrdef
    have hr : 0 < r := by positivity
    have hcl : closedBall x (2 * r) ⊆ U :=
      (closedBall_subset_ball (by rw [hrdef]; linarith)).trans hRU
    have hbr : ball x r ⊆ U := (ball_subset_ball (by rw [hrdef]; linarith)).trans hRU
    obtain ⟨C, hC⟩ := hbd _ hcl (isCompact_closedBall x (2 * r))
    have hderiv : ∀ i, ∀ y ∈ ball x r, ‖deriv (F i) y‖ ≤ C / r := by
      intro i y hy
      have hsub : closedBall y r ⊆ closedBall x (2 * r) := by
        intro w hw
        rw [mem_closedBall] at hw ⊢
        rw [mem_ball] at hy
        linarith [dist_triangle w y x]
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
        ((hF i).diffContOnCl_ball (hsub.trans hcl))
        (fun w hw ↦ hC i w (hsub (sphere_subset_closedBall hw)))
    refine ⟨r, hr, C / r, fun i y hy y' hy' ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_ball x r).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ (hF i).differentiableAt (hU.mem_nhds (hbr hz))) (hderiv i) hy' hy
  have hTLU : TendstoLocallyUniformlyOn F H (𝒰 : Filter ι) U :=
    tendstoLocallyUniformlyOn_of_tendsto_of_lipschitz hU hHt hlip
  exact ⟨H, hTLU.differentiableOn (Filter.Eventually.of_forall hF) hU, hTLU⟩

/-- **Montel, locally bounded form, sequences of entire functions**: a sequence of entire
functions that is uniformly bounded on every compact set has a subsequence converging locally
uniformly on `ℂ` to an entire function. -/
theorem exists_subseq_tendstoLocallyUniformly_of_locallyBounded {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n))
    (hbd : ∀ K : Set ℂ, IsCompact K → ∃ B : ℝ, ∀ n, ∀ z ∈ K, ‖F n z‖ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      TendstoLocallyUniformly (fun n ↦ F (φ n)) f atTop := by
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨f, hfd, hT⟩ := exists_tendstoLocallyUniformlyOn_of_ultrafilter_of_locallyBounded 𝒰
    isOpen_univ (fun n ↦ (hF n).differentiableOn) (fun K _ hK ↦ hbd K hK)
  have hfd' : Differentiable ℂ f := differentiableOn_univ.1 hfd
  let u : ℕ → C(ℂ, ℂ) := fun n ↦ ⟨F n, (hF n).continuous⟩
  let f' : C(ℂ, ℂ) := ⟨f, hfd'.continuous⟩
  have hu : Tendsto u (𝒰 : Filter ℕ) (𝓝 f') :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 (tendstoLocallyUniformlyOn_univ.1 hT)
  have hcl : MapClusterPt f' atTop u := (ClusterPt.of_le_nhds hu).mono (map_mono h𝒰)
  obtain ⟨ψ, hψ, hψt⟩ := hcl.tendsto_subseq
  exact ⟨ψ, hψ, f, hfd', ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hψt⟩

/-- **Montel, sequential form with bounds on discs** (convenience version, the hypothesis form of
M07): a sequence of entire functions that is uniformly bounded on every disc `D̄(0, R)` has a
subsequence converging locally uniformly on `ℂ` to an entire function. -/
theorem exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n))
    (hbd : ∀ R : ℝ, ∃ B : ℝ, ∀ n, ∀ z ∈ closedBall (0 : ℂ) R, ‖F n z‖ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      TendstoLocallyUniformly (fun n ↦ F (φ n)) f atTop := by
  refine exists_subseq_tendstoLocallyUniformly_of_locallyBounded hF fun K hK ↦ ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨B, hB⟩ := hbd R
  exact ⟨B, fun n z hz ↦ hB n z (hR hz)⟩

/-! ## Arzelà–Ascoli -/

/-- **Arzelà–Ascoli, ultrafilter form.**  A pointwise bounded, locally equi-Lipschitz family of
maps `ℂ → E` (`E` a proper normed group, e.g. `ℝ` or `ℂ`) converges locally uniformly along any
ultrafilter, to a continuous limit. -/
theorem exists_tendstoLocallyUniformly_of_ultrafilter_of_lipschitz {ι E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] (𝒰 : Ultrafilter ι) {F : ι → ℂ → E}
    (hbd : ∀ z, ∃ B : ℝ, ∀ i, ‖F i z‖ ≤ B)
    (hlip : ∀ x : ℂ, ∃ r > 0, ∃ L : ℝ, ∀ i, ∀ y ∈ ball x r, ∀ y' ∈ ball x r,
      dist (F i y) (F i y') ≤ L * dist y y') :
    ∃ H : ℂ → E, Continuous H ∧ TendstoLocallyUniformly F H (𝒰 : Filter ι) := by
  classical
  have hlim : ∀ z, ∃ x : E, Tendsto (fun i ↦ F i z) (𝒰 : Filter ι) (𝓝 x) := by
    intro z
    obtain ⟨B, hB⟩ := hbd z
    obtain ⟨x, -, hle⟩ := (isCompact_closedBall (0 : E) B).ultrafilter_le_nhds'
      (Ultrafilter.map (fun i ↦ F i z) 𝒰)
      (Ultrafilter.mem_map.2 (Filter.univ_mem' fun i ↦ by
        simpa [mem_closedBall_zero_iff] using hB i))
    exact ⟨x, hle⟩
  choose H hHt using hlim
  have hT : TendstoLocallyUniformlyOn F H (𝒰 : Filter ι) univ :=
    tendstoLocallyUniformlyOn_of_tendsto_of_lipschitz isOpen_univ (fun z _ ↦ hHt z)
      (fun x _ ↦ hlip x)
  have hT' : TendstoLocallyUniformly F H (𝒰 : Filter ι) := tendstoLocallyUniformlyOn_univ.1 hT
  have hFc : ∀ i, Continuous (F i) := fun i ↦ continuous_of_forall_lipschitz_ball fun x ↦ by
    obtain ⟨r, hr, L, hL⟩ := hlip x
    exact ⟨r, hr, L, hL i⟩
  exact ⟨H, hT'.continuous (Filter.Eventually.of_forall hFc).frequently, hT'⟩

/-- **Arzelà–Ascoli, sequential form.**  A pointwise bounded, locally equi-Lipschitz sequence of
maps `ℂ → E` (`E` a proper normed group, e.g. `ℝ`) has a subsequence converging locally uniformly
on `ℂ` to a continuous function. -/
theorem exists_subseq_tendstoLocallyUniformly_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {F : ℕ → ℂ → E} (hbd : ∀ z, ∃ B : ℝ, ∀ n, ‖F n z‖ ≤ B)
    (hlip : ∀ x : ℂ, ∃ r > 0, ∃ L : ℝ, ∀ n, ∀ y ∈ ball x r, ∀ y' ∈ ball x r,
      dist (F n y) (F n y') ≤ L * dist y y') :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℂ → E, Continuous g ∧
      TendstoLocallyUniformly (fun n ↦ F (φ n)) g atTop := by
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨g, hgc, hT⟩ := exists_tendstoLocallyUniformly_of_ultrafilter_of_lipschitz 𝒰 hbd hlip
  have hFc : ∀ n, Continuous (F n) := fun n ↦ continuous_of_forall_lipschitz_ball fun x ↦ by
    obtain ⟨r, hr, L, hL⟩ := hlip x
    exact ⟨r, hr, L, hL n⟩
  let u : ℕ → C(ℂ, E) := fun n ↦ ⟨F n, hFc n⟩
  let g' : C(ℂ, E) := ⟨g, hgc⟩
  have hu : Tendsto u (𝒰 : Filter ℕ) (𝓝 g') :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 hT
  have hcl : MapClusterPt g' atTop u := (ClusterPt.of_le_nhds hu).mono (map_mono h𝒰)
  obtain ⟨ψ, hψ, hψt⟩ := hcl.tendsto_subseq
  exact ⟨ψ, hψ, g, hgc, ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hψt⟩

/-- **Arzelà–Ascoli, sequential form with bounds on discs** (convenience version): if on every
disc `D̄(0, R)` the `F n` are uniformly bounded and uniformly Lipschitz, a subsequence converges
locally uniformly to a continuous function. -/
theorem exists_subseq_tendstoLocallyUniformly_of_lipschitz_closedBall {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] {F : ℕ → ℂ → E}
    (hbd : ∀ R : ℝ, ∃ B : ℝ, ∀ n, ∀ z ∈ closedBall (0 : ℂ) R, ‖F n z‖ ≤ B)
    (hlip : ∀ R : ℝ, ∃ L : ℝ, ∀ n, ∀ y ∈ closedBall (0 : ℂ) R, ∀ y' ∈ closedBall (0 : ℂ) R,
      dist (F n y) (F n y') ≤ L * dist y y') :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℂ → E, Continuous g ∧
      TendstoLocallyUniformly (fun n ↦ F (φ n)) g atTop := by
  refine exists_subseq_tendstoLocallyUniformly_of_lipschitz (fun z ↦ ?_) (fun x ↦ ?_)
  · obtain ⟨B, hB⟩ := hbd ‖z‖
    exact ⟨B, fun n ↦ hB n z (by simp)⟩
  · obtain ⟨L, hL⟩ := hlip (‖x‖ + 1)
    have hsub : ball x 1 ⊆ closedBall (0 : ℂ) (‖x‖ + 1) := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      rw [mem_closedBall, dist_zero_right]
      calc ‖y‖ = ‖x + (y - x)‖ := by rw [add_sub_cancel]
        _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
        _ ≤ ‖x‖ + 1 := by linarith
    exact ⟨1, one_pos, L, fun n y hy y' hy' ↦ hL n y (hsub hy) y' (hsub hy')⟩

end MMO
