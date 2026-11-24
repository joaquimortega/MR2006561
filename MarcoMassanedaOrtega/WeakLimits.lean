import MarcoMassanedaOrtega.Translations
import MarcoMassanedaOrtega.Corona
import MarcoMassanedaOrtega.Local
import MarcoMassanedaOrtega.Foundations.NormalFamily

/-!
# M12 — Weak limits (paper, §3.5, pp. 888–890)

Blueprint: `blueprint/M12_WeakLimits.md`.

* Definition 6 (compactwise convergence `Λ_n ⇀ Λ*`), in the pointwise form
  `TendstoCompactwise`, and its equivalence with the printed form (Hausdorff distance of
  `(Q_j ∩ K) ∪ ∂K`), `definition6_iff`.
* Weak convergence of triples `(Λ_n, φ_n, w_n) → (Λ*, φ*, w*)`, `TendstoWeak`: sets converge
  compactwise, weights and Laplacian densities converge locally uniformly.
* Definition 7 (`IsWeakLimitSet`) and the set `W(Λ, φ)` of weak limits (`IsWeakLimit`): limits of
  translates `φ ∘ τ_{x_n} - Re H_n` (`H_n` entire; blueprint §3.2).
* Translates are M11's objects with the standard scale `s = ρ(x)`: `τ_x = tau x (ρ x)`,
  `Λ_x = tau x (ρ x) ⁻¹' Λ`, `w_x = pullbackDensity w x (ρ x)`, `T f = transOp x (ρ x) H f`.  The
  wrappers `IsRegularWeight.transl`, `massRadius_translDensity`, `fockNorm_transl`, … restate
  M11's Lemmas 22–23 for the measure `densityMeasure w_x` (M11 states them for `pullback μ x s`).
* Lemma 24 (compactness of normalised regular weights, for an arbitrary sequence of regular
  weights with fixed constants, and for translates), Corollary 25, Lemma 26 (densities).
* The toolbox used in §4: convergence of `ρ`, regularity and separation of limits, sums over
  compacts, normal families for varying weights.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

variable {ι : Type*}

/-! ## Two facts on locally uniform convergence -/

/-- Reindexing a locally uniform convergence along `k` with `Tendsto k l' l` (Mathlib's
`TendstoLocallyUniformly.comp` composes in the space variable). -/
private theorem TendstoLocallyUniformly.reindex {α β : Type*} [TopologicalSpace α] [UniformSpace β]
    {ι' : Type*} {F : ι → α → β} {f : α → β} {l : Filter ι} (h : TendstoLocallyUniformly F f l)
    {k : ι' → ι} {l' : Filter ι'} (hk : Tendsto k l' l) :
    TendstoLocallyUniformly (F ∘ k) f l' := fun u hu x ↦
  let ⟨t, ht, h'⟩ := h u hu x
  ⟨t, ht, hk.eventually h'⟩

/-- Pointwise convergence from locally uniform convergence. -/
private theorem TendstoLocallyUniformly.tendsto_apply {α β : Type*} [TopologicalSpace α]
    [UniformSpace β] {F : ι → α → β} {f : α → β} {l : Filter ι}
    (h : TendstoLocallyUniformly F f l) (z : α) : Tendsto (fun i ↦ F i z) l (𝓝 (f z)) :=
  (h.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ z)

/-! ## Definition 6: compactwise convergence of sets -/

/-- **Definition 6** (p. 888), pointwise form: `Λs i ⇀ Λ'` along `l`.
(W1) every point of `Λ'` is eventually approximated by points of `Λs i`;
(W2) on every disc `‖a‖ ≤ R`, eventually every point of `Λs i` is close to `Λ'`.
Equivalent to the printed definition (`definition6_iff`). -/
def TendstoCompactwise (Λs : ι → Set ℂ) (l : Filter ι) (Λ' : Set ℂ) : Prop :=
  (∀ z ∈ Λ', ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∃ a ∈ Λs i, dist a z < ε) ∧
    ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ a ∈ Λs i, ‖a‖ ≤ R → ∃ z ∈ Λ', dist a z < ε

/-- **Definition 6 as printed** (p. 888): `Q_j ⇀ Q` iff for every compact `K`,
`(Q_j ∩ K) ∪ ∂K → (Q ∩ K) ∪ ∂K` in the Hausdorff distance (the paper's "Fréchet distance"). -/
theorem definition6_iff (Λs : ι → Set ℂ) (l : Filter ι) (Λ' : Set ℂ) :
    TendstoCompactwise Λs l Λ' ↔ ∀ K : Set ℂ, IsCompact K →
      Tendsto (fun i ↦ hausdorffDist (Λs i ∩ K ∪ frontier K) (Λ' ∩ K ∪ frontier K)) l (𝓝 0) := by
  constructor
  · intro h K hK
    have hKu : K ≠ univ := fun hK' ↦ noncompact_univ ℂ (hK' ▸ hK)
    -- segment fact: a point of `K` is within `dist y y'` of `∂K` if `y' ∉ K`
    have hseg : ∀ y ∈ K, ∀ y' ∉ K, ∃ u ∈ frontier K, dist y u ≤ dist y y' := fun y hy y' hy' ↦ by
      obtain ⟨u, hu, hdu⟩ := exists_mem_frontier_infDist_compl_eq_dist hy hKu
      exact ⟨u, hu, hdu ▸ infDist_le_dist_of_mem hy'⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨t, htK, htfin, hcov⟩ :=
      finite_approx_of_totallyBounded (hK.totallyBounded.subset inter_subset_right) (ε / 4)
        (by positivity)
    filter_upwards [h.2 R (ε / 2) (half_pos hε),
      (Filter.eventually_all_finite htfin).2 fun y hy ↦ h.1 y (htK hy).1 (ε / 4) (by positivity)]
      with i h1 h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]
    refine lt_of_le_of_lt (hausdorffDist_le_of_infDist (half_pos hε).le (fun x hx ↦ ?_)
      (fun x hx ↦ ?_)) (half_lt_self hε)
    · rcases hx with ⟨hxΛ, hxK⟩ | hx
      · obtain ⟨z, hz, hxz⟩ := h1 x hxΛ (mem_closedBall_zero_iff.1 (hR hxK))
        by_cases hzK : z ∈ K
        · exact (infDist_le_dist_of_mem (mem_union_left _ (mem_inter hz hzK))).trans hxz.le
        · obtain ⟨u, hu, hxu⟩ := hseg x hxK z hzK
          exact (infDist_le_dist_of_mem (mem_union_right _ hu)).trans (hxu.trans hxz.le)
      · exact (infDist_zero_of_mem (mem_union_right _ hx)).le.trans (half_pos hε).le
    · rcases hx with ⟨hxΛ, hxK⟩ | hx
      · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov ⟨hxΛ, hxK⟩)
        obtain ⟨a, ha, had⟩ := h2 y hy
        have hxa : dist x a < ε / 2 := by
          rw [mem_ball] at hxy
          linarith [dist_triangle_right x a y]
        by_cases haK : a ∈ K
        · exact (infDist_le_dist_of_mem (mem_union_left _ (mem_inter ha haK))).trans hxa.le
        · obtain ⟨u, hu, hxu⟩ := hseg x hxK a haK
          exact (infDist_le_dist_of_mem (mem_union_right _ hu)).trans (hxu.trans hxa.le)
      · exact (infDist_zero_of_mem (mem_union_right _ hx)).le.trans (half_pos hε).le
  · intro h
    -- the sets attached to a closed disc are nonempty and bounded
    have hfin : ∀ (c : ℂ) (ρ : ℝ), 0 ≤ ρ → ∀ i, hausdorffEDist
        (Λs i ∩ closedBall c ρ ∪ frontier (closedBall c ρ))
        (Λ' ∩ closedBall c ρ ∪ frontier (closedBall c ρ)) ≠ ⊤ := fun c ρ hρ i ↦ by
      have hne : (frontier (closedBall c ρ)).Nonempty := by
        rw [frontier_closedBall']; exact NormedSpace.sphere_nonempty.2 hρ
      have hsub : ∀ T : Set ℂ, T ∩ closedBall c ρ ∪ frontier (closedBall c ρ) ⊆
          closedBall c ρ := fun T ↦
        union_subset inter_subset_right (frontier_subset_closure.trans
          isClosed_closedBall.closure_subset)
      exact hausdorffEDist_ne_top_of_nonempty_of_bounded (hne.mono subset_union_right)
        (hne.mono subset_union_right) (isBounded_closedBall.subset (hsub _))
        (isBounded_closedBall.subset (hsub _))
    refine ⟨fun z hz ε hε ↦ ?_, fun R ε hε ↦ ?_⟩
    · have hT := (Metric.tendsto_nhds.1 (h _ (isCompact_closedBall z (ε / 2)))) (ε / 4)
        (by positivity)
      filter_upwards [hT] with i hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg] at hi
      obtain ⟨y, hy, hzy⟩ := exists_dist_lt_of_hausdorffDist_lt'
        (mem_union_left _ (mem_inter hz (mem_closedBall_self (by positivity)))) hi
        (hfin z _ (by positivity) i)
      rcases hy with ⟨hyΛ, -⟩ | hy
      · exact ⟨y, hyΛ, by linarith⟩
      · rw [frontier_closedBall', mem_sphere] at hy
        linarith
    · set R' := max R 0 with hR'
      have hT := (Metric.tendsto_nhds.1 (h _ (isCompact_closedBall (0 : ℂ) (R' + 1))))
        (min ε 1) (lt_min hε one_pos)
      filter_upwards [hT] with i hi a ha haR
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg] at hi
      have haK : a ∈ closedBall (0 : ℂ) (R' + 1) :=
        mem_closedBall_zero_iff.2 (by linarith [le_max_left R 0])
      obtain ⟨y, hy, hay⟩ := exists_dist_lt_of_hausdorffDist_lt
        (mem_union_left _ (mem_inter ha haK)) hi
        (hfin 0 _ (by positivity) i)
      rcases hy with ⟨hyΛ, -⟩ | hy
      · exact ⟨y, hyΛ, hay.trans_le (min_le_left _ _)⟩
      · rw [frontier_closedBall', mem_sphere_zero_iff_norm] at hy
        have h1 := norm_le_norm_add_norm_sub' y a
        rw [← dist_eq_norm, dist_comm] at h1
        linarith [min_le_right ε 1, le_max_left R 0]

theorem TendstoCompactwise.comp {ι' : Type*} {Λs : ι → Set ℂ} {l : Filter ι} {Λ' : Set ℂ}
    (h : TendstoCompactwise Λs l Λ') {k : ι' → ι} {l' : Filter ι'} (hk : Tendsto k l' l) :
    TendstoCompactwise (Λs ∘ k) l' Λ' :=
  ⟨fun z hz ε hε ↦ hk.eventually (h.1 z hz ε hε), fun R ε hε ↦ hk.eventually (h.2 R ε hε)⟩

theorem TendstoCompactwise.union {Λs Λs' : ι → Set ℂ} {l : Filter ι} {Λ' Λ'' : Set ℂ}
    (h : TendstoCompactwise Λs l Λ') (h' : TendstoCompactwise Λs' l Λ'') :
    TendstoCompactwise (fun i ↦ Λs i ∪ Λs' i) l (Λ' ∪ Λ'') := by
  refine ⟨fun z hz ε hε ↦ ?_, fun R ε hε ↦ ?_⟩
  · rcases hz with hz | hz
    · exact (h.1 z hz ε hε).mono fun i ⟨a, ha, hd⟩ ↦ ⟨a, Or.inl ha, hd⟩
    · exact (h'.1 z hz ε hε).mono fun i ⟨a, ha, hd⟩ ↦ ⟨a, Or.inr ha, hd⟩
  · filter_upwards [h.2 R ε hε, h'.2 R ε hε] with i h1 h2 a ha haR
    rcases ha with ha | ha
    · obtain ⟨z, hz, hd⟩ := h1 a ha haR
      exact ⟨z, Or.inl hz, hd⟩
    · obtain ⟨z, hz, hd⟩ := h2 a ha haR
      exact ⟨z, Or.inr hz, hd⟩

/-- **Compactness for sets** (Blaschke–Fell): every sequence of subsets of `ℂ` has a compactwise
convergent subsequence, with a closed limit. -/
theorem exists_subseq_tendstoCompactwise (Λs : ℕ → Set ℂ) :
    ∃ (ns : ℕ → ℕ) (Λ' : Set ℂ), StrictMono ns ∧ IsClosed Λ' ∧
      TendstoCompactwise (Λs ∘ ns) atTop Λ' := by
  classical
  -- truncated distance functions
  set d : ℕ → ℂ → ℝ := fun n z ↦ if (Λs n).Nonempty then min 1 (infDist z (Λs n)) else 1
    with hd
  have hd0 : ∀ n z, 0 ≤ d n z := fun n z ↦ by
    simp only [hd]; split_ifs
    · exact le_min zero_le_one infDist_nonneg
    · exact zero_le_one
  have hd1 : ∀ n z, d n z ≤ 1 := fun n z ↦ by
    simp only [hd]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hdlip : ∀ n y y', |d n y - d n y'| ≤ dist y y' := fun n y y' ↦ by
    simp only [hd]; split_ifs
    · refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
      have h1 := infDist_le_infDist_add_dist (x := y) (y := y') (s := Λs n)
      have h2 := infDist_le_infDist_add_dist (x := y') (y := y) (s := Λs n)
      rw [dist_comm] at h2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · simp
  have hdlt : ∀ n z t, t ≤ 1 → d n z < t → ∃ a ∈ Λs n, dist a z < t := fun n z t ht hlt ↦ by
    simp only [hd] at hlt
    split_ifs at hlt with hne
    · rcases min_lt_iff.1 hlt with h | h
      · linarith
      · obtain ⟨a, ha, had⟩ := (infDist_lt_iff hne).1 h
        exact ⟨a, ha, by rwa [dist_comm]⟩
    · linarith
  have hdmem : ∀ n a, a ∈ Λs n → d n a = 0 := fun n a ha ↦ by
    have hne : (Λs n).Nonempty := ⟨a, ha⟩
    simp only [hd, hne, ↓reduceIte, infDist_zero_of_mem ha, min_eq_right zero_le_one]
  obtain ⟨ns, hns, D, hDc, hT⟩ := exists_subseq_tendstoLocallyUniformly_of_lipschitz_closedBall
    (F := d)
    (fun _ ↦ ⟨1, fun n z _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hd0 n z)]; exact hd1 n z⟩)
    (fun _ ↦ ⟨1, fun n y _ y' _ ↦ by rw [Real.dist_eq, one_mul]; exact hdlip n y y'⟩)
  refine ⟨ns, D ⁻¹' {0}, hns, isClosed_singleton.preimage hDc, ?_, ?_⟩
  · -- (W1)
    intro z hz ε hε
    have hz0 : D z = 0 := hz
    have t := TendstoLocallyUniformly.tendsto_apply hT z
    rw [hz0] at t
    filter_upwards [t.eventually (gt_mem_nhds (lt_min hε one_pos))] with k hk
    obtain ⟨a, ha, had⟩ := hdlt (ns k) z (min ε 1) (min_le_right _ _) hk
    exact ⟨a, ha, had.trans_le (min_le_left _ _)⟩
  · -- (W2), by contradiction and compactness
    intro R ε hε
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    have hcon' : ∃ᶠ k in atTop, ∃ a ∈ Λs (ns k), ‖a‖ ≤ R ∧ ∀ z ∈ D ⁻¹' {0}, ε ≤ dist a z :=
      hcon.mono fun k hk ↦ by
        push Not at hk
        obtain ⟨a, ha, haR, hz⟩ := hk
        exact ⟨a, ha, haR, hz⟩
    obtain ⟨ψ, hψ, hP⟩ := extraction_of_frequently_atTop hcon'
    choose a ha haR hfar using hP
    obtain ⟨b, -, χ, hχ, hab⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq
      (x := a) fun j ↦ mem_closedBall_zero_iff.2 (haR j)
    have hmono : StrictMono (ns ∘ ψ ∘ χ) := hns.comp (hψ.comp hχ)
    have t1 : Tendsto (fun j ↦ d (ns (ψ (χ j))) b) atTop (𝓝 (D b)) :=
      TendstoLocallyUniformly.tendsto_apply
        (TendstoLocallyUniformly.reindex hT (hψ.comp hχ).tendsto_atTop) b
    have t2 : Tendsto (fun j ↦ dist b (a (χ j))) atTop (𝓝 0) := by
      have := (tendsto_iff_dist_tendsto_zero.1 hab)
      simpa [dist_comm] using this
    have t3 : Tendsto (fun j ↦ d (ns (ψ (χ j))) b) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t2
        (fun j ↦ hd0 _ _) fun j ↦ ?_
      have h1 := hdlip (ns (ψ (χ j))) b (a (χ j))
      rw [hdmem _ _ (ha (χ j)), sub_zero, abs_of_nonneg (hd0 _ _)] at h1
      exact h1
    have hb : b ∈ D ⁻¹' {0} := tendsto_nhds_unique t1 t3
    obtain ⟨j, hj⟩ := (Metric.tendsto_atTop.1 hab ε hε)
    exact absurd (hfar (χ j) b hb) (not_le.2 (hj j le_rfl))

/-- Partners: a point of the limit is the limit of points of the sets. -/
theorem TendstoCompactwise.exists_tendsto {Λs : ℕ → Set ℂ} {Λ' : Set ℂ}
    (h : TendstoCompactwise Λs atTop Λ') {z : ℂ} (hz : z ∈ Λ') :
    ∃ a : ℕ → ℂ, Tendsto a atTop (𝓝 z) ∧ ∀ᶠ n in atTop, a n ∈ Λs n := by
  classical
  have hex : ∀ n, (Λs n).Nonempty →
      ∃ a ∈ Λs n, dist a z < infDist z (Λs n) + 1 / ((n : ℝ) + 1) := fun n hn ↦ by
    obtain ⟨y, hy, hyd⟩ := (infDist_lt_iff hn).1
      (lt_add_of_pos_right (infDist z (Λs n)) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ⟨y, hy, by rwa [dist_comm]⟩
  set a : ℕ → ℂ := fun n ↦ if hn : (Λs n).Nonempty then (hex n hn).choose else z with ha
  refine ⟨a, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (h.1 z hz (ε / 2) (half_pos hε))
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    obtain ⟨b, hb, hbd⟩ := hN₁ n (le_of_max_le_left hn)
    have hne : (Λs n).Nonempty := ⟨b, hb⟩
    have h1 : infDist z (Λs n) ≤ dist z b := infDist_le_dist_of_mem hb
    have h2 := (hex n hne).choose_spec.2
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₂ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by have := le_of_max_le_right hn; exact_mod_cast Nat.add_le_add_right this 1)
    simp only [ha, hne, ↓reduceDIte]
    rw [dist_comm] at hbd
    linarith
  · filter_upwards [h.1 z hz 1 one_pos] with n ⟨b, hb, _⟩
    have hne : (Λs n).Nonempty := ⟨b, hb⟩
    simp only [ha, hne, ↓reduceDIte]
    exact (hex n hne).choose_spec.1

/-- **Upper semicontinuity of sums over compacts.**  If the sets are eventually uniformly
separated on `closedBall 0 (R + 1)` and `g i → g'` uniformly there (`g'` continuous), then
eventually `∑_{a ∈ Λs i, ‖a‖ ≤ R} g i a ≤ ∑_{z ∈ Λ', ‖z‖ ≤ R + 1} g' z + η`. -/
theorem TendstoCompactwise.eventually_tsum_le {Λs : ι → Set ℂ} {l : Filter ι} {Λ' : Set ℂ}
    (h : TendstoCompactwise Λs l Λ') {R s : ℝ} (hs : 0 < s)
    (hsep : ∀ᶠ i in l, ∀ a ∈ Λs i, ∀ b ∈ Λs i, a ≠ b → ‖a‖ ≤ R + 1 → ‖b‖ ≤ R + 1 →
      s ≤ dist a b)
    (hfin : (Λ' ∩ closedBall 0 (R + 1)).Finite) {g : ι → ℂ → ℝ} {g' : ℂ → ℝ}
    (hg' : ContinuousOn g' (closedBall 0 (R + 1)))
    (hg : TendstoUniformlyOn g g' l (closedBall 0 (R + 1))) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∑' a : ↥(Λs i ∩ closedBall 0 R), ENNReal.ofReal (g i a) ≤
      ∑' z : ↥(Λ' ∩ closedBall 0 (R + 1)), ENNReal.ofReal (g' z) + ENNReal.ofReal η := by
  set B := Λ' ∩ closedBall (0 : ℂ) (R + 1) with hB
  set N := hfin.toFinset.card with hN
  set η' := η / (2 * ((N : ℝ) + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨θ₀, hθ₀, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℂ) (R + 1)).uniformContinuousOn_of_continuous hg') η' hη'0
  set θ := min (min θ₀ 1) (s / 2) with hθ
  have hθ0 : 0 < θ := lt_min (lt_min hθ₀ one_pos) (half_pos hs)
  have hθθ₀ : θ ≤ θ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hθ1 : θ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hθs : θ ≤ s / 2 := min_le_right _ _
  filter_upwards [h.2 R θ hθ0, hsep, Metric.tendstoUniformlyOn_iff.1 hg η' hη'0]
    with i h1 h2 h3
  choose! π hπΛ hπd using h1
  have hπB : ∀ a : ↥(Λs i ∩ closedBall 0 R), π a ∈ B := fun a ↦ by
    have ha := mem_closedBall_zero_iff.1 a.2.2
    refine ⟨hπΛ a a.2.1 ha, mem_closedBall_zero_iff.2 ?_⟩
    have := hπd a a.2.1 ha
    have h' := norm_le_norm_add_norm_sub' (π a) (a : ℂ)
    rw [← dist_eq_norm, dist_comm] at h'
    linarith
  set πA : ↥(Λs i ∩ closedBall 0 R) → ↥B := fun a ↦ ⟨π a, hπB a⟩ with hπA
  have hinj : Function.Injective πA := by
    intro a a' haa'
    have he : π a = π a' := congrArg Subtype.val haa'
    by_contra hne
    have hne' : (a : ℂ) ≠ a' := fun h ↦ hne (Subtype.ext h)
    have ha := mem_closedBall_zero_iff.1 a.2.2
    have ha' := mem_closedBall_zero_iff.1 a'.2.2
    have hs' := h2 a a.2.1 a' a'.2.1 hne' (by linarith) (by linarith)
    have d1 := hπd a a.2.1 ha
    have d2 := hπd a' a'.2.1 ha'
    have := dist_triangle_right (a : ℂ) a' (π a)
    rw [he] at this d1
    linarith
  set F : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (g' z) + ENNReal.ofReal (2 * η') with hF
  have hle : ∀ a : ↥(Λs i ∩ closedBall 0 R), ENNReal.ofReal (g i a) ≤ F (πA a) := fun a ↦ by
    have ha := mem_closedBall_zero_iff.1 a.2.2
    have haB : (a : ℂ) ∈ closedBall (0 : ℂ) (R + 1) := mem_closedBall_zero_iff.2 (by linarith)
    have e1 := h3 a haB
    have e2 := hunif a haB (π a) (hπB a).2 ((hπd a a.2.1 ha).trans_le hθθ₀)
    rw [Real.dist_eq, abs_lt] at e1 e2
    refine (ENNReal.ofReal_le_ofReal (?_ : g i a ≤ g' (π a) + 2 * η')).trans
      ENNReal.ofReal_add_le
    linarith
  calc ∑' a : ↥(Λs i ∩ closedBall 0 R), ENNReal.ofReal (g i a)
      ≤ ∑' a : ↥(Λs i ∩ closedBall 0 R), F (πA a) := tsum_le_tsum hle
    _ ≤ ∑' z : ↥B, F z := tsum_comp_le_tsum_of_injective hinj (fun z : ↥B ↦ F z)
    _ = ∑' z : ↥B, ENNReal.ofReal (g' z) + B.encard * ENNReal.ofReal (2 * η') := by
        rw [tsum_add, ENNReal.tsum_set_const]
    _ ≤ ∑' z : ↥B, ENNReal.ofReal (g' z) + ENNReal.ofReal η := by
        gcongr
        rw [hfin.encard_eq_coe_toFinset_card, ← hN]
        simp only [ENat.toENNReal_coe]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hη', mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-! ## Weak convergence of triples `(Λ, φ, Δφ)` -/

/-- `(Λs i, φs i, ws i) → (Λ', φ', w')` along `l` (paper, p. 890: `(Λ_{x_n}, φ_{x_n}) → (Λ*, φ*)`):
compactwise convergence of the sets and locally uniform convergence of the weights and of the
densities of their Laplacians. -/
structure TendstoWeak (Λs : ι → Set ℂ) (φs ws : ι → ℂ → ℝ) (l : Filter ι) (Λ' : Set ℂ)
    (φ' w' : ℂ → ℝ) : Prop where
  sets : TendstoCompactwise Λs l Λ'
  weight : TendstoLocallyUniformly φs φ' l
  density : TendstoLocallyUniformly ws w' l

theorem TendstoWeak.comp {ι' : Type*} {Λs : ι → Set ℂ} {φs ws : ι → ℂ → ℝ} {l : Filter ι}
    {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} (h : TendstoWeak Λs φs ws l Λ' φ' w') {k : ι' → ι}
    {l' : Filter ι'} (hk : Tendsto k l' l) :
    TendstoWeak (Λs ∘ k) (φs ∘ k) (ws ∘ k) l' Λ' φ' w' :=
  ⟨h.sets.comp hk, TendstoLocallyUniformly.reindex h.weight hk,
    TendstoLocallyUniformly.reindex h.density hk⟩

/-- **Definition 7** (p. 888): `Λ'` is a weak limit of `Λ` if `Λ_{x_n} ⇀ Λ'` for some `x_n`, where
`Λ_x = τ_x⁻¹(Λ)` and `τ_x(z) = x + ρ(x) z`. -/
def IsWeakLimitSet (μ : Measure ℂ) (Λ Λ' : Set ℂ) : Prop :=
  ∃ x : ℕ → ℂ, TendstoCompactwise (fun n ↦ tau (x n) (massRadius μ (x n)) ⁻¹' Λ) atTop Λ'

/-- **The set `W(Λ, φ)`** (p. 890): `(φ', w', Λ') ∈ W(φ, w, Λ)` (with `Δφ' = w' dm`) if for some
sequence `x_n` and entire functions `H_n`, the translates
`(Λ_{x_n}, φ ∘ τ_{x_n} - Re H_n, w_{x_n})` converge weakly to `(Λ', φ', w')`; here
`τ_x = tau x (ρ(x))` and `w_x = pullbackDensity w x (ρ(x))` (M11).
(The paper uses the canonical translates `φ_{x_n}`; allowing every `H_n` adds exactly the weights
`φ' + Re G`, `G` entire, which define isometric spaces: blueprint `M12_WeakLimits.md` §3.2.) -/
def IsWeakLimit (φ w : ℂ → ℝ) (Λ : Set ℂ) (φ' w' : ℂ → ℝ) (Λ' : Set ℂ) : Prop :=
  ∃ (x : ℕ → ℂ) (H : ℕ → ℂ → ℂ), (∀ n, Differentiable ℂ (H n)) ∧
    TendstoWeak (fun n ↦ tau (x n) (massRadius (densityMeasure w) (x n)) ⁻¹' Λ)
      (fun n z ↦ φ (tau (x n) (massRadius (densityMeasure w) (x n)) z) - (H n z).re)
      (fun n ↦ pullbackDensity w (x n) (massRadius (densityMeasure w) (x n))) atTop Λ' φ' w'

/-! ## Translates of a regular weight (consumer-side wrappers of M11, blueprint §7)

For a regular weight `(φ, w)` the standard scale `ρ(x) = massRadius (densityMeasure w) x` is
positive, so `densityMeasure (pullbackDensity w x (ρ x)) = pullback (densityMeasure w) x (ρ x)`
(`pullback_densityMeasure`), and M11's Lemmas 22–23 transfer to the density form used here. -/

/-- Identity (11) (p. 887) for the standard translate: `ρ_{w_x}(z) = ρ(τ_x z)/ρ(x)`. -/
theorem massRadius_translDensity {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x z : ℂ) :
    massRadius (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) z =
      massRadius (densityMeasure w) (tau x (massRadius (densityMeasure w) x) z) /
        massRadius (densityMeasure w) x := by
  have hs := (hφ.doublingWeight.isDoublingMeasure hφ.doublingWith).massRadius_pos x
  rw [← pullback_densityMeasure w x hs]
  exact massRadius_pullback _ x hs z

/-- Lemma 22(a): `ρ_{w_x}(0) = 1`. -/
theorem massRadius_translDensity_zero {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x : ℂ) :
    massRadius (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) 0 = 1 := by
  have hμ := hφ.doublingWeight.isDoublingMeasure hφ.doublingWith
  rw [← pullback_densityMeasure w x (hμ.massRadius_pos x)]
  exact massRadius_pullback_self_zero hμ x

/-- Every translate `φ ∘ τ_x - Re H` (`H` entire) of a regular weight is regular with the same
constants and density `w_x` (M11 `IsRegularWeight.comp_tau`, plus a harmonic correction). -/
theorem IsRegularWeight.transl {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x : ℂ) {H : ℂ → ℂ} (hH : Differentiable ℂ H) :
    IsRegularWeight (fun z ↦ φ (tau x (massRadius (densityMeasure w) x) z) - (H z).re)
      (pullbackDensity w x (massRadius (densityMeasure w) x)) Cd K := by
  have hs := (hφ.doublingWeight.isDoublingMeasure hφ.doublingWith).massRadius_pos x
  have h1 := hφ.comp_tau x hs
  have hharm : InnerProductSpace.HarmonicOnNhd (fun z ↦ -(H z).re) univ := fun z _ ↦
    ((hH.analyticAt z).harmonicAt_re).neg
  have h2 := (isSubharmonicWeight_iff_oc.1 h1.doublingWeight.weight).add_harmonic isOpen_univ
    hharm
  simp only [← sub_eq_add_neg] at h2
  exact h1.of_isSubharmonicWeight (isSubharmonicWeight_iff_oc.2 h2)

/-- Lemma 23(a) (p. 888) for the standard translate, with the same constant. -/
theorem isRhoSeparatedWith_transl_iff {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x : ℂ) (δ : ℝ) (Λ : Set ℂ) :
    IsRhoSeparatedWith (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) δ
        (tau x (massRadius (densityMeasure w) x) ⁻¹' Λ) ↔
      IsRhoSeparatedWith (densityMeasure w) δ Λ := by
  have hs := (hφ.doublingWeight.isDoublingMeasure hφ.doublingWith).massRadius_pos x
  rw [← pullback_densityMeasure w x hs]
  exact lemma23a_with _ x hs δ Λ

/-- The identity (13) of the proof of Lemma 23(c) (p. 888) for the standard translate. -/
theorem densityQuot_transl {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℂ) (Λ : Set ℂ) (r : ℝ) (z : ℂ) :
    densityQuot (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x)))
        (tau x (massRadius (densityMeasure w) x) ⁻¹' Λ) r z =
      densityQuot (densityMeasure w) Λ r (tau x (massRadius (densityMeasure w) x) z) := by
  have hs := (hφ.doublingWeight.isDoublingMeasure hφ.doublingWith).massRadius_pos x
  rw [← pullback_densityMeasure w x hs]
  exact densityQuot_pullback _ x hs Λ r z

/-- Lemma 22(b) (p. 887) for the standard translate and any `H`: `T f = (f ∘ τ_x) e^{-H}` is an
isometry `F^p_φ → F^p_{φ ∘ τ_x - Re H}`. -/
theorem fockNorm_transl {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℂ) {H : ℂ → ℂ} (hHm : Measurable H) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    fockNorm (fun z ↦ φ (tau x (massRadius (densityMeasure w) x) z) - (H z).re)
        (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) p
        (transOp x (massRadius (densityMeasure w) x) H f) =
      fockNorm φ (densityMeasure w) p f := by
  have hs := (hφ.doublingWeight.isDoublingMeasure hφ.doublingWith).massRadius_pos x
  rw [← pullback_densityMeasure w x hs]
  exact lemma22b _ x hs hHm (fun _ ↦ (sub_sub_cancel _ _).symm) p f

/-- Lemma 22(b), membership, for the standard translate and any entire `H`. -/
theorem memFock_transl_iff {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℂ) {H : ℂ → ℂ} (hH : Differentiable ℂ H) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    MemFock (fun z ↦ φ (tau x (massRadius (densityMeasure w) x) z) - (H z).re)
        (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) p
        (transOp x (massRadius (densityMeasure w) x) H f) ↔
      MemFock φ (densityMeasure w) p f := by
  have hs := (hφ.doublingWeight.isDoublingMeasure hφ.doublingWith).massRadius_pos x
  rw [← pullback_densityMeasure w x hs]
  exact lemma22b_memFock _ x hs hH (fun _ ↦ (sub_sub_cancel _ _).symm) p f

/-- `‖v|Λ‖_{ℓ^p_φ(Λ)} = ‖T v|Λ_x‖` (proof of Lemma 23(b)) for the standard translate. -/
theorem seqNorm_transl {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℂ) (H : ℂ → ℂ) (p : ℝ≥0∞) (Λ : Set ℂ) (v : ℂ → ℂ) :
    seqNorm (fun z ↦ φ (tau x (massRadius (densityMeasure w) x) z) - (H z).re) p
        (tau x (massRadius (densityMeasure w) x) ⁻¹' Λ)
        (transOp x (massRadius (densityMeasure w) x) H v) =
      seqNorm φ p Λ v :=
  seqNorm_transOp x ((hφ.doublingWeight.isDoublingMeasure hφ.doublingWith).massRadius_pos x)
    (fun _ ↦ (sub_sub_cancel _ _).symm) p Λ v

/-- Lemma 23(b) (p. 888), sampling, same constant, for the standard translate and any entire
`H`. -/
theorem isSamplingWith_transl_iff {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x : ℂ) {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (p : ℝ≥0∞) (Λ : Set ℂ) (C : ℝ≥0) :
    IsSamplingWith (fun z ↦ φ (tau x (massRadius (densityMeasure w) x) z) - (H z).re)
        (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) p
        (tau x (massRadius (densityMeasure w) x) ⁻¹' Λ) C ↔
      IsSamplingWith φ (densityMeasure w) p Λ C := by
  have hs := (hφ.doublingWeight.isDoublingMeasure hφ.doublingWith).massRadius_pos x
  rw [← pullback_densityMeasure w x hs]
  exact lemma23b_sampling_with _ x hs hH (fun _ ↦ (sub_sub_cancel _ _).symm) p Λ C

/-- Lemma 23(b) (p. 888), interpolation, same constant, for the standard translate and any entire
`H`. -/
theorem isInterpolatingWith_transl_iff {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (x : ℂ) {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (p : ℝ≥0∞) (Λ : Set ℂ) (M : ℝ≥0) :
    IsInterpolatingWith (fun z ↦ φ (tau x (massRadius (densityMeasure w) x) z) - (H z).re)
        (densityMeasure (pullbackDensity w x (massRadius (densityMeasure w) x))) p
        (tau x (massRadius (densityMeasure w) x) ⁻¹' Λ) M ↔
      IsInterpolatingWith φ (densityMeasure w) p Λ M := by
  have hs := (hφ.doublingWeight.isDoublingMeasure hφ.doublingWith).massRadius_pos x
  rw [← pullback_densityMeasure w x hs]
  exact lemma23b_interpolating_with _ x hs hH (fun _ ↦ (sub_sub_cancel _ _).symm) p Λ M

/-! ## Limits of regular weights -/

/-- Comparison of the masses of a set for two densities with `w₁ ≤ w₂ + θ` on it (no
measurability of the densities is needed). -/
private theorem densityMeasure_le_add_of_le {w₁ w₂ : ℂ → ℝ} {S : Set ℂ} (hS : MeasurableSet S)
    {θ : ℝ} (h : ∀ z ∈ S, w₁ z ≤ w₂ z + θ) :
    densityMeasure w₁ S ≤ densityMeasure w₂ S + ENNReal.ofReal θ * volume S := by
  rw [densityMeasure, densityMeasure, withDensity_apply _ hS, withDensity_apply _ hS,
    ← setLIntegral_const, ← lintegral_add_right _ measurable_const]
  exact setLIntegral_mono' hS fun z hz ↦
    (ENNReal.ofReal_le_ofReal (h z hz)).trans ENNReal.ofReal_add_le

/-- Masses of a set of finite volume converge when the densities converge uniformly on it. -/
private theorem tendsto_densityMeasure_of_tendstoUniformlyOn {ws : ι → ℂ → ℝ} {w' : ℂ → ℝ}
    {l : Filter ι} {S : Set ℂ} (hS : MeasurableSet S) (hSv : volume S ≠ ∞)
    (hS' : densityMeasure w' S ≠ ∞) (hw : TendstoUniformlyOn ws w' l S) :
    Tendsto (fun i ↦ densityMeasure (ws i) S) l (𝓝 (densityMeasure w' S)) := by
  rw [ENNReal.tendsto_nhds hS']
  intro ε hε
  obtain ⟨θ, hθ, hθε⟩ : ∃ θ : ℝ, 0 < θ ∧ ENNReal.ofReal θ * volume S ≤ ε := by
    obtain ⟨n, hn, hnε⟩ := ENNReal.exists_nnreal_pos_mul_lt hSv hε.ne'
    exact ⟨n, hn, by rw [ENNReal.ofReal_coe_nnreal]; exact hnε.le⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hw θ hθ] with i hi
  have h1 : ∀ z ∈ S, ws i z ≤ w' z + θ := fun z hz ↦ by
    have := hi z hz
    rw [Real.dist_eq, abs_lt] at this
    linarith
  have h2 : ∀ z ∈ S, w' z ≤ ws i z + θ := fun z hz ↦ by
    have := hi z hz
    rw [Real.dist_eq, abs_lt] at this
    linarith
  constructor
  · rw [tsub_le_iff_right]
    exact (densityMeasure_le_add_of_le hS h2).trans (add_le_add_right hθε _)
  · exact (densityMeasure_le_add_of_le hS h1).trans (add_le_add_right hθε _)

/-- Masses of discs converge when the densities converge locally uniformly. -/
private theorem tendsto_densityMeasure_ball {ws : ι → ℂ → ℝ} {w' : ℂ → ℝ} {l : Filter ι}
    (hw : TendstoLocallyUniformly ws w' l) (z : ℂ) (r : ℝ)
    (h' : densityMeasure w' (ball z r) ≠ ∞) :
    Tendsto (fun i ↦ densityMeasure (ws i) (ball z r)) l (𝓝 (densityMeasure w' (ball z r))) :=
  tendsto_densityMeasure_of_tendstoUniformlyOn measurableSet_ball measure_ball_lt_top.ne h'
    ((tendstoLocallyUniformly_iff_forall_isCompact.1 hw _ (isCompact_closedBall z r)).mono
      ball_subset_closedBall)

/-- Pointwise convergence of the mass radii (paper, proof of Lemma 24). -/
private theorem tendsto_massRadius_of_tendstoLocallyUniformly {ws : ι → ℂ → ℝ} {w' : ℂ → ℝ}
    {l : Filter ι} {Cd Cd' : ℝ≥0} (hd : ∀ i, IsDoublingMeasure (densityMeasure (ws i)) Cd)
    (hd' : IsDoublingMeasure (densityMeasure w') Cd') (hw : TendstoLocallyUniformly ws w' l)
    (z : ℂ) :
    Tendsto (fun i ↦ massRadius (densityMeasure (ws i)) z) l
      (𝓝 (massRadius (densityMeasure w') z)) := by
  set ρ' := massRadius (densityMeasure w') z with hρ'def
  have hρ' : 0 < ρ' := hd'.massRadius_pos z
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' := min ε ρ' / 2 with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' < ε := by have := min_le_left ε ρ'; linarith
  have hε'2 : ε' < ρ' := by have := min_le_right ε ρ'; linarith
  have hlow : densityMeasure w' (ball z (ρ' - ε')) < 1 :=
    (hd'.measure_ball_lt_one_iff z).2 (by linarith)
  have hup : 1 < densityMeasure w' (ball z (ρ' + ε')) := by
    rw [← hd'.measure_ball_massRadius z]
    have hm1 : ρ' ∈ Ioi (0 : ℝ) := hρ'
    have hm2 : ρ' + ε' ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by linarith)
    have hm3 : ρ' < ρ' + ε' := by linarith
    exact hd'.strictMonoOn_measure_ball z hm1 hm2 hm3
  have t1 := tendsto_densityMeasure_ball hw z (ρ' - ε') (hd'.measure_ball_lt_top _ _).ne
  have t2 := tendsto_densityMeasure_ball hw z (ρ' + ε') (hd'.measure_ball_lt_top _ _).ne
  filter_upwards [t1.eventually (gt_mem_nhds hlow), t2.eventually (lt_mem_nhds hup)] with i h1 h2
  have a1 : ρ' - ε' < massRadius (densityMeasure (ws i)) z :=
    ((hd i).measure_ball_lt_one_iff z).1 h1
  have a2 : massRadius (densityMeasure (ws i)) z ≤ ρ' + ε' :=
    ((hd i).one_le_measure_ball_iff z).1 h2.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- `∫ χ d(w dm) = ∫ χ w` for a continuous nonnegative density. -/
private theorem integral_densityMeasure_of_continuous {w : ℂ → ℝ} (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z)
    (χ : ℂ → ℝ) : ∫ z, χ z ∂(densityMeasure w) = ∫ z, χ z * w z := by
  rw [densityMeasure, integral_withDensity_eq_integral_toReal_smul
    (f := fun z ↦ ENNReal.ofReal (w z)) (ENNReal.measurable_ofReal.comp hw.measurable)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (hw0 z), smul_eq_mul, mul_comm]

/-- Integrals against a continuous function with compact support converge under locally uniform
convergence (for an arbitrary filter: no dominated convergence). -/
private theorem tendsto_integral_mul_of_tendstoLocallyUniformly {F : ι → ℂ → ℝ} {f : ℂ → ℝ}
    {l : Filter ι} (hF : TendstoLocallyUniformly F f l) (hFc : ∀ i, Continuous (F i))
    (hfc : Continuous f) {g : ℂ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun i ↦ ∫ z, F i z * g z) l (𝓝 (∫ z, f z * g z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set I := ∫ z, |g z| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun z ↦ abs_nonneg _
  set θ := ε / (I + 1) with hθ
  have hθ0 : 0 < θ := by positivity
  have hU := Metric.tendstoUniformlyOn_iff.1
    (tendstoLocallyUniformly_iff_forall_isCompact.1 hF _ hgc.isCompact) θ hθ0
  have hint : ∀ h : ℂ → ℝ, Continuous h → Integrable fun z ↦ h z * g z := fun h hh ↦
    (hh.mul hg).integrable_of_hasCompactSupport hgc.mul_left
  filter_upwards [hU] with i hi
  rw [Real.dist_eq, ← integral_sub (hint _ (hFc i)) (hint _ hfc)]
  have hbound : ∀ z, ‖F i z * g z - f z * g z‖ ≤ θ * |g z| := fun z ↦ by
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
    by_cases hz : z ∈ tsupport g
    · have := hi z hz
      rw [Real.dist_eq, abs_sub_comm] at this
      exact mul_le_mul_of_nonneg_right this.le (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero, mul_zero, mul_zero]
  calc |∫ z, (F i z * g z - f z * g z)| ≤ ∫ z, θ * |g z| :=
        norm_integral_le_of_norm_le ((hg.abs.integrable_of_hasCompactSupport hgc.abs).const_mul θ)
          (Eventually.of_forall hbound)
    _ = θ * I := integral_const_mul _ _
    _ < ε := by
        rw [hθ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

/-- The mass radii converge locally uniformly when the densities do (paper, proof of Lemma 24:
"this implies that `ρ_{φ_{x_n}} → ρ*` uniformly on compacts"). -/
theorem tendstoLocallyUniformly_massRadius {ws : ι → ℂ → ℝ} {w' : ℂ → ℝ} {l : Filter ι}
    {Cd Cd' : ℝ≥0} (hd : ∀ i, IsDoublingMeasure (densityMeasure (ws i)) Cd)
    (hd' : IsDoublingMeasure (densityMeasure w') Cd') (hw : TendstoLocallyUniformly ws w' l) :
    TendstoLocallyUniformly (fun i ↦ massRadius (densityMeasure (ws i)))
      (massRadius (densityMeasure w')) l := by
  rcases l.eq_or_neBot with rfl | hl
  · exact fun _ _ _ ↦ ⟨univ, univ_mem, Filter.eventually_bot⟩
  refine tendstoLocallyUniformlyOn_univ.1 (tendstoLocallyUniformlyOn_of_tendsto_of_lipschitz
    isOpen_univ (fun z _ ↦ tendsto_massRadius_of_tendstoLocallyUniformly hd hd' hw z)
    fun _ _ ↦ ⟨1, one_pos, 1, fun i y _ y' _ ↦ ?_⟩)
  simpa using (hd i).lipschitzWith_massRadius.dist_le_mul y y'

/-- A locally uniform limit of regular weights with constants `Cd, K`, whose mass radii at `0`
stay bounded, is a regular weight with the same constants (paper, Lemma 24: "`Δφ*` is doubling
and `C_{Δφ*} ≤ C_{Δφ}`"). -/
theorem isRegularWeight_of_tendsto {φs ws : ι → ℂ → ℝ} {φ' w' : ℂ → ℝ} {l : Filter ι}
    [l.NeBot] {Cd : ℝ≥0} {K b : ℝ} (hreg : ∀ i, IsRegularWeight (φs i) (ws i) Cd K)
    (hb : ∀ᶠ i in l, massRadius (densityMeasure (ws i)) 0 ≤ b)
    (hφ : TendstoLocallyUniformly φs φ' l) (hw : TendstoLocallyUniformly ws w' l) :
    IsRegularWeight φ' w' Cd K := by
  obtain ⟨i₀⟩ := nonempty_of_neBot l
  have hK1 : 1 ≤ K := (hreg i₀).one_le
  have hK : 0 < K := by linarith
  have hd : ∀ i, IsDoublingMeasure (densityMeasure (ws i)) Cd := fun i ↦
    (hreg i).doublingWeight.isDoublingMeasure (hreg i).doublingWith
  have hwc : Continuous w' := hw.continuous (Frequently.of_forall fun i ↦ (hreg i).continuous)
  have hφic : ∀ i, Continuous (φs i) := fun i ↦
    continuousOn_univ.1 (hreg i).doublingWeight.weight.continuousOn
  have hφc : Continuous φ' := hφ.continuous (Frequently.of_forall hφic)
  have hpt : ∀ z, Tendsto (fun i ↦ ws i z) l (𝓝 (w' z)) := fun z ↦
    (hw.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ z)
  have hwi0 : ∀ i z, 0 ≤ ws i z := fun i z ↦
    le_trans (by have := (hd i).massRadius_pos z; positivity) ((hreg i).le_density z)
  have hw0 : ∀ z, 0 ≤ w' z := fun z ↦ ge_of_tendsto' (hpt z) fun i ↦ hwi0 i z
  -- finiteness on compacts
  have hfin : ∀ L, IsCompact L → densityMeasure w' L < ∞ := fun L hL ↦ by
    obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hwc.continuousOn
    rw [densityMeasure, withDensity_apply _ hL.isClosed.measurableSet]
    calc ∫⁻ z in L, ENNReal.ofReal (w' z) ≤ ∫⁻ _z in L, ENNReal.ofReal C :=
          setLIntegral_mono' hL.isClosed.measurableSet fun z hz ↦
            ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hC z hz))
      _ = ENNReal.ofReal C * volume L := setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL.measure_lt_top
  have hball : ∀ z r, densityMeasure w' (ball z r) < ∞ := fun z r ↦
    (measure_mono ball_subset_closedBall).trans_lt (hfin _ (isCompact_closedBall z r))
  have hmass : ∀ z r, Tendsto (fun i ↦ densityMeasure (ws i) (ball z r)) l
      (𝓝 (densityMeasure w' (ball z r))) := fun z r ↦
    tendsto_densityMeasure_ball hw z r (hball z r).ne
  -- doubling
  have hdbl : IsDoublingWith (densityMeasure w') Cd := fun z r hr ↦
    le_of_tendsto_of_tendsto' (hmass z (2 * r))
      (ENNReal.Tendsto.const_mul (hmass z r) (Or.inr ENNReal.coe_ne_top))
      fun i ↦ (hreg i).doublingWith z r hr
  -- nonzero
  have hne : densityMeasure w' ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ≥0∞) ≤ densityMeasure w' (ball 0 b) :=
      ge_of_tendsto (hmass 0 b) (hb.mono fun i hi ↦ ((hd i).one_le_measure_ball_iff 0).2 hi)
    rw [h0] at h1
    simp at h1
  have hd' : IsDoublingMeasure (densityMeasure w') Cd := ⟨hdbl, hne, fun z r ↦ hball z r⟩
  have hρ := tendsto_massRadius_of_tendstoLocallyUniformly hd hd' hw
  -- the Laplacian
  have hweight : IsSubharmonicWeight univ φ' (densityMeasure w') := by
    refine ⟨hφc.continuousOn, fun L _ hL ↦ hfin L hL, by simp, fun χ hχ hc _ ↦ ?_⟩
    have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
    have hΔc := OC.continuous_laplacian hχ2
    have hΔs := OC.hasCompactSupport_laplacian hc
    have hχc : Continuous χ := hχ.continuous
    have e : ∀ i, ∫ z, φs i z * Laplacian.laplacian χ z = ∫ z, ws i z * χ z := fun i ↦ by
      rw [(hreg i).doublingWeight.weight.laplacian_eq χ hχ hc (subset_univ _),
        integral_densityMeasure_of_continuous (hreg i).continuous (hwi0 i)]
      simp_rw [mul_comm (χ _)]
    have t1 := tendsto_integral_mul_of_tendstoLocallyUniformly hφ hφic hφc hΔc hΔs
    have t2 := tendsto_integral_mul_of_tendstoLocallyUniformly hw (fun i ↦ (hreg i).continuous)
      hwc hχc hc
    simp_rw [e] at t1
    rw [tendsto_nhds_unique t1 t2, integral_densityMeasure_of_continuous hwc hw0]
    simp_rw [mul_comm (χ _)]
  refine ⟨⟨hweight, ⟨Cd, hdbl⟩, hne⟩, hdbl, hwc, hK1, fun z ↦ ?_, fun z ↦ ?_, fun z ζ hzζ ↦ ?_⟩
  · have hρz := hd'.massRadius_pos z
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.div ((hρ z).pow 2) (by positivity))
      (hpt z) fun i ↦ (hreg i).le_density z
  · have hρz := hd'.massRadius_pos z
    exact le_of_tendsto_of_tendsto' (hpt z)
      (tendsto_const_nhds.div ((hρ z).pow 2) (by positivity)) fun i ↦ (hreg i).density_le z
  · set ρ' := massRadius (densityMeasure w') z with hρ'
    have hρz : 0 < ρ' := hd'.massRadius_pos z
    have hclosed : IsClosed {ζ | |w' z - w' ζ| ≤ K * dist z ζ / ρ' ^ 3} :=
      isClosed_le (continuous_const.sub hwc).abs
        ((continuous_const.mul (continuous_const.dist continuous_id)).div_const _)
    have hsub : ball z ρ' ⊆ {ζ | |w' z - w' ζ| ≤ K * dist z ζ / ρ' ^ 3} := by
      intro ζ hζ
      rw [mem_ball, dist_comm] at hζ
      have hev : ∀ᶠ i in l, dist z ζ ≤ massRadius (densityMeasure (ws i)) z :=
        ((hρ z).eventually (lt_mem_nhds hζ)).mono fun i hi ↦ hi.le
      have t1 : Tendsto (fun i ↦ |ws i z - ws i ζ|) l (𝓝 |w' z - w' ζ|) :=
        ((hpt z).sub (hpt ζ)).abs
      have t2 : Tendsto (fun i ↦ K * dist z ζ / massRadius (densityMeasure (ws i)) z ^ 3) l
          (𝓝 (K * dist z ζ / ρ' ^ 3)) :=
        tendsto_const_nhds.div ((hρ z).pow 3) (by positivity)
      exact le_of_tendsto_of_tendsto t1 t2 (hev.mono fun i hi ↦ (hreg i).lipschitz z ζ hi)
    have := closure_minimal hsub hclosed
    rw [closure_ball z hρz.ne'] at this
    exact this (by rw [mem_closedBall, dist_comm]; exact hzζ)

/-- Separation passes to weak limits, with the same constant (paper, Corollary 25). -/
theorem isRhoSeparatedWith_of_tendstoWeak {Λs : ι → Set ℂ} {φs ws : ι → ℂ → ℝ}
    {l : Filter ι} [l.NeBot] {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K δ : ℝ}
    (hreg : ∀ i, IsRegularWeight (φs i) (ws i) Cd K) (hreg' : IsRegularWeight φ' w' Cd K)
    (hsep : ∀ i, IsRhoSeparatedWith (densityMeasure (ws i)) δ (Λs i))
    (h : TendstoWeak Λs φs ws l Λ' φ' w') :
    IsRhoSeparatedWith (densityMeasure w') δ Λ' := by
  intro z hz z' hz' hzz'
  set ρ' := massRadius (densityMeasure w') with hρ'
  have hmax0 : 0 ≤ max (ρ' z) (ρ' z') := (massRadius_nonneg _ _).trans (le_max_left _ _)
  rcases le_or_gt δ 0 with hδ | hδ
  · exact (mul_nonpos_of_nonpos_of_nonneg hδ hmax0).trans dist_nonneg
  have hd : ∀ i, IsDoublingMeasure (densityMeasure (ws i)) Cd := fun i ↦
    (hreg i).doublingWeight.isDoublingMeasure (hreg i).doublingWith
  have hd' := hreg'.doublingWeight.isDoublingMeasure hreg'.doublingWith
  have hρ := tendstoLocallyUniformly_iff_forall_isCompact.1
    (tendstoLocallyUniformly_massRadius hd hd' h.density)
  have hlip := hd'.lipschitzWith_massRadius
  set D := dist z z' with hDdef
  have hD : 0 < D := dist_pos.2 hzz'
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set θ := min (min 1 (D / 4)) (ε / (2 + 2 * δ)) with hθdef
  have hθ : 0 < θ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hθ1 : θ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hθD : θ ≤ D / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hθε : (2 + 2 * δ) * θ ≤ ε := by
    have := min_le_right (min 1 (D / 4)) (ε / (2 + 2 * δ))
    rw [← hθdef, le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨i, ⟨a, ha, hda⟩, ⟨a', ha', hda'⟩, hu, hu'⟩ :=
    ((h.sets.1 z hz θ hθ).and ((h.sets.1 z' hz' θ hθ).and
      ((Metric.tendstoUniformlyOn_iff.1 (hρ _ (isCompact_closedBall z 1)) θ hθ).and
        (Metric.tendstoUniformlyOn_iff.1 (hρ _ (isCompact_closedBall z' 1)) θ hθ)))).exists
  have hdist : dist a a' ≤ D + 2 * θ := by
    have := dist_triangle4 a z z' a'
    rw [dist_comm z' a'] at this
    linarith
  have haa' : a ≠ a' := by
    rintro rfl
    have := dist_triangle_left z z' a
    linarith
  have hsep' := hsep i a ha a' ha' haa'
  have h1 : ρ' z - 2 * θ ≤ massRadius (densityMeasure (ws i)) a := by
    have e1 := hu a (by rw [mem_closedBall]; linarith)
    have e2 : |ρ' a - ρ' z| ≤ dist a z := by simpa [Real.dist_eq] using hlip.dist_le_mul a z
    rw [Real.dist_eq] at e1
    linarith [abs_lt.1 e1, abs_le.1 e2]
  have h2 : ρ' z' - 2 * θ ≤ massRadius (densityMeasure (ws i)) a' := by
    have e1 := hu' a' (by rw [mem_closedBall]; linarith)
    have e2 : |ρ' a' - ρ' z'| ≤ dist a' z' := by simpa [Real.dist_eq] using hlip.dist_le_mul a' z'
    rw [Real.dist_eq] at e1
    linarith [abs_lt.1 e1, abs_le.1 e2]
  set m := max (massRadius (densityMeasure (ws i)) a) (massRadius (densityMeasure (ws i)) a')
    with hm
  have hm1 : massRadius (densityMeasure (ws i)) a ≤ m := le_max_left _ _
  have hm2 : massRadius (densityMeasure (ws i)) a' ≤ m := le_max_right _ _
  have h3 : max (ρ' z) (ρ' z') ≤ m + 2 * θ := max_le (by linarith) (by linarith)
  nlinarith

/-- **Lemma 24** (p. 888), for an arbitrary sequence of regular weights with fixed constants
`Cd, K`, normalised by `ρ_n(0) ∈ [a, b] ⊂ (0, ∞)`: along a subsequence, the densities converge
locally uniformly, the weights converge locally uniformly after subtracting harmonic functions
`Re H_k`, the limit is a regular weight with the same constants, and `ρ_n → ρ*` locally
uniformly.  (The potentials are M11's `potK`.) -/
theorem exists_subseq_tendsto_of_isRegularWeight (Cd : ℝ≥0) (K a b : ℝ) (ha : 0 < a)
    (φs ws : ℕ → ℂ → ℝ) (hreg : ∀ n, IsRegularWeight (φs n) (ws n) Cd K)
    (hρ : ∀ n, a ≤ massRadius (densityMeasure (ws n)) 0 ∧
      massRadius (densityMeasure (ws n)) 0 ≤ b) :
    ∃ (ns : ℕ → ℕ) (H : ℕ → ℂ → ℂ) (φ' w' : ℂ → ℝ), StrictMono ns ∧
      (∀ k, Differentiable ℂ (H k)) ∧ IsRegularWeight φ' w' Cd K ∧
      TendstoLocallyUniformly (fun k z ↦ φs (ns k) z - (H k z).re) φ' atTop ∧
      TendstoLocallyUniformly (fun k ↦ ws (ns k)) w' atTop ∧
      TendstoLocallyUniformly (fun k ↦ massRadius (densityMeasure (ws (ns k))))
        (massRadius (densityMeasure w')) atTop := by
  have hd : ∀ n, IsDoublingMeasure (densityMeasure (ws n)) Cd := fun n ↦
    (hreg n).doublingWeight.isDoublingMeasure (hreg n).doublingWith
  have hwpos : ∀ n z, 0 ≤ ws n z := fun n z ↦
    le_trans (by have := (hd n).massRadius_pos z; have := (hreg n).one_le; positivity)
      ((hreg n).le_density z)
  -- 1. uniform growth bound
  obtain ⟨ag, -, hgrowth⟩ := exists_density_growth Cd
  obtain ⟨B, -, hwB⟩ := hgrowth K a⁻¹ (inv_pos.2 ha)
  have hbound : ∀ n z, |ws n z| ≤ B * (1 + ‖z‖) ^ ag := fun n z ↦ by
    rw [abs_of_nonneg (hwpos n z)]
    exact hwB (φs n) (ws n) (hreg n) (by rw [inv_inv]; exact (hρ n).1) z
  -- 2. uniform lower bound for `ρ_n` on discs
  obtain ⟨A, δ, η, hA, -, -, hη, hcomp⟩ := massRadius_comparison Cd
  have hρlow : ∀ n z (R : ℝ), ‖z‖ ≤ R →
      a / (A * (1 + R / a) ^ η) ≤ massRadius (densityMeasure (ws n)) z := fun n z R hzR ↦ by
    have hR : 0 ≤ R := (norm_nonneg z).trans hzR
    have h0 := (hρ n).1
    have hρ0 : 0 < massRadius (densityMeasure (ws n)) 0 := ha.trans_le h0
    have h1 := ((hcomp _ (hd n) 0 z).2)
    have hq : qdist (densityMeasure (ws n)) 0 z ≤ R / a := by
      rw [qdist, dist_zero_left]
      calc ‖z‖ / massRadius (densityMeasure (ws n)) 0 ≤ ‖z‖ / a :=
            div_le_div_of_nonneg_left (norm_nonneg z) ha h0
        _ ≤ R / a := div_le_div_of_nonneg_right hzR ha.le
    have hq0 : 0 ≤ qdist (densityMeasure (ws n)) 0 z := div_nonneg dist_nonneg hρ0.le
    have h2 : (1 + qdist (densityMeasure (ws n)) 0 z) ^ η ≤ (1 + R / a) ^ η :=
      Real.rpow_le_rpow (by linarith) (by linarith) hη.le
    rw [div_le_iff₀ (by positivity)]
    calc a ≤ massRadius (densityMeasure (ws n)) 0 := h0
      _ ≤ A * massRadius (densityMeasure (ws n)) z *
            (1 + qdist (densityMeasure (ws n)) 0 z) ^ η := h1
      _ ≤ A * massRadius (densityMeasure (ws n)) z * (1 + R / a) ^ η :=
          mul_le_mul_of_nonneg_left h2
            (mul_nonneg (by linarith) (massRadius_nonneg _ _))
      _ = massRadius (densityMeasure (ws n)) z * (A * (1 + R / a) ^ η) := by ring
  -- 3. Arzelà–Ascoli for the densities (locally equi-Lipschitz, at scale `ρ`)
  obtain ⟨ns, hns, w', hw'c, hwT⟩ := exists_subseq_tendstoLocallyUniformly_of_lipschitz
    (F := ws) (fun z ↦ ⟨B * (1 + ‖z‖) ^ ag, fun n ↦ by rw [Real.norm_eq_abs]; exact hbound n z⟩)
    (fun x ↦ by
      set c := a / (A * (1 + (‖x‖ + 1) / a) ^ η) with hc
      have hc0 : 0 < c := by positivity
      refine ⟨min (c / 2) 1, lt_min (half_pos hc0) one_pos, K / c ^ 3, fun n y hy y' hy' ↦ ?_⟩
      rw [mem_ball] at hy hy'
      have hyR : ‖y‖ ≤ ‖x‖ + 1 := by
        have := norm_le_norm_add_norm_sub' y x
        rw [← dist_eq_norm] at this
        linarith [min_le_right (c / 2) 1]
      have hρy := hρlow n y _ hyR
      have hyy' : dist y y' ≤ massRadius (densityMeasure (ws n)) y := by
        have := dist_triangle_right y y' x
        linarith [min_le_left (c / 2) 1]
      rw [Real.dist_eq]
      calc |ws n y - ws n y'| ≤ K * dist y y' / massRadius (densityMeasure (ws n)) y ^ 3 :=
            (hreg n).lipschitz y y' hyy'
        _ ≤ K * dist y y' / c ^ 3 :=
            div_le_div_of_nonneg_left
              (mul_nonneg (zero_le_one.trans (hreg n).one_le) dist_nonneg) (by positivity)
              (pow_le_pow_left₀ hc0.le hρy 3)
        _ = K / c ^ 3 * dist y y' := by ring)
  have hw'pt := TendstoLocallyUniformly.tendsto_apply hwT
  have hw'0 : ∀ z, 0 ≤ w' z := fun z ↦ ge_of_tendsto' (hw'pt z) fun k ↦ hwpos _ z
  have hw'B : ∀ z, |w' z| ≤ B * (1 + ‖z‖) ^ ag := fun z ↦
    le_of_tendsto' (hw'pt z).abs fun k ↦ hbound _ z
  -- 4. potentials
  obtain ⟨q, hq⟩ := exists_nat_gt (ag + 1)
  set ψ : ℕ → ℂ → ℝ := fun k ↦ potK q (ws (ns k)) with hψdef
  have hψ : ∀ k, IsSubharmonicWeight univ (ψ k) (densityMeasure (ws (ns k))) := fun k ↦
    isSubharmonicWeight_potK (hreg _).continuous (hbound _) hq (hwpos _)
  have hψT : TendstoLocallyUniformly ψ (potK q w') atTop :=
    tendstoLocallyUniformly_potK (fun k ↦ (hreg _).continuous) (fun k ↦ hbound _) hq hwT
  -- 5. harmonic corrections
  have hharm : ∀ k, ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ z, (H z).re = φs (ns k) z - ψ k z :=
    fun k ↦ exists_differentiable_re_eq (OC.IsSubharmonicWeight.harmonicOnNhd_sub isOpen_univ
      (isSubharmonicWeight_iff_oc.1 (hreg (ns k)).doublingWeight.weight)
      (isSubharmonicWeight_iff_oc.1 (hψ k)))
  choose H hHd hHre using hharm
  have hφeq : (fun k z ↦ φs (ns k) z - (H k z).re) = ψ := by
    funext k z
    rw [hHre, sub_sub_cancel]
  -- 6. regularity of the limit and convergence of `ρ`
  have hreg' : IsRegularWeight (potK q w') w' Cd K :=
    isRegularWeight_of_tendsto (fun k ↦ (hreg (ns k)).of_isSubharmonicWeight (hψ k))
      (b := b) (Eventually.of_forall fun k ↦ (hρ _).2) hψT hwT
  refine ⟨ns, H, potK q w', w', hns, hHd, hreg', by rw [hφeq]; exact hψT, hwT, ?_⟩
  exact tendstoLocallyUniformly_massRadius (fun k ↦ hd (ns k))
    (hreg'.doublingWeight.isDoublingMeasure hreg'.doublingWith) hwT

/-- **Lemma 24** (p. 888) for the translates of one regular weight. -/
theorem lemma24 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (x : ℕ → ℂ) :
    ∃ (ns : ℕ → ℕ) (H : ℕ → ℂ → ℂ) (φ' w' : ℂ → ℝ), StrictMono ns ∧
      (∀ k, Differentiable ℂ (H k)) ∧ IsRegularWeight φ' w' Cd K ∧
      TendstoLocallyUniformly
        (fun k z ↦ φ (tau (x (ns k)) (massRadius (densityMeasure w) (x (ns k))) z) - (H k z).re)
        φ' atTop ∧
      TendstoLocallyUniformly
        (fun k ↦ pullbackDensity w (x (ns k)) (massRadius (densityMeasure w) (x (ns k)))) w'
        atTop ∧
      TendstoLocallyUniformly
        (fun k ↦ massRadius (densityMeasure
          (pullbackDensity w (x (ns k)) (massRadius (densityMeasure w) (x (ns k))))))
        (massRadius (densityMeasure w')) atTop := by
  have hμ := hφ.doublingWeight.isDoublingMeasure hφ.doublingWith
  exact exists_subseq_tendsto_of_isRegularWeight Cd K 1 1 one_pos
    (fun n z ↦ φ (tau (x n) (massRadius (densityMeasure w) (x n)) z))
    (fun n ↦ pullbackDensity w (x n) (massRadius (densityMeasure w) (x n)))
    (fun n ↦ hφ.comp_tau (x n) (hμ.massRadius_pos (x n)))
    (fun n ↦ by rw [massRadius_translDensity_zero hφ (x n)]; exact ⟨le_rfl, le_rfl⟩)

/-- **Corollary 25** (p. 890): for a `ρ`-separated `Λ` and any sequence `z_n`, a subsequence of
the translates converges weakly to a triple `(Λ', φ', w')` with `(φ', w')` regular with the same
constants and `Λ'` `ρ'`-separated with the same constant. -/
theorem corollary25 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K δ : ℝ} (hφ : IsRegularWeight φ w Cd K)
    {Λ : Set ℂ} (hΛ : IsRhoSeparatedWith (densityMeasure w) δ Λ) (z : ℕ → ℂ) :
    ∃ (ns : ℕ → ℕ) (H : ℕ → ℂ → ℂ) (φ' w' : ℂ → ℝ) (Λ' : Set ℂ), StrictMono ns ∧
      (∀ k, Differentiable ℂ (H k)) ∧ IsRegularWeight φ' w' Cd K ∧
      IsRhoSeparatedWith (densityMeasure w') δ Λ' ∧
      TendstoWeak (fun k ↦ tau (z (ns k)) (massRadius (densityMeasure w) (z (ns k))) ⁻¹' Λ)
        (fun k ζ ↦ φ (tau (z (ns k)) (massRadius (densityMeasure w) (z (ns k))) ζ) - (H k ζ).re)
        (fun k ↦ pullbackDensity w (z (ns k)) (massRadius (densityMeasure w) (z (ns k)))) atTop
        Λ' φ' w' := by
  obtain ⟨ns₁, H, φ', w', hns₁, hH, hreg', hφT, hwT, -⟩ := lemma24 hφ z
  obtain ⟨ns₂, Λ', hns₂, -, hΛT⟩ := exists_subseq_tendstoCompactwise
    (fun k ↦ tau (z (ns₁ k)) (massRadius (densityMeasure w) (z (ns₁ k))) ⁻¹' Λ)
  have hW : TendstoWeak
      (fun k ↦ tau (z (ns₁ (ns₂ k))) (massRadius (densityMeasure w) (z (ns₁ (ns₂ k)))) ⁻¹' Λ)
      (fun k ζ ↦ φ (tau (z (ns₁ (ns₂ k))) (massRadius (densityMeasure w) (z (ns₁ (ns₂ k)))) ζ) -
        (H (ns₂ k) ζ).re)
      (fun k ↦ pullbackDensity w (z (ns₁ (ns₂ k)))
        (massRadius (densityMeasure w) (z (ns₁ (ns₂ k))))) atTop Λ' φ' w' :=
    ⟨hΛT, TendstoLocallyUniformly.reindex hφT hns₂.tendsto_atTop,
      TendstoLocallyUniformly.reindex hwT hns₂.tendsto_atTop⟩
  refine ⟨ns₁ ∘ ns₂, H ∘ ns₂, φ', w', Λ', hns₁.comp hns₂, fun k ↦ hH _, hreg', ?_, hW⟩
  exact isRhoSeparatedWith_of_tendstoWeak (fun k ↦ hφ.transl _ (hH (ns₂ k))) hreg'
    (fun k ↦ (isRhoSeparatedWith_transl_iff hφ _ δ Λ).2 hΛ) hW

/-! ## Properties of `W(Λ, φ)` -/

theorem IsWeakLimit.isRegularWeight {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (h : IsWeakLimit φ w Λ φ' w' Λ') :
    IsRegularWeight φ' w' Cd K := by
  obtain ⟨x, H, hH, hw⟩ := h
  exact isRegularWeight_of_tendsto (b := 1) (fun n ↦ hφ.transl (x n) (hH n))
    (Eventually.of_forall fun n ↦ (massRadius_translDensity_zero hφ (x n)).le) hw.weight
    hw.density

theorem IsWeakLimit.isRhoSeparatedWith {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0}
    {K δ : ℝ} (hφ : IsRegularWeight φ w Cd K)
    (hΛ : IsRhoSeparatedWith (densityMeasure w) δ Λ) (h : IsWeakLimit φ w Λ φ' w' Λ') :
    IsRhoSeparatedWith (densityMeasure w') δ Λ' := by
  have hreg' := h.isRegularWeight hφ
  obtain ⟨x, H, hH, hw⟩ := h
  exact isRhoSeparatedWith_of_tendstoWeak (fun n ↦ hφ.transl (x n) (hH n)) hreg'
    (fun n ↦ (isRhoSeparatedWith_transl_iff hφ (x n) δ Λ).2 hΛ) hw

/-- Changing the limit weight by `Re G`, `G` entire, stays in `W(Λ, φ)`. -/
theorem IsWeakLimit.add_re {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ}
    (h : IsWeakLimit φ w Λ φ' w' Λ') {G : ℂ → ℂ} (hG : Differentiable ℂ G) :
    IsWeakLimit φ w Λ (fun z ↦ φ' z + (G z).re) w' Λ' := by
  obtain ⟨x, H, hH, hw⟩ := h
  refine ⟨x, fun n z ↦ H n z - G z, fun n ↦ (hH n).sub hG, hw.sets, ?_, hw.density⟩
  have h1 := hw.weight
  rw [Metric.tendstoLocallyUniformly_iff] at h1 ⊢
  intro ε hε z
  obtain ⟨t, ht, h2⟩ := h1 ε hε z
  refine ⟨t, ht, h2.mono fun n hn y hy ↦ ?_⟩
  convert hn y hy using 1
  simp only [Real.dist_eq, sub_re]
  ring_nf

theorem IsWeakLimit.isWeakLimitSet {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ}
    (h : IsWeakLimit φ w Λ φ' w' Λ') : IsWeakLimitSet (densityMeasure w) Λ Λ' :=
  let ⟨x, _, _, hw⟩ := h
  ⟨x, hw.sets⟩

/-! ## Lemma 26: densities of weak limits -/

/-- A `ρ`-separated set (constant `δ > 0`, doubling measure) has finitely many points in every
disc `D̄(z, rρ(z))` (M03 `countRho_le`). -/
private theorem finite_inter_closedBall_of_isRhoSeparatedWith {μ : Measure ℂ} {Cd : ℝ≥0} {δ : ℝ}
    (hδ : 0 < δ) (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ} (hΛ : IsRhoSeparatedWith μ δ Λ)
    (z : ℂ) (r : ℝ) : (Λ ∩ closedBall z (r * massRadius μ z)).Finite := by
  obtain ⟨C, s, -, -, hcnt⟩ := countRho_le Cd δ hδ
  have h := hcnt μ hμ Λ hΛ z (max r 1) (le_max_right _ _)
  have h' : (countRho μ Λ z (max r 1) : ℝ≥0∞) < ∞ := h.trans_lt ENNReal.ofReal_lt_top
  rw [ENat.toENNReal_lt_top, countRho, rhoClosedBall, Set.encard_lt_top_iff] at h'
  refine h'.subset (inter_subset_inter_right _ (closedBall_subset_closedBall ?_))
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (massRadius_nonneg _ _)

/-- **Upper counting inequality** (proof of Lemma 26(a)): if `Λs i ⇀ Λ'`, the densities converge
and `#(Λs i ∩ D̄_i^{r+1}(z)) / μ_i(D_i^{r+1}(z)) ≤ S` for all `i`, then
`#(Λ' ∩ D̄_*^r(z)) ≤ S μ'(D_*^{r+2}(z))`. -/
private theorem encard_inter_closedBall_le_of_tendsto {Λs : ι → Set ℂ} {ws : ι → ℂ → ℝ}
    {l : Filter ι} [l.NeBot] {Λ' : Set ℂ} {w' : ℂ → ℝ} {Cd : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ i, IsDoublingMeasure (densityMeasure (ws i)) Cd)
    (hd' : IsDoublingMeasure (densityMeasure w') Cd)
    (hsep' : IsRhoSeparatedWith (densityMeasure w') δ Λ')
    (hΛ : TendstoCompactwise Λs l Λ') (hw : TendstoLocallyUniformly ws w' l)
    {r : ℝ} (hr : 0 < r) (z : ℂ) {S : ℝ≥0∞}
    (hS : ∀ i, densityQuot (densityMeasure (ws i)) (Λs i) (r + 1) z ≤ S) :
    ((Λ' ∩ closedBall z (r * massRadius (densityMeasure w') z)).encard : ℝ≥0∞) ≤
      S * densityMeasure w' (ball z ((r + 2) * massRadius (densityMeasure w') z)) := by
  set μ' := densityMeasure w' with hμ'
  set ρ' := massRadius μ' with hρ'
  have hρz : 0 < ρ' z := hd'.massRadius_pos z
  set Z := Λ' ∩ closedBall z (r * ρ' z) with hZ
  have hZfin : Z.Finite := finite_inter_closedBall_of_isRhoSeparatedWith hδ hd' hsep' z r
  -- a positive lower bound for `ρ'` on the disc
  obtain ⟨y₀, -, hy₀⟩ := (isCompact_closedBall z (r * ρ' z)).exists_isMinOn
    (nonempty_closedBall.2 (by positivity)) hd'.continuous_massRadius.continuousOn
  set m := ρ' y₀ with hm
  have hm0 : 0 < m := hd'.massRadius_pos y₀
  set θ := min (δ * m / 3) (ρ' z / 2) with hθ
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  have hθm : θ ≤ δ * m / 3 := min_le_left _ _
  have hθρ : θ ≤ ρ' z / 2 := min_le_right _ _
  have hρT := TendstoLocallyUniformly.tendsto_apply
    (tendstoLocallyUniformly_massRadius hd hd' hw) z
  have hlo : (r * ρ' z + θ) / (r + 1) < ρ' z := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hhi : ρ' z < (r + 2) / (r + 1) * ρ' z := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]; nlinarith
  have hev : ∀ᶠ i in l, (Z.encard : ℝ≥0∞) ≤
      S * densityMeasure (ws i) (ball z ((r + 2) * ρ' z)) := by
    filter_upwards [(Filter.eventually_all_finite hZfin).2 fun y hy ↦ hΛ.1 y hy.1 θ hθ0,
      hρT.eventually (lt_mem_nhds hlo), hρT.eventually (gt_mem_nhds hhi)] with i h1 h2 h3
    set ρi := massRadius (densityMeasure (ws i)) z with hρi
    choose! f hfΛ hfd using h1
    have hmaps : MapsTo f Z (Λs i ∩ closedBall z ((r + 1) * ρi)) := fun y hy ↦ by
      refine ⟨hfΛ y hy, ?_⟩
      rw [mem_closedBall]
      have e1 := hfd y hy
      have e2 : dist y z ≤ r * ρ' z := hy.2
      have e3 := (div_lt_iff₀ (by linarith : (0 : ℝ) < r + 1)).1 h2
      linarith [dist_triangle (f y) y z]
    have hinj : InjOn f Z := fun y hy y' hy' hyy' ↦ by
      by_contra hne
      have e1 := hfd y hy
      have e2 := hfd y' hy'
      rw [hyy'] at e1
      have e3 : dist y y' < 2 * θ := by
        linarith [dist_triangle_left y y' (f y')]
      have e4 := hsep' y hy.1 y' hy'.1 hne
      have e5 : m ≤ ρ' y := hy₀ hy.2
      have e6 : ρ' y ≤ max (ρ' y) (ρ' y') := le_max_left _ _
      nlinarith
    have hρi0 : 0 < ρi := (hd i).massRadius_pos z
    have hcard := Set.encard_le_encard_of_injOn hmaps hinj
    have hq := hS i
    unfold densityQuot at hq
    rw [ENNReal.div_le_iff ((hd i).measure_ball_pos z (by positivity)).ne'
      ((hd i).measure_ball_lt_top _ _).ne] at hq
    calc (Z.encard : ℝ≥0∞) ≤ ((Λs i ∩ closedBall z ((r + 1) * ρi)).encard : ℝ≥0∞) :=
          ENat.toENNReal_le.2 hcard
      _ ≤ S * densityMeasure (ws i) (ball z ((r + 1) * ρi)) := hq
      _ ≤ S * densityMeasure (ws i) (ball z ((r + 2) * ρ' z)) := by
          refine mul_le_mul_of_nonneg_left (measure_mono (ball_subset_ball ?_)) zero_le
          rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)] at h3
          linarith
  exact ge_of_tendsto (ENNReal.Tendsto.const_mul (tendsto_densityMeasure_ball hw z _
    (hd'.measure_ball_lt_top _ _).ne) (Or.inl (hd'.measure_ball_pos z (by positivity)).ne')) hev

/-- **Lower counting inequality** (proof of Lemma 26(b)): if `Λs i ⇀ Λ'` (uniformly
`ρ`-separated), the densities converge and `I ≤ #(Λs i ∩ D̄_i^{r-1}(z)) / μ_i(D_i^{r-1}(z))` for
all `i`, then `I μ'(D_*^{r-2}(z)) ≤ #(Λ' ∩ D̄_*^r(z))`. -/
private theorem le_encard_inter_closedBall_of_tendsto {Λs : ι → Set ℂ} {ws : ι → ℂ → ℝ}
    {l : Filter ι} [l.NeBot] {Λ' : Set ℂ} {w' : ℂ → ℝ} {Cd : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ i, IsDoublingMeasure (densityMeasure (ws i)) Cd)
    (hd' : IsDoublingMeasure (densityMeasure w') Cd)
    (hsep : ∀ i, IsRhoSeparatedWith (densityMeasure (ws i)) δ (Λs i))
    (hΛ : TendstoCompactwise Λs l Λ') (hw : TendstoLocallyUniformly ws w' l)
    {r : ℝ} (hr : 2 < r) (z : ℂ) {I : ℝ≥0∞}
    (hI : ∀ i, I ≤ densityQuot (densityMeasure (ws i)) (Λs i) (r - 1) z) :
    I * densityMeasure w' (ball z ((r - 2) * massRadius (densityMeasure w') z)) ≤
      ((Λ' ∩ closedBall z (r * massRadius (densityMeasure w') z)).encard : ℝ≥0∞) := by
  set μ' := densityMeasure w' with hμ'
  set ρ' := massRadius μ' with hρ'
  have hρz : 0 < ρ' z := hd'.massRadius_pos z
  set Z := Λ' ∩ closedBall z (r * ρ' z) with hZ
  set R₀ := ‖z‖ + r * ρ' z + 1 with hR₀
  obtain ⟨y₀, -, hy₀⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_isMinOn
    (nonempty_closedBall.2 (by positivity)) hd'.continuous_massRadius.continuousOn
  set m := ρ' y₀ with hm
  have hm0 : 0 < m := hd'.massRadius_pos y₀
  set θ := min (δ * m / 6) (ρ' z / 2) with hθ
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  have hθm : θ ≤ δ * m / 6 := min_le_left _ _
  have hθρ : θ ≤ ρ' z / 2 := min_le_right _ _
  have hρU := tendstoLocallyUniformly_massRadius hd hd' hw
  have hρT := TendstoLocallyUniformly.tendsto_apply hρU z
  have hhi : ρ' z < (r * ρ' z - θ) / (r - 1) := by
    rw [lt_div_iff₀ (by linarith)]; nlinarith
  have hlo : (r - 2) / (r - 1) * ρ' z < ρ' z := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  have hev : ∀ᶠ i in l,
      I * densityMeasure (ws i) (ball z ((r - 2) * ρ' z)) ≤ (Z.encard : ℝ≥0∞) := by
    filter_upwards [hΛ.2 R₀ θ hθ0,
      Metric.tendstoUniformlyOn_iff.1 (tendstoLocallyUniformly_iff_forall_isCompact.1 hρU _
        (isCompact_closedBall (0 : ℂ) R₀)) (m / 2) (half_pos hm0),
      hρT.eventually (gt_mem_nhds hhi), hρT.eventually (lt_mem_nhds hlo)] with i h1 h2 h3 h4
    set ρi := massRadius (densityMeasure (ws i)) z with hρi
    have hρi0 : 0 < ρi := (hd i).massRadius_pos z
    have h3' : (r - 1) * ρi ≤ r * ρ' z - θ := by
      rw [lt_div_iff₀ (by linarith)] at h3; linarith
    set T := Λs i ∩ closedBall z ((r - 1) * ρi) with hT
    have hTR : ∀ a ∈ T, ‖a‖ ≤ R₀ := fun a ha ↦ by
      have e1 : dist a z ≤ (r - 1) * ρi := ha.2
      have e2 := norm_le_norm_add_norm_sub' a z
      rw [← dist_eq_norm] at e2
      linarith
    choose! π hπΛ hπd using h1
    have hmaps : MapsTo π T Z := fun a ha ↦ by
      refine ⟨hπΛ a ha.1 (hTR a ha), ?_⟩
      rw [mem_closedBall]
      have e1 := hπd a ha.1 (hTR a ha)
      have e2 : dist a z ≤ (r - 1) * ρi := ha.2
      linarith [dist_triangle (π a) a z, dist_comm (π a) a]
    have hinj : InjOn π T := fun a ha a' ha' haa' ↦ by
      by_contra hne
      have e1 := hπd a ha.1 (hTR a ha)
      have e2 := hπd a' ha'.1 (hTR a' ha')
      rw [haa'] at e1
      have e3 : dist a a' < 2 * θ := by
        linarith [dist_triangle a (π a') a', dist_comm (π a') a']
      have e4 := hsep i a ha.1 a' ha'.1 hne
      have e5 := h2 a (mem_closedBall_zero_iff.2 (hTR a ha))
      rw [Real.dist_eq] at e5
      have e6 : m ≤ ρ' a := hy₀ (mem_closedBall_zero_iff.2 (hTR a ha))
      have e7 : massRadius (densityMeasure (ws i)) a ≤
          max (massRadius (densityMeasure (ws i)) a) (massRadius (densityMeasure (ws i)) a') :=
        le_max_left _ _
      have e8 : m / 2 ≤ massRadius (densityMeasure (ws i)) a := by linarith [abs_lt.1 e5]
      have e9 := mul_le_mul_of_nonneg_left (e8.trans e7) hδ.le
      linarith
    have hcard := Set.encard_le_encard_of_injOn hmaps hinj
    have hq := hI i
    unfold densityQuot at hq
    rw [ENNReal.le_div_iff_mul_le
      (Or.inl ((hd i).measure_ball_pos z (mul_pos (by linarith) hρi0)).ne')
      (Or.inl ((hd i).measure_ball_lt_top _ _).ne)] at hq
    calc I * densityMeasure (ws i) (ball z ((r - 2) * ρ' z))
        ≤ I * densityMeasure (ws i) (ball z ((r - 1) * ρi)) := by
          refine mul_le_mul_of_nonneg_left (measure_mono (ball_subset_ball ?_)) zero_le
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)] at h4
          linarith
      _ ≤ (T.encard : ℝ≥0∞) := hq
      _ ≤ (Z.encard : ℝ≥0∞) := ENat.toENNReal_le.2 hcard
  exact le_of_tendsto (ENNReal.Tendsto.const_mul (tendsto_densityMeasure_ball hw z _
    (hd'.measure_ball_lt_top _ _).ne)
    (Or.inl (hd'.measure_ball_pos z (mul_pos (by linarith) hρz)).ne')) hev

private theorem tendsto_ofReal_one_add :
    Tendsto (fun η : ℝ ↦ ENNReal.ofReal (1 + η)) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous fun η : ℝ ↦ ENNReal.ofReal (1 + η) :=
    ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)
  have h := hc.tendsto 0
  simp only [add_zero, ENNReal.ofReal_one] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- **Lemma 26**, quantitative form of (a): `D⁺_{Δφ*}(Λ*) ≤ D⁺_{Δφ}(Λ)`. -/
theorem lemma26_upperDensity_le {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (hΛ : IsRhoSeparated (densityMeasure w) Λ)
    (h : IsWeakLimit φ w Λ φ' w' Λ') :
    upperDensity (densityMeasure w') Λ' ≤ upperDensity (densityMeasure w) Λ := by
  have hreg' := h.isRegularWeight hφ
  obtain ⟨δ, hδ, hsep⟩ := (isRhoSeparated_iff _ _).1 hΛ
  have hsep' := h.isRhoSeparatedWith hφ hsep
  obtain ⟨x, H, hH, hW⟩ := h
  have hd' := hreg'.doublingWeight.isDoublingMeasure hreg'.doublingWith
  have hdn : ∀ n, IsDoublingMeasure (densityMeasure
      (pullbackDensity w (x n) (massRadius (densityMeasure w) (x n)))) Cd := fun n ↦
    (hφ.transl (x n) (hH n)).doublingWeight.isDoublingMeasure
      (hφ.transl (x n) (hH n)).doublingWith
  set S : ℝ → ℝ≥0∞ := fun t ↦ ⨆ ζ, densityQuot (densityMeasure w) Λ t ζ with hSdef
  have hS : ∀ t n z, densityQuot
      (densityMeasure (pullbackDensity w (x n) (massRadius (densityMeasure w) (x n))))
      (tau (x n) (massRadius (densityMeasure w) (x n)) ⁻¹' Λ) t z ≤ S t := fun t n z ↦ by
    rw [densityQuot_transl hφ]
    exact le_iSup (fun ζ ↦ densityQuot (densityMeasure w) Λ t ζ) _
  have key : ∀ η : ℝ, 0 < η → upperDensity (densityMeasure w') Λ' ≤
      ENNReal.ofReal (1 + η) * upperDensity (densityMeasure w) Λ := by
    intro η hη
    obtain ⟨R₀, -, hL11⟩ := lemma11 Cd (fun _ ↦ 2)
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id) η hη
    have hT : ∀ r, max R₀ 1 ≤ r → ⨆ z, densityQuot (densityMeasure w') Λ' r z ≤
        ENNReal.ofReal (1 + η) * S (r + 1) := by
      intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le one_pos (le_of_max_le_right hr)
      refine iSup_le fun z ↦ ?_
      have hρz := hd'.massRadius_pos z
      have hcount := encard_inter_closedBall_le_of_tendsto hδ hdn hd' hsep' hW.sets hW.density
        hr0 z (fun n ↦ hS (r + 1) n z)
      have hL := (hL11 _ hd' z r (le_of_max_le_left hr)).1
      simp only [rhoBall] at hL
      unfold densityQuot
      rw [ENNReal.div_le_iff (hd'.measure_ball_pos z (by positivity)).ne'
        (hd'.measure_ball_lt_top _ _).ne]
      calc _ ≤ S (r + 1) *
            densityMeasure w' (ball z ((r + 2) * massRadius (densityMeasure w') z)) := hcount
        _ ≤ S (r + 1) * (ENNReal.ofReal (1 + η) *
            densityMeasure w' (ball z (r * massRadius (densityMeasure w') z))) :=
          mul_le_mul_of_nonneg_left hL zero_le
        _ = ENNReal.ofReal (1 + η) * S (r + 1) *
            densityMeasure w' (ball z (r * massRadius (densityMeasure w') z)) := by ring
    calc upperDensity (densityMeasure w') Λ'
        ≤ limsup (fun r ↦ ENNReal.ofReal (1 + η) * S (r + 1)) atTop :=
          limsup_le_limsup (eventually_atTop.2 ⟨max R₀ 1, hT⟩)
      _ = ENNReal.ofReal (1 + η) * limsup (fun r ↦ S (r + 1)) atTop :=
          ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (1 + η) * upperDensity (densityMeasure w) Λ := by
          congr 1
          change limsup (S ∘ fun r ↦ r + 1) atTop = limsup S atTop
          rw [limsup_comp, map_add_atTop_eq]
  have hlim := ENNReal.Tendsto.mul_const tendsto_ofReal_one_add (Or.inl one_ne_zero)
    (b := upperDensity (densityMeasure w) Λ)
  rw [one_mul] at hlim
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun η hη ↦ key η hη)

/-- **Lemma 26**, quantitative form of (b): `D⁻_{Δφ}(Λ) ≤ D⁻_{Δφ*}(Λ*)`. -/
theorem lemma26_lowerDensity_le {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (hΛ : IsRhoSeparated (densityMeasure w) Λ)
    (h : IsWeakLimit φ w Λ φ' w' Λ') :
    lowerDensity (densityMeasure w) Λ ≤ lowerDensity (densityMeasure w') Λ' := by
  have hreg' := h.isRegularWeight hφ
  obtain ⟨δ, hδ, hsep⟩ := (isRhoSeparated_iff _ _).1 hΛ
  obtain ⟨x, H, hH, hW⟩ := h
  have hd' := hreg'.doublingWeight.isDoublingMeasure hreg'.doublingWith
  have hdn : ∀ n, IsDoublingMeasure (densityMeasure
      (pullbackDensity w (x n) (massRadius (densityMeasure w) (x n)))) Cd := fun n ↦
    (hφ.transl (x n) (hH n)).doublingWeight.isDoublingMeasure
      (hφ.transl (x n) (hH n)).doublingWith
  have hsepn : ∀ n, IsRhoSeparatedWith
      (densityMeasure (pullbackDensity w (x n) (massRadius (densityMeasure w) (x n)))) δ
      (tau (x n) (massRadius (densityMeasure w) (x n)) ⁻¹' Λ) := fun n ↦
    (isRhoSeparatedWith_transl_iff hφ (x n) δ Λ).2 hsep
  set I : ℝ → ℝ≥0∞ := fun t ↦ ⨅ ζ, densityQuot (densityMeasure w) Λ t ζ with hIdef
  have hI : ∀ t n z, I t ≤ densityQuot
      (densityMeasure (pullbackDensity w (x n) (massRadius (densityMeasure w) (x n))))
      (tau (x n) (massRadius (densityMeasure w) (x n)) ⁻¹' Λ) t z := fun t n z ↦ by
    rw [densityQuot_transl hφ]
    exact iInf_le (fun ζ ↦ densityQuot (densityMeasure w) Λ t ζ) _
  have key : ∀ η : ℝ, 0 < η → (ENNReal.ofReal (1 + η))⁻¹ * lowerDensity (densityMeasure w) Λ ≤
      lowerDensity (densityMeasure w') Λ' := by
    intro η hη
    obtain ⟨R₀, -, hL11⟩ := lemma11 Cd (fun _ ↦ 2)
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id) η hη
    set c := ENNReal.ofReal (1 + η) with hc
    have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
    have hT : ∀ r, max R₀ 3 ≤ r →
        c⁻¹ * I (r - 1) ≤ ⨅ z, densityQuot (densityMeasure w') Λ' r z := by
      intro r hr
      have hr2 : 2 < r := by linarith [le_max_right R₀ 3]
      refine le_iInf fun z ↦ ?_
      have hρz := hd'.massRadius_pos z
      have hcount := le_encard_inter_closedBall_of_tendsto hδ hdn hd' hsepn hW.sets hW.density
        hr2 z (fun n ↦ hI (r - 1) n z)
      have hL := (hL11 _ hd' z r (le_of_max_le_left hr)).2
      simp only [rhoBall] at hL
      unfold densityQuot
      rw [ENNReal.le_div_iff_mul_le
        (Or.inl (hd'.measure_ball_pos z (mul_pos (by linarith) hρz)).ne')
        (Or.inl (hd'.measure_ball_lt_top _ _).ne)]
      calc c⁻¹ * I (r - 1) * densityMeasure w' (ball z (r * massRadius (densityMeasure w') z))
          ≤ c⁻¹ * I (r - 1) * (c *
            densityMeasure w' (ball z ((r - 2) * massRadius (densityMeasure w') z))) :=
            mul_le_mul_of_nonneg_left hL zero_le
        _ = I (r - 1) *
            densityMeasure w' (ball z ((r - 2) * massRadius (densityMeasure w') z)) := by
            rw [mul_comm c⁻¹, mul_assoc, ← mul_assoc c⁻¹,
              ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
        _ ≤ _ := hcount
    calc c⁻¹ * lowerDensity (densityMeasure w) Λ
        = c⁻¹ * liminf (fun r ↦ I (r - 1)) atTop := by
          congr 1
          change liminf I atTop = liminf (I ∘ fun r ↦ r - 1) atTop
          rw [liminf_comp, map_sub_atTop_eq]
      _ = liminf (fun r ↦ c⁻¹ * I (r - 1)) atTop :=
          (ENNReal.liminf_const_mul_of_ne_top (ENNReal.inv_ne_top.2 hc0)).symm
      _ ≤ lowerDensity (densityMeasure w') Λ' :=
          liminf_le_liminf (eventually_atTop.2 ⟨max R₀ 3, hT⟩)
  have h1 : Tendsto (fun η : ℝ ↦ (ENNReal.ofReal (1 + η))⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_inv_iff.2 tendsto_ofReal_one_add
  have hlim := ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero)
    (b := lowerDensity (densityMeasure w) Λ)
  rw [one_mul] at hlim
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun η hη ↦ key η hη)

/-- **Lemma 26(a)** (p. 890). -/
theorem lemma26a {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (hΛ : IsRhoSeparated (densityMeasure w) Λ)
    (h : IsWeakLimit φ w Λ φ' w' Λ') (hD : upperDensity (densityMeasure w) Λ < criticalDensity) :
    upperDensity (densityMeasure w') Λ' < criticalDensity :=
  (lemma26_upperDensity_le hφ hΛ h).trans_lt hD

/-- **Lemma 26(b)** (p. 890). -/
theorem lemma26b {φ w φ' w' : ℂ → ℝ} {Λ Λ' : Set ℂ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (hΛ : IsRhoSeparated (densityMeasure w) Λ)
    (h : IsWeakLimit φ w Λ φ' w' Λ') (hD : criticalDensity < lowerDensity (densityMeasure w) Λ) :
    criticalDensity < lowerDensity (densityMeasure w') Λ' :=
  hD.trans_le (lemma26_lowerDensity_le hφ hΛ h)

/-! ## Normal families for converging weights -/


/-- **Montel for varying weights** (sup form): if `φs n → φ'` locally uniformly (`φ'` continuous)
and `|f_n| e^{-φs n} ≤ C`, a subsequence converges locally uniformly to an entire `g` with
`|g| e^{-φ'} ≤ C`.  (Corollary of M01's
`exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall`.) -/
theorem exists_subseq_tendsto_of_norm_mul_exp_le {φs : ℕ → ℂ → ℝ} {φ' : ℂ → ℝ}
    (hφ' : Continuous φ') (hφ : TendstoLocallyUniformly φs φ' atTop) {f : ℕ → ℂ → ℂ}
    (hf : ∀ n, Differentiable ℂ (f n)) {C : ℝ}
    (hC : ∀ n z, ‖f n z‖ * Real.exp (-φs n z) ≤ C) :
    ∃ (ns : ℕ → ℕ) (g : ℂ → ℂ), StrictMono ns ∧ Differentiable ℂ g ∧
      TendstoLocallyUniformly (fun k ↦ f (ns k)) g atTop ∧
      ∀ z, ‖g z‖ * Real.exp (-φ' z) ≤ C := by
  have hbd : ∀ R : ℝ, ∃ B : ℝ, ∀ n, ∀ z ∈ closedBall (0 : ℂ) R, ‖f n z‖ ≤ B := by
    intro R
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      hφ'.continuousOn
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1
      (tendstoLocallyUniformly_iff_forall_isCompact.1 hφ _ (isCompact_closedBall 0 R)) 1 one_pos)
    choose B hB using fun n ↦ (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      (hf n).continuous.continuousOn
    refine ⟨max (max C 0 * Real.exp (M + 1)) (∑ n ∈ Finset.range N, |B n|), fun n z hz ↦ ?_⟩
    rcases lt_or_ge n N with hn | hn
    · refine le_max_of_le_right ((hB n z hz).trans ((le_abs_self _).trans ?_))
      exact Finset.single_le_sum (f := fun n ↦ |B n|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 hn)
    · refine le_max_of_le_left ?_
      have h1 := hN n hn z hz
      have h2 := hM z hz
      rw [Real.dist_eq] at h1
      rw [Real.norm_eq_abs] at h2
      have hφn : φs n z ≤ M + 1 := by linarith [abs_lt.1 h1, abs_le.1 h2]
      calc ‖f n z‖ = ‖f n z‖ * Real.exp (-φs n z) * Real.exp (φs n z) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ max C 0 * Real.exp (φs n z) :=
            mul_le_mul_of_nonneg_right ((hC n z).trans (le_max_left _ _)) (Real.exp_pos _).le
        _ ≤ max C 0 * Real.exp (M + 1) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hφn) (le_max_right _ _)
  obtain ⟨ns, hns, g, hg, hT⟩ := exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall hf hbd
  refine ⟨ns, g, hns, hg, hT, fun z ↦ ?_⟩
  have t1 := (TendstoLocallyUniformly.tendsto_apply hT z).norm
  have t2 := (TendstoLocallyUniformly.tendsto_apply
    (TendstoLocallyUniformly.reindex hφ hns.tendsto_atTop) z).neg.rexp
  exact le_of_tendsto' (t1.mul t2) fun k ↦ hC (ns k) z

/-- **Normal families in `F^p` for converging regular weights** (Montel + Fatou): a bounded
sequence `f_n ∈ F^p_{φ_n}` has a subsequence converging locally uniformly to `g ∈ F^p_{φ'}` with
`‖g‖ ≤ liminf ‖f_n‖`.  (Corollary of M07's `exists_subseq_tendsto_fock`, with the convergence of
`ρ` from `tendstoLocallyUniformly_massRadius`.) -/
theorem exists_subseq_tendsto_of_fockNorm_le {φs ws : ℕ → ℂ → ℝ} {φ' w' : ℂ → ℝ}
    {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hreg : ∀ n, IsRegularWeight (φs n) (ws n) Cd K) (hreg' : IsRegularWeight φ' w' Cd K)
    (hφ : TendstoLocallyUniformly φs φ' atTop) (hw : TendstoLocallyUniformly ws w' atTop)
    {f : ℕ → ℂ → ℂ} (hf : ∀ n, MemFock (φs n) (densityMeasure (ws n)) p (f n)) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hfC : ∀ n, fockNorm (φs n) (densityMeasure (ws n)) p (f n) ≤ C) :
    ∃ (ns : ℕ → ℕ) (g : ℂ → ℂ), StrictMono ns ∧ MemFock φ' (densityMeasure w') p g ∧
      TendstoLocallyUniformly (fun k ↦ f (ns k)) g atTop ∧
      fockNorm φ' (densityMeasure w') p g ≤
        liminf (fun n ↦ fockNorm (φs n) (densityMeasure (ws n)) p (f n)) atTop := by
  have hd : ∀ n, IsDoublingMeasure (densityMeasure (ws n)) Cd := fun n ↦
    (hreg n).doublingWeight.isDoublingMeasure (hreg n).doublingWith
  have hd' := hreg'.doublingWeight.isDoublingMeasure hreg'.doublingWith
  have hρ := tendstoLocallyUniformly_massRadius hd hd' hw
  obtain ⟨ns, g, hns, hg, hT, hle⟩ := exists_subseq_tendsto_fock Cd hp
    (fun n ↦ (hreg n).doublingWeight) (fun n ↦ (hreg n).doublingWith) hφ
    (TendstoLocallyUniformly.tendsto_apply hρ)
    (fun n ↦ (hf n).1) (M := C.toNNReal) fun n ↦ by rw [ENNReal.coe_toNNReal hC]; exact hfC n
  refine ⟨ns, g, hns, ⟨hg, hle.trans_lt ?_⟩, hT, hle⟩
  exact (liminf_le_of_frequently_le' (Frequently.of_forall hfC)).trans_lt hC.lt_top

end MMO
