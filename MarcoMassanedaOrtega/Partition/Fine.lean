import MarcoMassanedaOrtega.Partition.Coarse

/-!
# M05 — The fine partition into rectangles of mass one (blueprint `M05_Partition.md`, §3.2)

Every coarse rectangle (side ratio `≤ 3`, integer mass `n ≥ 1`, `exists_coarse_partition`) is
split by OC's bisection-and-slicing `OC.exists_rect_partition` into `n` rectangles of mass `1` and
side ratio `≤ L`, with `L` depending only on the doubling constant; the pieces are re-indexed
by `ℕ`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO.Partition

/-- A countable family of finite partitions of disjoint blocks, reindexed by `ℕ`.
(Copied from `../MR1949832/OrtegaCerdaMultipliers/Partition/Lemma4.lean`, commit `0b811f4`,
`OC.l4_sigma_partition`, with the index set `ℤ × ℤ` replaced by `ℕ`.) -/
theorem sigma_partition {n : ℕ → ℕ} (hn : ∀ j, 1 ≤ n j) (B : ℕ → Set ℂ)
    (hB : Pairwise (Function.onFun Disjoint B)) (f : (Σ j : ℕ, Fin (n j)) → Set ℂ)
    (hf : ∀ j, Pairwise (Function.onFun Disjoint fun a : Fin (n j) ↦ f ⟨j, a⟩))
    (hfB : ∀ j, ⋃ a, f ⟨j, a⟩ = B j) :
    ∃ e : ℕ ≃ (Σ j : ℕ, Fin (n j)), Pairwise (Function.onFun Disjoint fun i ↦ f (e i)) ∧
      ⋃ i, f (e i) = ⋃ j, B j := by
  have : Infinite (Σ j : ℕ, Fin (n j)) :=
    Infinite.of_injective (fun j : ℕ ↦ (⟨j, ⟨0, hn j⟩⟩ : Σ j : ℕ, Fin (n j)))
      (fun a b h ↦ congrArg Sigma.fst h)
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := Σ j : ℕ, Fin (n j))
  have hsub : ∀ j a, f ⟨j, a⟩ ⊆ B j := fun j a ↦
    (hfB j) ▸ subset_iUnion (fun a ↦ f ⟨j, a⟩) a
  have hfd : Pairwise (Function.onFun Disjoint f) := by
    rintro ⟨j, a⟩ ⟨j', b⟩ hne
    by_cases h : j = j'
    · subst h
      have : a ≠ b := fun hab ↦ hne (by rw [hab])
      exact hf j this
    · exact (hB h).mono (hsub j a) (hsub j' b)
  refine ⟨e, fun i j hij ↦ hfd (fun h ↦ hij (e.injective h)), ?_⟩
  rw [e.surjective.iUnion_comp f, iUnion_sigma]
  exact iUnion_congr hfB

/-- Bounded rectangles.  (Copied from `../MR1949832/OrtegaCerdaMultipliers/Partition/Lemma4.lean`,
commit `0b811f4`, `OC.l4_rect_subset_ball`.) -/
theorem rect_subset_ball (x₁ x₂ y₁ y₂ : ℝ) :
    OC.rect x₁ x₂ y₁ y₂ ⊆ ball 0 (|x₁| + |x₂| + |y₁| + |y₂| + 1) := by
  rintro z ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  rw [mem_ball_zero_iff]
  have h0 := Complex.norm_le_abs_re_add_abs_im z
  have : |z.re| ≤ |x₁| + |x₂| := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le x₁, le_abs_self x₂, abs_nonneg x₁, abs_nonneg x₂]
  have : |z.im| ≤ |y₁| + |y₂| := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le y₁, le_abs_self y₂, abs_nonneg y₁, abs_nonneg y₂]
  linarith

/-- Rectangles have finite mass. -/
theorem measure_rect_lt_top {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd)
    (x₁ x₂ y₁ y₂ : ℝ) : μ (OC.rect x₁ x₂ y₁ y₂) < ∞ :=
  (measure_mono (rect_subset_ball x₁ x₂ y₁ y₂)).trans_lt (hμ.measure_ball_lt_top _ _)

/-- The side-ratio bound of the fine partition: `OC.rectRatioBound ⌈Cd⁵⌉ Cd³ 1`. -/
def unitRatioBound (Cd : ℝ≥0) : ℝ :=
  OC.rectRatioBound ⌈(Cd : ℝ) ^ 5⌉₊ ((Cd : ℝ) ^ 3) 1

theorem one_le_unitRatioBound (Cd : ℝ≥0) : 1 ≤ unitRatioBound Cd :=
  OC.one_le_rectRatioBound _ _ _

/-- **The fine partition** (blueprint §3.2): a partition of `ℂ` into rectangles of `μ`-mass `1` and
side ratio `≤ unitRatioBound Cd`. -/
theorem exists_unit_partition {Cd : ℝ≥0} {μ : Measure ℂ} (hμ : IsDoublingMeasure μ Cd) :
    ∃ q : ℕ → ℝ × ℝ × ℝ × ℝ,
      Pairwise (Function.onFun Disjoint fun i ↦ OC.rect (q i).1 (q i).2.1 (q i).2.2.1 (q i).2.2.2) ∧
      (⋃ i, OC.rect (q i).1 (q i).2.1 (q i).2.2.1 (q i).2.2.2) = univ ∧
      ∀ i, μ (OC.rect (q i).1 (q i).2.1 (q i).2.2.1 (q i).2.2.2) = 1 ∧
        OC.IsRectLE (unitRatioBound Cd) (q i).1 (q i).2.1 (q i).2.2.1 (q i).2.2.2 := by
  set C₀ : ℕ := ⌈(Cd : ℝ) ^ 5⌉₊ with hC₀
  set C_E : ℝ := (Cd : ℝ) ^ 3 with hCE
  -- the threshold `C₀`: a ratio-`3` rectangle of mass `> C₀` has middle third of mass `> 1`
  have hC5 : (Cd : ℝ≥0∞) ^ 5 ≤ (C₀ : ℝ≥0∞) := by
    rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by push_cast; exact Nat.le_ceil _)
  have hC₀' : ∀ x₁ x₂ y₁ y₂ : ℝ, OC.IsRectLE 3 x₁ x₂ y₁ y₂ → True →
      (C₀ : ℝ≥0∞) < μ (OC.rect x₁ x₂ y₁ y₂) → 1 < μ (OC.midThird x₁ x₂ y₁ y₂) := by
    intro x₁ x₂ y₁ y₂ hg _ hlt
    obtain ⟨p, r, hr, -, hin, hout⟩ := OC.rect_inner_outer (by norm_num : (1 : ℝ) ≤ 3) hg
    have h32 : μ (OC.rect x₁ x₂ y₁ y₂) ≤ (Cd : ℝ≥0∞) ^ 5 * μ (OC.midThird x₁ x₂ y₁ y₂) := by
      calc μ (OC.rect x₁ x₂ y₁ y₂) ≤ μ (ball p (2 ^ 5 * r)) :=
            measure_mono (hout.trans (ball_subset_ball (by nlinarith)))
        _ ≤ (Cd : ℝ≥0∞) ^ 5 * μ (ball p r) := hμ.measure_ball_two_pow_le p r 5
        _ ≤ (Cd : ℝ≥0∞) ^ 5 * μ (OC.midThird x₁ x₂ y₁ y₂) := by gcongr
    by_contra hle
    push Not at hle
    have := hlt.trans_le (h32.trans (by
      calc (Cd : ℝ≥0∞) ^ 5 * μ (OC.midThird x₁ x₂ y₁ y₂) ≤ (Cd : ℝ≥0∞) ^ 5 * 1 := by gcongr
        _ ≤ (C₀ : ℝ≥0∞) := by rw [mul_one]; exact hC5))
    exact lt_irrefl _ this
  -- doubling at all scales
  have hσ' : ∀ x₁ x₂ y₁ y₂ : ℝ, OC.IsRectLE 3 x₁ x₂ y₁ y₂ → True →
      1 * max (x₂ - x₁) (y₂ - y₁) ≤ max (x₂ - x₁) (y₂ - y₁) ∧
      ∀ w ∈ OC.rect x₁ x₂ y₁ y₂, ∀ r : ℝ, 0 < r → r ≤ max (x₂ - x₁) (y₂ - y₁) →
        μ (ball w (4 * r)) ≤ ENNReal.ofReal C_E * μ (ball w (r / 2)) := by
    intro x₁ x₂ y₁ y₂ _ _
    refine ⟨by rw [one_mul], fun w _ r _ _ ↦ ?_⟩
    have := hμ.measure_ball_two_pow_le w (r / 2) 3
    rw [show (2 : ℝ) ^ 3 * (r / 2) = 4 * r by ring] at this
    rw [hCE, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal]
    exact this
  have hpart := OC.exists_rect_partition hμ.measure_re_eq hμ.measure_im_eq
    (fun _ _ _ _ ↦ True) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ trivial)
    (fun x₁ x₂ y₁ y₂ _ ↦ measure_rect_lt_top hμ x₁ x₂ y₁ y₂) C₀ hC₀'
    (fun x₁ x₂ y₁ y₂ ↦ max (x₂ - x₁) (y₂ - y₁)) C_E 1 one_pos hσ'
  -- the coarse blocks and their fine pieces
  obtain ⟨B, hBdisj, hBcov, hB⟩ := exists_coarse_partition hμ
  choose n hn1 hnμ using fun j ↦ (hB j).2
  have hblock : ∀ j, ∃ q : Fin (n j) → ℝ × ℝ × ℝ × ℝ,
      Pairwise (Function.onFun Disjoint fun i ↦
        OC.rect (q i).1 (q i).2.1 (q i).2.2.1 (q i).2.2.2) ∧
      (⋃ i, OC.rect (q i).1 (q i).2.1 (q i).2.2.1 (q i).2.2.2) =
        OC.rect (B j).1 (B j).2.1 (B j).2.2.1 (B j).2.2.2 ∧
      ∀ i, μ (OC.rect (q i).1 (q i).2.1 (q i).2.2.1 (q i).2.2.2) = 1 ∧
        OC.IsRectLE (unitRatioBound Cd) (q i).1 (q i).2.1 (q i).2.2.1 (q i).2.2.2 := by
    intro j
    obtain ⟨q, h1, h2, h3⟩ := hpart (n j) _ _ _ _ (hn1 j) (hB j).1 trivial (hnμ j)
    exact ⟨q, h1, h2, fun i ↦ ⟨(h3 i).1, (h3 i).2.1⟩⟩
  choose q hqdisj hqunion hqprops using hblock
  set f : (Σ j : ℕ, Fin (n j)) → Set ℂ := fun p ↦
    OC.rect (q p.1 p.2).1 (q p.1 p.2).2.1 (q p.1 p.2).2.2.1 (q p.1 p.2).2.2.2 with hf
  obtain ⟨e, hedisj, heunion⟩ := sigma_partition hn1
    (fun j ↦ OC.rect (B j).1 (B j).2.1 (B j).2.2.1 (B j).2.2.2) hBdisj f
    (fun j ↦ hqdisj j) (fun j ↦ hqunion j)
  refine ⟨fun i ↦ q (e i).1 (e i).2, hedisj, by rw [heunion, hBcov], fun i ↦ hqprops _ _⟩

end MMO.Partition
