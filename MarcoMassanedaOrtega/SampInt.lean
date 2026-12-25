/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.SampInt.Lemma27b
import MarcoMassanedaOrtega.SampInt.Cutoff
import MarcoMassanedaOrtega.SampInt.Interp
import MarcoMassanedaOrtega.SampInt.Lemma29
import MarcoMassanedaOrtega.SampInt.ApproxMain

/-!
# M13, part 1 — Preliminary properties of sampling and interpolating sequences
(paper, §4 and §4.1, pp. 890–894)

Blueprint: `blueprint/M13_SampInt.md`.

* The interpolation constant (`IsInterpolating.exists_isInterpolatingWith`, Baire category
  in `ℓ^p(Λ)`; the paper's "closed graph theorem", p. 864).
* Lemma 27 (a)–(d), with gradient-free proofs.
* The two transfer lemmas between a weak limit and its approximants
  (`exists_approx_of_tendstoWeak`, limit → approximants, via Theorem C in `L^p(σ)`;
  `isInterpolatingWith_of_tendstoWeak`, approximants → limit, via normal families and Fatou),
  and Proposition 28 (a), (b) in the abstract form (`isSampling_of_tendstoWeak`) and as printed.
* Lemma 29 and Corollary 30 (Beurling's characterisation of `Samp F^∞_φ`).

Lemma 27 and the interpolation constant are stated for general doubling weights (they are used
in Theorem 31, which is a main statement for general weights); everything involving weak
limits is stated for regular weights (`IsRegularWeight`, blueprint README §2.7).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-- `Λ` is a *uniqueness set* for `F^p_φ`: the only `f ∈ F^p_φ` vanishing on `Λ` is `0`. -/
def IsUniquenessSet (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (Λ : Set ℂ) : Prop :=
  ∀ f : ℂ → ℂ, MemFock φ μ p f → (∀ a ∈ Λ, f a = 0) → f = 0

theorem isSampling_iff_exists_isSamplingWith (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞)
    (Λ : Set ℂ) : IsSampling φ μ p Λ ↔ ∃ C : ℝ≥0, 0 < C ∧ IsSamplingWith φ μ p Λ C := Iff.rfl

theorem IsInterpolatingWith.isInterpolating {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞}
    {Λ : Set ℂ} {M : ℝ≥0} (h : IsInterpolatingWith φ μ p Λ M) : IsInterpolating φ μ p Λ :=
  fun v hv ↦ (h v hv).imp fun _ hf ↦ ⟨hf.1, hf.2.1⟩

/-- **The interpolation constant** (paper, p. 864): an interpolating sequence interpolates with
a bound `‖f‖ ≤ M ‖v‖`.  Proof by the Baire category theorem in `ℓ^p(Λ)`, normal families and
Fatou's lemma. -/
theorem IsInterpolating.exists_isInterpolatingWith {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞}
    {Λ : Set ℂ} (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsInterpolating φ μ p Λ) :
    ∃ M : ℝ≥0, IsInterpolatingWith φ μ p Λ M :=
  SampIntAux.exists_isInterpolatingWith_of_isInterpolating hφ hp h

/-- A sampling sequence is a uniqueness set.  (The weight hypothesis matters: for `μ = 0` the
measure `σ` vanishes and `∅` is sampling for every `p < ∞`.) -/
theorem IsSampling.isUniquenessSet {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (h : IsSampling φ μ p Λ) : IsUniquenessSet φ μ p Λ := by
  intro f hf hzero
  obtain ⟨C, -, hS⟩ := h
  rcases eq_or_ne p 0 with rfl | hp0
  · -- for `p = 0` there is no sampling sequence: `seqNorm = 1`, `fockNorm = 0`
    have h1 := (hS f hf).1 (by simp)
    have hseq : seqNorm φ 0 Λ f = 1 := by simp [seqNorm]
    have hfock : fockNorm φ μ 0 f = 0 := by
      rw [fockNorm_of_ne_top (by simp), eLpNorm_exponent_zero]
      exact (hf.1.continuous.mul (continuous_ofReal.comp (Real.continuous_exp.comp
        (SampIntAux.continuous_of_isDoublingWeight hφ).neg))).aestronglyMeasurable
    rw [hseq, hfock, mul_one, nonpos_iff_eq_zero, ENNReal.inv_eq_zero] at h1
    exact absurd h1 ENNReal.coe_ne_top
  have hseq : seqNorm φ p Λ f = 0 := (seqNorm_eq_zero_iff hp0).2 hzero
  have h0 : fockNorm φ μ p f = 0 := by
    have := (hS f hf).2
    rwa [hseq, mul_zero, nonpos_iff_eq_zero] at this
  exact SampIntAux.eq_zero_of_fockNorm_eq_zero hφ hp0 hf.1.continuous h0


/-! ## Lemma 27 -/

/-- **Lemma 27(a)**, uniform form: an interpolating sequence with constant `M` is
`δ`-separated, `δ = δ(Cd, p, M)`. -/
theorem lemma27a_uniform (Cd : ℝ≥0) (p : ℝ≥0∞) (hp : 1 ≤ p) (M : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ Λ : Set ℂ, IsInterpolatingWith φ μ p Λ M → IsRhoSeparatedWith μ δ Λ := by
  obtain ⟨C₁, hC₁, h19⟩ := lemma19c Cd (1 / 2) 1 one_pos (by norm_num)
  set B : ℝ := max 1 (C₁ * M)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hCB : C₁ * M ≤ B := le_max_right _ _
  refine ⟨1 / (4 * B), by positivity, fun φ μ hφ hd Λ hI ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hφc := SampIntAux.continuous_of_isDoublingWeight hφ
  have hexp : Continuous fun z ↦ (Real.exp (-φ z) : ℂ) :=
    continuous_ofReal.comp (Real.continuous_exp.comp hφc.neg)
  have key : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → 1 / (4 * B) * massRadius μ a ≤ dist a b := by
    intro a ha b hb hab
    have hρ := hμ.massRadius_pos a
    by_contra hlt
    rw [not_le] at hlt
    have h4B : 1 / (4 * B) ≤ 1 / 4 := by gcongr; linarith
    have hab4 : dist a b < massRadius μ a / 4 := by nlinarith
    have hd0 : 0 < dist a b := dist_pos.2 hab
    set v : ℂ → ℂ := fun z ↦ if z = a then (Real.exp (φ a) : ℂ) else 0 with hv
    have hva : v a = Real.exp (φ a) := by simp [hv]
    have hvs : seqNorm φ p Λ v ≤ 1 := by
      refine (SampIntAux.seqNorm_le_of_eq_zero_of_ne hp0 (a := a)
        fun z _ hz ↦ by simp [hv, hz]).trans ?_
      rw [hva, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
    obtain ⟨f, hf, hfi, hfb⟩ := hI v (hvs.trans_lt ENNReal.one_lt_top)
    have hfa : f a = Real.exp (φ a) := by rw [hfi a ha, hva]
    have hfb0 : f b = 0 := by rw [hfi b hb]; simp [hv, Ne.symm hab]
    have hg := M09.differentiable_dslope hf.1 b
    have hga : dslope f b a = f a / (a - b) := by
      rw [dslope_of_ne _ hab, slope_def_field, hfb0, sub_zero]
    have h1 := h19 φ μ hφ hd p hp (dslope f b) a hg.differentiableOn
    have hlhs : ‖dslope f b a‖ * Real.exp (-φ a) = 1 / dist a b := by
      rw [hga, hfa, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← dist_eq_norm, div_mul_eq_mul_div, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    set ann := rhoBall μ a 1 \ rhoBall μ a (1 / 2)
    have hann : ∀ z ∈ ann, ‖dslope f b z * (Real.exp (-φ z) : ℂ)‖ ≤
        4 / massRadius μ a * ‖f z * (Real.exp (-φ z) : ℂ)‖ := by
      intro z hz
      have hz2 : massRadius μ a / 2 ≤ dist z a := by
        have := hz.2
        simp only [rhoBall, mem_ball, not_lt] at this
        linarith
      have hzb : massRadius μ a / 4 < dist z b := by
        have := dist_triangle z b a
        rw [dist_comm b a] at this
        linarith
      have hzb' : z ≠ b := fun h ↦ by rw [h, dist_self] at hzb; linarith
      rw [dslope_of_ne _ hzb', slope_def_field, hfb0, sub_zero, norm_mul, norm_mul, norm_div,
        ← dist_eq_norm]
      have hle : ‖f z‖ / dist z b ≤ 4 / massRadius μ a * ‖f z‖ := by
        rw [div_le_iff₀ (by linarith)]
        calc ‖f z‖ = 4 / massRadius μ a * ‖f z‖ * (massRadius μ a / 4) := by field_simp
          _ ≤ 4 / massRadius μ a * ‖f z‖ * dist z b := by gcongr
      calc ‖f z‖ / dist z b * ‖(Real.exp (-φ z) : ℂ)‖
          ≤ 4 / massRadius μ a * ‖f z‖ * ‖(Real.exp (-φ z) : ℂ)‖ := by gcongr
        _ = _ := by ring
    have h2 : eLpNorm (fun w ↦ dslope f b w * (Real.exp (-φ w) : ℂ)) p
        ((sigmaMeasure μ).restrict ann) ≤
        ENNReal.ofReal (4 / massRadius μ a) * fockNorm φ μ p f := by
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (hg.continuous.mul hexp).aestronglyMeasurable
        (ae_restrict_of_forall_mem (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
          hann) p).trans ?_
      gcongr
      exact SampIntAux.eLpNorm_restrict_le_fockNorm hφc μ p hf.1.continuous ann
    have h3 : fockNorm φ μ p f ≤ M := (hfb.trans (by gcongr)).trans_eq (mul_one _)
    have h4 : ENNReal.ofReal (1 / dist a b) ≤
        ENNReal.ofReal (C₁ * (4 / massRadius μ a) * M) := by
      rw [← hlhs]
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc,
        ENNReal.ofReal_coe_nnreal]
      gcongr
      exact h2.trans (by gcongr)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    have h5 : 1 ≤ C₁ * M * 4 * (dist a b / massRadius μ a) := by
      have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ dist a b by positivity)
      rw [one_div_mul_cancel hd0.ne'] at this
      calc (1 : ℝ) ≤ C₁ * (4 / massRadius μ a) * M * dist a b := this
        _ = C₁ * M * 4 * (dist a b / massRadius μ a) := by ring
    have h6 : dist a b / massRadius μ a < 1 / (4 * B) := by
      rw [div_lt_iff₀ hρ]; linarith
    have h7 : C₁ * M * 4 * (dist a b / massRadius μ a) ≤ B * 4 * (dist a b / massRadius μ a) := by
      gcongr
    have h8 : B * 4 * (dist a b / massRadius μ a) < 1 := by
      calc B * 4 * (dist a b / massRadius μ a) < B * 4 * (1 / (4 * B)) := by gcongr
        _ = 1 := by field_simp
    linarith
  intro a ha b hb hab
  rw [mul_max_of_nonneg _ _ (by positivity)]
  exact max_le (key a ha b hb hab) (by rw [dist_comm]; exact key b hb a ha (Ne.symm hab))

/-- **Lemma 27(a)** (p. 891): interpolating sequences are `ρ`-separated. -/
theorem lemma27a {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsInterpolating φ μ p Λ) :
    IsRhoSeparated μ Λ := by
  obtain ⟨M, hM⟩ := IsInterpolating.exists_isInterpolatingWith hφ hp h
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨δ, hδ, hsep⟩ := lemma27a_uniform Cd p hp M
  exact ⟨δ, hδ, hsep φ μ hφ hd Λ hM⟩

/-- An interpolating uniqueness set is sampling (paper, p. 896: "otherwise `Λ` would also be
sampling"): the interpolant of `f|Λ` is `f` itself. -/
theorem isSampling_of_isInterpolating_of_isUniquenessSet {φ : ℂ → ℝ} {μ : Measure ℂ}
    {p : ℝ≥0∞} {Λ : Set ℂ} (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p)
    (hI : IsInterpolating φ μ p Λ) (hU : IsUniquenessSet φ μ p Λ) : IsSampling φ μ p Λ := by
  obtain ⟨δ, hδ, hsep⟩ := lemma27a hφ hp hI
  obtain ⟨M, hM⟩ := IsInterpolating.exists_isInterpolatingWith hφ hp hI
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨CB, -, hbes⟩ := bessel Cd δ hδ
  set C : ℝ≥0 := max (max M CB.toNNReal) 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
  have hMC : (M : ℝ≥0∞) ≤ C := by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
  have hBC : ENNReal.ofReal CB ≤ C := by
    rw [ENNReal.ofReal]
    exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨C, hC0, fun f hf ↦ ?_⟩
  have hs := hbes φ μ hφ hd Λ hsep p hp f hf.1
  have hsfin : seqNorm φ p Λ f < ∞ :=
    hs.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)
  obtain ⟨g, hg, hgi, hgb⟩ := hM f hsfin
  have hfg : f = g := by
    have hdiff : MemFock φ μ p (fun z ↦ f z + (-1 : ℂ) * g z) := by
      refine ⟨hf.1.add ((differentiable_const _).mul hg.1), ?_⟩
      refine (fockNorm_add_le μ hp _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hf.2, ?_⟩)
      rw [fockNorm_const_mul]
      simpa using hg.2
    have h0 := hU _ hdiff fun a ha ↦ by rw [hgi a ha]; ring
    funext z
    have := congrFun h0 z
    simp only [Pi.zero_apply] at this
    linear_combination this
  refine ⟨fun _ ↦ ?_, ?_⟩
  · have hCne : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC0.ne'
    calc (C : ℝ≥0∞)⁻¹ * seqNorm φ p Λ f ≤ (C : ℝ≥0∞)⁻¹ * (C * fockNorm φ μ p f) := by
          gcongr
          exact hs.trans (by gcongr)
      _ = fockNorm φ μ p f := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hCne ENNReal.coe_ne_top, one_mul]
  · calc fockNorm φ μ p f = fockNorm φ μ p g := by rw [← hfg]
      _ ≤ M * seqNorm φ p Λ f := hgb
      _ ≤ C * seqNorm φ p Λ f := by gcongr


/-- The counting bound in the proof of **Lemma 27(c)**: for `p < ∞`, a sampling sequence has at
most `N` points in every disc `D^r(z)`, for some `r > 0`. -/
theorem lemma27c_count {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hp' : p ≠ ∞) (h : IsSampling φ μ p Λ) :
    ∃ (r : ℝ) (N : ℕ), 0 < r ∧ ∀ z : ℂ, (Λ ∩ rhoBall μ z r).encard ≤ N := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨m₀, hm₀⟩ := SampIntAux.fockNorm_le_of_le_decay Cd p hp
  obtain ⟨C, c, r, hC, hc, hr, hpk⟩ := SampIntAux.exists_peak Cd m₀
  obtain ⟨B, hB, hfock⟩ := hm₀ m₀ le_rfl C hC.le
  obtain ⟨Cs, hCs, hS⟩ := h
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  refine ⟨r, ⌊(Cs * B / c) ^ p.toReal⌋₊, hr, fun z ↦ ?_⟩
  obtain ⟨f, hf, -, hdec, hlow⟩ := hpk φ μ hφ hd z
  have hfB := hfock φ μ hφ hd z f hf.continuous hdec
  have hmem : MemFock φ μ p f := ⟨hf, hfB.trans_lt ENNReal.ofReal_lt_top⟩
  have hleft := (hS f hmem).1 hp'
  have hCs0 : (Cs : ℝ≥0∞) ≠ 0 := by exact_mod_cast hCs.ne'
  have hseq : seqNorm φ p Λ f ≤ ENNReal.ofReal (Cs * B) := by
    calc seqNorm φ p Λ f = Cs * ((Cs : ℝ≥0∞)⁻¹ * seqNorm φ p Λ f) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hCs0 ENNReal.coe_ne_top, one_mul]
      _ ≤ Cs * ENNReal.ofReal B := by gcongr; exact hleft.trans hfB
      _ = ENNReal.ofReal (Cs * B) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
  have hsum : ((Λ ∩ rhoBall μ z r).encard : ℝ≥0∞) * ENNReal.ofReal c ^ p.toReal ≤
      ENNReal.ofReal (Cs * B) ^ p.toReal := by
    rw [← ENNReal.tsum_set_const]
    calc ∑' _ : ↥(Λ ∩ rhoBall μ z r), ENNReal.ofReal c ^ p.toReal
        ≤ ∑' a : ↥(Λ ∩ rhoBall μ z r), ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ^ p.toReal :=
          tsum_le_tsum fun a ↦ by gcongr; exact hlow a a.property.2
      _ ≤ ∑' a : Λ, ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ^ p.toReal :=
          tsum_mono_subtype (fun a ↦ ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ^ p.toReal)
            inter_subset_left
      _ = seqNorm φ p Λ f ^ p.toReal := (SampIntAux.seqNorm_rpow hp0 hp' Λ f).symm
      _ ≤ ENNReal.ofReal (Cs * B) ^ p.toReal := by gcongr
  apply SampIntAux.encard_le_floor_of_le_ofReal
  have hc' : ENNReal.ofReal c ^ p.toReal ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, hc, hq]
  have hc'' : ENNReal.ofReal c ^ p.toReal ≠ ∞ := by simp [hq.le]
  rw [← ENNReal.le_div_iff_mul_le (Or.inl hc') (Or.inl hc'')] at hsum
  refine hsum.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
    ENNReal.ofReal_rpow_of_nonneg hc.le hq.le, ← ENNReal.ofReal_div_of_pos (by positivity),
    Real.div_rpow (by positivity) hc.le]

/-- **Lemma 27(c)** (p. 891): for `p < ∞`, a sampling sequence is a finite union of `ρ`-separated
sequences. -/
theorem lemma27c {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hp' : p ≠ ∞) (h : IsSampling φ μ p Λ) :
    IsFiniteUnionRhoSeparated μ Λ := by
  obtain ⟨r, N, hr, hcount⟩ := lemma27c_count hφ hp hp' h
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  set δ' : ℝ := r / (1 + r) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  -- close points of `Λ` lie in `D^r`
  have hclose : ∀ a b : ℂ, dist a b < δ' * max (massRadius μ a) (massRadius μ b) →
      b ∈ rhoBall μ a r := by
    intro a b hab
    have hρa := hμ.massRadius_pos a
    have hlip := massRadius_le_add_dist μ b a
    change dist b a < r * massRadius μ a
    rw [dist_comm]
    have h1 : δ' * (1 + r) = r := by rw [hδ']; field_simp
    rcases le_total (massRadius μ b) (massRadius μ a) with hba | hab'
    · rw [max_eq_left hba] at hab
      calc dist a b < δ' * massRadius μ a := hab
        _ ≤ r * massRadius μ a := by
            gcongr
            rw [hδ', div_le_iff₀ (by positivity)]
            nlinarith
    · rw [max_eq_right hab'] at hab
      rw [dist_comm] at hlip
      nlinarith
  -- iterated maximal separated subsets
  choose M hMsub hMsep hMmax using fun T : Set ℂ ↦
    SampIntAux.exists_maximal_rhoSeparated μ δ' T
  let R : ℕ → Set ℂ := fun k ↦ Nat.rec Λ (fun _ S ↦ S \ M S) k
  have hRs : ∀ k, R (k + 1) = R k \ M (R k) := fun _ ↦ rfl
  have hRanti : ∀ j k, j ≤ k → R k ⊆ R j := by
    intro j k hjk
    induction hjk with
    | refl => exact le_rfl
    | step _ ih => exact (hRs _ ▸ sdiff_subset).trans ih
  have hRΛ : ∀ k, R k ⊆ Λ := fun k ↦ hRanti 0 k (Nat.zero_le k)
  -- `R N = ∅`
  have hRN : R N = ∅ := by
    refine eq_empty_of_forall_notMem fun a ha ↦ ?_
    have haR : ∀ j, j < N → a ∈ R j ∧ a ∉ M (R j) := fun j hj ↦
      ⟨hRanti j N hj.le ha, fun hM ↦ ((hRs j ▸ hRanti (j + 1) N hj ha) : a ∈ R j \ M (R j)).2 hM⟩
    choose! b hbM hbd using fun j (hj : j < N) ↦ hMmax (R j) a (haR j hj).1 (haR j hj).2
    let g : Fin (N + 1) → ℂ := fun i ↦ if i = 0 then a else b (i.val - 1)
    have hgmem : ∀ i, g i ∈ Λ ∩ rhoBall μ a r := by
      intro i
      by_cases hi : i = 0
      · simp only [g, hi, ↓reduceIte]
        exact ⟨hRΛ N ha, by
          change dist a a < r * massRadius μ a
          rw [dist_self]; exact mul_pos hr (hμ.massRadius_pos a)⟩
      · have hlt : i.val - 1 < N := by omega
        simp only [g, hi, ↓reduceIte]
        exact ⟨hRΛ _ (hMsub _ (hbM _ hlt)), hclose a _ (hbd _ hlt)⟩
    have hbne : ∀ j, j < N → b j ≠ a := fun j hj h ↦ (haR j hj).2 (h ▸ hbM j hj)
    have hbinj : ∀ i j, i < N → j < N → i < j → b i ≠ b j := by
      intro i j hi hj hij h
      have h1 : b j ∈ R (i + 1) := hRanti (i + 1) j hij (hMsub _ (hbM j hj))
      rw [hRs] at h1
      exact h1.2 (h ▸ hbM i hi)
    have hginj : Function.Injective g := by
      intro i j hij
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · rw [hi, hj]
      · simp only [g, hi, hj, ↓reduceIte] at hij
        exact absurd hij.symm (hbne _ (by omega))
      · simp only [g, hi, hj, ↓reduceIte] at hij
        exact absurd hij (hbne _ (by omega))
      · simp only [g, hi, hj, ↓reduceIte] at hij
        have hi' : i.val - 1 < N := by omega
        have hj' : j.val - 1 < N := by omega
        rcases lt_trichotomy (i.val - 1) (j.val - 1) with h | h | h
        · exact absurd hij (hbinj _ _ hi' hj' h)
        · have hi0 : i.val ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
          have hj0 : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
          exact Fin.ext (by omega)
        · exact absurd hij.symm (hbinj _ _ hj' hi' h)
    have h1 : (range g).encard ≤ (Λ ∩ rhoBall μ a r).encard :=
      encard_le_encard (range_subset_iff.2 hgmem)
    rw [hginj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h1
    have h2 := h1.trans (hcount a)
    norm_cast at h2
    omega
  -- `Λ` is the union of the `M (R i)`
  have hcover : ∀ a ∈ Λ, ∀ k, a ∈ R k ∨ ∃ j < k, a ∈ M (R j) := by
    intro a ha k
    induction k with
    | zero => exact Or.inl ha
    | succ k ih =>
      rcases ih with h | ⟨j, hj, hjM⟩
      · by_cases hM : a ∈ M (R k)
        · exact Or.inr ⟨k, Nat.lt_succ_self k, hM⟩
        · exact Or.inl (by rw [hRs]; exact ⟨h, hM⟩)
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hjM⟩
  refine ⟨N, fun i ↦ M (R i), fun i ↦ ⟨δ', hδ'0, hMsep _⟩, ?_⟩
  refine subset_antisymm (fun a ha ↦ ?_) (iUnion_subset fun i ↦ (hMsub _).trans (hRΛ i))
  rcases hcover a ha N with h | ⟨j, hj, hjM⟩
  · rw [hRN] at h; exact absurd h (notMem_empty a)
  · exact mem_iUnion.2 ⟨⟨j, hj⟩, hjM⟩

/-- **Lemma 27(b)** (p. 891): a sampling sequence contains a `ρ`-separated sampling
subsequence. -/
theorem lemma27b {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsSampling φ μ p Λ) :
    ∃ Λ' ⊆ Λ, IsRhoSeparated μ Λ' ∧ IsSampling φ μ p Λ' :=
  SampIntAux.lemma27b_aux hφ hp h (fun hpt ↦ lemma27c_count hφ hp hpt h)
    (fun hpt ↦ lemma27c hφ hp hpt h)

/-- Lemma 27(d), step 1 for `p = ∞`: every point is at `ρ`-distance `< s` from `Λ`. -/
private theorem lemma27d_top {φ : ℂ → ℝ} {μ : Measure ℂ} {Λ : Set ℂ} {Cd Cs : ℝ≥0} {C : ℝ}
    {m : ℕ} (hμ : IsDoublingMeasure μ Cd) (hCs : 0 < Cs) (hC : 0 < C) (hm1 : (1 : ℝ) ≤ m)
    (hpkz : ∀ z, ∃ f : ℂ → ℂ, MemFock φ μ ∞ f ∧ ‖f z‖ * Real.exp (-φ z) = 1 ∧
      ∀ a, ‖f a‖ * Real.exp (-φ a) ≤ C * (1 + qdist μ z a) ^ (-(m : ℝ)))
    (hS : ∀ f, MemFock φ μ ∞ f → fockNorm φ μ ∞ f ≤ Cs * seqNorm φ ∞ Λ f) :
    ∃ s : ℝ, 1 ≤ s ∧ ∀ z, ∃ a ∈ Λ, dist z a < s * massRadius μ z := by
  have hdecay : ∀ z ζ, 1 ≤ 1 + qdist μ z ζ := fun z ζ ↦ by
    have := qdist_nonneg μ z ζ; linarith
  refine ⟨max 1 (2 * Cs * C), le_max_left _ _, fun z ↦ ?_⟩
  set s := max 1 (2 * Cs * C)
  obtain ⟨f, hmem, hfz, hdec⟩ := hpkz z
  by_contra hcon
  push Not at hcon
  have hfar : ∀ a ∈ Λ, ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ≤
      ENNReal.ofReal (C / (1 + s)) := fun a ha ↦ by
    refine ENNReal.ofReal_le_ofReal ((hdec a).trans ?_)
    have hq : s ≤ qdist μ z a := by
      rw [qdist, le_div_iff₀ (hμ.massRadius_pos z)]; exact hcon a ha
    have h1 : (1 + qdist μ z a) ^ (-(m : ℝ)) ≤ (1 + qdist μ z a) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (hdecay z a) (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 : (1 + qdist μ z a)⁻¹ ≤ (1 + s)⁻¹ := by
      gcongr
    calc C * (1 + qdist μ z a) ^ (-(m : ℝ)) ≤ C * (1 + s)⁻¹ := by gcongr; exact h1.trans h2
      _ = C / (1 + s) := by rw [div_eq_mul_inv]
  have h1 : (1 : ℝ≥0∞) ≤ Cs * ENNReal.ofReal (C / (1 + s)) := by
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) := by rw [hfz,
        ENNReal.ofReal_one]
      _ ≤ fockNorm φ μ ∞ f := by
          rw [fockNorm_top]
          exact le_iSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) z
      _ ≤ Cs * seqNorm φ ∞ Λ f := hS f hmem
      _ ≤ Cs * ENNReal.ofReal (C / (1 + s)) := by
          gcongr
          simp only [seqNorm, ↓reduceIte]
          exact iSup₂_le hfar
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.one_le_ofReal] at h1
  have hs : 2 * Cs * C ≤ s := le_max_right _ _
  have h2 : (Cs : ℝ) * (C / (1 + s)) < 1 := by
    rw [mul_div_assoc', div_lt_one (by positivity)]
    nlinarith
  linarith

/-- Lemma 27(d), step 1 for `p < ∞`: every point is at `ρ`-distance `< s` from `Λ`. -/
private theorem lemma27d_fin {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ} {Cd Cs : ℝ≥0}
    {C Cev δ : ℝ} {m : ℕ} (hp : 1 ≤ p) (hpt : p ≠ ∞) (hμ : IsDoublingMeasure μ Cd)
    (hCs : 0 < Cs) (hC : 0 < C) (hCev : 0 < Cev)
    (hsepδ : IsRhoSeparatedWith μ δ Λ)
    (hev : ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ z : ℂ,
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal Cev * fockNorm φ μ p f)
    (hpkz : ∀ z, ∃ f : ℂ → ℂ, MemFock φ μ p f ∧ ‖f z‖ * Real.exp (-φ z) = 1 ∧
      ∀ a, ‖f a‖ * Real.exp (-φ a) ≤ C * (1 + qdist μ z a) ^ (-(m : ℝ)))
    (hS : ∀ f, MemFock φ μ p f → fockNorm φ μ p f ≤ Cs * seqNorm φ p Λ f)
    (h7 : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ μ' : Measure ℂ, IsDoublingMeasure μ' Cd →
      ∀ Λ' : Set ℂ, IsRhoSeparatedWith μ' δ Λ' → ∀ z : ℂ,
        ∑' a : ↥(Λ' \ rhoBall μ' z R), ENNReal.ofReal ((1 + qdist μ' z a) ^ (-(m * p.toReal))) ≤
          ENNReal.ofReal ε) :
    ∃ s : ℝ, 1 ≤ s ∧ ∀ z, ∃ a ∈ Λ, dist z a < s * massRadius μ z := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hdecay : ∀ z ζ, 1 ≤ 1 + qdist μ z ζ := fun z ζ ↦ by
    have := qdist_nonneg μ z ζ; linarith
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  set κ : ℝ := 1 / (Cev * Cs) with hκ
  have hκ0 : 0 < κ := by
    have : (0 : ℝ) < Cs := hCs
    positivity
  obtain ⟨R, -, hRb⟩ := h7 (κ ^ p.toReal / (2 * C ^ p.toReal)) (by positivity)
  refine ⟨max R 1, le_max_right _ _, fun z ↦ ?_⟩
  obtain ⟨f, hmem, hfz, hdec⟩ := hpkz z
  -- lower bound for `‖f|Λ‖`
  have hlow : ENNReal.ofReal κ ≤ seqNorm φ p Λ f := by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Cev * (Cs * seqNorm φ p Λ f) := by
      calc (1 : ℝ≥0∞) = ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) := by
            rw [hfz, ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal Cev * fockNorm φ μ p f := hev f hmem.1 z
        _ ≤ _ := by gcongr; exact hS f hmem
    rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hCev.le] at h1
    have hne : ENNReal.ofReal (Cev * Cs) ≠ 0 := by
      have : (0 : ℝ) < Cs := hCs
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    calc ENNReal.ofReal κ = (ENNReal.ofReal (Cev * Cs))⁻¹ := by
          rw [hκ, one_div, ENNReal.ofReal_inv_of_pos (by
            have : (0 : ℝ) < Cs := hCs
            positivity)]
      _ ≤ seqNorm φ p Λ f := by
          rw [ENNReal.inv_le_iff_le_mul (fun _ ↦ hne) (fun h ↦ absurd h ENNReal.ofReal_ne_top)]
          exact h1
  by_contra hcon
  push Not at hcon
  have hsub : Λ ⊆ Λ \ rhoBall μ z R := fun a ha ↦ ⟨ha, fun hab ↦ by
    have h1 := hcon a ha
    have h2 : dist a z < R * massRadius μ z := hab
    rw [dist_comm] at h2
    have : R * massRadius μ z ≤ max R 1 * massRadius μ z := by
      gcongr; exacts [(hμ.massRadius_pos z).le, le_max_left _ _]
    linarith⟩
  have hsum : seqNorm φ p Λ f ^ p.toReal ≤ ENNReal.ofReal (κ ^ p.toReal / 2) := by
    rw [SampIntAux.seqNorm_rpow hp0 hpt]
    calc ∑' a : Λ, ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ^ p.toReal
        ≤ ∑' a : ↥(Λ \ rhoBall μ z R), ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ^ p.toReal :=
          tsum_mono_subtype
            (fun a ↦ ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ^ p.toReal) hsub
      _ ≤ ∑' a : ↥(Λ \ rhoBall μ z R), ENNReal.ofReal (C ^ p.toReal) *
            ENNReal.ofReal ((1 + qdist μ z a) ^ (-(m * p.toReal))) := by
          refine tsum_le_tsum fun a ↦ ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hq0 := hdecay z a
          calc (‖f a‖ * Real.exp (-φ a)) ^ p.toReal
              ≤ (C * (1 + qdist μ z a) ^ (-(m : ℝ))) ^ p.toReal :=
                Real.rpow_le_rpow (by positivity) (hdec a) hq.le
            _ = C ^ p.toReal * (1 + qdist μ z a) ^ (-(m * p.toReal)) := by
                rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul (by linarith),
                  neg_mul]
      _ = ENNReal.ofReal (C ^ p.toReal) * ∑' a : ↥(Λ \ rhoBall μ z R),
            ENNReal.ofReal ((1 + qdist μ z a) ^ (-(m * p.toReal))) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (C ^ p.toReal) *
            ENNReal.ofReal (κ ^ p.toReal / (2 * C ^ p.toReal)) := by
          gcongr; exact hRb μ hμ Λ hsepδ z
      _ = ENNReal.ofReal (κ ^ p.toReal / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  have h3 : ENNReal.ofReal κ ^ p.toReal ≤ ENNReal.ofReal (κ ^ p.toReal / 2) :=
    (ENNReal.rpow_le_rpow hlow hq.le).trans hsum
  rw [ENNReal.ofReal_rpow_of_nonneg hκ0.le hq.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have : 0 < κ ^ p.toReal := by positivity
  linarith

/-- **Lemma 27(d)** (p. 891): the discs `D^r(λ)`, `λ` in a `ρ`-separated sampling sequence,
cover `ℂ` for some `r > 0`. -/
theorem lemma27d {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsSampling φ μ p Λ)
    (hsep : IsRhoSeparated μ Λ) : ∃ r : ℝ, 0 < r ∧ ⋃ a ∈ Λ, rhoBall μ a r = univ := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨δ, hδ, hsepδ⟩ := hsep
  obtain ⟨Cs, hCs, hS⟩ := h
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  -- every point is at `ρ`-distance `< s` from `Λ`
  have step1 : ∃ s : ℝ, 1 ≤ s ∧ ∀ z, ∃ a ∈ Λ, dist z a < s * massRadius μ z := by
    obtain ⟨m₀, hm₀⟩ := SampIntAux.fockNorm_le_of_le_decay Cd p hp
    obtain ⟨m₇, -, h7⟩ := corollary7 Cd δ hδ
    set m : ℕ := max (max m₀ 1) ⌈m₇⌉₊
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
    obtain ⟨C, c, r, hC, -, -, hpk⟩ := SampIntAux.exists_peak Cd m
    obtain ⟨B, -, hfock⟩ := hm₀ m (le_trans (le_max_left _ _) (le_max_left _ _)) C hC.le
    have hpkz : ∀ z, ∃ f : ℂ → ℂ, MemFock φ μ p f ∧ ‖f z‖ * Real.exp (-φ z) = 1 ∧
        ∀ a, ‖f a‖ * Real.exp (-φ a) ≤ C * (1 + qdist μ z a) ^ (-(m : ℝ)) := fun z ↦ by
      obtain ⟨f, hf, hfz, hdec, -⟩ := hpk φ μ hφ hd z
      exact ⟨f, ⟨hf, (hfock φ μ hφ hd z f hf.continuous hdec).trans_lt ENNReal.ofReal_lt_top⟩,
        hfz, hdec⟩
    have hS' : ∀ f, MemFock φ μ p f → fockNorm φ μ p f ≤ Cs * seqNorm φ p Λ f := fun f hf ↦
      (hS f hf).2
    rcases eq_or_ne p ∞ with rfl | hpt
    · exact lemma27d_top hμ hCs hC hm1 hpkz hS'
    · have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
      obtain ⟨Cev, hCev, hev⟩ := norm_le_fockNorm Cd
      have hm7 : m₇ ≤ m * p.toReal :=
        (Nat.le_ceil m₇).trans ((by exact_mod_cast le_max_right _ _ : (⌈m₇⌉₊ : ℝ) ≤ m).trans
          (le_mul_of_one_le_right (by positivity) hq1))
      exact lemma27d_fin hp hpt hμ hCs hC hCev hsepδ (fun f hf z ↦ hev φ μ hφ hd p hp f hf z)
        hpkz hS' fun ε hε ↦ by
          obtain ⟨R, hR, hRb⟩ := h7 (m * p.toReal) hm7 ε hε
          exact ⟨R, hR, hRb⟩
  obtain ⟨s, hs1, hcov⟩ := step1
  obtain ⟨A, γ, hA, -, hc3⟩ := corollary3 Cd
  refine ⟨A * s ^ (1 + γ), by positivity, eq_univ_of_forall fun z ↦ ?_⟩
  obtain ⟨a, ha, hza⟩ := hcov z
  have h1 := (hc3 μ hμ z a s hs1 hza.le).2
  have hρa := hμ.massRadius_pos a
  rw [div_le_iff₀ hρa] at h1
  refine mem_iUnion₂.2 ⟨a, ha, ?_⟩
  change dist z a < A * s ^ (1 + γ) * massRadius μ a
  calc dist z a < s * massRadius μ z := hza
    _ ≤ s * (A * s ^ γ * massRadius μ a) := by gcongr
    _ = A * s ^ (1 + γ) * massRadius μ a := by
        rw [Real.rpow_add (by linarith), Real.rpow_one]; ring

/-! ## Transfer between a weak limit and its approximants -/

/-- A smooth radial cut-off: `X = 1` on `‖z‖ ≤ R₁`, `X = 0` on `‖z‖ ≥ R₂`,
`|∂̄X| ≤ C₀/(R₂ - R₁)` (paper, proof of Proposition 28). -/
theorem exists_cutoff : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ R₁ R₂ : ℝ, 0 < R₁ → R₁ < R₂ →
    ∃ X : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) X ∧ (∀ z, 0 ≤ X z ∧ X z ≤ 1) ∧
      (∀ z, ‖z‖ ≤ R₁ → X z = 1) ∧ (∀ z, R₂ ≤ ‖z‖ → X z = 0) ∧
      ∀ z, ‖dbar (fun ζ ↦ (X ζ : ℂ)) z‖ ≤ C₀ / (R₂ - R₁) :=
  SampIntAux.exists_cutoff_aux

/-- The product rule for `∂̄` with a smooth real cut-off (proof of Proposition 28(a)):
`∂̄(f X) = f ∂̄X` weakly on `ℂ` for `f` entire and `X` smooth.  (From the vendored
`OC.isWeakDbarSol_of_contDiffOn`, `OC.dbar_mul`, `OC.dbar_eq_zero_of_differentiableAt`.) -/
theorem isWeakDbarSol_mul_smooth {f : ℂ → ℂ} (hf : Differentiable ℂ f) {X : ℂ → ℝ}
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) :
    IsWeakDbarSol univ (fun z ↦ f z * (X z : ℂ)) (fun z ↦ f z * dbar (fun ζ ↦ (X ζ : ℂ)) z) :=
  SampIntAux.isWeakDbarSol_mul_smooth_aux hf hX

/-- **Transfer from the limit to the approximants** (the construction in the proof of
Proposition 28(a), p. 892, and of Lemma 33, p. 897): a function `f ∈ F^p_{φ'}` of the limit space
is approximated, for `i` eventually, by `G ∈ F^p_{φs i}` with almost the same norm, almost
the same `ℓ^p` norm on the sets, and almost the same values on a given disc. -/
theorem exists_approx_of_tendstoWeak {ι : Type*} {l : Filter ι} {Λs : ι → Set ℂ}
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
      ∀ z, ‖z‖ ≤ R → ‖G z - f z‖ ≤ η :=
  SampIntAux.exists_approx_of_tendstoWeak_aux hp hreg hreg' hδ hsep hlim hf hη R

/-- **Proposition 28(a), abstract form**: weak limits of uniformly separated sequences that are
sampling with a common constant are sampling. -/
theorem isSampling_of_tendstoWeak {ι : Type*} {l : Filter ι} [l.NeBot] {Λs : ι → Set ℂ}
    {φs ws : ι → ℂ → ℝ} {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K δ : ℝ} {p : ℝ≥0∞}
    {C : ℝ≥0} (hp : 1 ≤ p) (hreg : ∀ i, IsRegularWeight (φs i) (ws i) Cd K)
    (hreg' : IsRegularWeight φ' w' Cd K) (hδ : 0 < δ)
    (hsep : ∀ i, IsRhoSeparatedWith (densityMeasure (ws i)) δ (Λs i))
    (hS : ∀ i, IsSamplingWith (φs i) (densityMeasure (ws i)) p (Λs i) C)
    (hlim : TendstoWeak Λs φs ws l Λ' φ' w') :
    IsSampling φ' (densityMeasure w') p Λ' := by
  have hsep' := isRhoSeparatedWith_of_tendstoWeak hreg hreg' hsep hlim
  obtain ⟨CB, -, hbes⟩ := bessel Cd δ hδ
  set C' : ℝ≥0 := max (max C CB.toNNReal) 1
  have hC'0 : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hCC' : (C : ℝ≥0∞) ≤ C' := by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
  have hBC' : ENNReal.ofReal CB ≤ C' := by
    rw [ENNReal.ofReal]
    exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨C', hC'0, fun f hf ↦ ⟨fun _ ↦ ?_, ?_⟩⟩
  · have hs := hbes φ' _ hreg'.doublingWeight hreg'.doublingWith Λ' hsep' p hp f hf.1
    have hC'ne : (C' : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC'0.ne'
    calc (C' : ℝ≥0∞)⁻¹ * seqNorm φ' p Λ' f
        ≤ (C' : ℝ≥0∞)⁻¹ * (C' * fockNorm φ' (densityMeasure w') p f) := by
          gcongr; exact hs.trans (by gcongr)
      _ = fockNorm φ' (densityMeasure w') p f := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hC'ne ENNReal.coe_ne_top, one_mul]
  · have key : fockNorm φ' (densityMeasure w') p f ≤ C * seqNorm φ' p Λ' f := by
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      set η : ℝ := ε / (C + 1) with hη
      have hη0 : 0 < η := by positivity
      obtain ⟨i, G, hG, h1, -, h3, -⟩ :=
        (exists_approx_of_tendstoWeak hp hreg hreg' hδ hsep hlim hf hη0 0).exists
      have h4 := (hS i G hG).2
      calc fockNorm φ' (densityMeasure w') p f
          ≤ fockNorm (φs i) (densityMeasure (ws i)) p G + ENNReal.ofReal η := h1
        _ ≤ C * (seqNorm φ' p Λ' f + ENNReal.ofReal η) + ENNReal.ofReal η := by
            gcongr; exact h4.trans (by gcongr)
        _ = C * seqNorm φ' p Λ' f + ENNReal.ofReal (C * η + η) := by
            rw [mul_add, add_assoc, ENNReal.ofReal_add (by positivity) hη0.le,
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
        _ ≤ C * seqNorm φ' p Λ' f + ε := by
            gcongr
            rw [← ENNReal.ofReal_coe_nnreal]
            refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
            rw [hη]
            field_simp
    exact key.trans (by gcongr)

/-- **Proposition 28(b), abstract form** (transfer from the approximants to the limit): weak
limits of sequences that are interpolating with a common constant `M` are interpolating with
the same constant. -/
theorem isInterpolatingWith_of_tendstoWeak {Λs : ℕ → Set ℂ} {φs ws : ℕ → ℂ → ℝ}
    {Λ' : Set ℂ} {φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {M : ℝ≥0} (hp : 1 ≤ p)
    (hreg : ∀ n, IsRegularWeight (φs n) (ws n) Cd K) (hreg' : IsRegularWeight φ' w' Cd K)
    (hI : ∀ n, IsInterpolatingWith (φs n) (densityMeasure (ws n)) p (Λs n) M)
    (hlim : TendstoWeak Λs φs ws atTop Λ' φ' w') :
    IsInterpolatingWith φ' (densityMeasure w') p Λ' M := by
  obtain ⟨δ, hδ, hsepδ⟩ := lemma27a_uniform Cd p hp M
  exact SampIntAux.isInterpolatingWith_of_tendstoWeak_aux hp hreg hreg' hδ
    (fun n ↦ hsepδ (φs n) _ (hreg n).doublingWeight (hreg n).doublingWith (Λs n) (hI n)) hI hlim

/-- **Proposition 28(a)** (p. 892). -/
theorem proposition28a {φ w φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ}
    (hφ : IsRegularWeight φ w Cd K) (hp : 1 ≤ p) (hsep : IsRhoSeparated (densityMeasure w) Λ)
    (hS : IsSampling φ (densityMeasure w) p Λ) (hL : IsWeakLimit φ w Λ φ' w' Λ') :
    IsSampling φ' (densityMeasure w') p Λ' := by
  obtain ⟨C, -, hSC⟩ := (isSampling_iff_exists_isSamplingWith _ _ _ _).1 hS
  obtain ⟨δ, hδ, hsepδ⟩ := hsep
  have hreg' := hL.isRegularWeight hφ
  obtain ⟨x, H, hH, hlim⟩ := hL
  exact isSampling_of_tendstoWeak (l := atTop) hp (fun n ↦ hφ.transl (x n) (hH n)) hreg' hδ
    (fun n ↦ (isRhoSeparatedWith_transl_iff hφ (x n) δ Λ).2 hsepδ)
    (fun n ↦ (isSamplingWith_transl_iff hφ (x n) (hH n) p Λ C).2 hSC) hlim

/-- **Proposition 28(b)** (p. 892).  (The printed hypothesis "`Λ` `ρ`-separated" is automatic,
Lemma 27(a).) -/
theorem proposition28b {φ w φ' w' : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ}
    (hφ : IsRegularWeight φ w Cd K) (hp : 1 ≤ p) (hI : IsInterpolating φ (densityMeasure w) p Λ)
    (hL : IsWeakLimit φ w Λ φ' w' Λ') : IsInterpolating φ' (densityMeasure w') p Λ' := by
  obtain ⟨M, hM⟩ := IsInterpolating.exists_isInterpolatingWith hφ.doublingWeight hp hI
  have hreg' := hL.isRegularWeight hφ
  obtain ⟨x, H, hH, hlim⟩ := hL
  exact (isInterpolatingWith_of_tendstoWeak hp (fun n ↦ hφ.transl (x n) (hH n)) hreg'
    (fun n ↦ (isInterpolatingWith_transl_iff hφ (x n) (hH n) p Λ M).2 hM) hlim).isInterpolating

/-! ## Lemma 29 and Corollary 30 -/

/-- The common core of Lemma 29 and Corollary 30: if `Λ` fails to be sampling for
`F^∞_{(1+ε_n)φ}` with constant `n + 1`, `ε_n → 0`, some weak limit of `Λ` is not a uniqueness set
for `F^∞_{φ'}`. -/
theorem exists_isWeakLimit_not_isUniquenessSet {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) {Λ : Set ℂ} (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hns : ∀ n : ℕ, ¬ IsSamplingWith (fun z ↦ (1 + ε n) * φ z)
      (ENNReal.ofReal (1 + ε n) • densityMeasure w) ∞ Λ ((n : ℝ≥0) + 1)) :
    ∃ (φ' w' : ℂ → ℝ) (Λ' : Set ℂ), IsWeakLimit φ w Λ φ' w' Λ' ∧
      ¬ IsUniquenessSet φ' (densityMeasure w') ∞ Λ' :=
  SampIntAux.exists_isWeakLimit_not_isUniquenessSet_aux hφ ε hε hns

/-- **Lemma 29** (p. 894). -/
theorem lemma29 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K) {Λ : Set ℂ}
    (h : ∀ (φ' w' : ℂ → ℝ) (Λ' : Set ℂ), IsWeakLimit φ w Λ φ' w' Λ' →
      IsUniquenessSet φ' (densityMeasure w') ∞ Λ') :
    ∃ ε : ℝ, 0 < ε ∧
      IsSampling (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • densityMeasure w) ∞ Λ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨φ', w', Λ', hL, hU⟩ := exists_isWeakLimit_not_isUniquenessSet hφ
    (fun n ↦ 1 / ((n : ℝ) + 1)) tendsto_one_div_add_atTop_nhds_zero_nat
    fun n hS ↦ hcon _ (by positivity) ⟨(n : ℝ≥0) + 1, by positivity, hS⟩
  exact hU (h φ' w' Λ' hL)

/-- **Corollary 30** (p. 894). -/
theorem corollary30 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K)
    {Λ : Set ℂ} (hsep : IsRhoSeparated (densityMeasure w) Λ) :
    IsSampling φ (densityMeasure w) ∞ Λ ↔ ∀ (φ' w' : ℂ → ℝ) (Λ' : Set ℂ),
      IsWeakLimit φ w Λ φ' w' Λ' → IsUniquenessSet φ' (densityMeasure w') ∞ Λ' := by
  constructor
  · intro hS φ' w' Λ' hL
    exact IsSampling.isUniquenessSet (hL.isRegularWeight hφ).doublingWeight
      (proposition28a hφ le_top hsep hS hL)
  · intro h
    by_contra hnS
    have e1 : (fun z ↦ (1 + (0 : ℝ)) * φ z) = φ := by funext z; simp
    have e2 : ENNReal.ofReal (1 + 0) • densityMeasure w = densityMeasure w := by simp
    obtain ⟨φ', w', Λ', hL, hU⟩ := exists_isWeakLimit_not_isUniquenessSet hφ (fun _ ↦ 0)
      tendsto_const_nhds fun n hS ↦ hnS ⟨(n : ℝ≥0) + 1, by positivity, by rwa [e1, e2] at hS⟩
    exact hU (h φ' w' Λ' hL)

end MMO
