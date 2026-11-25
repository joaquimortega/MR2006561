/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.WeakLimits
import MarcoMassanedaOrtega.TheoremC

/-!
# M13, auxiliary lemmas for `SampInt.lean`

Blueprint: `blueprint/M13_SampInt.md` (§3, §4.1, §4.2).

* Local norms are bounded by the global norm (`eLpNorm_restrict_le_fockNorm`).
* `fockNorm = 0` forces `f = 0` for a doubling weight (`eq_zero_of_fockNorm_eq_zero`).
* The bridge between `seqNorm` and the Banach space `lp (fun _ : Λ ↦ ℂ) p`, used for the
  Baire-category proof of the interpolation constant.
* Maximal `ρ`-separated subsets (Zorn), used for Lemma 27 (b), (c).

All names live in the namespace `MMO.SampIntAux`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

namespace SampIntAux

/-- A doubling weight is continuous. -/
theorem continuous_of_isDoublingWeight {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) : Continuous φ :=
  continuousOn_univ.1 hφ.weight.continuousOn

theorem enorm_mul_exp (f : ℂ → ℂ) (φ : ℂ → ℝ) (z : ℂ) :
    ‖f z * (Real.exp (-φ z) : ℂ)‖ₑ = ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) := by
  rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The local norm `‖f e^{-φ}‖_{L^p(σ|U)}` is bounded by `‖f‖_{F^p_φ}`. -/
theorem eLpNorm_restrict_le_fockNorm {φ : ℂ → ℝ} (hφ : Continuous φ) (μ : Measure ℂ)
    (p : ℝ≥0∞) {f : ℂ → ℂ} (hf : Continuous f) (U : Set ℂ) :
    eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p ((sigmaMeasure μ).restrict U) ≤
      fockNorm φ μ p f := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [fockNorm_top, eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_eNorm]
    · refine essSup_le_of_ae_le _ (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [enorm_mul_exp]
      exact le_iSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) z
    · exact (hf.mul (continuous_ofReal.comp (Real.continuous_exp.comp hφ.neg))).aestronglyMeasurable
  · rw [fockNorm_of_ne_top hp]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- For a doubling weight, `‖f‖_{F^p_φ} = 0` (`p ≠ 0`) forces `f = 0` (continuous `f`). -/
theorem eq_zero_of_fockNorm_eq_zero {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {p : ℝ≥0∞} (hp : p ≠ 0) {f : ℂ → ℂ} (hf : Continuous f) (h0 : fockNorm φ μ p f = 0) :
    f = 0 := by
  have hφc := continuous_of_isDoublingWeight hφ
  rcases eq_or_ne p ∞ with rfl | hpt
  · rw [fockNorm_top, ENNReal.iSup_eq_zero] at h0
    funext z
    have h1 := h0 z
    rw [ENNReal.ofReal_eq_zero] at h1
    have h2 : ‖f z‖ ≤ 0 := by
      by_contra hc
      exact absurd h1 (not_le.2 (mul_pos (not_le.1 hc) (Real.exp_pos _)))
    simpa using h2
  · rw [fockNorm_of_ne_top hpt, eLpNorm_eq_zero_iff hp] at h0
    obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
    have := hμ.isOpenPosMeasure_sigma
    have hc : Continuous fun w ↦ f w * (Real.exp (-φ w) : ℂ) :=
      hf.mul (continuous_ofReal.comp (Real.continuous_exp.comp hφc.neg))
    have := (Continuous.ae_eq_iff_eq (sigmaMeasure μ) hc continuous_const).1 h0
    funext z
    have h1 : f z * (Real.exp (-φ z) : ℂ) = 0 := congrFun this z
    rcases mul_eq_zero.1 h1 with h1 | h1
    · exact h1
    · exact absurd (ofReal_eq_zero.1 h1) (Real.exp_pos _).ne'

/-! ## `seqNorm` only depends on the values on `Λ` -/

theorem seqNorm_congr {φ : ℂ → ℝ} {p : ℝ≥0∞} {Λ : Set ℂ} {v v' : ℂ → ℂ}
    (h : ∀ a ∈ Λ, v a = v' a) : seqNorm φ p Λ v = seqNorm φ p Λ v' := by
  unfold seqNorm
  split_ifs
  · exact iSup_congr fun a ↦ iSup_congr fun ha ↦ by rw [h a ha]
  · congr 1
    exact tsum_congr fun a ↦ by rw [h a a.2]

theorem fockNorm_zero (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) :
    fockNorm φ μ p (fun _ ↦ 0) = 0 := by
  have h := fockNorm_const_mul φ μ p 0 (fun _ ↦ 0)
  simpa using h

theorem memFock_zero (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) : MemFock φ μ p (fun _ ↦ 0) :=
  ⟨differentiable_const 0, by rw [fockNorm_zero]; exact ENNReal.zero_lt_top⟩

/-! ## The bridge `seqNorm` ↔ `ℓ^p(Λ)` -/

open Classical in
/-- The datum on `Λ` attached to `u : Λ → ℂ`: `v(a) = u(a) e^{φ(a)}` on `Λ`, `0` elsewhere. -/
def lpData (φ : ℂ → ℝ) (Λ : Set ℂ) (u : Λ → ℂ) (z : ℂ) : ℂ :=
  if h : z ∈ Λ then u ⟨z, h⟩ * (Real.exp (φ z) : ℂ) else 0

theorem lpData_mem {φ : ℂ → ℝ} {Λ : Set ℂ} (u : Λ → ℂ) {a : ℂ} (ha : a ∈ Λ) :
    lpData φ Λ u a = u ⟨a, ha⟩ * (Real.exp (φ a) : ℂ) := by
  simp [lpData, ha]

theorem norm_lpData_mul_exp {φ : ℂ → ℝ} {Λ : Set ℂ} (u : Λ → ℂ) (a : Λ) :
    ‖lpData φ Λ u a‖ * Real.exp (-φ a) = ‖u a‖ := by
  rw [lpData_mem u a.2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

theorem lpData_add {φ : ℂ → ℝ} {Λ : Set ℂ} (u u' : Λ → ℂ) (z : ℂ) :
    lpData φ Λ (u + u') z = lpData φ Λ u z + lpData φ Λ u' z := by
  unfold lpData
  split_ifs <;> simp [add_mul]

theorem lpData_smul {φ : ℂ → ℝ} {Λ : Set ℂ} (c : ℂ) (u : Λ → ℂ) (z : ℂ) :
    lpData φ Λ (c • u) z = c * lpData φ Λ u z := by
  unfold lpData
  split_ifs <;> simp [mul_assoc]

theorem seqNorm_lpData {φ : ℂ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Λ : Set ℂ}
    (u : lp (fun _ : Λ ↦ ℂ) p) : seqNorm φ p Λ (lpData φ Λ u) = ENNReal.ofReal ‖u‖ := by
  have hp1 : 1 ≤ p := Fact.out
  unfold seqNorm
  split_ifs with htop
  · subst htop
    rw [lp.norm_eq_ciSup, iSup_subtype']
    simp only [norm_lpData_mul_exp]
    refine le_antisymm (iSup_le fun a ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · exact le_ciSup (lp.memℓp u).bddAbove a
    · rw [ENNReal.ofReal_le_iff_le_toReal]
      · refine Real.iSup_le (fun a ↦ ?_) ENNReal.toReal_nonneg
        rw [← ENNReal.ofReal_le_iff_le_toReal]
        · exact le_iSup (fun a : Λ ↦ ENNReal.ofReal ‖(u : Λ → ℂ) a‖) a
        · refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ‖u‖)) (iSup_le fun b ↦ ?_)
          exact ENNReal.ofReal_le_ofReal (lp.norm_apply_le_norm (by simp) u b)
      · refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ‖u‖)) (iSup_le fun b ↦ ?_)
        exact ENNReal.ofReal_le_ofReal (lp.norm_apply_le_norm (by simp) u b)
  · have hp : 0 < p.toReal := ENNReal.toReal_pos (by positivity) htop
    rw [lp.norm_eq_tsum_rpow hp]
    simp only [norm_lpData_mul_exp]
    rw [← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (by positivity),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) ((lp.memℓp u).summable hp)]
    congr 1
    exact tsum_congr fun a ↦ ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le

/-- Every datum with finite `ℓ^p_φ` norm comes from an element of `ℓ^p(Λ)`. -/
theorem exists_lp_of_seqNorm_lt_top {φ : ℂ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Λ : Set ℂ}
    {v : ℂ → ℂ} (hv : seqNorm φ p Λ v < ∞) :
    ∃ u : lp (fun _ : Λ ↦ ℂ) p, ∀ a ∈ Λ, lpData φ Λ u a = v a := by
  have hp1 : 1 ≤ p := Fact.out
  set u₀ : Λ → ℂ := fun a ↦ v a * (Real.exp (-φ a) : ℂ) with hu₀
  have hnorm : ∀ a : Λ, ‖u₀ a‖ = ‖v a‖ * Real.exp (-φ a) := fun a ↦ by
    rw [hu₀, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hmem : Memℓp u₀ p := by
    unfold seqNorm at hv
    split_ifs at hv with htop
    · subst htop
      rw [memℓp_infty_iff]
      refine ⟨(⨆ a ∈ Λ, ENNReal.ofReal (‖v a‖ * Real.exp (-φ a))).toReal, ?_⟩
      rintro _ ⟨a, rfl⟩
      dsimp only
      rw [hnorm, ← ENNReal.ofReal_le_iff_le_toReal hv.ne]
      exact le_iSup₂ (f := fun a (_ : a ∈ Λ) ↦ ENNReal.ofReal (‖v a‖ * Real.exp (-φ a))) a a.2
    · have hp : 0 < p.toReal := ENNReal.toReal_pos (by positivity) htop
      rw [memℓp_gen_iff hp]
      have hfin : ∑' a : Λ, ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ^ p.toReal ≠ ∞ := by
        intro h
        rw [h, ENNReal.top_rpow_of_pos (by positivity)] at hv
        exact lt_irrefl _ hv
      refine (ENNReal.summable_toReal hfin).congr fun a ↦ ?_
      rw [hnorm, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
        ENNReal.toReal_ofReal (by positivity)]
  refine ⟨⟨u₀, hmem⟩, fun a ha ↦ ?_⟩
  rw [lpData_mem _ ha]
  change v a * (Real.exp (-φ a) : ℂ) * (Real.exp (φ a) : ℂ) = v a
  rw [mul_assoc, ← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one,
    mul_one]

/-! ## The interpolation constant (Baire category in `ℓ^p(Λ)`) -/

/-- The sets `A_n` of the Baire argument are closed (normal families with the constant weight
and Fatou, M07 `exists_subseq_tendsto_fock`). -/
theorem isClosed_interpSet {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Λ : Set ℂ} (n : ℕ) :
    IsClosed {u : lp (fun _ : Λ ↦ ℂ) p | ∃ f, MemFock φ μ p f ∧
      (∀ a ∈ Λ, f a = lpData φ Λ u a) ∧ fockNorm φ μ p f ≤ n} := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  obtain ⟨Cd, hd⟩ := hφ.doubling
  refine isClosed_of_closure_subset fun u hu ↦ ?_
  obtain ⟨us, hus, hlim⟩ := mem_closure_iff_seq_limit.1 hu
  choose fs hfs hint hbd using hus
  have hTLU : TendstoLocallyUniformly (fun _ : ℕ ↦ φ) φ atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K _ U hU
    exact Eventually.of_forall fun _ x _ ↦ refl_mem_uniformity hU
  obtain ⟨ns, g, hns, hg, hconv, hgle⟩ := exists_subseq_tendsto_fock Cd hp1
    (fun _ ↦ hφ) (fun _ ↦ hd) hTLU (fun _ ↦ tendsto_const_nhds) (fun k ↦ (hfs k).1)
    (M := (n : ℝ≥0)) (fun k ↦ by rw [ENNReal.coe_natCast]; exact hbd k)
  have hgn : fockNorm φ μ p g ≤ n :=
    hgle.trans (liminf_le_of_frequently_le' (Frequently.of_forall hbd))
  refine ⟨g, ⟨hg, hgn.trans_lt (ENNReal.natCast_lt_top n)⟩, fun a ha ↦ ?_, hgn⟩
  have h1 : Tendsto (fun k ↦ fs (ns k) a) atTop (𝓝 (g a)) :=
    hconv.tendsto_comp hg.continuous.continuousAt tendsto_const_nhds
  have hcoord : Tendsto (fun k ↦ (us k : Λ → ℂ) ⟨a, ha⟩) atTop (𝓝 ((u : Λ → ℂ) ⟨a, ha⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.1
    hlim)
    have := lp.norm_apply_le_norm hp0 (us k - u) ⟨a, ha⟩
    rwa [lp.coeFn_sub, Pi.sub_apply] at this
  have h2 : Tendsto (fun k ↦ fs (ns k) a) atTop (𝓝 (lpData φ Λ u a)) := by
    have h3 := ((hcoord.comp hns.tendsto_atTop).mul_const (Real.exp (φ a) : ℂ))
    rw [← lpData_mem _ ha] at h3
    refine h3.congr fun k ↦ ?_
    simp only [Function.comp_apply]
    rw [hint (ns k) a ha, lpData_mem _ ha]
  exact tendsto_nhds_unique h1 h2

/-- **The interpolation constant** (paper, p. 864), by the Baire category theorem in
`ℓ^p(Λ)` (blueprint §4.2). -/
theorem exists_isInterpolatingWith_of_isInterpolating {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞}
    {Λ : Set ℂ} (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (h : IsInterpolating φ μ p Λ) :
    ∃ M : ℝ≥0, IsInterpolatingWith φ μ p Λ M := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  set E := lp (fun _ : Λ ↦ ℂ) p
  set A : ℕ → Set E := fun n ↦ {u : E | ∃ f, MemFock φ μ p f ∧
      (∀ a ∈ Λ, f a = lpData φ Λ u a) ∧ fockNorm φ μ p f ≤ n}
  have hcov : ⋃ n, A n = univ := by
    refine eq_univ_of_forall fun u ↦ mem_iUnion.2 ?_
    obtain ⟨f, hf, hfi⟩ := h (lpData φ Λ u) (by rw [seqNorm_lpData]; exact ENNReal.ofReal_lt_top)
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hf.2.ne
    exact ⟨n, f, hf, hfi, hn.le⟩
  obtain ⟨n, u₀, hu₀⟩ := nonempty_interior_of_iUnion_of_closed (fun n ↦ isClosed_interpSet hφ n)
      hcov
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hu₀)
  -- the small ball around `0` is in `A n`
  have hsmall : ∀ u : E, ‖u‖ < r → ∃ f, MemFock φ μ p f ∧
      (∀ a ∈ Λ, f a = lpData φ Λ u a) ∧ fockNorm φ μ p f ≤ n := by
    intro u hu
    obtain ⟨f₁, hf₁, hi₁, hb₁⟩ := hball (show u₀ + u ∈ ball u₀ r by
      rwa [mem_ball, dist_eq_norm, add_sub_cancel_left])
    obtain ⟨f₂, hf₂, hi₂, hb₂⟩ := hball (show u₀ - u ∈ ball u₀ r by
      rwa [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg])
    set g : ℂ → ℂ := fun z ↦ f₁ z + (-1 : ℂ) * f₂ z with hg
    have hgle : fockNorm φ μ p g ≤ 2 * n := by
      calc fockNorm φ μ p g ≤ fockNorm φ μ p f₁ + fockNorm φ μ p (fun z ↦ (-1 : ℂ) * f₂ z) :=
            fockNorm_add_le μ hp _ _
        _ ≤ n + n := by
            rw [fockNorm_const_mul]
            simp only [eNorm_neg, eNorm_one, one_mul]
            exact add_le_add hb₁ hb₂
        _ = 2 * n := by rw [two_mul]
    refine ⟨fun z ↦ (1 / 2 : ℂ) * g z, ⟨?_, ?_⟩, fun a ha ↦ ?_, ?_⟩
    · exact (differentiable_const _).mul (hf₁.1.add ((differentiable_const _).mul hf₂.1))
    · rw [fockNorm_const_mul]
      exact ENNReal.mul_lt_top (by simp) (hgle.trans_lt (by simp [ENNReal.mul_lt_top]))
    · simp only [hg, hi₁ a ha, hi₂ a ha]
      rw [lp.coeFn_add, lp.coeFn_sub, lpData_add, sub_eq_add_neg, lpData_add, ← neg_one_smul ℂ (u :
          Λ → ℂ),
        lpData_smul]
      ring
    · rw [fockNorm_const_mul]
      calc ‖(1 / 2 : ℂ)‖ₑ * fockNorm φ μ p g ≤ 2⁻¹ * (2 * n) := by
            gcongr
            · simp [eNorm_eq_nnNorm]
        _ = n := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  -- conclusion
  refine ⟨(2 * n / r).toNNReal, fun v hv ↦ ?_⟩
  rcases eq_or_ne (seqNorm φ p Λ v) 0 with hs0 | hs0
  · refine ⟨fun _ ↦ 0, memFock_zero φ μ p, fun a ha ↦ ?_, by rw [fockNorm_zero]; exact bot_le⟩
    exact ((seqNorm_eq_zero_iff hp0).1 hs0 a ha).symm
  obtain ⟨u, hu⟩ := exists_lp_of_seqNorm_lt_top hv
  have hsu : seqNorm φ p Λ v = ENNReal.ofReal ‖u‖ := by
    rw [← seqNorm_lpData u]
    exact seqNorm_congr fun a ha ↦ (hu a ha).symm
  have hupos : 0 < ‖u‖ := by
    rw [hsu] at hs0
    exact ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hs0)
  set c : ℝ := r / (2 * ‖u‖) with hc
  have hcpos : 0 < c := by positivity
  obtain ⟨f', hf', hi', hb'⟩ := hsmall ((c : ℂ) • u) (by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hcpos.le, hc]
    field_simp
    linarith)
  refine ⟨fun z ↦ ((c : ℂ)⁻¹) * f' z, ⟨(differentiable_const _).mul hf'.1, ?_⟩, fun a ha ↦ ?_, ?_⟩
  · rw [fockNorm_const_mul]
    exact ENNReal.mul_lt_top (by simp) hf'.2
  · change (c : ℂ)⁻¹ * f' a = v a
    rw [hi' a ha, lp.coeFn_smul, lpData_smul, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast
    hcpos.ne'),
      one_mul, hu a ha]
  · rw [fockNorm_const_mul, hsu]
    calc ‖((c : ℂ)⁻¹)‖ₑ * fockNorm φ μ p f' ≤ ENNReal.ofReal c⁻¹ * n := by
          gcongr
          rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg hcpos.le]
      _ = ENNReal.ofReal (2 * n / r) * ENNReal.ofReal ‖u‖ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hc]
          field_simp

/-- `‖v|Λ‖ ≤ |v(a)| e^{-φ(a)}` for a datum vanishing on `Λ ∖ {a}` (`p ≠ 0`). -/
theorem seqNorm_le_of_eq_zero_of_ne {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0) {Λ : Set ℂ} {v : ℂ → ℂ}
    {a : ℂ} (hv : ∀ z ∈ Λ, z ≠ a → v z = 0) :
    seqNorm φ p Λ v ≤ ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) := by
  unfold seqNorm
  split_ifs with htop
  · refine iSup₂_le fun z hz ↦ ?_
    by_cases hza : z = a
    · rw [hza]
    · rw [hv z hz hza, norm_zero, zero_mul, ENNReal.ofReal_zero]
      exact bot_le
  · have hq : 0 < p.toReal := ENNReal.toReal_pos hp htop
    set c := ENNReal.ofReal (‖v a‖ * Real.exp (-φ a))
    have hle : ∑' z : Λ, ENNReal.ofReal (‖v z‖ * Real.exp (-φ z)) ^ p.toReal ≤ c ^ p.toReal := by
      by_cases ha : a ∈ Λ
      · rw [tsum_eq_single ⟨a, ha⟩ fun b hb ↦ ?_]
        have hba : (b : ℂ) ≠ a := fun h ↦ hb (Subtype.ext h)
        rw [hv b b.2 hba, norm_zero, zero_mul, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hq]
      · have : ∀ b : Λ, ENNReal.ofReal (‖v b‖ * Real.exp (-φ b)) ^ p.toReal = 0 := fun b ↦ by
          have hba : (b : ℂ) ≠ a := fun h ↦ ha (h ▸ b.2)
          rw [hv b b.2 hba, norm_zero, zero_mul, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hq]
        rw [tsum_congr this, tsum_zero]
        exact bot_le
    calc (∑' z : Λ, ENNReal.ofReal (‖v z‖ * Real.exp (-φ z)) ^ p.toReal) ^ (1 / p.toReal)
        ≤ (c ^ p.toReal) ^ (1 / p.toReal) := by gcongr
      _ = c := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- `dslope f b` of an entire `f` is entire. -/
theorem differentiable_dslope {f : ℂ → ℂ} (hf : Differentiable ℂ f) (b : ℂ) :
    Differentiable ℂ (dslope f b) :=
  differentiableOn_univ.1 ((differentiableOn_dslope univ_mem).2 hf.differentiableOn)

/-! ## Peak functions at a point (blueprint §4.4) -/

/-- Normalised peak functions `f_z = e^{φ(z)} P_z` (M09 `theorem18_strong`, `ε = 1`):
`F_z(z) = 1`, `F_z(ζ) ≤ C (1 + |z - ζ|/ρ(z))^{-m}` and `F_z ≥ c` on `D^r(z)`, where
`F_z = |f_z| e^{-φ}`. -/
theorem exists_peak (Cd : ℝ≥0) (m : ℕ) :
    ∃ C c r : ℝ, 0 < C ∧ 0 < c ∧ 0 < r ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ z : ℂ, ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
        ‖f z‖ * Real.exp (-φ z) = 1 ∧
        (∀ ζ, ‖f ζ‖ * Real.exp (-φ ζ) ≤ C * (1 + qdist μ z ζ) ^ (-(m : ℝ))) ∧
        ∀ ζ ∈ rhoBall μ z r, c ≤ ‖f ζ‖ * Real.exp (-φ ζ) := by
  obtain ⟨C, c, r, hC, hc, hr, hP⟩ := theorem18_strong Cd 1 one_pos m
  refine ⟨C, c, r, hC, hc, hr, fun φ μ hφ hd z ↦ ?_⟩
  obtain ⟨P, hPd, hPz, hPup, hPlow⟩ := hP φ μ hφ hd z
  have hμ := hφ.isDoublingMeasure hd
  have hρ := hμ.massRadius_pos z
  have hnorm : ∀ ζ, ‖(Real.exp (φ z) : ℂ) * P ζ‖ * Real.exp (-φ ζ) =
      ‖P ζ‖ / Real.exp (1 * (φ ζ - φ z)) := fun ζ ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
      Real.exp_sub, div_div_eq_mul_div, Real.exp_neg]
    field_simp
  refine ⟨fun ζ ↦ (Real.exp (φ z) : ℂ) * P ζ, (differentiable_const _).mul hPd, ?_, fun ζ ↦ ?_,
    fun ζ hζ ↦ ?_⟩
  · rw [hnorm, hPz, norm_one, sub_self, mul_zero, Real.exp_zero, div_one]
  · rw [hnorm, div_le_iff₀ (Real.exp_pos _)]
    have h1 := hPup ζ
    have hq : 0 < 1 + qdist μ z ζ := by have := qdist_nonneg μ z ζ; linarith
    rw [Real.rpow_neg hq.le, Real.rpow_natCast, qdist, dist_comm]
    calc ‖P ζ‖ ≤ C * Real.exp (1 * (φ ζ - φ z)) / (1 + dist ζ z / massRadius μ z) ^ m := h1
      _ = C * ((1 + dist ζ z / massRadius μ z) ^ m)⁻¹ * Real.exp (1 * (φ ζ - φ z)) := by
          field_simp
  · rw [hnorm, le_div_iff₀ (Real.exp_pos _)]
    exact hPlow ζ hζ

/-- `eLpNorm` bounded through a pointwise `enorm` bound (`0 < p < ∞`). -/
theorem eLpNorm_le_of_enorm_le {F : ℂ → ℂ} {ν : Measure ℂ} {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hpt : p ≠ ∞) (hF : AEStronglyMeasurable F ν) {G : ℂ → ℝ≥0∞} (h : ∀ ζ, ‖F ζ‖ₑ ≤ G ζ) :
    eLpNorm F p ν ≤ (∫⁻ ζ, G ζ ^ p.toReal ∂ν) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hF]
  gcongr
  exact h _

/-- A uniform bound for the norm of functions with the decay of peak functions. -/
theorem fockNorm_le_of_le_decay (Cd : ℝ≥0) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧
      ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
        ∀ (z : ℂ) (f : ℂ → ℂ), Continuous f →
          (∀ ζ, ‖f ζ‖ * Real.exp (-φ ζ) ≤ C * (1 + qdist μ z ζ) ^ (-(m : ℝ))) →
          fockNorm φ μ p f ≤ ENNReal.ofReal B := by
  obtain ⟨m₁, -, h5⟩ := lemma5b_sigma Cd
  refine ⟨⌈m₁⌉₊, fun m hm C hC ↦ ?_⟩
  have hmm : m₁ ≤ m := (Nat.le_ceil m₁).trans (by exact_mod_cast hm)
  rcases eq_or_ne p ∞ with rfl | hpt
  · refine ⟨C + 1, by positivity, fun φ μ _ _ z f _ hdec ↦ ?_⟩
    rw [fockNorm_top]
    refine iSup_le fun ζ ↦ ENNReal.ofReal_le_ofReal ((hdec ζ).trans ?_)
    have hq : 1 ≤ 1 + qdist μ z ζ := by have := qdist_nonneg μ z ζ; linarith
    have : (1 + qdist μ z ζ) ^ (-(m : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hq (by simp)
    nlinarith
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hq1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hpt hp
    simpa using this
  obtain ⟨C₅, hC₅, h5'⟩ := h5 (m * p.toReal) (hmm.trans (le_mul_of_one_le_right (by positivity)
      hq1))
  refine ⟨(C ^ p.toReal * C₅) ^ (1 / p.toReal) + 1, by positivity,
    fun φ μ hφ hd z f hf hdec ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  have hφc := continuous_of_isDoublingWeight hφ
  rw [fockNorm_of_ne_top hpt]
  refine (eLpNorm_le_of_enorm_le hp0 hpt (F := fun w ↦ f w * (Real.exp (-φ w) : ℂ))
    (hf.mul (continuous_ofReal.comp (Real.continuous_exp.comp hφc.neg))).aestronglyMeasurable
    (G := fun ζ ↦ ENNReal.ofReal (C * (1 + qdist μ z ζ) ^ (-(m : ℝ))))
    fun ζ ↦ by rw [enorm_mul_exp]; exact ENNReal.ofReal_le_ofReal (hdec ζ)).trans ?_
  have hint : ∫⁻ ζ, ENNReal.ofReal (C * (1 + qdist μ z ζ) ^ (-(m : ℝ))) ^ p.toReal
      ∂(sigmaMeasure μ) ≤ ENNReal.ofReal (C ^ p.toReal * C₅) := by
    have heq : ∀ ζ, ENNReal.ofReal (C * (1 + qdist μ z ζ) ^ (-(m : ℝ))) ^ p.toReal =
        ENNReal.ofReal (C ^ p.toReal) *
          ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-(m * p.toReal))) := fun ζ ↦ by
      have hq0 : 0 ≤ 1 + qdist μ z ζ := by have := qdist_nonneg μ z ζ; linarith
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le, ← ENNReal.ofReal_mul (by positivity),
        Real.mul_rpow hC (by positivity), ← Real.rpow_mul hq0, neg_mul]
    simp_rw [heq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact (h5' μ hμ z).1
  calc (∫⁻ ζ, ENNReal.ofReal (C * (1 + qdist μ z ζ) ^ (-(m : ℝ))) ^ p.toReal
        ∂(sigmaMeasure μ)) ^ (1 / p.toReal)
      ≤ ENNReal.ofReal (C ^ p.toReal * C₅) ^ (1 / p.toReal) := by gcongr
    _ = ENNReal.ofReal ((C ^ p.toReal * C₅) ^ (1 / p.toReal)) :=
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- From an `ℝ≥0∞` bound on a cardinality to a natural bound. -/
theorem encard_le_floor_of_le_ofReal {s : Set ℂ} {x : ℝ}
    (h : (s.encard : ℝ≥0∞) ≤ ENNReal.ofReal x) : s.encard ≤ ⌊x⌋₊ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℕ∞) = s.encard := ENat.ne_top_iff_exists.1 fun ht ↦ by
    rw [ht] at h
    simp at h
  rw [← hn] at h ⊢
  have h' : ((n : ℝ≥0∞)) ≤ ENNReal.ofReal x := by simpa using h
  rw [← ENNReal.ofReal_natCast] at h'
  rcases (ENNReal.ofReal_le_ofReal_iff').1 h' with h1 | h1
  · exact_mod_cast Nat.le_floor h1
  · have : n = 0 := by exact_mod_cast le_antisymm h1 (Nat.cast_nonneg n)
    simp [this]

/-- `‖v|Λ‖^p = ∑_{a ∈ Λ} (|v(a)| e^{-φ(a)})^p` for `0 < p < ∞`. -/
theorem seqNorm_rpow {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) (Λ : Set ℂ)
    (v : ℂ → ℂ) : seqNorm φ p Λ v ^ p.toReal =
      ∑' a : Λ, ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ^ p.toReal := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  simp only [seqNorm, hpt, ↓reduceIte]
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]

/-! ## Maximal separated subsets -/

/-- A maximal `θ`-separated subset `S ⊆ T` (Zorn): every point of `T ∖ S` is `θ`-close to a
point of `S`. -/
theorem exists_maximal_rhoSeparated (μ : Measure ℂ) (θ : ℝ) (T : Set ℂ) :
    ∃ S ⊆ T, IsRhoSeparatedWith μ θ S ∧ ∀ a ∈ T, a ∉ S → ∃ b ∈ S,
      dist a b < θ * max (massRadius μ a) (massRadius μ b) := by
  obtain ⟨S, -, hS⟩ := zorn_subset_nonempty {S : Set ℂ | S ⊆ T ∧ IsRhoSeparatedWith μ θ S}
    (fun c hc hch _ ↦ by
      refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs ↦ (hc hs).1, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
      intro a ha b hb hab
      obtain ⟨s, hs, has⟩ := mem_sUnion.1 ha
      obtain ⟨t, ht, hbt⟩ := mem_sUnion.1 hb
      rcases hch.total hs ht with hst | hts
      · exact (hc ht).2 a (hst has) b hbt hab
      · exact (hc hs).2 a has b (hts hbt) hab)
    ∅ ⟨empty_subset _, fun a ha ↦ absurd ha (notMem_empty a)⟩
  refine ⟨S, hS.prop.1, hS.prop.2, fun a ha haS ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  have hins : insert a S ∈ {S : Set ℂ | S ⊆ T ∧ IsRhoSeparatedWith μ θ S} := by
    refine ⟨insert_subset ha hS.prop.1, fun x hx y hy hxy ↦ ?_⟩
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hcon y hy
    · rw [dist_comm, max_comm]; exact hcon x hx
    · exact hS.prop.2 x hx y hy hxy
  exact haS (hS.eq_of_subset hins (subset_insert a S) ▸ mem_insert a S)

end SampIntAux

end MMO
