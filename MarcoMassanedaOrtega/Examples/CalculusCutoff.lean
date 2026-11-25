/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import OrtegaCerdaMultipliers.Potential.Fundamental

/-!
# M23 helpers: a removable point for the weak Laplacian (blueprint `M23_Examples.md` §2.1)

If `φ` is continuous on `ℂ`, `C²` off a point `a`, and its pointwise Laplacian is locally
integrable, then `∫ φ Δχ = ∫ Δφ χ` for every `C²` test function `χ` with compact support.

Cut-off argument: with `b_ε(z) = B((z - a)/ε)` (`B` a fixed bump, `= 1` on `D̄(0,1)`, supported in
`D(0,2)`), split `χ = χ(1 - b_ε) + χ b_ε`.  The first piece is supported away from `a`
(`OC.integral_mul_laplacian_of_contDiffOn` on `{a}ᶜ`, then dominated convergence as `ε → 0`).
For the second, `∫ Δ(χ b_ε) = 0`, so `∫ φ Δ(χ b_ε) = ∫ (φ - φ(a)) Δ(χ b_ε)`, and
`|Δ(χ b_ε)| ≲ ε⁻²` (Leibniz rule and scaling of the bump) on a disc of area `4πε²`: the
`L¹` norm of `Δ(χ b_ε)` stays bounded, and the continuity of `φ` at `a` makes this term `→ 0`.
-/

open MeasureTheory Metric Set Filter Topology

noncomputable section

namespace MMO.Calc

/-! ### The scaled bump -/

/-- A fixed bump on `ℂ`: `1` on `D̄(0,1)`, supported in `D(0,2)`. -/
def bumpB : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The scaled bump `b_ε(z) = B((z - a)/ε)`. -/
def scaledBump (a : ℂ) (ε : ℝ) (z : ℂ) : ℝ :=
  bumpB (ε⁻¹ • (z - a))

theorem contDiff_bumpB (n : ℕ) : ContDiff ℝ n (bumpB : ℂ → ℝ) :=
  bumpB.contDiff.of_le (by exact_mod_cast le_top)

theorem scaledBump_eq_comp (a : ℂ) (ε : ℝ) :
    scaledBump a ε =
      fun z ↦ ((bumpB : ℂ → ℝ) ∘ (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ)) (z - a) := by
  funext z
  simp [scaledBump]

theorem contDiff_scaledBump (a : ℂ) (ε : ℝ) (n : ℕ) : ContDiff ℝ n (scaledBump a ε) := by
  rw [scaledBump_eq_comp]
  exact ((contDiff_bumpB n).comp (ContinuousLinearMap.contDiff _)).comp
    (contDiff_id.sub contDiff_const)

theorem scaledBump_nonneg (a : ℂ) (ε : ℝ) (z : ℂ) : 0 ≤ scaledBump a ε z :=
  bumpB.nonneg

theorem scaledBump_le_one (a : ℂ) (ε : ℝ) (z : ℂ) : scaledBump a ε z ≤ 1 :=
  bumpB.le_one

theorem norm_smul_sub_eq {a z : ℂ} {ε : ℝ} (hε : 0 < ε) :
    ‖ε⁻¹ • (z - a)‖ = ε⁻¹ * dist z a := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε, dist_eq_norm]

theorem scaledBump_eq_one {a z : ℂ} {ε : ℝ} (hε : 0 < ε) (hz : dist z a ≤ ε) :
    scaledBump a ε z = 1 := by
  apply bumpB.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul_sub_eq hε]
  change ε⁻¹ * dist z a ≤ 1
  rw [inv_mul_le_iff₀ hε]
  linarith

theorem scaledBump_eq_zero {a z : ℂ} {ε : ℝ} (hε : 0 < ε) (hz : 2 * ε ≤ dist z a) :
    scaledBump a ε z = 0 := by
  apply bumpB.zero_of_le_dist
  rw [dist_zero_right, norm_smul_sub_eq hε]
  change 2 ≤ ε⁻¹ * dist z a
  rw [le_inv_mul_iff₀ hε]
  linarith

/-- `‖D^j b_ε(z)‖ ≤ ε^{-j} ‖D^j B((z - a)/ε)‖`. -/
theorem norm_iteratedFDeriv_scaledBump_le {a : ℂ} {ε : ℝ} (hε : 0 < ε) (j : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ j (scaledBump a ε) z‖ ≤
      ε⁻¹ ^ j * ‖iteratedFDeriv ℝ j (bumpB : ℂ → ℝ) (ε⁻¹ • (z - a))‖ := by
  set L : ℂ →L[ℝ] ℂ := ε⁻¹ • ContinuousLinearMap.id ℝ ℂ with hL
  have hLn : ‖L‖ ≤ ε⁻¹ := by
    refine (norm_smul_le ε⁻¹ (ContinuousLinearMap.id ℝ ℂ)).trans ?_
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos hε]
    calc ε⁻¹ * ‖ContinuousLinearMap.id ℝ ℂ‖ ≤ ε⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_nonneg.2 hε.le)
      _ = ε⁻¹ := mul_one _
  rw [scaledBump_eq_comp, iteratedFDeriv_comp_sub,
    L.iteratedFDeriv_comp_right (contDiff_bumpB j) (z - a) le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hLz : L (z - a) = ε⁻¹ • (z - a) := by simp [hL]
  rw [hLz]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hLn j) (norm_nonneg _)

/-! ### Bounds on the Laplacian -/

/-- `|Δf(z)| ≤ 2‖D²f(z)‖`. -/
theorem abs_laplacian_le (f : ℂ → ℝ) (z : ℂ) :
    |Laplacian.laplacian f z| ≤ 2 * ‖iteratedFDeriv ℝ 2 f z‖ := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  have h1 : ∀ v : ℂ, ‖v‖ = 1 →
      |iteratedFDeriv ℝ 2 f z ![v, v]| ≤ ‖iteratedFDeriv ℝ 2 f z‖ := by
    intro v hv
    have := (iteratedFDeriv ℝ 2 f z).le_opNorm ![v, v]
    simpa [Fin.prod_univ_two, hv] using this
  calc _ ≤ |iteratedFDeriv ℝ 2 f z ![1, 1]| + |iteratedFDeriv ℝ 2 f z ![Complex.I, Complex.I]| :=
        abs_add_le _ _
    _ ≤ _ := by linarith [h1 1 (by simp), h1 Complex.I (by simp)]

/-- The derivatives of order `≤ 2` of a `C²` function with compact support are bounded. -/
theorem exists_bound_iteratedFDeriv {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ i : ℕ, i ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ N := by
  have h : ∀ i : ℕ, i ≤ 2 → ∃ C, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ C := fun i hi ↦
    (hf.continuous_iteratedFDeriv (by exact_mod_cast hi)).bounded_above_of_compact_support
      (hc.iteratedFDeriv i)
  obtain ⟨C0, h0⟩ := h 0 (by norm_num)
  obtain ⟨C1, h1⟩ := h 1 (by norm_num)
  obtain ⟨C2, h2⟩ := h 2 le_rfl
  refine ⟨max (max C0 C1) (max C2 0), le_max_of_le_right (le_max_right _ _), fun i hi z ↦ ?_⟩
  interval_cases i
  · exact (h0 z).trans (le_max_of_le_left (le_max_left _ _))
  · exact (h1 z).trans (le_max_of_le_left (le_max_right _ _))
  · exact (h2 z).trans (le_max_of_le_right (le_max_left _ _))

/-- **The key estimate**: `|Δ(χ b_ε)| ≤ K ε⁻²` for `0 < ε ≤ 1`, with `K` independent of `ε`. -/
theorem exists_bound_laplacian_mul_scaledBump {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hc : HasCompactSupport χ) (a : ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ z,
      |Laplacian.laplacian (fun w ↦ χ w * scaledBump a ε w) z| ≤ K * ε⁻¹ ^ 2 := by
  obtain ⟨N, hN, hNb⟩ := exists_bound_iteratedFDeriv hχ hc
  obtain ⟨M, hM, hMb⟩ := exists_bound_iteratedFDeriv (contDiff_bumpB 2) bumpB.hasCompactSupport
  refine ⟨8 * N * M, by positivity, fun ε hε hε1 z ↦ ?_⟩
  have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε1
  have hb : ∀ j : ℕ, j ≤ 2 → ‖iteratedFDeriv ℝ j (scaledBump a ε) z‖ ≤ M * ε⁻¹ ^ 2 := by
    intro j hj
    refine (norm_iteratedFDeriv_scaledBump_le hε j z).trans ?_
    rw [mul_comm M]
    exact mul_le_mul (pow_le_pow_right₀ hinv hj) (hMb j hj _) (norm_nonneg _) (by positivity)
  have hL := norm_iteratedFDeriv_mul_le hχ (contDiff_scaledBump a ε 2) z (n := 2) le_rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, one_mul] at hL
  have h0 := mul_le_mul (hNb 0 (by norm_num) z) (hb (2 - 0) (by norm_num)) (norm_nonneg _) hN
  have h1 := mul_le_mul (hNb 1 (by norm_num) z) (hb (2 - 1) (by norm_num)) (norm_nonneg _) hN
  have h2 := mul_le_mul (hNb 2 le_rfl z) (hb (2 - 2) (by norm_num)) (norm_nonneg _) hN
  refine (abs_laplacian_le _ z).trans ?_
  linarith

/-! ### The cut-off argument -/

theorem tsupport_mul_scaledBump_subset (χ : ℂ → ℝ) {a : ℂ} {ε : ℝ} (hε : 0 < ε) :
    tsupport (fun w ↦ χ w * scaledBump a ε w) ⊆ closedBall a (2 * ε) := by
  refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
  rw [mem_closedBall]
  by_contra h
  exact hz (by
    change χ z * scaledBump a ε z = 0
    rw [scaledBump_eq_zero hε (not_le.1 h).le, mul_zero])

theorem tsupport_mul_one_sub_scaledBump_subset (χ : ℂ → ℝ) {a : ℂ} {ε : ℝ} (hε : 0 < ε) :
    tsupport (fun w ↦ χ w * (1 - scaledBump a ε w)) ⊆ {a}ᶜ := by
  have hsub : tsupport (fun w ↦ χ w * (1 - scaledBump a ε w)) ⊆ (ball a ε)ᶜ := by
    refine closure_minimal (fun z hz ↦ ?_) isOpen_ball.isClosed_compl
    intro hzb
    exact hz (by
      change χ z * (1 - scaledBump a ε z) = 0
      rw [scaledBump_eq_one hε (mem_ball.1 hzb).le, sub_self, mul_zero])
  intro z hz hza
  rw [mem_singleton_iff] at hza
  subst hza
  exact hsub hz (mem_ball_self hε)

/-- The identity `∫ φ Δχ = ∫ Δφ χ(1 - b_ε) + ∫ (φ - φ(a)) Δ(χ b_ε)`, for a fixed cut-off `b_ε`
(the integral of `Δ(χ b_ε)` vanishes). -/
theorem integral_mul_laplacian_cutoff_split {φ : ℂ → ℝ} {a : ℂ} (hφ : Continuous φ)
    (h2 : ContDiffOn ℝ 2 φ {a}ᶜ) {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ z, φ z * Laplacian.laplacian χ z =
      (∫ z, Laplacian.laplacian φ z * (χ z * (1 - scaledBump a ε z))) +
        ∫ z, (φ z - φ a) * Laplacian.laplacian (fun w ↦ χ w * scaledBump a ε w) z := by
  set ψ : ℂ → ℝ := fun w ↦ χ w * scaledBump a ε w with hψdef
  set θ : ℂ → ℝ := fun w ↦ χ w * (1 - scaledBump a ε w) with hθdef
  have hψ2 : ContDiff ℝ 2 ψ := hχ.mul (contDiff_scaledBump a ε 2)
  have hθ2 : ContDiff ℝ 2 θ := hχ.mul (contDiff_const.sub (contDiff_scaledBump a ε 2))
  have hψc : HasCompactSupport ψ := hc.mul_right
  have hθc : HasCompactSupport θ := hc.mul_right
  have hsplit : χ = θ + ψ := by
    funext w
    simp only [hθdef, hψdef, Pi.add_apply]
    ring
  have hΔsplit : ∀ z, Laplacian.laplacian χ z =
      Laplacian.laplacian θ z + Laplacian.laplacian ψ z := fun z ↦ by
    conv_lhs => rw [hsplit]
    exact hθ2.contDiffAt.laplacian_add hψ2.contDiffAt
  have hint : ∀ f : ℂ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      Integrable (fun z ↦ φ z * Laplacian.laplacian f z) := fun f hf hfc ↦
    (hφ.mul (OC.continuous_laplacian hf)).integrable_of_hasCompactSupport
      (OC.hasCompactSupport_laplacian hfc).mul_left
  -- `∫ Δ(χ b_ε) = 0`
  have hzero : ∫ z, Laplacian.laplacian ψ z = 0 := by
    have h := OC.integral_mul_laplacian_of_contDiffOn isOpen_univ (U := fun _ ↦ (1 : ℝ))
      contDiffOn_const hψ2 hψc (subset_univ _)
    simpa [InnerProductSpace.laplacian_const] using h
  have e1 : ∫ z, φ z * Laplacian.laplacian χ z =
      (∫ z, φ z * Laplacian.laplacian θ z) + ∫ z, φ z * Laplacian.laplacian ψ z := by
    rw [← integral_add (hint _ hθ2 hθc) (hint _ hψ2 hψc)]
    congr 1
    funext z
    rw [hΔsplit z, mul_add]
  have e2 : ∫ z, φ z * Laplacian.laplacian θ z = ∫ z, Laplacian.laplacian φ z * θ z :=
    OC.integral_mul_laplacian_of_contDiffOn isOpen_compl_singleton h2 hθ2 hθc
      (tsupport_mul_one_sub_scaledBump_subset χ hε)
  have e3 : ∫ z, (φ z - φ a) * Laplacian.laplacian ψ z =
      ∫ z, φ z * Laplacian.laplacian ψ z := by
    simp_rw [sub_mul]
    rw [integral_sub (hint _ hψ2 hψc)
      (((OC.continuous_laplacian hψ2).integrable_of_hasCompactSupport
        (OC.hasCompactSupport_laplacian hψc)).const_mul (φ a)), integral_const_mul,
      hzero, mul_zero, sub_zero]
  rw [e1, e2, e3]

/-- First term: `∫ Δφ χ (1 - b_ε) → ∫ Δφ χ` as `ε = 1/(n+1) → 0` (dominated convergence). -/
theorem tendsto_integral_laplacian_mul_cutoff {φ : ℂ → ℝ} {a : ℂ}
    (hloc : LocallyIntegrable (fun z ↦ Laplacian.laplacian φ z))
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    Tendsto (fun n : ℕ ↦ ∫ z, Laplacian.laplacian φ z *
        (χ z * (1 - scaledBump a (1 / ((n : ℝ) + 1)) z))) atTop
      (𝓝 (∫ z, Laplacian.laplacian φ z * χ z)) := by
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) with hεdef
  have hε : ∀ n, 0 < ε n := fun n ↦ by positivity
  set θ : ℕ → ℂ → ℝ := fun n w ↦ χ w * (1 - scaledBump a (ε n) w) with hθdef
  have hθ2 : ∀ n, ContDiff ℝ 2 (θ n) := fun n ↦
    hχ.mul (contDiff_const.sub (contDiff_scaledBump a (ε n) 2))
  change Tendsto (fun n ↦ ∫ z, Laplacian.laplacian φ z * θ n z) atTop
      (𝓝 (∫ z, Laplacian.laplacian φ z * χ z))
  have hbound : Integrable (fun z ↦ Laplacian.laplacian φ z * χ z) := by
    simpa [smul_eq_mul] using hloc.integrable_smul_right_of_hasCompactSupport hχ.continuous hc
  refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖Laplacian.laplacian φ z * χ z‖)
    (fun n ↦ hloc.aestronglyMeasurable.mul (hθ2 n).continuous.aestronglyMeasurable)
    hbound.norm (fun n ↦ Eventually.of_forall fun z ↦ ?_) ?_
  · simp only [hθdef, norm_mul]
    have h01 : ‖1 - scaledBump a (ε n) z‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [scaledBump_nonneg a (ε n) z, scaledBump_le_one a (ε n) z]
    calc ‖Laplacian.laplacian φ z‖ * (‖χ z‖ * ‖1 - scaledBump a (ε n) z‖)
        ≤ ‖Laplacian.laplacian φ z‖ * (‖χ z‖ * 1) := by gcongr
      _ = ‖Laplacian.laplacian φ z‖ * ‖χ z‖ := by rw [mul_one]
  · have hae : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ a := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hae] with z hz
    have hd : 0 < dist z a := dist_pos.2 hz
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hd)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hεn : ε n ≤ ε N := by
      simp only [hεdef]
      gcongr
    have : 2 * ε n ≤ dist z a := by
      have : ε N < dist z a / 2 := hN
      linarith
    simp only [hθdef, scaledBump_eq_zero (hε n) this, sub_zero, mul_one]

/-- Second term: `∫ (φ - φ(a)) Δ(χ b_ε) → 0` as `ε = 1/(n+1) → 0` (continuity of `φ` at `a`). -/
theorem tendsto_integral_sub_mul_laplacian_cutoff {φ : ℂ → ℝ} {a : ℂ} (hφ : Continuous φ)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    Tendsto (fun n : ℕ ↦ ∫ z, (φ z - φ a) * Laplacian.laplacian
        (fun w ↦ χ w * scaledBump a (1 / ((n : ℝ) + 1)) w) z) atTop (𝓝 0) := by
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) with hεdef
  have hε : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hε1 : ∀ n, ε n ≤ 1 := fun n ↦ by
    rw [hεdef, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set ψ : ℕ → ℂ → ℝ := fun n w ↦ χ w * scaledBump a (ε n) w
  change Tendsto (fun n ↦ ∫ z, (φ z - φ a) * Laplacian.laplacian (ψ n) z) atTop (𝓝 0)
  obtain ⟨K, hK, hKb⟩ := exists_bound_laplacian_mul_scaledBump hχ hc a
  -- the bound `|∫ (φ - φ a) Δψ| ≤ 4π K η`
  have hest : ∀ n (η : ℝ), (∀ z ∈ closedBall a (2 * ε n), |φ z - φ a| ≤ η) →
      ‖∫ z, (φ z - φ a) * Laplacian.laplacian (ψ n) z‖ ≤ 4 * Real.pi * K * η := by
    intro n η hη
    have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη a (mem_closedBall_self (by
      linarith [hε n])))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall a (2 * ε n))
      (fun z hz ↦ by
        rw [OC.laplacian_eq_zero_of_notMem_tsupport
          (fun h ↦ hz (tsupport_mul_scaledBump_subset χ (hε n) h)), mul_zero])]
    have hvol : volume (closedBall a (2 * ε n)) < ⊤ := measure_closedBall_lt_top
    refine (norm_setIntegral_le_of_norm_le_const (C := η * (K * (ε n)⁻¹ ^ 2)) hvol
      fun z hz ↦ ?_).trans (le_of_eq ?_)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hη z hz) (hKb (ε n) (hε n) (hε1 n) z) (abs_nonneg _) hη0
    · rw [Measure.real, Complex.volume_closedBall]
      have h2ε : 0 ≤ 2 * ε n := by linarith [hε n]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal h2ε,
        ENNReal.coe_toReal, NNReal.coe_real_pi]
      have := (hε n).ne'
      field_simp
      ring
  rw [Metric.tendsto_atTop]
  intro η' hη'
  set K' := 4 * Real.pi * K
  set η := η' / (K' + 1) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.1 hφ.continuousAt η hη
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hεn : ε n ≤ ε N := by
    simp only [hεdef]
    gcongr
  have hball : ∀ z ∈ closedBall a (2 * ε n), |φ z - φ a| ≤ η := by
    intro z hz
    have hz' : dist z a < δ := by
      have : ε N < δ / 2 := hN
      linarith [mem_closedBall.1 hz]
    exact (hδb hz').le
  rw [dist_zero_right]
  calc ‖∫ z, (φ z - φ a) * Laplacian.laplacian (ψ n) z‖ ≤ K' * η := hest n η hball
    _ < η' := by
      rw [hηdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

/-- **A point is removable for the weak Laplacian of a continuous function.**  If `φ` is
continuous, `C²` off `a`, and `Δφ` (pointwise, off `a`) is locally integrable, then
`∫ φ Δχ = ∫ Δφ χ` for every `C²` function `χ` with compact support. -/
theorem integral_mul_laplacian_of_contDiffOn_compl {φ : ℂ → ℝ} {a : ℂ} (hφ : Continuous φ)
    (h2 : ContDiffOn ℝ 2 φ {a}ᶜ)
    (hloc : LocallyIntegrable (fun z ↦ Laplacian.laplacian φ z))
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∫ z, φ z * Laplacian.laplacian χ z = ∫ z, Laplacian.laplacian φ z * χ z := by
  have hid := fun n : ℕ ↦ integral_mul_laplacian_cutoff_split hφ h2 hχ hc
    (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hlim := (tendsto_integral_laplacian_mul_cutoff (a := a) hloc hχ hc).add
    (tendsto_integral_sub_mul_laplacian_cutoff (a := a) hφ hχ hc)
  rw [add_zero] at hlim
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ hid n) hlim

end MMO.Calc
