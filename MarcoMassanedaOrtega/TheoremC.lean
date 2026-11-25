/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Peak

/-!
# M10 — Theorem C: `L^p` estimates for `∂̄` (paper, pp. 867 and 884–885)

Blueprint: `blueprint/M10_TheoremC.md`.

The solution is a single integral operator
`u(z) = ∫ H(z, ζ) f(ζ) / (π (z - ζ)) dm(ζ)`, where `H(·, ζ) = m_λ/m_λ(ζ)` for the cell `λ` of a
measurable partition subordinate to a cover by discs `D^r(λ)`, and `m_λ` are the peak functions
of Theorem 18 (`ε = 1`).  The kernel satisfies
`|H(z, ζ)| ≤ A e^{φ(z) - φ(ζ)} (1 + |z - ζ|/ρ(ζ))^{-M}` (`exists_dbar_kernel`), so that
`|u| e^{-φ} ≤ ∫ k(z, ζ) |f(ζ)| e^{-φ(ζ)} ρ(ζ) dm(ζ)` with
`k(z, ζ) = (1 + |z - ζ|/ρ(ζ))^{-M} / (|z - ζ| ρ(ζ))` (`rhoKernel`), whose row and column integrals
are bounded (`lintegral_rhoKernel_le`).  The Schur test (`OC.schur_test_le_max`) gives the
`L^p` bound for all `p ∈ [1, ∞]` at once; this replaces the paper's Marcinkiewicz interpolation.

**The `σ`-version** (`theoremC_sigma_uniform`, used by Proposition 28): the same operator with
both norms taken in `L^p(σ)`, `σ = ρ⁻² dm`.  Since `dm(ζ) = ρ(ζ)² dσ(ζ)`, the Schur test is run on
`(ℂ, σ)` with the kernel `k(z, ζ) ρ(ζ)²` (`lintegral_rhoKernel_sigma_le`,
`dbar_kernel_operator_sigma`); the column bound needs `ρ(z)⁻² ≲ ρ(ζ)⁻² (1 + |z - ζ|/ρ(ζ))^{2η}`
(`massRadius_comparison`), hence a larger `M`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## The cover and the kernel `H` (§4.1–4.2) -/

/-- A countable cover of `ℂ` by discs `D^r(c_n)` (Lindelöf), for a doubling measure and `r > 0`. -/
theorem exists_rhoBall_cover {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {r : ℝ}
    (hr : 0 < r) : ∃ c : ℕ → ℂ, (⋃ n, rhoBall μ (c n) r) = univ := by
  obtain ⟨T, -, hTc, hT⟩ := TopologicalSpace.isOpen_biUnion_countable (univ : Set ℂ)
    (fun z ↦ rhoBall μ z r) (fun z _ ↦ isOpen_ball)
  have hU : (⋃ z ∈ T, rhoBall μ z r) = univ := by
    rw [hT, eq_univ_iff_forall]
    intro z
    exact mem_biUnion (mem_univ z) (mem_ball_self (mul_pos hr (hμ.massRadius_pos z)))
  have hTne : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, biUnion_empty] at hU
    exact empty_ne_univ hU
  obtain ⟨c, rfl⟩ := hTc.exists_eq_range hTne
  refine ⟨c, ?_⟩
  rw [← hU, biUnion_range]

/-- **The kernel of the solution operator** (proof of Theorem C, p. 884): for every `M ∈ ℕ` there is
`A = A(Cd, M)` and, for every doubling weight with constant `Cd`, a measurable
`H : ℂ → ℂ → ℂ`, holomorphic in the first variable, with `H(ζ, ζ) = 1` and
`|H(z, ζ)| ≤ A e^{φ(z) - φ(ζ)} (1 + |z - ζ|/ρ(ζ))^{-M}`. -/
theorem exists_dbar_kernel (Cd : ℝ≥0) (M : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∃ H : ℂ → ℂ → ℂ, Measurable (Function.uncurry H) ∧
        (∀ ζ, Differentiable ℂ (fun z ↦ H z ζ)) ∧ (∀ ζ, H ζ ζ = 1) ∧
        ∀ z ζ, ‖H z ζ‖ ≤
          A * Real.exp (φ z - φ ζ) / (1 + dist z ζ / massRadius μ ζ) ^ M := by
  classical
  obtain ⟨CP, cP, rP, hCP, hcP, hrP, hP⟩ := theorem18_strong Cd 1 one_pos M
  set r₂ := min rP 1 / 2 with hr₂
  have hr₂pos : 0 < r₂ := by positivity
  have hr₂rP : r₂ ≤ rP := by
    have := min_le_left rP 1
    linarith
  have hr₂half : r₂ ≤ 1 / 2 := by
    have := min_le_right rP 1
    linarith
  refine ⟨2 ^ M * CP / cP, by positivity, fun φ μ hφ hd ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨c, hc⟩ := exists_rhoBall_cover hμ hr₂pos
  have hcov : ∀ ζ, ∃ n, ζ ∈ rhoBall μ (c n) r₂ := fun ζ ↦ by
    have : ζ ∈ ⋃ n, rhoBall μ (c n) r₂ := hc ▸ mem_univ ζ
    exact mem_iUnion.1 this
  choose P hPd _ hPub hPlb using hP φ μ hφ hd
  have hmem : ∀ ζ, ζ ∈ rhoBall μ (c (Nat.find (hcov ζ))) r₂ := fun ζ ↦ Nat.find_spec (hcov ζ)
  have hlow : ∀ ζ, cP * Real.exp (φ ζ - φ (c (Nat.find (hcov ζ)))) ≤
      ‖P (c (Nat.find (hcov ζ))) ζ‖ := by
    intro ζ
    have hsub : rhoBall μ (c (Nat.find (hcov ζ))) r₂ ⊆ rhoBall μ (c (Nat.find (hcov ζ))) rP :=
      ball_subset_ball (mul_le_mul_of_nonneg_right hr₂rP (hμ.massRadius_pos _).le)
    simpa only [one_mul] using hPlb (c (Nat.find (hcov ζ))) ζ (hsub (hmem ζ))
  have hne : ∀ ζ, P (c (Nat.find (hcov ζ))) ζ ≠ 0 := fun ζ h ↦ by
    have := hlow ζ
    rw [h, norm_zero] at this
    exact absurd this (not_le.2 (by positivity))
  refine ⟨fun z ζ ↦ P (c (Nat.find (hcov ζ))) z / P (c (Nat.find (hcov ζ))) ζ, ?_, ?_, ?_, ?_⟩
  · have hPc : ∀ n, Continuous (P (c n)) := fun n ↦ (hPd (c n)).continuous
    exact Measurable.find (f := fun n (q : ℂ × ℂ) ↦ P (c n) q.1 / P (c n) q.2)
      (p := fun n (q : ℂ × ℂ) ↦ q.2 ∈ rhoBall μ (c n) r₂)
      (fun n ↦ ((hPc n).measurable.comp measurable_fst).div
        ((hPc n).measurable.comp measurable_snd))
      (fun n ↦ measurable_snd isOpen_ball.measurableSet) (fun q ↦ hcov q.2)
  · intro ζ
    exact (hPd _).div_const _
  · intro ζ
    exact div_self (hne ζ)
  · intro z ζ
    set l := c (Nat.find (hcov ζ))
    have hl : dist ζ l < r₂ * massRadius μ l := hmem ζ
    have hρl := hμ.massRadius_pos l
    have hρζ := hμ.massRadius_pos ζ
    have hdist : dist ζ l ≤ massRadius μ l / 2 := by
      have : r₂ * massRadius μ l ≤ 1 / 2 * massRadius μ l := by gcongr
      linarith
    have hρζl : massRadius μ l / 2 ≤ massRadius μ ζ := by
      have := massRadius_le_add_dist μ l ζ
      rw [dist_comm] at this
      linarith
    have hq : 1 + dist z ζ / massRadius μ ζ ≤ 2 * (1 + dist z l / massRadius μ l) := by
      have h1 : dist z ζ ≤ dist z l + massRadius μ l / 2 := by
        have := dist_triangle z l ζ
        rw [dist_comm l ζ] at this
        linarith
      have h2 : dist z ζ / massRadius μ ζ ≤
          (dist z l + massRadius μ l / 2) / (massRadius μ l / 2) :=
        div_le_div₀ (by positivity) h1 (by positivity) hρζl
      have h3 : (dist z l + massRadius μ l / 2) / (massRadius μ l / 2) =
          2 * (dist z l / massRadius μ l) + 1 := by
        field_simp
      linarith
    have hup := hPub l z
    rw [one_mul] at hup
    have hXl : 0 < (1 + dist z l / massRadius μ l) ^ M := by positivity
    have hXζ : 0 < (1 + dist z ζ / massRadius μ ζ) ^ M := by positivity
    have hpow : (1 + dist z ζ / massRadius μ ζ) ^ M ≤
        2 ^ M * (1 + dist z l / massRadius μ l) ^ M := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hq M
    calc ‖P l z / P l ζ‖ = ‖P l z‖ / ‖P l ζ‖ := norm_div _ _
      _ ≤ (CP * Real.exp (φ z - φ l) / (1 + dist z l / massRadius μ l) ^ M) /
          (cP * Real.exp (φ ζ - φ l)) :=
          div_le_div₀ (by positivity) hup (by positivity) (hlow ζ)
      _ = CP / cP * Real.exp (φ z - φ ζ) / (1 + dist z l / massRadius μ l) ^ M := by
          rw [Real.exp_sub, Real.exp_sub, Real.exp_sub]
          field_simp
      _ ≤ 2 ^ M * CP / cP * Real.exp (φ z - φ ζ) / (1 + dist z ζ / massRadius μ ζ) ^ M := by
          rw [div_le_div_iff₀ hXl hXζ]
          calc CP / cP * Real.exp (φ z - φ ζ) * (1 + dist z ζ / massRadius μ ζ) ^ M
              ≤ CP / cP * Real.exp (φ z - φ ζ) *
                  (2 ^ M * (1 + dist z l / massRadius μ l) ^ M) := by gcongr
            _ = _ := by ring

/-! ## The Schur kernel `k(z, ζ)` and its row and column bounds on `(ℂ, dm)` (§4.3–4.4) -/

/-- The positive kernel `k(z, ζ) = (1 + |z - ζ|/ρ(ζ))^{-M} / (|z - ζ| ρ(ζ))` of the Schur test in
the proof of Theorem C (`0` on the diagonal). -/
def rhoKernel (μ : Measure ℂ) (M : ℕ) (z ζ : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (((1 + dist z ζ / massRadius μ ζ) ^ M * (dist z ζ * massRadius μ ζ))⁻¹)

theorem measurable_rhoKernel (μ : Measure ℂ) (M : ℕ) :
    Measurable (Function.uncurry (rhoKernel μ M)) := by
  have hρ : Measurable (massRadius μ) := (continuous_massRadius_any μ).measurable
  unfold rhoKernel Function.uncurry
  fun_prop

/-- The one-dimensional integral `∫_0^∞ (1 + t/s)^{-a} / s dt = 1/(a - 1)` (`a > 1`). -/
private theorem lintegral_Ioi_one_add_div_rpow {s a : ℝ} (hs : 0 < s) (ha : 1 < a) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((1 + t / s) ^ (-a) / s) =
      ENNReal.ofReal (1 / (a - 1)) := by
  have ha1 : 0 < a - 1 := by linarith
  set g : ℝ → ℝ := fun t ↦ -((1 + t / s) ^ (1 - a) / (a - 1)) with hg
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g ((1 + t / s) ^ (-a) / s) t := by
    intro t ht
    have hpos : 0 < 1 + t / s := by
      have : 0 ≤ t / s := div_nonneg ht hs.le
      linarith
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t / s) (1 / s) t := by
      simpa using ((hasDerivAt_id t).div_const s).const_add 1
    have h2 := (h1.rpow_const (p := 1 - a) (Or.inl hpos.ne')).div_const (a - 1) |>.neg
    convert h2 using 1
    rw [show 1 - a - 1 = -a by ring]
    field_simp
    ring
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (1 + t / s) ^ (-a) / s := by
    intro t ht
    have hpos : 0 < 1 + t / s := by
      have : 0 ≤ t / s := div_nonneg (le_of_lt ht) hs.le
      linarith
    exact div_nonneg (Real.rpow_nonneg hpos.le _) hs.le
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 + t / s) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_div_const hs)
    have h2 := (tendsto_rpow_neg_atTop ha1).comp h1
    have h3 := (h2.div_const (a - 1)).neg
    simp only [zero_div, neg_zero] at h3
    refine h3.congr fun t ↦ ?_
    simp only [hg, Function.comp_apply, neg_sub]
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hnn)), hval]
  congr 1
  simp [hg]

/-- **The radial integral** `∫ (1 + |z - ζ|/s)^{-a} / (|z - ζ| s) dm(z) = 2π/(a - 1)` for
`s > 0`, `a > 1`. -/
private theorem lintegral_radial_eq (ζ : ℂ) {s a : ℝ} (hs : 0 < s) (ha : 1 < a) :
    ∫⁻ z, ENNReal.ofReal ((1 + ‖z - ζ‖ / s) ^ (-a) / (‖z - ζ‖ * s)) =
      ENNReal.ofReal (2 * Real.pi / (a - 1)) := by
  rw [OC.lintegral_comp_norm_sub ζ (F := fun t ↦ ENNReal.ofReal ((1 + t / s) ^ (-a) / (t * s)))
    (by fun_prop)]
  rw [setLIntegral_congr_fun measurableSet_Ioi
    (g := fun t ↦ ENNReal.ofReal ((1 + t / s) ^ (-a) / s)) (fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ by
      have ht : 0 < t := ht
      rw [← ENNReal.ofReal_mul ht.le]; congr 1; field_simp),
    lintegral_Ioi_one_add_div_rpow hs ha, ← ENNReal.ofReal_mul Real.two_pi_pos.le]
  congr 1
  ring

/-- Integration against `σ = ρ⁻² dm`, for any (not necessarily measurable) integrand. -/
private theorem lintegral_sigmaMeasure (μ : Measure ℂ) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, g z ∂(sigmaMeasure μ) = ∫⁻ z, ENNReal.ofReal ((massRadius μ z ^ 2)⁻¹) * g z := by
  rw [sigmaMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (measurable_sigmaDensity μ) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rfl

/-- `k(z, z) = 0` (in Lean `0⁻¹ = 0`). -/
private theorem rhoKernel_self (μ : Measure ℂ) (M : ℕ) (z : ℂ) : rhoKernel μ M z z = 0 := by
  simp [rhoKernel]

/-- `k(z, ζ)` as an `rpow`: `(1 + |z - ζ|/ρ(ζ))^{-M} / (|z - ζ| ρ(ζ))`. -/
private theorem rhoKernel_eq (μ : Measure ℂ) (M : ℕ) (z : ℂ) {ζ : ℂ} (hs : 0 < massRadius μ ζ) :
    rhoKernel μ M z ζ = ENNReal.ofReal ((1 + ‖z - ζ‖ / massRadius μ ζ) ^ (-(M : ℝ)) /
      (‖z - ζ‖ * massRadius μ ζ)) := by
  rw [rhoKernel, dist_eq_norm, Real.rpow_neg (by positivity), Real.rpow_natCast]
  simp only [div_eq_mul_inv, mul_inv]

/-- Pointwise bound behind the row integral of `rhoKernel`: near `z` the kernel is
`≤ 2/(ρ(z)|z - ζ|)`, far from `z` it is `≤ 3 (1 + |z - ζ|/ρ(ζ))^{-M} ρ(ζ)^{-2}`. -/
private theorem rhoKernel_le_row {μ : Measure ℂ} (hρ : ∀ z, 0 < massRadius μ z) (M : ℕ)
    (z ζ : ℂ) :
    rhoKernel μ M z ζ ≤
      (closedBall z (massRadius μ z / 2)).indicator
          (fun ζ ↦ ENNReal.ofReal (2 / massRadius μ z) * ENNReal.ofReal ‖ζ - z‖⁻¹) ζ +
        ENNReal.ofReal 3 * (ENNReal.ofReal ((massRadius μ ζ ^ 2)⁻¹) *
          ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-(M : ℝ)))) := by
  rcases eq_or_ne ζ z with rfl | hne
  · rw [rhoKernel_self]; exact zero_le
  have hr := hρ z
  have hs := hρ ζ
  set r := massRadius μ z
  set s := massRadius μ ζ
  set t := dist z ζ with ht
  have htpos : 0 < t := dist_pos.2 hne.symm
  have hq : 0 ≤ t / s := div_nonneg htpos.le hs.le
  have h1q : 1 ≤ (1 + t / s) ^ M := one_le_pow₀ (by linarith)
  have hnorm : ‖ζ - z‖ = t := by rw [ht, dist_comm, dist_eq_norm]
  by_cases hζ : ζ ∈ closedBall z (r / 2)
  · refine le_add_right ?_
    rw [indicator_of_mem hζ, ← ENNReal.ofReal_mul (by positivity), hnorm, rhoKernel]
    apply ENNReal.ofReal_le_ofReal
    have htr : t ≤ r / 2 := by rw [ht, dist_comm]; exact hζ
    have hsr : r / 2 ≤ s := by
      have := massRadius_le_add_dist μ z ζ
      linarith
    calc ((1 + t / s) ^ M * (t * s))⁻¹ ≤ (t * (r / 2))⁻¹ := by
          apply inv_anti₀ (by positivity)
          calc t * (r / 2) ≤ t * s := by gcongr
            _ ≤ (1 + t / s) ^ M * (t * s) := le_mul_of_one_le_left (by positivity) h1q
      _ = 2 / r * t⁻¹ := by field_simp
  · refine le_add_left ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num), rhoKernel]
    apply ENNReal.ofReal_le_ofReal
    have htr : r / 2 < t := by
      rw [mem_closedBall, not_le, dist_comm] at hζ; exact hζ
    have hst : s ≤ 3 * t := by
      have := massRadius_le_add_dist μ ζ z
      rw [dist_comm] at this
      linarith
    have hqd : qdist μ ζ z = t / s := by rw [qdist, dist_comm]
    rw [hqd, Real.rpow_neg (by positivity), Real.rpow_natCast]
    set X := (1 + t / s) ^ M
    have hXpos : 0 < X := by positivity
    rw [show 3 * ((s ^ 2)⁻¹ * X⁻¹) = 3 / (s ^ 2 * X) by field_simp, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hst (le_of_lt (mul_pos hs hXpos))]

/-- **Row integral of `rhoKernel`**: `∫ k(z, ζ) dm(ζ) ≤ 4π + 3 ∫ (1 + |ζ - z|/ρ(ζ))^{-M} dσ(ζ)`. -/
private theorem lintegral_rhoKernel_row {μ : Measure ℂ} (hρ : ∀ z, 0 < massRadius μ z) (M : ℕ)
    (z : ℂ) :
    ∫⁻ ζ, rhoKernel μ M z ζ ≤ ENNReal.ofReal (4 * Real.pi) +
      ENNReal.ofReal 3 *
        ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-(M : ℝ))) ∂(sigmaMeasure μ) := by
  have hr := hρ z
  set r := massRadius μ z
  have hm : Measurable ((closedBall z (r / 2)).indicator
      (fun ζ : ℂ ↦ ENNReal.ofReal (2 / r) * ENNReal.ofReal ‖ζ - z‖⁻¹)) :=
    Measurable.indicator (by fun_prop) measurableSet_closedBall
  calc ∫⁻ ζ, rhoKernel μ M z ζ
      ≤ ∫⁻ ζ, ((closedBall z (r / 2)).indicator
          (fun ζ ↦ ENNReal.ofReal (2 / r) * ENNReal.ofReal ‖ζ - z‖⁻¹) ζ +
        ENNReal.ofReal 3 * (ENNReal.ofReal ((massRadius μ ζ ^ 2)⁻¹) *
          ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-(M : ℝ))))) :=
        lintegral_mono fun ζ ↦ rhoKernel_le_row hρ M z ζ
    _ = ENNReal.ofReal (2 / r) * (∫⁻ ζ in closedBall z (r / 2), ENNReal.ofReal ‖ζ - z‖⁻¹) +
        ENNReal.ofReal 3 *
          ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-(M : ℝ))) ∂(sigmaMeasure μ) := by
        rw [lintegral_add_left hm, lintegral_indicator measurableSet_closedBall,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sigmaMeasure]
    _ ≤ ENNReal.ofReal (2 / r) * ENNReal.ofReal (4 * Real.pi * (r / 2)) +
        ENNReal.ofReal 3 *
          ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-(M : ℝ))) ∂(sigmaMeasure μ) := by
        gcongr
        exact OC.lintegral_inv_norm_sub_le (mem_closedBall_self (by positivity))
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp

/-- **Column integral of `rhoKernel`**: `∫ k(z, ζ) dm(z) = 2π/(M - 1)`. -/
private theorem lintegral_rhoKernel_col {μ : Measure ℂ} (hρ : ∀ z, 0 < massRadius μ z) {M : ℕ}
    (hM : 2 ≤ M) (ζ : ℂ) :
    ∫⁻ z, rhoKernel μ M z ζ = ENNReal.ofReal (2 * Real.pi / (M - 1)) := by
  simp_rw [rhoKernel_eq μ M _ (hρ ζ)]
  exact lintegral_radial_eq ζ (hρ ζ) (by exact_mod_cast hM)

/-- **Schur bounds for `rhoKernel`**: for `M` large (depending only on `Cd`) the row and column
integrals of `k` are bounded by a constant `B = B(Cd, M)`. -/
theorem lintegral_rhoKernel_le (Cd : ℝ≥0) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ B : ℝ, 0 < B ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      (∀ z, ∫⁻ ζ, rhoKernel μ M z ζ ≤ ENNReal.ofReal B) ∧
        ∀ ζ, ∫⁻ z, rhoKernel μ M z ζ ≤ ENNReal.ofReal B := by
  obtain ⟨m₀, -, h5⟩ := lemma5b_sigma Cd
  refine ⟨max 2 ⌈m₀⌉₊, fun M hM ↦ ?_⟩
  have hM2 : 2 ≤ M := le_of_max_le_left hM
  have hMm : m₀ ≤ (M : ℝ) :=
    (Nat.le_ceil m₀).trans (by exact_mod_cast le_of_max_le_right hM)
  obtain ⟨Cσ, hCσ, hσ⟩ := h5 M hMm
  have hpi := Real.pi_pos
  refine ⟨4 * Real.pi + 3 * Cσ + 2 * Real.pi, by positivity,
    fun μ hμ ↦ ⟨fun z ↦ ?_, fun ζ ↦ ?_⟩⟩
  · calc _ ≤ _ := lintegral_rhoKernel_row hμ.massRadius_pos M z
      _ ≤ ENNReal.ofReal (4 * Real.pi) + ENNReal.ofReal 3 * ENNReal.ofReal Cσ := by
          gcongr; exact (hσ μ hμ z).2
      _ = ENNReal.ofReal (4 * Real.pi + 3 * Cσ) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  · rw [lintegral_rhoKernel_col hμ.massRadius_pos hM2 ζ]
    apply ENNReal.ofReal_le_ofReal
    have h1 : (1 : ℝ) ≤ M - 1 := by
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
      linarith
    calc 2 * Real.pi / (M - 1) ≤ 2 * Real.pi := div_le_self (by positivity) h1
      _ ≤ _ := by linarith

/-! ## Row and column bounds on `(ℂ, σ)` (§4.7) -/

/-- Pointwise bound behind the column integral of `k(z, ζ) ρ(ζ)²` on `(ℂ, σ)`. -/
private theorem rhoKernel_sigma_le_col {μ : Measure ℂ} (hρ : ∀ z, 0 < massRadius μ z) {M : ℕ}
    {Ac η : ℝ}
    (hcomp : ∀ z ζ, massRadius μ z ≤ Ac * massRadius μ ζ * (1 + qdist μ z ζ) ^ η)
    (z ζ : ℂ) :
    ENNReal.ofReal ((massRadius μ z ^ 2)⁻¹) *
        (rhoKernel μ M z ζ * ENNReal.ofReal (massRadius μ ζ ^ 2)) ≤
      ENNReal.ofReal (Ac ^ 2 * ((1 + ‖z - ζ‖ / massRadius μ ζ) ^ (-((M : ℝ) - 2 * η)) /
        (‖z - ζ‖ * massRadius μ ζ))) := by
  rcases eq_or_ne z ζ with rfl | hne
  · rw [rhoKernel_self, zero_mul, mul_zero]; exact zero_le
  have hr := hρ z
  have hs := hρ ζ
  rw [rhoKernel_eq μ M z hs, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  set r := massRadius μ z
  set s := massRadius μ ζ
  set t := ‖z - ζ‖
  have htpos : 0 < t := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set X := 1 + t / s
  have hX1 : 1 ≤ X := by have : 0 ≤ t / s := by positivity
                         linarith
  have hX0 : 0 < X := by linarith
  have hc := hcomp ζ z
  have hqd : qdist μ ζ z = t / s := by rw [qdist, dist_comm, dist_eq_norm]
  rw [hqd] at hc
  have key : s ^ 2 / r ^ 2 ≤ Ac ^ 2 * X ^ (2 * η) := by
    rw [div_le_iff₀ (by positivity), mul_comm 2 η, Real.rpow_mul hX0.le, Real.rpow_two]
    calc s ^ 2 ≤ (Ac * r * X ^ η) ^ 2 := by gcongr
      _ = _ := by ring
  calc (r ^ 2)⁻¹ * (X ^ (-(M : ℝ)) / (t * s) * s ^ 2)
      = (s ^ 2 / r ^ 2) * (X ^ (-(M : ℝ)) / (t * s)) := by ring
    _ ≤ (Ac ^ 2 * X ^ (2 * η)) * (X ^ (-(M : ℝ)) / (t * s)) := by gcongr
    _ = Ac ^ 2 * (X ^ (-((M : ℝ) - 2 * η)) / (t * s)) := by
        rw [show -((M : ℝ) - 2 * η) = 2 * η + -(M : ℝ) by ring, Real.rpow_add hX0]
        ring

/-- **Schur bounds on `(ℂ, σ)`** for the kernel `K(z, ζ) = k(z, ζ) ρ(ζ)²` (`k = rhoKernel`), which
satisfies `∫ k(z, ζ) F(ζ) dm(ζ) = ∫ K(z, ζ) F(ζ) dσ(ζ)`: for `M` large (depending only on `Cd`;
`M > 2η + 1` with `η` from `massRadius_comparison`) the row and column integrals of `K` with
respect to `σ` are bounded by a constant `B = B(Cd, M)`. -/
theorem lintegral_rhoKernel_sigma_le (Cd : ℝ≥0) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ B : ℝ, 0 < B ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      (∀ z, ∫⁻ ζ, rhoKernel μ M z ζ * ENNReal.ofReal (massRadius μ ζ ^ 2) ∂(sigmaMeasure μ) ≤
          ENNReal.ofReal B) ∧
        ∀ ζ, ∫⁻ z, rhoKernel μ M z ζ * ENNReal.ofReal (massRadius μ ζ ^ 2) ∂(sigmaMeasure μ) ≤
          ENNReal.ofReal B := by
  obtain ⟨M₀, hM₀⟩ := lintegral_rhoKernel_le Cd
  obtain ⟨Ac, δ, η, -, -, -, -, hcomp⟩ := massRadius_comparison Cd
  refine ⟨max M₀ (⌊2 * η⌋₊ + 2), fun M hM ↦ ?_⟩
  obtain ⟨B₁, hB₁, hrow⟩ := hM₀ M (le_of_max_le_left hM)
  have ha : 1 < (M : ℝ) - 2 * η := by
    have h1 : ((⌊2 * η⌋₊ + 2 : ℕ) : ℝ) ≤ M := by exact_mod_cast le_of_max_le_right hM
    have h2 := Nat.lt_floor_add_one (2 * η)
    push_cast at h1
    linarith
  refine ⟨max B₁ (2 * Real.pi * Ac ^ 2 / ((M : ℝ) - 2 * η - 1)), lt_max_of_lt_left hB₁,
    fun μ hμ ↦ ⟨fun z ↦ ?_, fun ζ ↦ ?_⟩⟩
  · rw [lintegral_sigmaMeasure]
    calc _ = ∫⁻ ζ, rhoKernel μ M z ζ := lintegral_congr fun ζ ↦ by
            rw [mul_comm (rhoKernel μ M z ζ), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              inv_mul_cancel₀ (pow_pos (hμ.massRadius_pos ζ) 2).ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal B₁ := (hrow μ hμ).1 z
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · rw [lintegral_sigmaMeasure]
    have hs := hμ.massRadius_pos ζ
    calc _ ≤ ∫⁻ z, ENNReal.ofReal (Ac ^ 2 * ((1 + ‖z - ζ‖ / massRadius μ ζ) ^
            (-((M : ℝ) - 2 * η)) / (‖z - ζ‖ * massRadius μ ζ))) :=
          lintegral_mono fun z ↦ rhoKernel_sigma_le_col hμ.massRadius_pos
            (fun z ζ ↦ (hcomp μ hμ z ζ).2) z ζ
      _ = ENNReal.ofReal (Ac ^ 2) * ∫⁻ z, ENNReal.ofReal ((1 + ‖z - ζ‖ / massRadius μ ζ) ^
            (-((M : ℝ) - 2 * η)) / (‖z - ζ‖ * massRadius μ ζ)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun z ↦ ?_
          rw [ENNReal.ofReal_mul (sq_nonneg _)]
      _ = ENNReal.ofReal (2 * Real.pi * Ac ^ 2 / ((M : ℝ) - 2 * η - 1)) := by
          rw [lintegral_radial_eq ζ hs ha, ← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1
          ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-! ## Local integrability (§4.5 Step 4, §4.8 (σ4)) -/

/-- Hölder on a set of finite measure: `L^p(ν) ⊂ L¹(ν|K)` when `ν K < ∞`.  (Copied from the
proof of `OC.lintegral_lt_top_of_eLpNorm_volume`, `OrtegaCerdaMultipliers/ModelKernels.lean`, with
`volume` replaced by a general measure `ν`.) -/
private theorem lintegral_lt_top_of_eLpNorm {ν : Measure ℂ} {g : ℂ → ℝ≥0∞}
    (hg : AEStronglyMeasurable g ν) {K : Set ℂ} (hK : ν K < ∞)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hfin : eLpNorm g p ν < ∞) :
    ∫⁻ z in K, g z ∂ν < ∞ := by
  have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    rw [ENNReal.toReal_one, div_one, sub_nonneg]
    rcases eq_or_ne p ∞ with rfl | hpt
    · simp
    · exact div_le_one_of_le₀ (by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpt hp)
        ENNReal.toReal_nonneg
  calc ∫⁻ z in K, g z ∂ν = eLpNorm g 1 (ν.restrict K) := by
        rw [eLpNorm_one_eq_lintegral_eNorm hg.restrict]; simp
    _ ≤ eLpNorm g p (ν.restrict K) *
          (ν.restrict K) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hg.restrict
    _ ≤ eLpNorm g p ν *
          (ν.restrict K) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) := by
        gcongr
        exact Measure.restrict_le_self
    _ < ∞ := by
        refine ENNReal.mul_lt_top hfin (ENNReal.rpow_lt_top_of_nonneg hexp ?_)
        rw [Measure.restrict_apply_univ]
        exact hK.ne

/-- `L^p(σ) ⊂ L¹_loc(dm)`: for `g` with `‖g‖_{L^p(σ)} < ∞` (`p ≥ 1`), `∫_K g dm < ∞` on compacts. -/
private theorem setLIntegral_lt_top_of_eLpNorm_sigma {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {g : ℂ → ℝ≥0∞} (hg : AEStronglyMeasurable g volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hfin : eLpNorm g p (sigmaMeasure μ) < ∞) {K : Set ℂ}
    (hK : IsCompact K) : ∫⁻ z in K, g z < ∞ := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hμ.continuous_massRadius.continuousOn
  have hσK : sigmaMeasure μ K < ∞ := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_ball 0
    exact (measure_mono hr).trans_lt (hμ.sigmaMeasure_ball_lt_top 0 r)
  have hgσ : AEStronglyMeasurable g (sigmaMeasure μ) :=
    hg.mono_ac (withDensity_absolutelyContinuous _ _)
  calc ∫⁻ z in K, g z ≤ ∫⁻ z in K, ENNReal.ofReal (R ^ 2) *
        (ENNReal.ofReal ((massRadius μ z ^ 2)⁻¹) * g z) := by
        refine setLIntegral_mono' hK.measurableSet fun z hz ↦ ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
        refine le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 ?_)
        have hρz := hμ.massRadius_pos z
        have : massRadius μ z ≤ R := (le_abs_self _).trans (hR z hz)
        rw [le_mul_inv_iff₀ (by positivity), one_mul]
        gcongr
    _ = ENNReal.ofReal (R ^ 2) * ∫⁻ z in K, g z ∂(sigmaMeasure μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, sigmaMeasure,
          setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ (measurable_sigmaDensity μ)
            _ hK.measurableSet (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        rfl
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_lt_top_of_eLpNorm hgσ hσK hp hfin)

/-! ## The kernel operator (§4.5, §4.8) -/

/-- Pointwise domination of the integrand of the solution operator:
`|H(z,ζ)/(π(z - ζ))| |f(ζ)| ≤ (A/π) e^{φ(z)} k(z, ζ) |f(ζ)| e^{-φ(ζ)} ρ(ζ)`. -/
private theorem kernel_enorm_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hρ : ∀ z, 0 < massRadius μ z)
    {M : ℕ} {A : ℝ} {H : ℂ → ℂ → ℂ}
    (hHb : ∀ z ζ, ‖H z ζ‖ ≤ A * Real.exp (φ z - φ ζ) / (1 + dist z ζ / massRadius μ ζ) ^ M)
    (hA : 0 ≤ A) (f : ℂ → ℂ) (z ζ : ℂ) :
    ‖H z ζ / ((Real.pi : ℂ) * (z - ζ))‖ₑ * ‖f ζ‖ₑ ≤
      ENNReal.ofReal (A / Real.pi * Real.exp (φ z)) *
        (rhoKernel μ M z ζ * ‖f ζ * ((Real.exp (-φ ζ) * massRadius μ ζ : ℝ) : ℂ)‖ₑ) := by
  rcases eq_or_ne z ζ with rfl | hne
  · simp
  have hs := hρ ζ
  have hpi := Real.pi_pos
  have ht : 0 < ‖z - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [rhoKernel_eq μ M z hs, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hb := hHb z ζ
  rw [dist_eq_norm] at hb
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  set X := (1 + ‖z - ζ‖ / massRadius μ ζ) ^ M
  have hX : 0 < X := by positivity
  calc ‖H z ζ‖ / (Real.pi * ‖z - ζ‖) * ‖f ζ‖
      ≤ (A * Real.exp (φ z - φ ζ) / X) / (Real.pi * ‖z - ζ‖) * ‖f ζ‖ := by gcongr
    _ = _ := by
        rw [Real.exp_sub, Real.exp_neg]
        field_simp

/-- Local integrability of `f` from the finiteness of `∫⁻_K ‖f e^{-φ} ρ‖ₑ` on compact sets. -/
private theorem kernel_operator_core_locInt {φ : ℂ → ℝ} {μ : Measure ℂ} (hφc : Continuous φ)
    (hρ : ∀ z, 0 < massRadius μ z) {f : ℂ → ℂ} (hf : AEStronglyMeasurable f volume)
    (hFl : ∀ K : Set ℂ, IsCompact K →
      ∫⁻ z in K, ‖f z * (Real.exp (-φ z) * massRadius μ z : ℝ)‖ₑ < ∞) :
    LocallyIntegrableOn f univ := by
  have hρc : Continuous (massRadius μ) := continuous_massRadius_any μ
  have hFnorm : ∀ ζ, ‖f ζ * (Real.exp (-φ ζ) * massRadius μ ζ : ℝ)‖ =
      ‖f ζ‖ * (Real.exp (-φ ζ) * massRadius μ ζ) := by
    intro ζ
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (hρ ζ)).le]
  rw [locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
  intro K _ hK
  refine ⟨hf.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hgc : Continuous fun z ↦ Real.exp (φ z) / massRadius μ z :=
    (Real.continuous_exp.comp hφc).div hρc fun z ↦ (hρ z).ne'
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hgc.continuousOn
  calc ∫⁻ z in K, ‖f z‖ₑ
      ≤ ∫⁻ z in K, ENNReal.ofReal C * ‖f z * (Real.exp (-φ z) * massRadius μ z : ℝ)‖ₑ := by
        refine setLIntegral_mono' hK.measurableSet fun z hzK ↦ ?_
        have hCz := hC z hzK
        have hρz := hρ z
        rw [Real.norm_of_nonneg (by positivity)] at hCz
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul ((by positivity : (0 : ℝ) ≤
          Real.exp (φ z) / massRadius μ z).trans hCz), hFnorm z]
        apply ENNReal.ofReal_le_ofReal
        calc ‖f z‖ = Real.exp (φ z) / massRadius μ z *
              (‖f z‖ * (Real.exp (-φ z) * massRadius μ z)) := by
              rw [Real.exp_neg]; field_simp
          _ ≤ C * (‖f z‖ * (Real.exp (-φ z) * massRadius μ z)) := by gcongr
    _ = ENNReal.ofReal C * ∫⁻ z in K, ‖f z * (Real.exp (-φ z) * massRadius μ z : ℝ)‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hFl K hK)

/-- Integrability of the kernel integral over compact sets, from that of `TF`. -/
private theorem kernel_operator_core_loc {φ : ℂ → ℝ} (hφc : Continuous φ) {A : ℝ}
    (hAπ : 0 ≤ A / Real.pi) {H : ℂ → ℂ → ℂ} {f : ℂ → ℂ} {TF : ℂ → ℝ≥0∞}
    (hKP : ∀ z, ∫⁻ ζ, ‖H z ζ / ((Real.pi : ℂ) * (z - ζ))‖ₑ * ‖f ζ‖ₑ ≤
      ENNReal.ofReal (A / Real.pi * Real.exp (φ z)) * TF z)
    (hTF : ∀ K : Set ℂ, IsCompact K → ∫⁻ z in K, TF z < ∞) :
    ∀ K ⊆ (univ : Set ℂ), IsCompact K →
      ∫⁻ z in K, ∫⁻ ζ in univ, ‖H z ζ / ((Real.pi : ℂ) * (z - ζ))‖ₑ * ‖f ζ‖ₑ < ∞ := by
  intro K _ hK
  simp only [Measure.restrict_univ]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφc.continuousOn
  calc ∫⁻ z in K, ∫⁻ ζ, ‖H z ζ / ((Real.pi : ℂ) * (z - ζ))‖ₑ * ‖f ζ‖ₑ
      ≤ ∫⁻ z in K, ENNReal.ofReal (A / Real.pi * Real.exp C) * TF z := by
        refine setLIntegral_mono' hK.measurableSet fun z hzK ↦ (hKP z).trans ?_
        gcongr
        exact (le_abs_self _).trans (hC z hzK)
    _ = ENNReal.ofReal (A / Real.pi * Real.exp C) * ∫⁻ z in K, TF z :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hTF K hK)

/-- **The core of the kernel operator**, for a measure `ν ≪ dm` on which the positive operator
`G ↦ ∫ k(·, ζ) G(ζ) dm(ζ)` is bounded on every `L^p(ν)` (`hT`) and `L^p(ν) ⊂ L¹_loc(dm)` (`hL`). -/
private theorem kernel_operator_core {φ : ℂ → ℝ} {μ : Measure ℂ} (hφc : Continuous φ)
    (hρ : ∀ z, 0 < massRadius μ z) {M : ℕ} {A B : ℝ} {ν : Measure ℂ} (hν : ν ≪ volume)
    (hT : ∀ G : ℂ → ℝ≥0∞, AEMeasurable G volume → ∀ p : ℝ≥0∞, 1 ≤ p →
      eLpNorm (fun z ↦ ∫⁻ ζ, rhoKernel μ M z ζ * G ζ) p ν ≤ ENNReal.ofReal B * eLpNorm G p ν)
    (hL : ∀ g : ℂ → ℝ≥0∞, AEStronglyMeasurable g volume → ∀ p : ℝ≥0∞, 1 ≤ p →
      eLpNorm g p ν < ∞ → ∀ K : Set ℂ, IsCompact K → ∫⁻ z in K, g z < ∞)
    {H : ℂ → ℂ → ℂ} (hHm : Measurable (Function.uncurry H))
    (hHd : ∀ ζ, Differentiable ℂ (fun z ↦ H z ζ)) (hH1 : ∀ ζ, H ζ ζ = 1)
    (hHb : ∀ z ζ, ‖H z ζ‖ ≤ A * Real.exp (φ z - φ ζ) / (1 + dist z ζ / massRadius μ ζ) ^ M)
    {f : ℂ → ℂ} (hf : AEStronglyMeasurable f volume)
    (hadm : ∃ p : ℝ≥0∞, 1 ≤ p ∧
      eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p ν < ∞) :
    IsWeakDbarSol univ (fun z ↦ ∫ ζ, H z ζ / ((Real.pi : ℂ) * (z - ζ)) * f ζ) f ∧
      ∀ p : ℝ≥0∞, 1 ≤ p →
        eLpNorm (fun z ↦ (∫ ζ, H z ζ / ((Real.pi : ℂ) * (z - ζ)) * f ζ) *
            (Real.exp (-φ z) : ℝ)) p ν ≤
          ENNReal.ofReal (A / Real.pi * B) *
            eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p ν := by
  set u : ℂ → ℂ := fun z ↦ ∫ ζ, H z ζ / ((Real.pi : ℂ) * (z - ζ)) * f ζ
  set F : ℂ → ℂ := fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)
  obtain ⟨p₀, hp₀, hFfin⟩ := hadm
  have hA : 1 ≤ A := by
    have := hHb 0 0
    simpa [hH1 0] using this
  have hpi := Real.pi_pos
  have hAπ : 0 ≤ A / Real.pi := div_nonneg (by linarith) hpi.le
  have hρc : Continuous (massRadius μ) := continuous_massRadius_any μ
  have hEc : Continuous fun z : ℂ ↦ ((Real.exp (-φ z) : ℝ) : ℂ) := by fun_prop
  have hWc : Continuous fun z : ℂ ↦ ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ) := by fun_prop
  have hF : AEStronglyMeasurable F volume := hf.mul hWc.aestronglyMeasurable
  have hFe : AEMeasurable (fun z ↦ ‖F z‖ₑ) volume := hF.eNorm
  set TF : ℂ → ℝ≥0∞ := fun z ↦ ∫⁻ ζ, rhoKernel μ M z ζ * ‖F ζ‖ₑ with hTF
  have hTFm : AEStronglyMeasurable TF volume := by
    have : AEMeasurable (fun q : ℂ × ℂ ↦ rhoKernel μ M q.1 q.2 * ‖F q.2‖ₑ)
        (volume.prod volume) :=
      (measurable_rhoKernel μ M).aemeasurable.mul hFe.comp_snd
    exact this.lintegral_prod_right'.aestronglyMeasurable
  have hTFb : ∀ p : ℝ≥0∞, 1 ≤ p → eLpNorm TF p ν ≤ ENNReal.ofReal B * eLpNorm F p ν := by
    intro p hp
    have := hT _ hFe p hp
    rwa [eLpNorm_eNorm _ (hF.mono_ac hν)] at this
  have hKP : ∀ z, ∫⁻ ζ, ‖H z ζ / ((Real.pi : ℂ) * (z - ζ))‖ₑ * ‖f ζ‖ₑ ≤
      ENNReal.ofReal (A / Real.pi * Real.exp (φ z)) * TF z := by
    intro z
    rw [hTF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun ζ ↦ kernel_enorm_le hρ hHb (by linarith) f z ζ
  have hfl : LocallyIntegrableOn f univ :=
    kernel_operator_core_locInt hφc hρ hf fun K hK ↦
      hL _ hFe.aestronglyMeasurable p₀ hp₀ (by rwa [eLpNorm_eNorm _ (hF.mono_ac hν)]) K hK
  have hloc : ∀ K ⊆ (univ : Set ℂ), IsCompact K →
      ∫⁻ z in K, ∫⁻ ζ in univ, ‖H z ζ / ((Real.pi : ℂ) * (z - ζ))‖ₑ * ‖f ζ‖ₑ < ∞ :=
    kernel_operator_core_loc hφc hAπ hKP fun K hK ↦
      hL TF hTFm p₀ hp₀ ((hTFb p₀ hp₀).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFfin)) K hK
  have hfu : AEStronglyMeasurable f (volume.restrict univ) := by
    rw [Measure.restrict_univ]; exact hf
  have hsol := OC.isWeakDbarSol_kernel isOpen_univ hHm (fun ζ _ ↦ (hHd ζ).differentiableOn)
    (fun ζ _ ↦ hH1 ζ) hfu hfl hloc
  simp only [Measure.restrict_univ] at hsol
  refine ⟨hsol, fun p hp ↦ ?_⟩
  have hum : AEStronglyMeasurable u volume := by
    have := OC.weak_aestronglyMeasurable_kernelOp hHm hfu
    simpa only [Measure.restrict_univ] using this
  have hv : AEStronglyMeasurable (fun z ↦ u z * ((Real.exp (-φ z) : ℝ) : ℂ)) ν :=
    (hum.mul hEc.aestronglyMeasurable).mono_ac hν
  have hpt : ∀ᵐ z ∂ν, ‖u z * ((Real.exp (-φ z) : ℝ) : ℂ)‖ₑ ≤
      ‖ENNReal.ofReal (A / Real.pi) * TF z‖ₑ := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    rw [eNorm_eq_self, eNorm_mul, ← ofReal_norm (((Real.exp (-φ z) : ℝ) : ℂ)),
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖u z‖ₑ * ENNReal.ofReal (Real.exp (-φ z))
        ≤ (∫⁻ ζ, ‖H z ζ / ((Real.pi : ℂ) * (z - ζ))‖ₑ * ‖f ζ‖ₑ) *
            ENNReal.ofReal (Real.exp (-φ z)) := by
          gcongr
          refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
          simp_rw [eNorm_mul]
      _ ≤ ENNReal.ofReal (A / Real.pi * Real.exp (φ z)) * TF z *
            ENNReal.ofReal (Real.exp (-φ z)) := by
          gcongr
          exact hKP z
      _ = ENNReal.ofReal (A / Real.pi) * TF z := by
          rw [mul_comm _ (TF z), mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
            ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, mul_comm]
  calc eLpNorm (fun z ↦ u z * ((Real.exp (-φ z) : ℝ) : ℂ)) p ν
      ≤ eLpNorm (fun z ↦ ENNReal.ofReal (A / Real.pi) * TF z) p ν :=
        eLpNorm_mono_eNorm_ae hv hpt
    _ = ENNReal.ofReal (A / Real.pi) * eLpNorm TF p ν :=
        eLpNorm_const_mul_ennreal (hTFm.mono_ac hν)
    _ ≤ ENNReal.ofReal (A / Real.pi) * (ENNReal.ofReal B * eLpNorm F p ν) := by
        gcongr
        exact hTFb p hp
    _ = ENNReal.ofReal (A / Real.pi * B) * eLpNorm F p ν := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hAπ]

/-- **The kernel operator** (the analogue of `OC.plane_kernel_operator` with the weight
`e^{-φ} ρ`): a kernel `H` as in `exists_dbar_kernel`, with `M ≥ M₀(Cd)`, gives a solution of
`∂̄u = f` with `‖u e^{-φ}‖_p ≤ C ‖f e^{-φ} ρ‖_p` for every `p ∈ [1, ∞]`. -/
theorem dbar_kernel_operator (Cd : ℝ≥0) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ A : ℝ, ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ),
      IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ H : ℂ → ℂ → ℂ, Measurable (Function.uncurry H) →
        (∀ ζ, Differentiable ℂ (fun z ↦ H z ζ)) → (∀ ζ, H ζ ζ = 1) →
        (∀ z ζ, ‖H z ζ‖ ≤ A * Real.exp (φ z - φ ζ) / (1 + dist z ζ / massRadius μ ζ) ^ M) →
      ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
        (∃ p : ℝ≥0∞, 1 ≤ p ∧
          eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume < ∞) →
        IsWeakDbarSol univ (fun z ↦ ∫ ζ, H z ζ / ((Real.pi : ℂ) * (z - ζ)) * f ζ) f ∧
          ∀ p : ℝ≥0∞, 1 ≤ p →
            eLpNorm (fun z ↦ (∫ ζ, H z ζ / ((Real.pi : ℂ) * (z - ζ)) * f ζ) *
                (Real.exp (-φ z) : ℝ)) p volume ≤
              C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume := by
  obtain ⟨M₀, hM₀⟩ := lintegral_rhoKernel_le Cd
  refine ⟨M₀, fun M hM A ↦ ?_⟩
  obtain ⟨B, -, hKB⟩ := hM₀ M hM
  refine ⟨(A / Real.pi * B).toNNReal, fun φ μ hφ hd H hHm hHd hH1 hHb f hf hadm ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  exact kernel_operator_core (continuousOn_univ.1 hφ.weight.continuousOn) hμ.massRadius_pos
    (Measure.AbsolutelyContinuous.refl _)
    (fun G hG p hp ↦ OC.schur_test_le_max (measurable_rhoKernel μ M)
      (Eventually.of_forall (hKB μ hμ).1) (Eventually.of_forall (hKB μ hμ).2) hG hp)
    (fun g hg p hp hfin K hK ↦ OC.lintegral_lt_top_of_eLpNorm_volume hg hK hp hfin)
    hHm hHd hH1 hHb hf hadm

/-- **The kernel operator in `L^p(σ)`**: the same operator as in `dbar_kernel_operator`, with the
admissibility hypothesis and both norms taken with respect to `σ = sigmaMeasure μ` (Schur test on
`(ℂ, σ)` with the kernel `k(z, ζ) ρ(ζ)²`, `lintegral_rhoKernel_sigma_le`). -/
theorem dbar_kernel_operator_sigma (Cd : ℝ≥0) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ A : ℝ, ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ),
      IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ H : ℂ → ℂ → ℂ, Measurable (Function.uncurry H) →
        (∀ ζ, Differentiable ℂ (fun z ↦ H z ζ)) → (∀ ζ, H ζ ζ = 1) →
        (∀ z ζ, ‖H z ζ‖ ≤ A * Real.exp (φ z - φ ζ) / (1 + dist z ζ / massRadius μ ζ) ^ M) →
      ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
        (∃ p : ℝ≥0∞, 1 ≤ p ∧
          eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p
            (sigmaMeasure μ) < ∞) →
        IsWeakDbarSol univ (fun z ↦ ∫ ζ, H z ζ / ((Real.pi : ℂ) * (z - ζ)) * f ζ) f ∧
          ∀ p : ℝ≥0∞, 1 ≤ p →
            eLpNorm (fun z ↦ (∫ ζ, H z ζ / ((Real.pi : ℂ) * (z - ζ)) * f ζ) *
                (Real.exp (-φ z) : ℝ)) p (sigmaMeasure μ) ≤
              C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p
                (sigmaMeasure μ) := by
  obtain ⟨M₀, hM₀⟩ := lintegral_rhoKernel_sigma_le Cd
  refine ⟨M₀, fun M hM A ↦ ?_⟩
  obtain ⟨B, -, hKB⟩ := hM₀ M hM
  refine ⟨(A / Real.pi * B).toNNReal, fun φ μ hφ hd H hHm hHd hH1 hHb f hf hadm ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  have : SFinite (sigmaMeasure μ) := by unfold sigmaMeasure; infer_instance
  have hac : sigmaMeasure μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hρm : Measurable (massRadius μ) := (continuous_massRadius_any μ).measurable
  have hKm : Measurable (Function.uncurry fun z ζ ↦
      rhoKernel μ M z ζ * ENNReal.ofReal (massRadius μ ζ ^ 2)) :=
    (measurable_rhoKernel μ M).mul (by fun_prop)
  refine kernel_operator_core (continuousOn_univ.1 hφ.weight.continuousOn) hμ.massRadius_pos hac
    (fun G hG p hp ↦ ?_)
    (fun g hg p hp hfin K hK ↦ setLIntegral_lt_top_of_eLpNorm_sigma hμ hg hp hfin hK)
    hHm hHd hH1 hHb hf hadm
  have heq : (fun z ↦ ∫⁻ ζ, rhoKernel μ M z ζ * G ζ) = fun z ↦
      ∫⁻ ζ, rhoKernel μ M z ζ * ENNReal.ofReal (massRadius μ ζ ^ 2) * G ζ ∂(sigmaMeasure μ) := by
    funext z
    rw [lintegral_sigmaMeasure]
    refine lintegral_congr fun ζ ↦ ?_
    calc rhoKernel μ M z ζ * G ζ
        = (ENNReal.ofReal ((massRadius μ ζ ^ 2)⁻¹) * ENNReal.ofReal (massRadius μ ζ ^ 2)) *
            (rhoKernel μ M z ζ * G ζ) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            inv_mul_cancel₀ (pow_pos (hμ.massRadius_pos ζ) 2).ne', ENNReal.ofReal_one, one_mul]
      _ = _ := by ring
  rw [heq]
  exact OC.schur_test_le_max hKm (Eventually.of_forall (hKB μ hμ).1)
    (Eventually.of_forall (hKB μ hμ).2) (hG.mono_ac hac) hp

/-! ## Theorem C (§4.6, §4.9) -/

/-- **Theorem C, uniform form**: the constant depends only on the doubling constant of `Δφ`.
(This is what the proof gives and what §4 uses, for the translated weights `φ_x`.) -/
theorem theoremC_uniform (Cd : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
      (∃ p : ℝ≥0∞, 1 ≤ p ∧
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume < ∞) →
      ∃ u : ℂ → ℂ, IsWeakDbarSol univ u f ∧ ∀ p : ℝ≥0∞, 1 ≤ p →
        eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℝ)) p volume ≤
          C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume := by
  obtain ⟨M₀, hM₀⟩ := dbar_kernel_operator Cd
  obtain ⟨A, -, hA⟩ := exists_dbar_kernel Cd M₀
  obtain ⟨C, hC⟩ := hM₀ M₀ le_rfl A
  refine ⟨C, fun φ μ hφ hd f hf hadm ↦ ?_⟩
  obtain ⟨H, hHm, hHd, hH1, hHb⟩ := hA φ μ hφ hd
  exact ⟨_, hC φ μ hφ hd H hHm hHd hH1 hHb f hf hadm⟩

/-- **Theorem C** (paper, pp. 867 and 885).  There is a solution `u` of `∂̄u = f` with
`‖u e^{-φ}‖_{L^p(ℂ)} ≲ ‖f e^{-φ} ρ‖_{L^p(ℂ)}` for every `1 ≤ p ≤ ∞`.  The solution is given by a
linear operator, so one `u` works for all `p` at once. -/
theorem theoremC (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
      (∃ p : ℝ≥0∞, 1 ≤ p ∧
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume < ∞) →
      ∃ u : ℂ → ℂ, IsWeakDbarSol univ u f ∧ ∀ p : ℝ≥0∞, 1 ≤ p →
        eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℝ)) p volume ≤
          C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p volume := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨C, hC⟩ := theoremC_uniform Cd
  exact ⟨C, hC φ μ hφ hd⟩

/-- **Theorem C in `L^p(σ)`, uniform form** (used by Proposition 28 for the translated weights):
`‖u e^{-φ}‖_{L^p(σ)} ≤ C ‖f e^{-φ} ρ‖_{L^p(σ)}` for every `p ∈ [1, ∞]`, one `u` for all `p`, with
`C` depending only on the doubling constant.  (Not a corollary of `theoremC_uniform`: passing
from `dm` to `dσ` would change the weight in a `p`-dependent way.) -/
theorem theoremC_sigma_uniform (Cd : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
      (∃ p : ℝ≥0∞, 1 ≤ p ∧ eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p
        (sigmaMeasure μ) < ∞) →
      ∃ u : ℂ → ℂ, IsWeakDbarSol univ u f ∧ ∀ p : ℝ≥0∞, 1 ≤ p →
        eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℝ)) p (sigmaMeasure μ) ≤
          C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) * massRadius μ z : ℝ)) p
            (sigmaMeasure μ) := by
  obtain ⟨M₀, hM₀⟩ := dbar_kernel_operator_sigma Cd
  obtain ⟨A, -, hA⟩ := exists_dbar_kernel Cd M₀
  obtain ⟨C, hC⟩ := hM₀ M₀ le_rfl A
  refine ⟨C, fun φ μ hφ hd f hf hadm ↦ ?_⟩
  obtain ⟨H, hHm, hHd, hH1, hHb⟩ := hA φ μ hφ hd
  exact ⟨_, hC φ μ hφ hd H hHm hHd hH1 hHb f hf hadm⟩

end MMO
