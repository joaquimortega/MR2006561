import MarcoMassanedaOrtega.Appendix.Main
import OrtegaCerdaMultipliers.Dbar.Hormander

/-!
# M22 — Appendix: alternative construction of peak functions (paper, pp. 910–912)

Blueprint: `blueprint/M22_Appendix.md`.

The Appendix proves Theorem 18 again, without the multiplier of Theorem 17: Hörmander's weighted
`L²` estimate with a weight that has a logarithmic singularity at `η` gives an entire `f_η` with
`f_η(η) = 0`, `f_η'(η) = 1` and `|f_η| ≲ e^{φ - φ(η)} ρ(η)²/ρ`; then `P_η = f_η/(z - η)`.

This file must not import `MarcoMassanedaOrtega.Multiplier`, `Peak` or `TheoremC`: the point of
the Appendix is a proof of Theorem 18 independent of Theorem 17
(`scripts/check_appendix_independence.py`).

* `appendix_lemma`: Lemma 47 (p. 911), for a smooth regular weight, with the decay
  factor `(1 + |z - η|/ρ(η))^{-M}` added (NOTEBOOK N-168; `M = 0` is the printed statement).
* `appendix_claim`: the claim `f_η` (p. 911), for every doubling weight, with the same decay factor.
* `appendix_peak`: the peak functions of the first display (p. 910), with any decay exponent.
* `appendix_reduction`: the opening reduction (p. 910), corrected (NOTEBOOK N-167).
* `theorem18_appendix`: Theorem 18, with the statement of `theorem18`.

The analytic work (Hörmander's theorem on `ℂ ∖ {η}`, the removable singularity, the weighted `L²`
bound and the `L^∞` bound through Lemma 19(a)) is in `Appendix/Main.lean` (`appendix_core`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-- **Lemma 47** (Appendix, p. 911), for a smooth regular weight, corrected (NOTEBOOK N-168):
for every `M` there is `C` such that, if `H` is holomorphic on `D^2(η)` with `H(η) = 0` and
`|φ - φ(η) - Re H| ≤ A` there (Lemma 13), then there is `u` with `∂̄u = ∂̄F` (i.e. `F - u` entire),
`u(η) = 0`, `∂u(η) = 0` (i.e. `Du(η) = 0`) and
`|u(z)| e^{-φ(z)} ρ(z) ≤ C ρ(η)² e^{-φ(η)} (1 + |z - η|/ρ(η))^{-M}`.
The paper states `M = 0`; the decay is needed for `appendix_peak` (N-168). -/
theorem appendix_lemma (Cd : ℝ≥0) (K A M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ w : ℂ → ℝ), IsRegularWeight φ w Cd K → ContDiff ℝ 2 φ →
      ∀ (η : ℂ) (H : ℂ → ℂ), DifferentiableOn ℂ H (rhoBall (densityMeasure w) η 2) → H η = 0 →
        (∀ z ∈ rhoBall (densityMeasure w) η 2, |φ z - φ η - (H z).re| ≤ A) →
        ∃ u : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) u ∧
          Differentiable ℂ (fun z ↦ appendixF (densityMeasure w) H η z - u z) ∧
          u η = 0 ∧ fderiv ℝ u η = 0 ∧
          ∀ z, ‖u z‖ * Real.exp (-φ z) * massRadius (densityMeasure w) z ≤
            C * massRadius (densityMeasure w) η ^ 2 * Real.exp (-φ η) *
              (1 + dist z η / massRadius (densityMeasure w) η) ^ (-M) := by
  obtain ⟨C, hC, hcore⟩ := appendix_core Cd K A M
  refine ⟨C, hC, fun φ w hφ h2 η H hH hH0 hA ↦ ?_⟩
  obtain ⟨f, hfd, hf0, hf1, -, hu⟩ := hcore φ w hφ h2 η H hH hH0 hA
  have hρ : 0 < massRadius (densityMeasure w) η :=
    hφ.appendix_isDoublingMeasure.massRadius_pos η
  have hF := contDiff_appendixF hρ hH
  have hfc : ContDiff ℝ (⊤ : ℕ∞) f :=
    (hfd.contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).restrict_scalars ℝ
  refine ⟨fun z ↦ appendixF (densityMeasure w) H η z - f z, hF.sub hfc, ?_, ?_, ?_, hu⟩
  · simpa only [sub_sub_cancel] using hfd
  · simp [appendixF_self, hf0]
  · have h := (hasDerivAt_appendixF_self hρ hH hH0).sub hf1
    rw [sub_self] at h
    rw [show (fun z ↦ appendixF (densityMeasure w) H η z - f z) =
      appendixF (densityMeasure w) H η - f from rfl, (h.hasFDerivAt.restrictScalars ℝ).fderiv]
    ext x
    simp

/-- **The claim of the Appendix** (p. 911), corrected (NOTEBOOK N-168): for every doubling weight
and every `M` there is `C` such that for every `η` there is an entire `f_η` with `f_η(η) = 0`,
`f_η'(η) = 1` and `|f_η(z)| ≤ C e^{φ(z) - φ(η)} (ρ(η)²/ρ(z)) (1 + |z - η|/ρ(η))^{-M}`.
(`M = 0` is the printed claim.) -/
theorem appendix_claim (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℂ, ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f η = 0 ∧ deriv f η = 1 ∧
      ∀ z, ‖f z‖ ≤ C * Real.exp (φ z - φ η) * (massRadius μ η ^ 2 / massRadius μ z) *
        (1 + dist z η / massRadius μ η) ^ (-M) := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨Cd', K, Cc, ε, -, hreg⟩ := theorem14_regular Cd
  obtain ⟨hR, hcmp, -, hsm, -, -⟩ := hreg φ μ hφ hd
  set ψ : ℂ → ℝ := fun z ↦ φ z + smoothingPot μ z with hψ
  set ν := densityMeasure (smoothedDens μ) with hν
  obtain ⟨A, -, hH⟩ := lemma13_holomorphic Cd' 2
  obtain ⟨C, hC, hcore⟩ := appendix_core Cd' K A M
  have hCc : 1 ≤ Cc := hcmp.one_le
  have hCc0 : 0 < Cc := by linarith
  refine ⟨C * Real.exp (2 * Cc) * Cc ^ 3 * Cc ^ |M|, by positivity, fun η ↦ ?_⟩
  obtain ⟨H, hHd, hH0, hHb⟩ := hH ψ ν hR.doublingWeight hR.doublingWith η
  obtain ⟨f, hfd, hf0, hf1, hfb, -⟩ :=
    hcore ψ (smoothedDens μ) hR (hsm.of_le (WithTop.coe_le_coe.2 le_top)) η H hHd hH0 hHb
  refine ⟨f, hfd, hf0, hf1.deriv, fun z ↦ ?_⟩
  have hν' := hR.appendix_isDoublingMeasure
  have hρνz : 0 < massRadius ν z := hν'.massRadius_pos z
  have hρνη : 0 < massRadius ν η := hν'.massRadius_pos η
  have hρz : 0 < massRadius μ z := hμ.massRadius_pos z
  have hρη : 0 < massRadius μ η := hμ.massRadius_pos η
  set X := (1 + dist z η / massRadius ν η) ^ (-M) with hX
  set Y := (1 + dist z η / massRadius μ η) ^ (-M) with hY
  have hX0 : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  have hY0 : 0 ≤ Y := Real.rpow_nonneg (by positivity) _
  -- the transfer of the four factors
  have hXY : X ≤ Cc ^ |M| * Y := by
    have hd0 : 0 ≤ dist z η := dist_nonneg
    refine appendix_rpow_neg_le hCc (by positivity) ?_ ?_
    · have h1 : dist z η / massRadius μ η ≤ Cc * (dist z η / massRadius ν η) := by
        rw [mul_div_assoc', div_le_div_iff₀ hρη hρνη]
        nlinarith [hcmp.massRadius_le η]
      nlinarith
    · have h1 : dist z η / massRadius ν η ≤ Cc * (dist z η / massRadius μ η) := by
        rw [mul_div_assoc', div_le_div_iff₀ hρνη hρη]
        nlinarith [hcmp.le_massRadius η]
      nlinarith
  have hexp : Real.exp (ψ z - ψ η) ≤ Real.exp (2 * Cc) * Real.exp (φ z - φ η) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 := abs_le.1 (hcmp.abs_sub_le z)
    have h2 := abs_le.1 (hcmp.abs_sub_le η)
    linarith [h1.1, h2.2]
  have hρ2 : massRadius ν η ^ 2 ≤ Cc ^ 2 * massRadius μ η ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hρνη.le (hcmp.massRadius_le η) 2
  have hinv : 1 / massRadius ν z ≤ Cc / massRadius μ z := by
    rw [div_le_div_iff₀ hρνz hρz, one_mul]
    exact hcmp.le_massRadius z
  have hb := hfb z
  have hpos : 0 < Real.exp (-ψ z) * massRadius ν z := by positivity
  have hf : ‖f z‖ ≤ C * massRadius ν η ^ 2 * Real.exp (-ψ η) * X /
      (Real.exp (-ψ z) * massRadius ν z) := by
    rw [le_div_iff₀ hpos, ← mul_assoc]
    exact hb
  calc ‖f z‖ ≤ C * massRadius ν η ^ 2 * Real.exp (-ψ η) * X /
        (Real.exp (-ψ z) * massRadius ν z) := hf
    _ = C * massRadius ν η ^ 2 * Real.exp (ψ z - ψ η) * X * (1 / massRadius ν z) := by
        rw [Real.exp_sub, Real.exp_neg, Real.exp_neg]
        field_simp
    _ ≤ C * (Cc ^ 2 * massRadius μ η ^ 2) * (Real.exp (2 * Cc) * Real.exp (φ z - φ η)) *
          (Cc ^ |M| * Y) * (Cc / massRadius μ z) := by
        gcongr
    _ = C * Real.exp (2 * Cc) * Cc ^ 3 * Cc ^ |M| * Real.exp (φ z - φ η) *
          (massRadius μ η ^ 2 / massRadius μ z) * Y := by
        ring

/-- **Peak functions of the Appendix** (first display, p. 910): for every doubling weight and every
`δ > 0` there is `C` such that for every `η` there is an entire `P_η` with `P_η(η) = 1` and
`|P_η(z)| ≤ C e^{φ(z) - φ(η)} (1 + |z - η|/ρ(η))^{-δ}`.  (The paper writes
`min {1, (ρ(η)/|z - η|)^δ}`, which is comparable, for one `δ ∈ (0, 1)`; its proof gives only
`|P_η(z)| ≲ e^{φ(z) - φ(η)} ρ(η)²/(ρ(z)|z - η|)`, which has no decay in general, N-168.) -/
theorem appendix_peak (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (δ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℂ, ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P η = 1 ∧
      ∀ z, ‖P z‖ ≤ C * Real.exp (φ z - φ η) * (1 + dist z η / massRadius μ η) ^ (-δ) := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ := hφ.isDoublingMeasure hd
  set δ' := max δ 0 with hδ'def
  have hδ' : 0 ≤ δ' := le_max_right _ _
  have hδδ' : δ ≤ δ' := le_max_left _ _
  obtain ⟨A', δ₀, γ, hA', -, -, -, hcomp⟩ := massRadius_comparison Cd
  obtain ⟨Cm, hCm, hmax⟩ := norm_mul_exp_le_of_sphere Cd
  obtain ⟨C₀, hC₀, hclaim⟩ := appendix_claim φ μ hφ (δ' + γ - 1)
  set C' := 2 * A' * C₀ with hC'
  have hC'0 : 0 < C' := by positivity
  refine ⟨max 1 Cm * C', by positivity, fun η ↦ ?_⟩
  obtain ⟨f, hfd, hf0, hf1, hfb⟩ := hclaim η
  set ρη := massRadius μ η with hρηdef
  have hρη : 0 < ρη := hμ.massRadius_pos η
  have hPd : Differentiable ℂ (dslope f η) :=
    differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 hfd.differentiableOn)
  -- the bound for `|z - η| ≥ ρ(η)`
  have hfar : ∀ z, ρη ≤ dist z η →
      ‖dslope f η z‖ ≤ C' * Real.exp (φ z - φ η) * (1 + dist z η / ρη) ^ (-δ') := by
    intro z hz
    have hd : 0 < dist z η := lt_of_lt_of_le hρη hz
    have hzη : z ≠ η := fun h ↦ by rw [h, dist_self] at hd; exact lt_irrefl _ hd
    have hρz : 0 < massRadius μ z := hμ.massRadius_pos z
    set t := dist z η / ρη with ht
    have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ hρη, one_mul]; exact hz
    set T := 1 + t with hT
    have hT0 : 0 < T := by linarith
    have hP : ‖dslope f η z‖ = ‖f z‖ / dist z η := by
      rw [dslope_of_ne _ hzη, slope_def_field, hf0, sub_zero, norm_div, dist_eq_norm]
    have h1 : ρη / massRadius μ z ≤ A' * T ^ γ := by
      have := (hcomp μ hμ η z).2
      rw [qdist, dist_comm η z, ← hρηdef, ← ht] at this
      rw [div_le_iff₀ hρz]
      linarith
    have h2 : ρη / dist z η ≤ 2 * T⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hd hT0, hT, ht]
      have : ρη * (dist z η / ρη) = dist z η := by field_simp
      nlinarith
    have hE : 0 ≤ Real.exp (φ z - φ η) := (Real.exp_pos _).le
    have hb := hfb z
    calc ‖dslope f η z‖ = ‖f z‖ / dist z η := hP
      _ ≤ C₀ * Real.exp (φ z - φ η) * (ρη ^ 2 / massRadius μ z) * T ^ (-(δ' + γ - 1)) /
            dist z η := by gcongr
      _ = C₀ * Real.exp (φ z - φ η) * (ρη / massRadius μ z) * (ρη / dist z η) *
            T ^ (-(δ' + γ - 1)) := by
          field_simp
      _ ≤ C₀ * Real.exp (φ z - φ η) * (A' * T ^ γ) * (2 * T⁻¹) * T ^ (-(δ' + γ - 1)) := by
          gcongr
      _ = C' * Real.exp (φ z - φ η) * (T ^ γ * T ^ (-1 : ℝ) * T ^ (-(δ' + γ - 1))) := by
          rw [Real.rpow_neg_one, hC']
          ring
      _ = C' * Real.exp (φ z - φ η) * T ^ (-δ') := by
          rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
          ring_nf
  refine ⟨dslope f η, hPd, by rw [dslope_same, hf1], fun z ↦ ?_⟩
  have hT : 0 < 1 + dist z η / ρη := by positivity
  have hdec : (1 + dist z η / ρη) ^ (-δ') ≤ (1 + dist z η / ρη) ^ (-δ) :=
    appendix_one_add_rpow_neg_le (div_nonneg dist_nonneg hρη.le) hδδ'
  have hE : 0 ≤ Real.exp (φ z - φ η) := (Real.exp_pos _).le
  have hm1 : 1 ≤ max 1 Cm := le_max_left _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hdec (by positivity))
  rcases le_or_gt ρη (dist z η) with hz | hz
  · calc ‖dslope f η z‖ ≤ C' * Real.exp (φ z - φ η) * (1 + dist z η / ρη) ^ (-δ') := hfar z hz
      _ ≤ max 1 Cm * C' * Real.exp (φ z - φ η) * (1 + dist z η / ρη) ^ (-δ') := by
          have : 0 ≤ C' * Real.exp (φ z - φ η) * (1 + dist z η / ρη) ^ (-δ') := by positivity
          nlinarith
  · -- the weighted maximum principle on `D̄(η, ρ(η))`, with the bound on the circle
    set B := C' * Real.exp (-φ η) * 2 ^ (-δ') with hB
    have hsph : ∀ w ∈ sphere η (1 * ρη), ‖dslope f η w‖ * Real.exp (-φ w) ≤ B := by
      intro w hw
      have hw' : dist w η = ρη := by rw [mem_sphere] at hw; linarith
      have h := hfar w hw'.ge
      rw [hw', div_self hρη.ne', show (1 : ℝ) + 1 = 2 by norm_num] at h
      calc ‖dslope f η w‖ * Real.exp (-φ w)
          ≤ C' * Real.exp (φ w - φ η) * 2 ^ (-δ') * Real.exp (-φ w) := by gcongr
        _ = B := by
            rw [hB, Real.exp_sub, Real.exp_neg, Real.exp_neg]
            field_simp
    have hzc : z ∈ closedBall η (1 * ρη) := by
      rw [mem_closedBall, one_mul]
      exact hz.le
    have h := hmax φ μ hφ hd (dslope f η) hPd η 1 B one_pos le_rfl hsph z hzc
    have h2 : (2 : ℝ) ^ (-δ') ≤ (1 + dist z η / ρη) ^ (-δ') := by
      refine Real.rpow_le_rpow_of_nonpos hT ?_ (by linarith)
      have : dist z η / ρη ≤ 1 := (div_le_one hρη).2 hz.le
      linarith
    have hez : 0 < Real.exp (-φ z) := Real.exp_pos _
    have h3 : ‖dslope f η z‖ ≤ Cm * B * Real.exp (φ z) := by
      have e : ‖dslope f η z‖ = ‖dslope f η z‖ * Real.exp (-φ z) * Real.exp (φ z) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rw [e]
      exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    have h4 : Cm * C' * Real.exp (φ z - φ η) ≤ max 1 Cm * C' * Real.exp (φ z - φ η) := by
      gcongr
      exact le_max_right _ _
    calc ‖dslope f η z‖ ≤ Cm * B * Real.exp (φ z) := h3
      _ = Cm * C' * Real.exp (φ z - φ η) * 2 ^ (-δ') := by
          rw [hB, Real.exp_sub, Real.exp_neg]
          field_simp
      _ ≤ max 1 Cm * C' * Real.exp (φ z - φ η) * (1 + dist z η / ρη) ^ (-δ') :=
          mul_le_mul h4 h2 (by positivity) (by positivity)

/-- **The opening reduction of the Appendix** (p. 910), corrected (NOTEBOOK N-167): if peak
functions with a fixed decay `(1 + |z - η|/ρ(η))^{-δ}` exist for all the weights `cφ`, `c > 0`
(the `δ` being the same for all `c`, as for the `δ` of Lemma 2), then Theorem 18 holds: apply them
to `(ε/N)φ` and take the `N`-th power, with `Nδ ≥ m`. -/
theorem appendix_reduction (φ : ℂ → ℝ) (μ : Measure ℂ)
    (hpeak : ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ η : ℂ, ∃ P : ℂ → ℂ,
      Differentiable ℂ P ∧ P η = 1 ∧ ∀ z, ‖P z‖ ≤
        C * Real.exp (c * (φ z - φ η)) * (1 + dist z η / massRadius μ η) ^ (-δ))
    (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃ C : ℝ, ∀ η : ℂ, ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P η = 1 ∧
      ∀ z, ‖P z‖ ≤ C * Real.exp (ε * (φ z - φ η)) / (1 + (dist z η / massRadius μ η) ^ m) := by
  obtain ⟨δ, hδ, H⟩ := hpeak
  set N : ℕ := ⌈(m : ℝ) / δ⌉₊ ⊔ 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNδ : (m : ℝ) ≤ N * δ := by
    have h1 : (m : ℝ) / δ ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
    rwa [div_le_iff₀ hδ] at h1
  obtain ⟨C, hC⟩ := H (ε / N) (div_pos hε hNpos)
  refine ⟨2 * C ^ N, fun η ↦ ?_⟩
  obtain ⟨P, hPd, hPη, hP⟩ := hC η
  have hC1 : 1 ≤ C := by simpa [hPη] using hP η
  refine ⟨P ^ N, hPd.pow N, by simp [hPη], fun z ↦ ?_⟩
  set q := dist z η / massRadius μ η
  have hq0 : 0 ≤ q := div_nonneg dist_nonneg (massRadius_nonneg μ η)
  have hpow : ‖P z‖ ^ N ≤ (C * Real.exp (ε / N * (φ z - φ η)) * (1 + q) ^ (-δ)) ^ N :=
    pow_le_pow_left₀ (norm_nonneg _) (hP z) N
  have h1q : (1 : ℝ) ≤ 1 + q := by linarith
  have e1 : (C * Real.exp (ε / N * (φ z - φ η)) * (1 + q) ^ (-δ)) ^ N =
      C ^ N * Real.exp (ε * (φ z - φ η)) * (1 + q) ^ (-(N * δ)) := by
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast ((1 + q) ^ (-δ)),
      ← Real.rpow_mul (by linarith)]
    congr 2
    · field_simp
    · ring_nf
  have h2 : (1 + q) ^ (-((N : ℝ) * δ)) ≤ 2 / (1 + q ^ m) := by
    have h3 : (1 + q) ^ (-((N : ℝ) * δ)) ≤ (1 + q) ^ (-(m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h1q (by linarith)
    have h4 : (1 + q) ^ (-(m : ℝ)) = ((1 + q) ^ m)⁻¹ := by
      rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
    have h5 : 1 + q ^ m ≤ 2 * (1 + q) ^ m := by
      have a1 : 1 ≤ (1 + q) ^ m := one_le_pow₀ h1q
      have a2 : q ^ m ≤ (1 + q) ^ m := pow_le_pow_left₀ hq0 (by linarith) m
      linarith
    rw [h4] at h3
    refine h3.trans ?_
    rw [le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  rw [Pi.pow_apply, norm_pow]
  calc ‖P z‖ ^ N ≤ C ^ N * Real.exp (ε * (φ z - φ η)) * (1 + q) ^ (-(N * δ)) := hpow.trans e1.le
    _ ≤ C ^ N * Real.exp (ε * (φ z - φ η)) * (2 / (1 + q ^ m)) := by gcongr
    _ = 2 * C ^ N * Real.exp (ε * (φ z - φ η)) / (1 + q ^ m) := by ring

/-- **Theorem 18 by the Appendix** (pp. 910–912): the statement of `theorem18`, proved without the
multiplier of Theorem 17. -/
theorem theorem18_appendix (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (ε : ℝ)
    (hε : 0 < ε) (m : ℕ) :
    ∃ C : ℝ, ∀ η : ℂ, ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P η = 1 ∧
      ∀ z, ‖P z‖ ≤ C * Real.exp (ε * (φ z - φ η)) / (1 + (dist z η / massRadius μ η) ^ m) := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ := hφ.isDoublingMeasure hd
  refine appendix_reduction φ μ ⟨1, one_pos, fun c hc ↦ ?_⟩ ε hε m
  obtain ⟨A, hA, hAc⟩ := massRadius_smul_comparison Cd c hc
  obtain ⟨C, hC, hP⟩ := appendix_peak (fun z ↦ c * φ z) (ENNReal.ofReal c • μ)
    (hφ.const_mul hc) 1
  refine ⟨C * A, fun η ↦ ?_⟩
  obtain ⟨P, hPd, hPη, hPb⟩ := hP η
  refine ⟨P, hPd, hPη, fun z ↦ ?_⟩
  have hρ := hμ.massRadius_pos η
  obtain ⟨hlo, hhi⟩ := hAc μ hμ η
  set ρ := massRadius μ η
  set ρc := massRadius (ENNReal.ofReal c • μ) η
  have hρc : 0 < ρc := lt_of_lt_of_le (by positivity) hlo
  have hd0 : 0 ≤ dist z η := dist_nonneg
  have key : (1 + dist z η / ρc) ^ (-1 : ℝ) ≤ A * (1 + dist z η / ρ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, Real.rpow_neg_one, ← one_div, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : dist z η / ρ ≤ A * (dist z η / ρc) := by
      rw [mul_div_assoc', div_le_div_iff₀ hρ hρc]
      nlinarith
    nlinarith
  calc ‖P z‖ ≤ C * Real.exp (c * φ z - c * φ η) * (1 + dist z η / ρc) ^ (-1 : ℝ) := hPb z
    _ ≤ C * Real.exp (c * φ z - c * φ η) * (A * (1 + dist z η / ρ) ^ (-1 : ℝ)) := by gcongr
    _ = C * A * Real.exp (c * (φ z - φ η)) * (1 + dist z η / ρ) ^ (-1 : ℝ) := by ring_nf

end MMO
