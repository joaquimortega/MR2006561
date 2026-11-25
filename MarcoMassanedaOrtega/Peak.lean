/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Multiplier

/-!
# M09 — Peak functions and point evaluations (paper, Theorem 18, p. 882; Lemma 21 and
Remark 6, p. 886)

Blueprint: `blueprint/M09_Multiplier.md`.

* `theorem18_strong`: uniform constants (depending on `Cd, ε, m`), decay
  `(1 + |z - η|/ρ(η))^{-m}`, and the lower bound `|P_η| ≥ c e^{ε(φ - φ(η))}` on `D^r(η)` (needed
  by Theorem C and Lemma 27; the paper derives it from Lemma 19(b)).
* `theorem18`: the main statement.
* `remark6_uniform`, `remark6`: `sup {|f(z)| : ‖f‖_{F^p_φ} ≤ 1} ≃ e^{φ(z)}`, uniformly in
  `p ∈ [1, ∞]`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Auxiliary lemmas -/

/-- **Division by finitely many zeros**: an entire function vanishing on a finite set `S` is
`Π_{σ ∈ S} (z - σ)` times an entire function. -/
theorem exists_eq_prod_mul_of_eq_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F) (S : Finset ℂ)
    (hS : ∀ σ ∈ S, F σ = 0) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ ∀ z, F z = (∏ σ ∈ S, (z - σ)) * Q z := by
  induction S using Finset.induction_on generalizing F with
  | empty => exact ⟨F, hF, fun z ↦ by simp⟩
  | insert σ S hσ ih =>
    have hFσ : F σ = 0 := hS σ (Finset.mem_insert_self σ S)
    obtain ⟨Q, hQ, hFQ⟩ := ih (M09.differentiable_dslope hF σ) (fun τ hτ ↦ by
      have hτσ : τ ≠ σ := fun h ↦ hσ (h ▸ hτ)
      have h := M09.eq_sub_mul_dslope hFσ τ
      rw [hS τ (Finset.mem_insert_of_mem hτ)] at h
      exact (mul_eq_zero.1 h.symm).resolve_left (sub_ne_zero.2 hτσ))
    refine ⟨Q, hQ, fun z ↦ ?_⟩
    rw [M09.eq_sub_mul_dslope hFσ z, hFQ z, Finset.prod_insert hσ, mul_assoc]

/-- Far from a cluster of points, the product of the distances is large. -/
private theorem pow_le_prod_dist_of_far {S : Finset ℂ} {η z : ℂ} {ρ₀ : ℝ}
    (hS : ∀ σ ∈ S, dist σ η ≤ ρ₀) (hz : 2 * ρ₀ ≤ dist z η) :
    (dist z η / 2) ^ S.card ≤ ∏ σ ∈ S, ‖z - σ‖ := by
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun σ hσ ↦ ?_
  have h1 := dist_triangle z σ η
  have h2 := hS σ hσ
  rw [← dist_eq_norm]
  linarith

/-- Near a separated cluster, the product of the distances is at least the distance to the
nearest point times `τ^{#S - 1}`. -/
private theorem le_prod_dist_of_near {S : Finset ℂ} {z σ₀ : ℂ} {τ : ℝ} (hσ₀ : σ₀ ∈ S)
    (hmin : ∀ σ ∈ S, ‖z - σ₀‖ ≤ ‖z - σ‖) (hτ : 0 ≤ τ)
    (hsep : ∀ σ ∈ S, σ ≠ σ₀ → 2 * τ ≤ dist σ σ₀) :
    ‖z - σ₀‖ * τ ^ (S.card - 1) ≤ ∏ σ ∈ S, ‖z - σ‖ := by
  rw [← Finset.mul_prod_erase S _ hσ₀, ← Finset.card_erase_of_mem hσ₀, ← Finset.prod_const]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ hτ) fun σ hσ ↦ ?_)
    (norm_nonneg _)
  obtain ⟨hne, hσS⟩ := Finset.mem_erase.1 hσ
  have h1 := hsep σ hσS hne
  have h2 := hmin σ hσS
  have h3 := dist_triangle σ z σ₀
  rw [dist_comm σ z] at h3
  simp only [dist_eq_norm] at h1 h3
  linarith


/-- **The geometric estimate for peak functions**: with `s = ρ(η)`,
`d(z, Z) s^m (1 + |z - η|/s)^m ≤ K ρ(z) Π_{σ ∈ S} |z - σ|` for a separated, `R`-dense `Z` and
`m` points `S ⊆ Z ∩ D̄(η, r s)`. -/
private theorem peak_geom (Cd : ℝ≥0) (R δ r : ℝ) (m : ℕ) (hR : 0 < R) (hδ : 0 < δ) (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ ν : Measure ℂ, IsDoublingMeasure ν Cd → ∀ (Z : Set ℂ) (η : ℂ),
      IsRhoSeparatedWith ν δ Z → (∀ z, ∃ w ∈ Z, dist z w ≤ R * massRadius ν z) →
      ∀ S : Finset ℂ, S.card = m → (∀ σ ∈ S, σ ∈ Z ∧ dist σ η ≤ r * massRadius ν η) →
      ∀ z, infDist z Z * massRadius ν η ^ m * (1 + dist z η / massRadius ν η) ^ m ≤
        K * massRadius ν z * ∏ σ ∈ S, ‖z - σ‖ := by
  obtain ⟨A₃, γ, hA₃, -, hc3⟩ := corollary3 Cd
  set B := 2 * r + 1
  set Λr := A₃ * max r 1 ^ γ
  set ΛB := A₃ * max B 1 ^ γ
  have hΛr : 0 < Λr := by positivity
  set τ := δ / (2 * Λr) with hτ_def
  have hτ : 0 < τ := by positivity
  set K := R * 4 ^ m + ΛB * (1 + B) ^ m / τ ^ (m - 1) with hK_def
  have hK1 : R * 4 ^ m ≤ K := le_add_of_nonneg_right (by positivity)
  have hK2 : ΛB * (1 + B) ^ m / τ ^ (m - 1) ≤ K := le_add_of_nonneg_left (by positivity)
  refine ⟨K, by positivity, ?_⟩
  intro ν hν Z η hsep hdense S hS hSZ z
  have hρ := hν.massRadius_pos
  set s := massRadius ν η
  have hs := hρ η
  have hρz := hρ z
  have hdR : infDist z Z ≤ R * massRadius ν z := by
    obtain ⟨w, hw, hwd⟩ := hdense z
    exact (infDist_le_dist_of_mem hw).trans hwd
  have hPi0 : 0 ≤ ∏ σ ∈ S, ‖z - σ‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  set q := dist z η / s
  have hsq : s * q = dist z η := mul_div_cancel₀ _ hs.ne'
  have hs' : s ≠ 0 := hs.ne'
  by_cases hfar : B ≤ q
  · have hfar' : 2 * (r * s) ≤ dist z η := by nlinarith
    have hprod := pow_le_prod_dist_of_far (fun σ hσ ↦ (hSZ σ hσ).2) hfar'
    rw [hS] at hprod
    have h1q : s * (1 + q) ≤ 2 * dist z η := by nlinarith
    calc infDist z Z * s ^ m * (1 + q) ^ m = infDist z Z * (s * (1 + q)) ^ m := by
          rw [mul_pow, mul_assoc]
      _ ≤ (R * massRadius ν z) * (2 * dist z η) ^ m :=
          mul_le_mul hdR (pow_le_pow_left₀ (by positivity) h1q m) (by positivity)
            (by positivity)
      _ = (R * 4 ^ m) * massRadius ν z * (dist z η / 2) ^ m := by
          rw [show (2 * dist z η) = 4 * (dist z η / 2) by ring, mul_pow]
          ring
      _ ≤ K * massRadius ν z * ∏ σ ∈ S, ‖z - σ‖ := by gcongr
  · have hqB : q ≤ B := (not_le.1 hfar).le
    have hdz : dist η z ≤ max B 1 * s := by
      rw [dist_comm, ← hsq, mul_comm]
      exact mul_le_mul_of_nonneg_right (hqB.trans (le_max_left _ _)) hs.le
    have hρzη : s ≤ ΛB * massRadius ν z := by
      have h := (hc3 ν hν η z (max B 1) (le_max_right _ _) hdz).2
      rwa [div_le_iff₀ hρz] at h
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · subst hSe
      rw [Finset.card_empty] at hS
      subst hS
      simp only [pow_zero, mul_one, Finset.prod_empty]
      calc infDist z Z ≤ R * massRadius ν z := hdR
        _ = R * 4 ^ 0 * massRadius ν z := by simp
        _ ≤ K * massRadius ν z := by gcongr
    · obtain ⟨σ₀, hσ₀, hmin⟩ := S.exists_min_image (fun σ ↦ ‖z - σ‖) hSne
      have hsepS : ∀ σ ∈ S, σ ≠ σ₀ → 2 * (τ * s) ≤ dist σ σ₀ := by
        intro σ hσ hne
        have h1 := hsep σ (hSZ σ hσ).1 σ₀ (hSZ σ₀ hσ₀).1 hne
        have hdσ : dist η σ ≤ max r 1 * s := by
          rw [dist_comm]
          exact (hSZ σ hσ).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le)
        have hρσ : s ≤ Λr * massRadius ν σ := by
          have h := (hc3 ν hν η σ (max r 1) (le_max_right _ _) hdσ).2
          rwa [div_le_iff₀ (hρ σ)] at h
        calc 2 * (τ * s) = δ * (s / Λr) := by rw [hτ_def]; field_simp
          _ ≤ δ * massRadius ν σ := by
              refine mul_le_mul_of_nonneg_left ?_ hδ.le
              rw [div_le_iff₀ hΛr]
              linarith
          _ ≤ δ * max (massRadius ν σ) (massRadius ν σ₀) :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) hδ.le
          _ ≤ dist σ σ₀ := h1
      have hprod := le_prod_dist_of_near hσ₀ hmin (by positivity) hsepS
      rw [hS] at hprod
      have hdσ₀ : infDist z Z ≤ ‖z - σ₀‖ := by
        rw [← dist_eq_norm]
        exact infDist_le_dist_of_mem (hSZ σ₀ hσ₀).1
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by
        have := Finset.card_pos.2 hSne
        omega⟩
      simp only [Nat.add_sub_cancel] at hprod hK2 ⊢
      calc infDist z Z * s ^ (k + 1) * (1 + q) ^ (k + 1)
          ≤ ‖z - σ₀‖ * s ^ (k + 1) * (1 + B) ^ (k + 1) := by
            gcongr
          _ = ‖z - σ₀‖ * (τ * s) ^ k * (s * (1 + B) ^ (k + 1) / τ ^ k) := by
            rw [mul_pow, pow_succ]
            field_simp
          _ ≤ ‖z - σ₀‖ * (τ * s) ^ k * (ΛB * massRadius ν z * (1 + B) ^ (k + 1) / τ ^ k) := by
            gcongr
          _ = (ΛB * (1 + B) ^ (k + 1) / τ ^ k) * massRadius ν z * (‖z - σ₀‖ * (τ * s) ^ k) := by
            ring
          _ ≤ K * massRadius ν z * ∏ σ ∈ S, ‖z - σ‖ := by gcongr


/-- Off the finite set `S`, the upper bound for `‖Q z / Q η‖ (1 + |z - η|/s)^m` (first half of
`peak_of_multiplier`). -/
private theorem peak_of_multiplier_off {Cd : ℝ≥0} {ν : Measure ℂ} {ψ : ℂ → ℝ}
    {C δ r K : ℝ} {m : ℕ} {h : ℂ → ℂ} {R : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hr : 0 < r)
    (hK : 0 < K) (hν : IsDoublingMeasure ν Cd) (hh : IsMultiplierWith ψ ν C R δ h) {η : ℂ}
    {S : Finset ℂ} {Q : ℂ → ℂ}
    (hnormh : ∀ z, ‖h z‖ = (∏ σ ∈ S, ‖z - σ‖) * ‖Q z‖) (hQη0 : 0 < ‖Q η‖)
    (hQη_ge : C⁻¹ * Real.exp (ψ η) * δ / (r * massRadius ν η) ^ m ≤ ‖Q η‖)
    (hgeom' : ∀ z, infDist z {w | h w = 0} * massRadius ν η ^ m *
      (1 + dist z η / massRadius ν η) ^ m ≤ K * massRadius ν z * ∏ σ ∈ S, ‖z - σ‖)
    (z : ℂ) (hz : z ∉ (S : Set ℂ)) :
    ‖Q z / Q η‖ * (1 + dist z η / massRadius ν η) ^ m ≤
      C * C * K * r ^ m / δ * Real.exp (ψ z - ψ η) := by
  have hρ := hν.massRadius_pos
  set s := massRadius ν η
  have hs : 0 < s := hρ η
  have hs' : s ≠ 0 := hs.ne'
  set Z := {w | h w = 0}
  have hPiz : 0 < ∏ σ ∈ S, ‖z - σ‖ := Finset.prod_pos fun σ hσ ↦
    norm_pos_iff.2 (sub_ne_zero.2 fun e ↦ hz (e ▸ hσ))
  have hρz := hρ z
  have hQz : ‖Q z‖ * (1 + dist z η / s) ^ m * s ^ m ≤ C * Real.exp (ψ z) * K := by
    have h2 := hh.norm_le z
    rw [hnormh z] at h2
    refine le_of_mul_le_mul_right ?_ (mul_pos hPiz hρz)
    calc ‖Q z‖ * (1 + dist z η / s) ^ m * s ^ m * ((∏ σ ∈ S, ‖z - σ‖) * massRadius ν z)
        = ((∏ σ ∈ S, ‖z - σ‖) * ‖Q z‖) * massRadius ν z *
            ((1 + dist z η / s) ^ m * s ^ m) := by ring
      _ ≤ C * (Real.exp (ψ z) * (infDist z Z / massRadius ν z)) * massRadius ν z *
            ((1 + dist z η / s) ^ m * s ^ m) := by gcongr
      _ = C * Real.exp (ψ z) * (infDist z Z * s ^ m * (1 + dist z η / s) ^ m) := by
          field_simp
      _ ≤ C * Real.exp (ψ z) * (K * massRadius ν z * ∏ σ ∈ S, ‖z - σ‖) :=
          mul_le_mul_of_nonneg_left (hgeom' z) (by positivity)
      _ = C * Real.exp (ψ z) * K * ((∏ σ ∈ S, ‖z - σ‖) * massRadius ν z) := by ring
  rw [norm_div, Real.exp_sub, div_mul_eq_mul_div, div_le_iff₀ hQη0]
  calc ‖Q z‖ * (1 + dist z η / s) ^ m
      = ‖Q z‖ * (1 + dist z η / s) ^ m * s ^ m / s ^ m := by field_simp
    _ ≤ C * Real.exp (ψ z) * K / s ^ m := by gcongr
    _ = C * C * K * r ^ m / δ * (Real.exp (ψ z) / Real.exp (ψ η)) *
          (C⁻¹ * Real.exp (ψ η) * δ / (r * s) ^ m) := by
        rw [mul_pow]
        field_simp
    _ ≤ C * C * K * r ^ m / δ * (Real.exp (ψ z) / Real.exp (ψ η)) * ‖Q η‖ := by
        gcongr

/-- Near `η`, the lower bound for `‖Q z / Q η‖` (second half of `peak_of_multiplier`). -/
private theorem peak_of_multiplier_lower {Cd : ℝ≥0} {ν : Measure ℂ} {ψ : ℂ → ℝ}
    {C R δ r : ℝ} {m : ℕ} {h : ℂ → ℂ} (hC : 0 < C) (hR : 0 < R) (hδ : 0 < δ) (hr : 0 < r)
    (hν : IsDoublingMeasure ν Cd) (hh : IsMultiplierWith ψ ν C R δ h) {η : ℂ} {S : Finset ℂ}
    {Q : ℂ → ℂ} (hS : S.card = m)
    (hSZ : ∀ σ ∈ S, h σ = 0 ∧ dist σ η ≤ r * massRadius ν η)
    (hZη : ∀ σ ∈ {w | h w = 0}, δ * massRadius ν η ≤ dist σ η)
    (hZne : {w | h w = 0}.Nonempty)
    (hnormh : ∀ z, ‖h z‖ = (∏ σ ∈ S, ‖z - σ‖) * ‖Q z‖) (hQη0 : 0 < ‖Q η‖)
    (hQη_le : ‖Q η‖ ≤ C * Real.exp (ψ η) * R / (δ * massRadius ν η) ^ m)
    (z : ℂ) (hz : dist z η < δ / 2 * massRadius ν η) :
    C⁻¹ * C⁻¹ * R⁻¹ * ((δ / 2) / (1 + δ / 2)) * (δ / (δ / 2 + r)) ^ m *
      Real.exp (ψ z - ψ η) ≤ ‖Q z / Q η‖ := by
  have hρ := hν.massRadius_pos
  set s := massRadius ν η
  have hs : 0 < s := hρ η
  have hs' : s ≠ 0 := hs.ne'
  set Z := {w | h w = 0}
  have hρz := hρ z
  have hez := Real.exp_pos (ψ z)
  have hzZ : ∀ σ ∈ Z, δ / 2 * s ≤ dist z σ := fun σ hσ ↦ by
    have h1 := hZη σ hσ
    have h2 := dist_triangle σ z η
    rw [dist_comm σ z] at h2
    linarith
  have hdz : δ / 2 * s ≤ infDist z Z := (le_infDist hZne).2 hzZ
  have hρz_le : massRadius ν z ≤ (1 + δ / 2) * s := by
    have := massRadius_le_add_dist ν z η
    linarith
  have hPiz_le : ∏ σ ∈ S, ‖z - σ‖ ≤ ((δ / 2 + r) * s) ^ m := by
    rw [← hS, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun σ hσ ↦ ?_
    rw [← dist_eq_norm]
    have h1 := dist_triangle z η σ
    have h2 := (hSZ σ hσ).2
    rw [dist_comm η σ] at h1
    linarith
  have hhz : C⁻¹ * Real.exp (ψ z) * ((δ / 2) / (1 + δ / 2)) ≤ ‖h z‖ := by
    calc C⁻¹ * Real.exp (ψ z) * ((δ / 2) / (1 + δ / 2))
        = C⁻¹ * (Real.exp (ψ z) * (δ / 2 * s / ((1 + δ / 2) * s))) := by
          field_simp
      _ ≤ C⁻¹ * (Real.exp (ψ z) * (infDist z Z / massRadius ν z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (div_le_div₀ infDist_nonneg hdz hρz hρz_le) hez.le) (by positivity)
      _ ≤ ‖h z‖ := hh.le_norm z
  have hQz : C⁻¹ * Real.exp (ψ z) * ((δ / 2) / (1 + δ / 2)) / ((δ / 2 + r) * s) ^ m ≤
      ‖Q z‖ := by
    rw [div_le_iff₀ (by positivity)]
    calc C⁻¹ * Real.exp (ψ z) * ((δ / 2) / (1 + δ / 2)) ≤ ‖h z‖ := hhz
      _ = (∏ σ ∈ S, ‖z - σ‖) * ‖Q z‖ := hnormh z
      _ ≤ ((δ / 2 + r) * s) ^ m * ‖Q z‖ := mul_le_mul_of_nonneg_right hPiz_le (norm_nonneg _)
      _ = ‖Q z‖ * ((δ / 2 + r) * s) ^ m := mul_comm _ _
  change _ ≤ ‖Q z / Q η‖
  rw [norm_div, le_div_iff₀ hQη0, Real.exp_sub]
  calc C⁻¹ * C⁻¹ * R⁻¹ * ((δ / 2) / (1 + δ / 2)) * (δ / (δ / 2 + r)) ^ m *
        (Real.exp (ψ z) / Real.exp (ψ η)) * ‖Q η‖
      ≤ C⁻¹ * C⁻¹ * R⁻¹ * ((δ / 2) / (1 + δ / 2)) * (δ / (δ / 2 + r)) ^ m *
        (Real.exp (ψ z) / Real.exp (ψ η)) * (C * Real.exp (ψ η) * R / (δ * s) ^ m) := by
        gcongr
    _ = C⁻¹ * Real.exp (ψ z) * ((δ / 2) / (1 + δ / 2)) / ((δ / 2 + r) * s) ^ m := by
        rw [div_pow, mul_pow, mul_pow]
        field_simp
    _ ≤ ‖Q z‖ := hQz

/-- **Peak functions from a multiplier** (single scale): if `h` is a multiplier for `ψ` (at the
scale `ρ_ν`) not vanishing at `η`, with `Z(h) ∪ {η}` separated, and `S` consists of `m` zeros
of `h` within `r ρ(η)` of `η`, then `P = (h/Π_{σ∈S}(z - σ)) / (same at η)` satisfies
`|P(z)| (1 + |z - η|/ρ(η))^m ≤ K₁ e^{ψ(z) - ψ(η)}` and `|P(z)| ≥ K₂ e^{ψ(z) - ψ(η)}` on
`D(η, (δ/2) ρ(η))`. -/
private theorem peak_of_multiplier (Cd : ℝ≥0) (C R δ r : ℝ) (m : ℕ) (hC : 0 < C) (hR : 0 < R)
    (hδ : 0 < δ) (hr : 0 < r) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ ∀ (ψ : ℂ → ℝ) (ν : Measure ℂ), IsDoublingMeasure ν Cd →
      Continuous ψ → ∀ h : ℂ → ℂ, IsMultiplierWith ψ ν C R δ h → ∀ η : ℂ, h η ≠ 0 →
      IsRhoSeparatedWith ν δ ({w | h w = 0} ∪ {η}) →
      ∀ S : Finset ℂ, S.card = m → (∀ σ ∈ S, h σ = 0 ∧ dist σ η ≤ r * massRadius ν η) →
      ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P η = 1 ∧
        (∀ z, ‖P z‖ * (1 + dist z η / massRadius ν η) ^ m ≤ K₁ * Real.exp (ψ z - ψ η)) ∧
        ∀ z, dist z η < δ / 2 * massRadius ν η → K₂ * Real.exp (ψ z - ψ η) ≤ ‖P z‖ := by
  obtain ⟨K, hK, hgeom⟩ := peak_geom Cd R δ r m hR hδ hr
  refine ⟨C * C * K * r ^ m / δ,
    C⁻¹ * C⁻¹ * R⁻¹ * ((δ / 2) / (1 + δ / 2)) * (δ / (δ / 2 + r)) ^ m,
    by positivity, by positivity, ?_⟩
  intro ψ ν hν hψ h hh η hη hsep S hS hSZ
  have hρ := hν.massRadius_pos
  set s := massRadius ν η
  have hs : 0 < s := hρ η
  have hs' : s ≠ 0 := hs.ne'
  set Z := {w | h w = 0}
  have hZη : ∀ σ ∈ Z, δ * s ≤ dist σ η := fun σ hσ ↦ by
    have hne : σ ≠ η := fun e ↦ hη (e ▸ hσ)
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le).trans
      (hsep σ (Or.inl hσ) η (Or.inr rfl) hne)
  have hZne : Z.Nonempty := by
    obtain ⟨w, hw, -⟩ := hh.dense η
    exact ⟨w, hw⟩
  obtain ⟨Q, hQd, hQ⟩ := exists_eq_prod_mul_of_eq_zero hh.differentiable S
    (fun σ hσ ↦ (hSZ σ hσ).1)
  have hnormh : ∀ z, ‖h z‖ = (∏ σ ∈ S, ‖z - σ‖) * ‖Q z‖ := fun z ↦ by
    rw [hQ z, norm_mul, norm_prod]
  have hPiη_le : ∏ σ ∈ S, ‖η - σ‖ ≤ (r * s) ^ m := by
    rw [← hS, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun σ hσ ↦ ?_
    rw [← dist_eq_norm, dist_comm]
    exact (hSZ σ hσ).2
  have hPiη_ge : (δ * s) ^ m ≤ ∏ σ ∈ S, ‖η - σ‖ := by
    rw [← hS, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun σ hσ ↦ ?_
    rw [← dist_eq_norm, dist_comm]
    exact hZη σ (hSZ σ hσ).1
  have hdη_ge : δ * s ≤ infDist η Z := (le_infDist hZne).2 fun σ hσ ↦ by
    rw [dist_comm]
    exact hZη σ hσ
  have hdη_le : infDist η Z ≤ R * s := by
    obtain ⟨w, hw, hwd⟩ := hh.dense η
    exact (infDist_le_dist_of_mem (show w ∈ Z from hw)).trans hwd
  have hQη : Q η ≠ 0 := fun h0 ↦ hη (by rw [hQ η, h0, mul_zero])
  have hQη0 : 0 < ‖Q η‖ := norm_pos_iff.2 hQη
  have hQη_ge : C⁻¹ * Real.exp (ψ η) * δ / (r * s) ^ m ≤ ‖Q η‖ := by
    have h1 := hh.le_norm η
    rw [hnormh η] at h1
    rw [div_le_iff₀ (by positivity)]
    calc C⁻¹ * Real.exp (ψ η) * δ = C⁻¹ * (Real.exp (ψ η) * (δ * s / s)) := by
          field_simp
      _ ≤ C⁻¹ * (Real.exp (ψ η) * (infDist η Z / s)) := by gcongr
      _ ≤ (∏ σ ∈ S, ‖η - σ‖) * ‖Q η‖ := h1
      _ ≤ (r * s) ^ m * ‖Q η‖ := mul_le_mul_of_nonneg_right hPiη_le (norm_nonneg _)
      _ = ‖Q η‖ * (r * s) ^ m := mul_comm _ _
  have hQη_le : ‖Q η‖ ≤ C * Real.exp (ψ η) * R / (δ * s) ^ m := by
    have h2 := hh.norm_le η
    rw [hnormh η] at h2
    rw [le_div_iff₀ (by positivity)]
    calc ‖Q η‖ * (δ * s) ^ m = (δ * s) ^ m * ‖Q η‖ := mul_comm _ _
      _ ≤ (∏ σ ∈ S, ‖η - σ‖) * ‖Q η‖ := mul_le_mul_of_nonneg_right hPiη_ge (norm_nonneg _)
      _ ≤ C * (Real.exp (ψ η) * (infDist η Z / s)) := h2
      _ ≤ C * (Real.exp (ψ η) * (R * s / s)) := by gcongr
      _ = C * Real.exp (ψ η) * R := by field_simp
  have hgeom' := hgeom ν hν Z η hh.separated (fun z ↦ hh.dense z) S hS
    (fun σ hσ ↦ hSZ σ hσ)
  refine ⟨fun z ↦ Q z / Q η, hQd.div_const _, div_self hQη, ?_, ?_⟩
  · have hoff := fun z hz ↦
      peak_of_multiplier_off hC hδ hr hK hν hh hnormh hQη0 hQη_ge hgeom' z hz
    have hPc : Continuous fun z ↦ Q z / Q η := (hQd.div_const _).continuous
    intro z
    exact M09.le_of_forall_notMem_countable
      (f₁ := fun z ↦ ‖Q z / Q η‖ * (1 + dist z η / s) ^ m)
      (f₂ := fun z ↦ C * C * K * r ^ m / δ * Real.exp (ψ z - ψ η))
      (hPc.norm.mul ((continuous_const.add ((continuous_id.dist continuous_const).div_const _)).pow
        m))
      (continuous_const.mul (Real.continuous_exp.comp (hψ.sub continuous_const)))
      S.countable_toSet hoff z
  · intro z hz
    change _ ≤ ‖Q z / Q η‖
    exact peak_of_multiplier_lower hC hR hδ hr hν hh hS hSZ hZη hZne hnormh hQη0 hQη_le z hz


/-! ## Theorem 18, Lemma 21 and Remark 6 -/

/-- **Theorem 18, uniform strong form**: for `ε > 0` and `m ∈ ℕ` there are `C, c, r > 0`
depending only on `(Cd, ε, m)` such that for every doubling weight with constant `Cd` and every
`η` there is an entire `P` with `P(η) = 1`,
`|P(z)| ≤ C e^{ε(φ(z) - φ(η))} (1 + |z - η|/ρ(η))^{-m}` on `ℂ`, and
`|P(z)| ≥ c e^{ε(φ(z) - φ(η))}` on `D^r(η)`. -/
theorem theorem18_strong (Cd : ℝ≥0) (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃ C c r : ℝ, 0 < C ∧ 0 < c ∧ 0 < r ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ η : ℂ, ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P η = 1 ∧
        (∀ z, ‖P z‖ ≤
          C * Real.exp (ε * (φ z - φ η)) / (1 + dist z η / massRadius μ η) ^ m) ∧
        ∀ z ∈ rhoBall μ η r, c * Real.exp (ε * (φ z - φ η)) ≤ ‖P z‖ := by
  obtain ⟨Aε, hAε, hcmp⟩ := massRadius_smul_comparison Cd ε hε
  obtain ⟨Ch, Rh, δh, C₁, κ, hCh, hRh, hδh, -, -, hκ1, H⟩ := theorem17_strong Cd 1 one_pos
  obtain ⟨rm, hrm, hcnt⟩ := exists_countRho_ge Cd C₁ κ hκ1 m
  obtain ⟨K₁, K₂, hK₁, hK₂, hpeak⟩ := peak_of_multiplier Cd Ch Rh δh rm m hCh hRh hδh hrm
  refine ⟨K₁ * Aε ^ m, K₂, δh / (2 * Aε), by positivity, hK₂, by positivity, ?_⟩
  intro φ μ hφ hd η
  have hμ := hφ.isDoublingMeasure hd
  have hφν : IsDoublingWeight (fun z ↦ ε * φ z) (ENNReal.ofReal ε • μ) := hφ.const_mul hε
  have hdν : IsDoublingWith (ENNReal.ofReal ε • μ) Cd := isDoublingWith_smul hd _
  have hν := hφν.isDoublingMeasure hdν
  have hψ : Continuous fun z ↦ ε * φ z :=
    continuous_const.mul (continuousOn_univ.1 hφ.weight.continuousOn)
  obtain ⟨h, hh, hdisj, hsep, hcount⟩ := H (fun z ↦ ε * φ z) _ hφν hdν {η}
    (fun a ha b hb hab ↦ absurd (ha.trans hb.symm) hab)
  have hη : h η ≠ 0 := fun h0 ↦ Set.disjoint_left.1 hdisj h0 rfl
  have hM := hcnt _ hν {w | h w = 0} η (fun t ht ↦ (hcount η t ht).1)
  obtain ⟨T, hTsub, hTcard⟩ := Set.exists_subset_encard_eq hM
  have hTfin : T.Finite := Set.finite_of_encard_eq_coe hTcard
  have hScard : hTfin.toFinset.card = m := by
    have := hTfin.encard_eq_coe_toFinset_card
    rw [hTcard] at this
    exact_mod_cast this.symm
  obtain ⟨P, hPd, hPη, hPup, hPlow⟩ := hpeak _ _ hν hψ h hh η hη hsep hTfin.toFinset hScard
    (fun σ hσ ↦ hTsub ((Set.Finite.mem_toFinset hTfin).1 hσ))
  have hρμη := hμ.massRadius_pos η
  have hρνη := hν.massRadius_pos η
  refine ⟨P, hPd, hPη, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · have hq : 1 + dist z η / massRadius μ η ≤
        Aε * (1 + dist z η / massRadius (ENNReal.ofReal ε • μ) η) := by
      have h1 : dist z η / massRadius μ η ≤
          Aε * (dist z η / massRadius (ENNReal.ofReal ε • μ) η) := by
        rw [mul_div_assoc', div_le_div_iff₀ hρμη hρνη]
        calc dist z η * massRadius (ENNReal.ofReal ε • μ) η
            ≤ dist z η * (Aε * massRadius μ η) :=
              mul_le_mul_of_nonneg_left (hcmp μ hμ η).2 dist_nonneg
          _ = Aε * dist z η * massRadius μ η := by ring
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    calc ‖P z‖ * (1 + dist z η / massRadius μ η) ^ m
        ≤ ‖P z‖ * (Aε * (1 + dist z η / massRadius (ENNReal.ofReal ε • μ) η)) ^ m := by
          gcongr
      _ = Aε ^ m * (‖P z‖ * (1 + dist z η / massRadius (ENNReal.ofReal ε • μ) η) ^ m) := by
          rw [mul_pow]
          ring
      _ ≤ Aε ^ m * (K₁ * Real.exp (ε * φ z - ε * φ η)) :=
          mul_le_mul_of_nonneg_left (hPup z) (by positivity)
      _ = K₁ * Aε ^ m * Real.exp (ε * (φ z - φ η)) := by
          rw [mul_sub]
          ring
  · have hz' : dist z η < δh / 2 * massRadius (ENNReal.ofReal ε • μ) η := by
      have h1 : dist z η < δh / (2 * Aε) * massRadius μ η := hz
      have h2 := (hcmp μ hμ η).1
      calc dist z η < δh / (2 * Aε) * massRadius μ η := h1
        _ = δh / 2 * (Aε⁻¹ * massRadius μ η) := by field_simp
        _ ≤ δh / 2 * massRadius (ENNReal.ofReal ε • μ) η :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    have := hPlow z hz'
    rw [mul_sub]
    exact this

/-- **Theorem 18** (paper, p. 882): peak functions.  Given `ε > 0` and `m ∈ ℕ` there is `C` such
that for every `η` there is an entire `P_η` with `P_η(η) = 1` and
`|P_η(z)| ≤ C e^{ε(φ(z) - φ(η))} / (1 + (|z - η|/ρ(η))^m)`.  (The paper writes `d_φ(z, η)^m`;
by Lemma 4 the two forms are equivalent for statements quantified over all `m`.) -/
theorem theorem18 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (ε : ℝ) (hε : 0 < ε)
    (m : ℕ) :
    ∃ C : ℝ, ∀ η : ℂ, ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P η = 1 ∧
      ∀ z, ‖P z‖ ≤ C * Real.exp (ε * (φ z - φ η)) / (1 + (dist z η / massRadius μ η) ^ m) := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨C, c, r, hC, -, -, H⟩ := theorem18_strong Cd ε hε m
  refine ⟨2 * C, fun η ↦ ?_⟩
  obtain ⟨P, hPd, hPη, hP, -⟩ := H φ μ hφ hd η
  refine ⟨P, hPd, hPη, fun z ↦ (hP z).trans ?_⟩
  set q := dist z η / massRadius μ η
  have hq : 0 ≤ q := div_nonneg dist_nonneg (massRadius_nonneg μ η)
  have hm : 1 + q ^ m ≤ 2 * (1 + q) ^ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · have h1 := pow_add_pow_le zero_le_one hq hm.ne'
      rw [one_pow] at h1
      have h2 : 1 ≤ (1 + q) ^ m := one_le_pow₀ (by linarith)
      linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc C * Real.exp (ε * (φ z - φ η)) * (1 + q ^ m)
      ≤ C * Real.exp (ε * (φ z - φ η)) * (2 * (1 + q) ^ m) := by gcongr
    _ = 2 * C * Real.exp (ε * (φ z - φ η)) * (1 + q) ^ m := by ring

/-- The `F^p_φ` norm of the peak function of `remark6_uniform` is at most `1`
(norm estimate step). -/
private theorem remark6_uniform_norm_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφc : Continuous φ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {z : ℂ} {M : ℕ} {f : ℂ → ℂ} (hfd : Differentiable ℂ f)
    {c₀ CP Cσ' : ℝ} (hc₀ : 0 < c₀) (hCP : 0 < CP) (hCσ' : 1 ≤ Cσ') (hc₀CP : c₀ * CP * Cσ' = 1)
    (hc₀CP1 : c₀ * CP ≤ 1)
    (hfb : ∀ ζ, ‖f ζ‖ * Real.exp (-φ ζ) ≤ c₀ * CP * ((1 + qdist μ z ζ) ^ M)⁻¹)
    (hqb : ∀ ζ, ((1 + qdist μ z ζ) ^ M)⁻¹ ≤ 1)
    (hσM : ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-(M : ℝ))) ∂(sigmaMeasure μ) ≤
      ENNReal.ofReal Cσ') :
    fockNorm φ μ p f ≤ 1 := by
  by_cases hpt : p = ∞
  · simp only [fockNorm, hpt, ↓reduceIte]
    refine iSup_le fun ζ ↦ ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ((hfb ζ).trans ?_)
    calc c₀ * CP * ((1 + qdist μ z ζ) ^ M)⁻¹ ≤ c₀ * CP * 1 :=
          mul_le_mul_of_nonneg_left (hqb ζ) (by positivity)
      _ ≤ 1 := by linarith
  · simp only [fockNorm, hpt, ↓reduceIte]
    have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
    have hp1 : 1 ≤ p.toReal := by
      have := ENNReal.toReal_mono hpt hp
      rwa [ENNReal.toReal_one] at this
    have hp0' : 0 < p.toReal := by linarith
    have hmeas : AEStronglyMeasurable (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ))
        (sigmaMeasure μ) :=
      (hfd.continuous.mul (continuous_ofReal.comp
        (Real.continuous_exp.comp hφc.neg))).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hmeas]
    have hpt' : ∀ ζ, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ p.toReal ≤
        ENNReal.ofReal (c₀ * CP) ^ p.toReal *
          ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-(M : ℝ))) := by
      intro ζ
      have hq0 : 0 ≤ qdist μ z ζ := div_nonneg dist_nonneg (massRadius_nonneg μ z)
      rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
      have h1 : ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ≤ ENNReal.ofReal (c₀ * CP) *
          ENNReal.ofReal (((1 + qdist μ z ζ) ^ M)⁻¹) := by
        rw [← ofReal_norm, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hfb ζ)
      calc ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ p.toReal
          ≤ (ENNReal.ofReal (c₀ * CP) * ENNReal.ofReal (((1 + qdist μ z ζ) ^ M)⁻¹)) ^
              p.toReal := ENNReal.rpow_le_rpow h1 hp0'.le
        _ = ENNReal.ofReal (c₀ * CP) ^ p.toReal *
              ENNReal.ofReal (((1 + qdist μ z ζ) ^ M)⁻¹) ^ p.toReal :=
            ENNReal.mul_rpow_of_nonneg _ _ hp0'.le
        _ ≤ ENNReal.ofReal (c₀ * CP) ^ p.toReal *
              ENNReal.ofReal (((1 + qdist μ z ζ) ^ M)⁻¹) := by
            gcongr
            exact ENNReal.rpow_le_self_of_le_one (ENNReal.ofReal_le_one.2 (hqb ζ)) hp1
    calc (∫⁻ ζ, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ p.toReal ∂(sigmaMeasure μ)) ^ (1 / p.toReal)
        ≤ (ENNReal.ofReal (c₀ * CP) ^ p.toReal * ENNReal.ofReal Cσ') ^ (1 / p.toReal) := by
          gcongr
          calc ∫⁻ ζ, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ p.toReal ∂(sigmaMeasure μ)
              ≤ ∫⁻ ζ, ENNReal.ofReal (c₀ * CP) ^ p.toReal *
                  ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-(M : ℝ))) ∂(sigmaMeasure μ) :=
                lintegral_mono hpt'
            _ = ENNReal.ofReal (c₀ * CP) ^ p.toReal *
                  ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-(M : ℝ))) ∂(sigmaMeasure μ) :=
                lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0'.le
                  ENNReal.ofReal_ne_top)
            _ ≤ ENNReal.ofReal (c₀ * CP) ^ p.toReal * ENNReal.ofReal Cσ' := by
                gcongr
      _ = ENNReal.ofReal (c₀ * CP) * ENNReal.ofReal Cσ' ^ (1 / p.toReal) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hp0'.ne', ENNReal.rpow_one]
      _ ≤ ENNReal.ofReal (c₀ * CP) * ENNReal.ofReal Cσ' ^ (1 : ℝ) := by
          gcongr
          · exact ENNReal.one_le_ofReal.2 hCσ'
          · rw [div_le_one hp0']
            exact hp1
      _ = 1 := by
          rw [ENNReal.rpow_one, ← ENNReal.ofReal_mul (by positivity), hc₀CP, ENNReal.ofReal_one]

/-- **Lemma 21 and Remark 6, uniform form**: one constant `C = C(Cd)` for all doubling weights
with constant `Cd`, all `p ∈ [1, ∞]` and all `z`. -/
theorem remark6_uniform (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ z : ℂ,
        (∀ f : ℂ → ℂ, MemFock φ μ p f →
          ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C * fockNorm φ μ p f) ∧
        ∃ f : ℂ → ℂ, MemFock φ μ p f ∧ fockNorm φ μ p f ≤ 1 ∧ C⁻¹ * Real.exp (φ z) ≤ ‖f z‖ := by
  obtain ⟨m₀, -, hσ⟩ := lemma5b_sigma Cd
  set M := ⌈m₀⌉₊
  obtain ⟨Cσ, -, hσM⟩ := hσ (M : ℝ) (Nat.le_ceil m₀)
  obtain ⟨CP, cP, rP, hCP, -, -, HP⟩ := theorem18_strong Cd 1 one_pos M
  obtain ⟨C₀, hC₀, H₀⟩ := norm_le_fockNorm Cd
  set Cσ' := max 1 Cσ
  have hCσ' : 1 ≤ Cσ' := le_max_left _ _
  set c₀ := (CP * Cσ')⁻¹ with hc₀_def
  have hc₀ : 0 < c₀ := by positivity
  have hc₀CP : c₀ * CP * Cσ' = 1 := by
    rw [hc₀_def]
    field_simp
  refine ⟨max C₀ c₀⁻¹, lt_max_of_lt_left hC₀, fun φ μ hφ hd p hp z ↦ ⟨fun f hf ↦ ?_, ?_⟩⟩
  · refine (H₀ φ μ hφ hd p hp f hf.1 z).trans ?_
    gcongr
    exact le_max_left _ _
  have hμ := hφ.isDoublingMeasure hd
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  obtain ⟨P, hPd, hPz, hPb, -⟩ := HP φ μ hφ hd z
  set f : ℂ → ℂ := fun ζ ↦ ((c₀ * Real.exp (φ z) : ℝ) : ℂ) * P ζ with hf_def
  have hfd : Differentiable ℂ f := (differentiable_const _).mul hPd
  have hnf : ∀ ζ, ‖f ζ‖ = c₀ * Real.exp (φ z) * ‖P ζ‖ := fun ζ ↦ by
    rw [hf_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  -- the pointwise bound `|f| e^{-φ} ≤ c₀ C_P (1 + |ζ - z|/ρ(z))^{-M}`
  have hfb : ∀ ζ, ‖f ζ‖ * Real.exp (-φ ζ) ≤ c₀ * CP * ((1 + qdist μ z ζ) ^ M)⁻¹ := by
    intro ζ
    have hb := hPb ζ
    have hq : dist ζ z / massRadius μ z = qdist μ z ζ := by rw [qdist, dist_comm]
    rw [hq, one_mul] at hb
    have hpos : 0 < (1 + qdist μ z ζ) ^ M := by
      have := div_nonneg (dist_nonneg (x := z) (y := ζ)) (massRadius_nonneg μ z)
      rw [← qdist] at this
      positivity
    rw [hnf]
    calc c₀ * Real.exp (φ z) * ‖P ζ‖ * Real.exp (-φ ζ)
        ≤ c₀ * Real.exp (φ z) * (CP * Real.exp (φ ζ - φ z) / (1 + qdist μ z ζ) ^ M) *
            Real.exp (-φ ζ) := by gcongr
      _ = c₀ * CP * ((1 + qdist μ z ζ) ^ M)⁻¹ := by
          rw [Real.exp_sub, Real.exp_neg]
          field_simp
  have hqb : ∀ ζ, ((1 + qdist μ z ζ) ^ M)⁻¹ ≤ 1 := fun ζ ↦ by
    have := div_nonneg (dist_nonneg (x := z) (y := ζ)) (massRadius_nonneg μ z)
    rw [← qdist] at this
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hc₀CP1 : c₀ * CP ≤ 1 := by
    have : c₀ * CP * 1 ≤ c₀ * CP * Cσ' := mul_le_mul_of_nonneg_left hCσ' (by positivity)
    linarith
  have hnorm : fockNorm φ μ p f ≤ 1 :=
    remark6_uniform_norm_le hφc hp hfd hc₀ hCP hCσ' hc₀CP hc₀CP1 hfb hqb
      (((hσM μ hμ z).1).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
  refine ⟨f, ⟨hfd, hnorm.trans_lt ENNReal.one_lt_top⟩, hnorm, ?_⟩
  rw [hnf, hPz, norm_one, mul_one]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc (max C₀ c₀⁻¹)⁻¹ ≤ (c₀⁻¹)⁻¹ := inv_anti₀ (by positivity) (le_max_right _ _)
    _ = c₀ := inv_inv c₀

/-- **Lemma 21 and Remark 6** (paper, p. 886): for every `p ∈ [1, ∞]`,
`sup {|f(z)| : ‖f‖_{F^p_φ} ≤ 1} ≃ e^{φ(z)}`.  (For `p = 2` the left side is `√K_φ(z,z)`, so this
is Lemma 21, `K_φ(z,z) ≃ e^{2φ(z)}`.) -/
theorem remark6 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
      (∀ f : ℂ → ℂ, MemFock φ μ p f →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C * fockNorm φ μ p f) ∧
      ∃ f : ℂ → ℂ, MemFock φ μ p f ∧ fockNorm φ μ p f ≤ 1 ∧ C⁻¹ * Real.exp (φ z) ≤ ‖f z‖ := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨C, hC, H⟩ := remark6_uniform Cd
  exact ⟨C, hC, H φ μ hφ hd p hp⟩

end MMO
