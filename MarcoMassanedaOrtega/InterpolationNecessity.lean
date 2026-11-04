import MarcoMassanedaOrtega.NoSampInt
import MarcoMassanedaOrtega.SamplingNecessity
import MarcoMassanedaOrtega.Transfer
import MarcoMassanedaOrtega.Local

/-!
# M18 — Necessary conditions for interpolation (paper, §8, pp. 908–910)

Blueprint: `blueprint/M18_InterpolationNecessity.md`.

* Theorem 44 (`theorem44`) and its extension to all `p` (`upperDensity_le_of_isInterpolating`):
  `Λ ∈ Int F^p_φ ⇒ D⁺(Λ) ≤ 1/2π`, for general doubling weights.
* Lemmas 45 and 46 (`lemma45`, `lemma46`), **corrected** (NOTEBOOK): the paper vanishes on
  `D^{1/ε}(z_k)` and claims `#Σ ∩ D^{1/ε}(z) ≤ C` uniformly in `ε` for a net `Σ` of density
  `ε/π`, which is false (`≈ 1/(πε)` points for `φ = |z|²`).  Here the vanishing radius `R` is
  fixed and the auxiliary sequence `Γ` (the paper's `Σ`) is sparse at scale `R`; the constant of
  Lemma 45 does not depend on `Γ` or `R`.  Lemma 33 (M13, cluster form) is used only for the
  bounded cluster `{z_k} ∪ {c_j}`; the at most `N` points of `Γ ∩ D̄^R(z_k)` are killed by
  explicit linear factors.
* `exists_sparse_avoiding`: the auxiliary sequence (a net is not needed).
* `interpolation_necessity`: the strict inequality `D⁺(Λ) < 1/2π` (necessity in Theorem B), for
  regular weights (Lemma 33 is only available in that class).

All statements are proved in the blueprint; proofs here are `sorry`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Densities and sparse sets -/

/-- Superadditivity of the densities on a disjoint union:
`D⁺(Λ) + D⁻(Γ) ≤ D⁺(Λ ∪ Γ)`. -/
theorem upperDensity_add_lowerDensity_le (μ : Measure ℂ) {Λ Γ : Set ℂ} (h : Disjoint Λ Γ) :
    upperDensity μ Λ + lowerDensity μ Γ ≤ upperDensity μ (Λ ∪ Γ) := by
  set a : ℝ → ℝ≥0∞ := fun r ↦ ⨆ z, densityQuot μ Λ r z with ha
  set b : ℝ → ℝ≥0∞ := fun r ↦ ⨅ z, densityQuot μ Γ r z with hb
  set u : ℝ → ℝ≥0∞ := fun r ↦ ⨆ z, densityQuot μ (Λ ∪ Γ) r z with hu
  have hq : ∀ r z, densityQuot μ (Λ ∪ Γ) r z = densityQuot μ Λ r z + densityQuot μ Γ r z := by
    intro r z
    simp only [densityQuot]
    rw [union_inter_distrib_right,
      Set.encard_union_eq (h.mono inter_subset_left inter_subset_left), ENat.toENNReal_add,
      ENNReal.add_div]
  have hab : ∀ r, a r + b r ≤ u r := by
    intro r
    rw [ha, hb, hu, ENNReal.iSup_add]
    exact iSup_mono fun z ↦ (hq r z).symm ▸ add_le_add le_rfl (iInf_le _ z)
  change limsup a atTop + liminf b atTop ≤ limsup u atTop
  refine (le_limsup_iff (by isBoundedDefault) (by isBoundedDefault)).2 fun y hy ↦ ?_
  rcases eq_or_ne (limsup a atTop) 0 with h0 | h0
  · rw [h0, zero_add] at hy
    exact ((eventually_lt_of_lt_liminf hy).mono fun r hr ↦
      hr.trans_le (le_add_self.trans (hab r))).frequently
  rcases eq_or_ne (liminf b atTop) 0 with h1 | h1
  · rw [h1, add_zero] at hy
    exact (frequently_lt_of_lt_limsup (h := hy)).mono fun r hr ↦
      hr.trans_le (le_self_add.trans (hab r))
  obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := ENNReal.exists_lt_add_of_lt_add hy h0 h1
  exact ((frequently_lt_of_lt_limsup (h := hy₁)).and_eventually
    (eventually_lt_of_lt_liminf hy₂)).mono fun r hr ↦
      hy.trans ((ENNReal.add_lt_add hr.1 hr.2).trans_le (hab r))

/-- A sufficiently separated set has at most one point in each disc `D̄^R(z)`. -/
theorem encard_inter_rhoClosedBall_le_one (Cd : ℝ≥0) (R : ℝ) :
    ∃ R' : ℝ, 0 < R' ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ Γ : Set ℂ,
      IsRhoSeparatedWith μ R' Γ → ∀ z : ℂ, (Γ ∩ rhoClosedBall μ z R).encard ≤ 1 := by
  obtain ⟨A, δ, η, hA, -, -, hη, hcomp⟩ := massRadius_comparison Cd
  set Rp := max R 0 with hRpdef
  have hRp : 0 ≤ Rp := le_max_right _ _
  set K := 2 * Rp * A * (1 + Rp) ^ η with hKdef
  have hK : 0 ≤ K := by positivity
  refine ⟨K + 1, by positivity, fun μ hμ Γ hΓ z ↦ ?_⟩
  rw [Set.encard_le_one_iff]
  intro a b ha hb
  by_contra hab
  have hρz := hμ.massRadius_pos z
  have hρa := hμ.massRadius_pos a
  have hda : dist a z ≤ R * massRadius μ z := ha.2
  have hdb : dist b z ≤ R * massRadius μ z := hb.2
  have hRR : R * massRadius μ z ≤ Rp * massRadius μ z :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hρz.le
  have hq : qdist μ z a ≤ Rp := by
    rw [qdist, div_le_iff₀ hρz, dist_comm]
    exact hda.trans hRR
  have h1 : massRadius μ z ≤ A * massRadius μ a * (1 + Rp) ^ η :=
    (hcomp μ hμ z a).2.trans (by
      have hq0 : 0 ≤ qdist μ z a := div_nonneg dist_nonneg hρz.le
      gcongr)
  have hab' : dist a b ≤ 2 * Rp * massRadius μ z := by
    have := dist_triangle a z b
    rw [dist_comm z b] at this
    linarith
  have h2 : dist a b ≤ K * massRadius μ a := by
    calc dist a b ≤ 2 * Rp * massRadius μ z := hab'
      _ ≤ 2 * Rp * (A * massRadius μ a * (1 + Rp) ^ η) := by gcongr
      _ = K * massRadius μ a := by rw [hKdef]; ring
  have h3 : (K + 1) * massRadius μ a ≤ dist a b :=
    ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))).trans (hΓ a ha.1 b hb.1 hab)
  nlinarith

/-- **The auxiliary sequence of §8.**  Given a `δ`-separated `Λ`, there is `δ' > 0` such that for
every `R` there is a sequence `Γ`, disjoint from `Λ`, `R`-separated, of positive lower density,
with `Λ ∪ Γ` `δ'`-separated; `δ'` does not depend on `R`.  (The paper uses a net for `2εφ`.)
The proof gives `δ' = min(δ, 1/(12 N₀ + 13))`, where `N₀ = ⌊C₀⌋₊` and `C₀` is the constant of
`countRho_le Cd δ` at radius `1` (blueprint M18 §4.3). -/
theorem exists_sparse_avoiding {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ) (hΛ : IsRhoSeparatedWith μ δ Λ) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ R : ℝ, ∃ Γ : Set ℂ, Disjoint Λ Γ ∧
      IsRhoSeparatedWith μ δ' (Λ ∪ Γ) ∧ IsRhoSeparatedWith μ R Γ ∧ 0 < lowerDensity μ Γ := sorry

/-! ## The non-strict inequality -/

/-- `(1 + c) · (1/2π) = 1/2π + c/2π`. -/
private theorem ofReal_one_add_mul_criticalDensity {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal (1 + c) * criticalDensity =
      criticalDensity + ENNReal.ofReal (c / (2 * Real.pi)) := by
  unfold criticalDensity
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- **Theorem 44** (p. 908): if `Λ ∈ Int F²_φ` then `D⁺_{Δφ}(Λ) ≤ 1/2π` (general doubling
weights). -/
theorem theorem44 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hΛ : IsInterpolating φ μ 2 Λ) : upperDensity μ Λ ≤ criticalDensity := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  set ε : ℝ := Real.pi * η with hεdef
  have hε : 0 < ε := mul_pos Real.pi_pos (by exact_mod_cast hη)
  have h₂ : (0 : ℝ) < 1 + 2 * ε := by linarith
  have hφ₂ := hφ.const_mul h₂
  have hμ₂ : IsDoublingMeasure (ENNReal.ofReal (1 + 2 * ε) • μ) Cd :=
    hμ.smul (ENNReal.ofReal_pos.2 h₂).ne' ENNReal.ofReal_ne_top
  -- the net `S` for `(1 + 2ε)φ`
  obtain ⟨S, hS⟩ := exists_isNet hφ₂
  have hSd := (lemma37 hφ₂ hS).1
  obtain ⟨g, C, R, δ, -, hδ, hg, hgS⟩ := hS.exists_multiplier
  have hSsep : IsRhoSeparated (ENNReal.ofReal (1 + 2 * ε) • μ) S := hgS ▸ hg.isRhoSeparated hδ
  -- `S` is sampling for `(1 - ε')(1 + 2ε)φ = (1 + ε)φ`
  set ε' : ℝ := ε / (1 + 2 * ε) with hε'def
  have hε' : 0 < ε' := div_pos hε h₂
  have hε'1 : ε' < 1 := (div_lt_one h₂).2 (by linarith)
  have h1ε' : 0 < 1 - ε' := by linarith
  have hsamp := (lemma38 hφ₂ hS hε' one_le_two).2 hε'1
  have hsep' : IsRhoSeparated (ENNReal.ofReal (1 - ε') • ENNReal.ofReal (1 + 2 * ε) • μ) S :=
    (isRhoSeparated_smul_iff hμ₂ h1ε' S).2 hSsep
  have hkey : (1 - ε') * (1 + 2 * ε) = 1 + ε := by
    rw [hε'def]
    field_simp
    ring
  have hc : (1 : ℝ) < 1 + ε := by linarith
  obtain ⟨A, δ', -, hδ', -, hcount⟩ := lemma40_general hφ hc
    (fun z ↦ by rw [← mul_assoc, hkey])
    (by rw [smul_smul, ← ENNReal.ofReal_mul h1ε'.le, hkey]) hΛ hsamp hsep'
  have hle := (density_le_of_countRho_le hμ hδ' fun z t ht ↦ (hcount z t ht).1).2
  -- `D⁺_μ(S) = (1 + 2ε) / 2π`
  rw [upperDensity_smul hμ h₂ S] at hSd
  have hD : upperDensity μ S = ENNReal.ofReal (1 + 2 * ε) * criticalDensity := by
    rw [← hSd, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 h₂).ne'
      ENNReal.ofReal_ne_top, one_mul]
  rw [hD, ofReal_one_add_mul_criticalDensity (by positivity)] at hle
  refine hle.trans_eq ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 2
  rw [hεdef]
  field_simp

/-- **Theorem 44 for every `p`** (p. 908, "by Theorem 35 it is enough to consider `p = 2`"):
`Λ ∈ Int F^p_φ ⇒ D⁺_{Δφ}(Λ) ≤ 1/2π`, `1 ≤ p ≤ ∞` (general doubling weights). -/
theorem upperDensity_le_of_isInterpolating {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ}
    (hΛ : IsInterpolating φ μ p Λ) : upperDensity μ Λ ≤ criticalDensity := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  set ε : ℝ := 2 * Real.pi * η with hεdef
  have hε : 0 < ε := mul_pos (by positivity) (by exact_mod_cast hη)
  have h₁ : (0 : ℝ) < 1 + ε := by linarith
  have h44 := theorem44 (hφ.const_mul h₁) (theorem35 φ μ hφ ε hε p 2 hp one_le_two Λ hΛ)
  rw [upperDensity_smul hμ h₁, ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.2 h₁).ne'
    ENNReal.ofReal_ne_top, ofReal_one_add_mul_criticalDensity hε.le] at h44
  refine h44.trans_eq ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 2
  rw [hεdef]
  field_simp

/-! ## Lemmas 45 and 46 (corrected) -/

/-- **Lemma 45** (p. 909), corrected.  Let `Λ ∈ Int F^p_φ`, `δ > 0` and `m, N ∈ ℕ`.  There is `C`
such that for every `Γ` and `R` with `Z = Λ ∪ Γ` `δ`-separated, and every `z_k ∈ Z` with
`#(Γ ∩ D̄^R(z_k)) ≤ N`, there is `f_k ∈ F^∞_φ` with
(a) `f_k(z_k) = 1`; (b) `f_k = 0` on `Λ ∖ {z_k}` and on `(Γ ∩ D̄^R(z_k)) ∖ {z_k}`;
(c) `|f_k(z)| ≤ C e^{φ(z) - φ(z_k)} (1 + |z - z_k|/ρ(z_k))^{-m}`; (d) `‖f_k‖_{F^∞} ≤ C e^{-φ(z_k)}`.
The constant does not depend on `Γ`, `R` or `z_k`. -/
theorem lemma45 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {Λ : Set ℂ} (hΛ : IsInterpolating φ (densityMeasure w) p Λ) {δ : ℝ}
    (hδ : 0 < δ) (m N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Γ : Set ℂ) (R : ℝ), IsRhoSeparatedWith (densityMeasure w) δ (Λ ∪ Γ) →
      ∀ zk ∈ Λ ∪ Γ, (Γ ∩ rhoClosedBall (densityMeasure w) zk R).encard ≤ N →
        ∃ f : ℂ → ℂ, MemFock φ (densityMeasure w) ∞ f ∧ f zk = 1 ∧
          (∀ a ∈ Λ, a ≠ zk → f a = 0) ∧
          (∀ a ∈ Γ ∩ rhoClosedBall (densityMeasure w) zk R, a ≠ zk → f a = 0) ∧
          fockNorm φ (densityMeasure w) ∞ f ≤ ENNReal.ofReal (C * Real.exp (-φ zk)) ∧
          ∀ z, ‖f z‖ ≤
            C * Real.exp (φ z - φ zk) * (1 + qdist (densityMeasure w) zk z) ^ (-(m : ℝ)) := sorry

/-- **Lemma 46** (p. 909), corrected: `Z = Λ ∪ Γ ∈ Int F^∞_φ` (same `φ`, NOTEBOOK) as soon as
`Z` is `δ`-separated and `Γ` is sparse at a scale `R` that depends only on `Λ`, `δ`, `N`. -/
theorem lemma46 {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hφ : IsRegularWeight φ w Cd K) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {Λ : Set ℂ} (hΛ : IsInterpolating φ (densityMeasure w) p Λ) {δ : ℝ}
    (hδ : 0 < δ) (N : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ Γ : Set ℂ, IsRhoSeparatedWith (densityMeasure w) δ (Λ ∪ Γ) →
      (∀ z ∈ Λ ∪ Γ, (Γ ∩ rhoClosedBall (densityMeasure w) z R).encard ≤ N) →
      IsInterpolating φ (densityMeasure w) ∞ (Λ ∪ Γ) := sorry

/-! ## The strict inequality -/

/-- **Necessity in Theorem B** for regular weights (pp. 908–910): if `Λ ∈ Int F^p_φ`,
`1 ≤ p ≤ ∞`, then `D⁺_{Δφ}(Λ) < 1/2π`. -/
theorem interpolation_necessity {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ}
    (hΛ : IsInterpolating φ (densityMeasure w) p Λ) :
    upperDensity (densityMeasure w) Λ < criticalDensity := by
  have hμ : IsDoublingMeasure (densityMeasure w) Cd :=
    hφ.doublingWeight.isDoublingMeasure hφ.doublingWith
  obtain ⟨δΛ, hδΛ, hΛsep⟩ := (isRhoSeparated_iff _ _).1 (lemma27a hφ.doublingWeight hp hΛ)
  obtain ⟨δ', hδ', hsparse⟩ := exists_sparse_avoiding hμ hδΛ hΛsep
  obtain ⟨R, -, h46⟩ := lemma46 hφ hp hΛ hδ' 1
  obtain ⟨R', -, hR'⟩ := encard_inter_rhoClosedBall_le_one Cd R
  obtain ⟨Γ, hdisj, hsepZ, hsepΓ, hlow⟩ := hsparse R'
  have hZ := h46 Γ hsepZ fun z _ ↦ by exact_mod_cast hR' _ hμ Γ hsepΓ z
  have hadd := (upperDensity_add_lowerDensity_le _ hdisj).trans
    (upperDensity_le_of_isInterpolating hφ.doublingWeight le_top hZ)
  by_contra hcon
  have hlt := ENNReal.lt_add_right (a := criticalDensity) ENNReal.ofReal_ne_top hlow.ne'
  exact absurd (hlt.trans_le ((add_le_add (not_lt.1 hcon) le_rfl).trans hadd)) (lt_irrefl _)

end MMO
