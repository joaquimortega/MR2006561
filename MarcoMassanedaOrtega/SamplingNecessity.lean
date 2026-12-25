/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Nets

/-!
# M16 — Necessary conditions for sampling (paper, §6, pp. 903–905)

Blueprint: `blueprint/M16_SamplingNecessity.md`.

* **Lemma 40** by a dimension argument instead of the trace argument of [OS, Lemma 4]
  (`lemma40_general`): if `I ∈ Int F²_{ψ₁}` and `S ∈ Samp F²_{ψ₂}` is `ρ`-separated, with
  `ψ₂ = c ψ₁`, `c > 1`, then `#(I ∩ D̄^t(z)) ≤ #(S ∩ D̄^{t + A(1+t)^{1-δ}}(z))` for all `z` and
  `t ≥ 0`, with discs measured with the `ρ` of either weight.  The printed form is `lemma40`.
* Comparison of densities from a counting inequality with an `o(t)` loss in the radius
  (`density_le_of_countRho_le`, Lemma 11; used by M18), and Lemma 40 in density form for regular
  weights (`lemma40_density`).
* **Theorem 39** (`theorem39`): `D⁻_{Δφ}(Λ) ≥ 1/2π` for `ρ`-separated `Λ ∈ Samp F²_φ`, general
  doubling weights.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Auxiliary lemmas for Lemma 40 -/

/-- `‖v|Λ‖²_{ℓ²_φ} = ∑_{a ∈ Λ} (|v(a)| e^{-φ(a)})²`. -/
private theorem seqNorm_two_sq (φ : ℂ → ℝ) (Λ : Set ℂ) (v : ℂ → ℂ) :
    seqNorm φ 2 Λ v ^ 2 = ∑' a : Λ, ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ^ 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [seqNorm, ENNReal.ofNat_ne_top, ↓reduceIte, h2, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- `‖∑ f_i‖_{F^p_φ} ≤ ∑ ‖f_i‖_{F^p_φ}` for finite sums (`1 ≤ p`). -/
private theorem fockNorm_finset_sum_le {ψ : ℂ → ℝ} {ν : Measure ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) :
    fockNorm ψ ν p (fun z ↦ ∑ i ∈ s, f i z) ≤ ∑ i ∈ s, fockNorm ψ ν p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : fockNorm ψ ν p (fun _ ↦ 0) = 0 := by
      simpa using fockNorm_const_mul ψ ν p 0 (fun _ ↦ (0 : ℂ))
    simpa using this.le
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (fockNorm_add_le ν hp (f a) fun z ↦ ∑ i ∈ s, f i z).trans (add_le_add le_rfl ih)

/-- A set all of whose finite subsets have at most `n` elements has at most `n` elements. -/
private theorem encard_le_of_forall_finset {s : Set ℂ} {n : ℕ}
    (h : ∀ u : Finset ℂ, ↑u ⊆ s → u.card ≤ n) : s.encard ≤ n := by
  by_contra hlt
  have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ s.encard := by
    rw [Nat.cast_add, Nat.cast_one]; exact Order.add_one_le_of_lt (not_le.1 hlt)
  obtain ⟨u, hu, hcard⟩ := Set.exists_subset_encard_eq h1
  have hfin := Set.finite_of_encard_eq_coe hcard
  have := h hfin.toFinset (by simpa using hu)
  rw [hfin.encard_eq_coe_toFinset_card, Nat.cast_inj] at hcard
  omega

/-- The tail estimate in the dimension argument: the `ℓ²` norm of `F` on `S` is at most
`R` times its norm on `I₀`, if `F` vanishes on `S₀` and the pointwise bound `hsq` holds. -/
private theorem card_le_card_of_tail_tail {ψ : ℂ → ℝ} {S : Set ℂ} {K : ℂ → ℂ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) {I₀ S₀ : Finset ℂ} {F : ℂ → ℂ}
    (hK0 : ∀ i ∈ I₀, ∀ z, 0 ≤ K i z) (hFS : ∀ s ∈ S₀, F s = 0)
    (hsq : ∀ s ∈ S, s ∉ S₀ → (‖F s‖ * Real.exp (-ψ s)) ^ 2 ≤
      R * ∑ i ∈ I₀, (‖F i‖ * Real.exp (-ψ i)) ^ 2 * K i s)
    (hcol : ∀ i ∈ I₀, ∑' s : S, (if (s : ℂ) ∈ S₀ then 0 else ENNReal.ofReal (K i s)) ≤
      ENNReal.ofReal R) :
    seqNorm ψ 2 S F ^ 2 ≤ ENNReal.ofReal R ^ 2 * seqNorm ψ 2 (↑I₀) F ^ 2 := by
  classical
  set x : ℂ → ℝ := fun a ↦ ‖F a‖ * Real.exp (-ψ a)
  have hx0 : ∀ a, 0 ≤ x a := fun a ↦ by positivity
  rw [seqNorm_two_sq, seqNorm_two_sq]
  have hfin : ∑' a : (↑I₀ : Set ℂ), ENNReal.ofReal (‖F a‖ * Real.exp (-ψ a)) ^ 2 =
      ∑ i ∈ I₀, ENNReal.ofReal (x i ^ 2) := by
    rw [Finset.tsum_subtype' I₀ (fun a ↦ ENNReal.ofReal (‖F a‖ * Real.exp (-ψ a)) ^ 2)]
    exact Finset.sum_congr rfl fun i _ ↦ (ENNReal.ofReal_pow (hx0 i) 2).symm
  rw [hfin]
  calc ∑' s : S, ENNReal.ofReal (‖F s‖ * Real.exp (-ψ s)) ^ 2
      ≤ ∑' s : S, ENNReal.ofReal R * ∑ i ∈ I₀, ENNReal.ofReal (x i ^ 2) *
          (if (s : ℂ) ∈ S₀ then 0 else ENNReal.ofReal (K i s)) := by
        refine tsum_le_tsum fun s ↦ ?_
        by_cases hs : (s : ℂ) ∈ S₀
        · rw [hFS s hs]; simp
        · simp only [hs, ↓reduceIte]
          rw [← ENNReal.ofReal_pow (by positivity)]
          calc ENNReal.ofReal ((‖F s‖ * Real.exp (-ψ s)) ^ 2)
              ≤ ENNReal.ofReal (R * ∑ i ∈ I₀, x i ^ 2 * K i s) :=
                ENNReal.ofReal_le_ofReal (hsq s s.property hs)
            _ = _ := by
              rw [ENNReal.ofReal_mul hR, ENNReal.ofReal_sum_of_nonneg
                (fun i hi ↦ mul_nonneg (sq_nonneg _) (hK0 i hi s))]
              congr 1
              exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (sq_nonneg _)
    _ = ENNReal.ofReal R * ∑ i ∈ I₀, ENNReal.ofReal (x i ^ 2) *
          ∑' s : S, (if (s : ℂ) ∈ S₀ then 0 else ENNReal.ofReal (K i s)) := by
        rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun i _ ↦ CompleteLattice.summable)]
        simp only [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal R * ∑ i ∈ I₀, ENNReal.ofReal (x i ^ 2) * ENNReal.ofReal R := by
        gcongr with i hi
        exact hcol i hi
    _ = ENNReal.ofReal R ^ 2 * ∑ i ∈ I₀, ENNReal.ofReal (x i ^ 2) := by
        rw [← Finset.sum_mul]; ring

/-- The contraction argument of the dimension argument: if `‖F|S‖² ≤ R² ‖F|I₀‖²`, `B L R < 1`,
`‖F|I₀‖ ≤ B ‖F‖` and `‖F‖ ≤ L ‖F|S‖`, then `F` vanishes on `I₀`. -/
private theorem card_le_card_of_tail_contract {ψ : ℂ → ℝ} {ν : Measure ℂ} {S : Set ℂ} {T : Set ℂ}
    {B L : ℝ≥0} {R : ℝ} {F : ℂ → ℂ} (hsmall : (B : ℝ) * L * R < 1)
    (hFmem : MemFock ψ ν 2 F) (hI₀I : seqNorm ψ 2 T F ≤ B * fockNorm ψ ν 2 F)
    (hSam : fockNorm ψ ν 2 F ≤ L * seqNorm ψ 2 S F)
    (htail : seqNorm ψ 2 S F ^ 2 ≤ ENNReal.ofReal R ^ 2 * seqNorm ψ 2 T F ^ 2) :
    seqNorm ψ 2 T F = 0 := by
  have hXt : seqNorm ψ 2 T F ^ 2 ≠ ∞ :=
    ENNReal.pow_ne_top (hI₀I.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hFmem.2)).ne
  have hy : (B : ℝ≥0∞) * L * ENNReal.ofReal R = ENNReal.ofReal ((B : ℝ) * L * R) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  have hθ : ((B : ℝ≥0∞) * L * ENNReal.ofReal R) ^ 2 < 1 := by
    rw [hy]
    exact pow_lt_one₀ bot_le (ENNReal.ofReal_lt_one.2 hsmall) two_ne_zero
  have hX : seqNorm ψ 2 T F ^ 2 ≤
      seqNorm ψ 2 T F ^ 2 * ((B : ℝ≥0∞) * L * ENNReal.ofReal R) ^ 2 :=
    calc seqNorm ψ 2 T F ^ 2 ≤ ((B : ℝ≥0∞) * (L * seqNorm ψ 2 S F)) ^ 2 := by
          gcongr
          exact hI₀I.trans (mul_le_mul_right (hSam) _)
      _ = (B : ℝ≥0∞) ^ 2 * L ^ 2 * seqNorm ψ 2 S F ^ 2 := by ring
      _ ≤ (B : ℝ≥0∞) ^ 2 * L ^ 2 * (ENNReal.ofReal R ^ 2 * seqNorm ψ 2 T F ^ 2) := by
          gcongr
      _ = _ := by ring
  have hX0 : seqNorm ψ 2 T F ^ 2 = 0 := by
    by_contra h0
    have := ENNReal.mul_lt_mul_right h0 hXt hθ
    rw [mul_one] at this
    exact absurd hX (not_le.2 this)
  exact (pow_eq_zero_iff two_ne_zero).1 hX0

/-- **The dimension argument** (core of Lemma 40).  Let `g_a ∈ F²_ψ`, `a ∈ I`, satisfy
`g_a(b) = δ_{ab}` on `I` and `|g_a(z)| e^{-ψ(z)} ≤ e^{-ψ(a)} K(a, z)`, let `I` satisfy the Bessel
inequality with constant `B` and `S` the sampling inequality with constant `L`.  If, for finite
`I₀ ⊆ I` and `S₀`, the kernel `K` restricted to `I₀ × (S ∖ S₀)` has row and column sums at most
`R` with `B L R < 1`, then `#I₀ ≤ #S₀`: the map `(a_i)_{i ∈ I₀} ↦ (∑ a_i g_i(s))_{s ∈ S₀}` is
injective. -/
private theorem card_le_card_of_tail {ψ : ℂ → ℝ} {ν : Measure ℂ} {I S : Set ℂ}
    {g : ℂ → ℂ → ℂ} {K : ℂ → ℂ → ℝ} {B L : ℝ≥0} {R : ℝ}
    (hmem : ∀ a ∈ I, MemFock ψ ν 2 (g a))
    (hdelta : ∀ a ∈ I, ∀ b ∈ I, g a b = if a = b then 1 else 0)
    (hbound : ∀ a ∈ I, ∀ z, ‖g a z‖ * Real.exp (-ψ z) ≤ Real.exp (-ψ a) * K a z)
    (hBes : ∀ f, MemFock ψ ν 2 f → seqNorm ψ 2 I f ≤ B * fockNorm ψ ν 2 f)
    (hSam : ∀ f, MemFock ψ ν 2 f → fockNorm ψ ν 2 f ≤ L * seqNorm ψ 2 S f)
    (hR : 0 ≤ R) (hsmall : (B : ℝ) * L * R < 1)
    (I₀ S₀ : Finset ℂ) (hI₀ : ↑I₀ ⊆ I)
    (hrow : ∀ s ∈ S, s ∉ S₀ → ∑ i ∈ I₀, K i s ≤ R)
    (hcol : ∀ i ∈ I₀, ∑' s : S, (if (s : ℂ) ∈ S₀ then 0 else ENNReal.ofReal (K i s)) ≤
      ENNReal.ofReal R) :
    I₀.card ≤ S₀.card := by
  classical
  have hK0 : ∀ a ∈ I, ∀ z, 0 ≤ K a z := fun a ha z ↦
    (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).1
      ((mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (hbound a ha z))
  let M : Matrix S₀ I₀ ℂ := fun s i ↦ g i s
  have hinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    set F : ℂ → ℂ := fun z ↦ ∑ i : I₀, b i * g i z with hF
    have hFS : ∀ s ∈ S₀, F s = 0 := by
      intro s hs
      have : ∑ i : I₀, g i s * b i = 0 := congrFun hb ⟨s, hs⟩
      rw [hF, ← this]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hFI : ∀ j : I₀, F j = b j := by
      intro j
      change ∑ i : I₀, b i * g i j = b j
      rw [Finset.sum_eq_single j]
      · simp [hdelta j (hI₀ j.property) j (hI₀ j.property)]
      · intro i _ hij
        have hne : (i : ℂ) ≠ j := fun h ↦ hij (Subtype.ext h)
        simp [hdelta i (hI₀ i.property) j (hI₀ j.property), hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hFmem : MemFock ψ ν 2 F := by
      refine ⟨Differentiable.fun_sum fun i _ ↦ (hmem i (hI₀ i.property)).1.const_mul (b i), ?_⟩
      refine (fockNorm_finset_sum_le (by norm_num) _ _).trans_lt (ENNReal.sum_lt_top.2 ?_)
      intro i _
      rw [fockNorm_const_mul]
      exact ENNReal.mul_lt_top eNorm_lt_top (hmem i (hI₀ i.property)).2
    set x : ℂ → ℝ := fun a ↦ ‖F a‖ * Real.exp (-ψ a) with hx
    have hpt : ∀ s, ‖F s‖ * Real.exp (-ψ s) ≤ ∑ i ∈ I₀, x i * K i s := by
      intro s
      calc ‖F s‖ * Real.exp (-ψ s) ≤ (∑ i : I₀, ‖b i‖ * ‖g i s‖) * Real.exp (-ψ s) := by
            gcongr
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            simp only [norm_mul]
        _ = ∑ i : I₀, ‖b i‖ * (‖g i s‖ * Real.exp (-ψ s)) := by
            rw [Finset.sum_mul]; simp only [mul_assoc]
        _ ≤ ∑ i : I₀, ‖b i‖ * (Real.exp (-ψ i) * K i s) := by
            exact Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hbound i (hI₀ i.property) s) (norm_nonneg _)
        _ = ∑ i : I₀, x i * K i s := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [hx, hFI i]; ring
        _ = ∑ i ∈ I₀, x i * K i s := Finset.sum_coe_sort I₀ (fun i ↦ x i * K i s)
    have hsq : ∀ s ∈ S, s ∉ S₀ →
        (‖F s‖ * Real.exp (-ψ s)) ^ 2 ≤ R * ∑ i ∈ I₀, x i ^ 2 * K i s := by
      intro s hs hs0
      have hK : ∀ i ∈ I₀, 0 ≤ K i s := fun i hi ↦ hK0 i (hI₀ hi) s
      calc (‖F s‖ * Real.exp (-ψ s)) ^ 2 ≤ (∑ i ∈ I₀, x i * K i s) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (hpt s) 2
        _ ≤ (∑ i ∈ I₀, K i s) * ∑ i ∈ I₀, x i ^ 2 * K i s :=
            Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ hK
              (fun i hi ↦ mul_nonneg (sq_nonneg _) (hK i hi)) (fun i _ ↦ le_of_eq (by ring))
        _ ≤ R * ∑ i ∈ I₀, x i ^ 2 * K i s :=
            mul_le_mul_of_nonneg_right (hrow s hs hs0)
              (Finset.sum_nonneg fun i hi ↦ mul_nonneg (sq_nonneg _) (hK i hi))
    have htail := card_le_card_of_tail_tail hR (fun i hi z ↦ hK0 i (hI₀ hi) z) hFS
      hsq hcol
    have hI₀I : seqNorm ψ 2 (↑I₀) F ≤ B * fockNorm ψ ν 2 F :=
      (seqNorm_mono hI₀ F).trans (hBes F hFmem)
    have hs0 : seqNorm ψ 2 (↑I₀) F = 0 :=
      card_le_card_of_tail_contract hsmall hFmem hI₀I (hSam F hFmem) htail
    rw [seqNorm_eq_zero_iff (by norm_num)] at hs0
    funext j
    rw [← hFI j]
    exact hs0 j (Finset.mem_coe.2 j.property)
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fintype_fun_eq_card] using this

/-- (E''') `(1+q)^{-m} ≤ (1+R)^{-1} (1+q)^{-(m-1)}` for `q ≥ R ≥ 0`. -/
private theorem rpow_neg_le_inv_mul {q R : ℝ} (hR : 0 ≤ R) (hq : R ≤ q) (m : ℝ) :
    (1 + q) ^ (-m) ≤ (1 + R)⁻¹ * (1 + q) ^ (-(m - 1)) := by
  have h0 : 0 < 1 + q := by linarith
  rw [show -m = -1 + -(m - 1) by ring, Real.rpow_add h0, Real.rpow_neg_one]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith))
    (Real.rpow_nonneg h0.le _)

/-- The geometry of Lemma 40: if `|i - z| ≤ tρ_z`, `|s - z| > (t + A₀(R+1)e)ρ_z` and
`ρ_i ≤ A₀ ρ_z e`, then `|i - s|/ρ_i ≥ R`. -/
private theorem le_dist_div_of_far {z i s : ℂ} {ρz ρi t A₀ R e : ℝ} (hρi : 0 < ρi)
    (hR : 0 ≤ R) (hi : dist i z ≤ t * ρz) (hs : (t + A₀ * (R + 1) * e) * ρz < dist s z)
    (hρ : ρi ≤ A₀ * ρz * e) : R ≤ dist i s / ρi := by
  rw [le_div_iff₀ hρi]
  have htri := dist_triangle s i z
  rw [dist_comm s i] at htri
  have h2 : R * ρi ≤ A₀ * (R + 1) * e * ρz := by
    calc R * ρi ≤ R * (A₀ * ρz * e) := mul_le_mul_of_nonneg_left hρ hR
      _ ≤ (R + 1) * (A₀ * ρz * e) := by nlinarith
      _ = A₀ * (R + 1) * e * ρz := by ring
  linarith

/-- The pointwise bound for the peak functions of Lemma 34, with the kernel
`K(a, z) = C₃₄ 2^m (1 + |z - a|/ρ(a))^{-m}`. -/
private theorem lemma40_bound {ψ₁ : ℂ → ℝ} {ν₁ : Measure ℂ} {I : Set ℂ} {g : ℂ → ℂ → ℂ}
    {c C₃₄ : ℝ} {m : ℕ} (hC₃₄ : 0 ≤ C₃₄)
    (hgbound : ∀ a ∈ I, ∀ z, ‖g a z‖ ≤
      C₃₄ * Real.exp (c * (ψ₁ z - ψ₁ a)) / (1 + (dist z a / massRadius ν₁ a) ^ m)) :
    ∀ a ∈ I, ∀ z, ‖g a z‖ * Real.exp (-(c * ψ₁ z)) ≤
      Real.exp (-(c * ψ₁ a)) * (C₃₄ * 2 ^ m * (1 + qdist ν₁ a z) ^ (-(m : ℝ))) := by
  intro a ha z
  have hq : 0 ≤ dist z a / massRadius ν₁ a := div_nonneg dist_nonneg (massRadius_nonneg _ _)
  have hE := Incl.inv_one_add_pow_le hq m
  have hexp : Real.exp (c * (ψ₁ z - ψ₁ a)) * Real.exp (-(c * ψ₁ z)) =
      Real.exp (-(c * ψ₁ a)) := by
    rw [← Real.exp_add]; ring_nf
  calc ‖g a z‖ * Real.exp (-(c * ψ₁ z))
      ≤ C₃₄ * Real.exp (c * (ψ₁ z - ψ₁ a)) / (1 + (dist z a / massRadius ν₁ a) ^ m) *
          Real.exp (-(c * ψ₁ z)) :=
        mul_le_mul_of_nonneg_right (hgbound a ha z) (Real.exp_pos _).le
    _ = C₃₄ * Real.exp (-(c * ψ₁ a)) * (1 / (1 + (dist z a / massRadius ν₁ a) ^ m)) := by
        rw [← hexp]; ring
    _ ≤ C₃₄ * Real.exp (-(c * ψ₁ a)) * (2 ^ m * (1 + dist z a / massRadius ν₁ a) ^ (-(m : ℝ))) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = Real.exp (-(c * ψ₁ a)) * (C₃₄ * 2 ^ m * (1 + qdist ν₁ a z) ^ (-(m : ℝ))) := by
        rw [qdist, dist_comm a z]; ring

/-- From the cardinality inequality for finite subsets to the counting functions, for the discs
of any `ν` whose radius function is comparable to that of `ν₁`. -/
private theorem lemma40_count {ν₁ : Measure ℂ} {Cd : ℝ≥0} (hμ₁ : IsDoublingMeasure ν₁ Cd)
    {I S : Set ℂ} {R' Ac A₁ δ₁ : ℝ} (hR'0 : 0 ≤ R') (hAc : 0 ≤ Ac) (hA₁ : 0 ≤ A₁)
    (hδ₁1 : δ₁ < 1)
    (hcard : ∀ I₀ S₀ : Finset ℂ, ↑I₀ ⊆ I →
      (∀ i ∈ I₀, ∀ s ∈ S, s ∉ S₀ → R' ≤ qdist ν₁ i s) → I₀.card ≤ S₀.card)
    (ν : Measure ℂ) (hρ : ∀ z, 0 < massRadius ν z)
    (hcmpν : ∀ z i, massRadius ν₁ i ≤
      Ac * A₁ * massRadius ν z * (1 + dist z i / massRadius ν z) ^ (1 - δ₁))
    (z : ℂ) (t : ℝ) :
    countRho ν I z t ≤ countRho ν S z (t + Ac * A₁ * (R' + 1) * (1 + t) ^ (1 - δ₁)) := by
  by_cases hT : (S ∩ rhoClosedBall ν z (t + Ac * A₁ * (R' + 1) * (1 + t) ^ (1 - δ₁))).Finite
  · rw [countRho, countRho, hT.encard_eq_coe_toFinset_card]
    refine encard_le_of_forall_finset fun u hu ↦
      hcard u hT.toFinset (hu.trans inter_subset_left) ?_
    intro i hi s hs hsT
    have hiu := hu hi
    have hsfar : (t + Ac * A₁ * (R' + 1) * (1 + t) ^ (1 - δ₁)) * massRadius ν z <
        dist s z := by
      rw [Set.Finite.mem_toFinset] at hsT
      have : s ∉ rhoClosedBall ν z (t + Ac * A₁ * (R' + 1) * (1 + t) ^ (1 - δ₁)) :=
        fun h ↦ hsT ⟨hs, h⟩
      simpa [rhoClosedBall, mem_closedBall] using this
    have hid : dist i z ≤ t * massRadius ν z := hiu.2
    have hρi : massRadius ν₁ i ≤ Ac * A₁ * massRadius ν z * (1 + t) ^ (1 - δ₁) := by
      refine (hcmpν z i).trans ?_
      have : 0 ≤ Ac * A₁ * massRadius ν z :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (hρ z).le
      have hd : 0 ≤ dist z i / massRadius ν z := div_nonneg dist_nonneg (hρ z).le
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) ?_ (by linarith)) this
      rw [dist_comm, add_le_add_iff_left, div_le_iff₀ (hρ z)]
      exact hid
    exact le_dist_div_of_far (hμ₁.massRadius_pos i) hR'0 hid hsfar hρi
  · rw [countRho, countRho, Set.Infinite.encard_eq hT]; exact le_top

/-- The kernel `K(a, z) = C₃₄ 2^m (1 + q)^{-m}` is bounded by `C' (1 + q)^{-(m-1)}` for
`q ≥ R'`, with `C' = C₃₄ 2^m (1 + R')⁻¹`. -/
private theorem lemma40_Kfar {C₃₄ R' q : ℝ} {m : ℕ} (hC₃₄ : 0 ≤ C₃₄) (hR'0 : 0 ≤ R')
    (haz : R' ≤ q) :
    C₃₄ * 2 ^ m * (1 + q) ^ (-(m : ℝ)) ≤
      C₃₄ * 2 ^ m * (1 + R')⁻¹ * (1 + q) ^ (-((m : ℝ) - 1)) := by
  rw [mul_assoc (C₃₄ * 2 ^ m)]
  exact mul_le_mul_of_nonneg_left (rpow_neg_le_inv_mul hR'0 haz _) (by positivity)

/-- A finite partial sum of the kernel `(1 + q)^{-(m-1)}` is bounded by the constant of
Lemma 6. -/
private theorem lemma40_sum_le {ν₁ : Measure ℂ} {I : Set ℂ} {I₀ : Finset ℂ} {s : ℂ} {C₆ : ℝ}
    {m : ℕ} (hC₆ : 0 < C₆) (hq0 : ∀ i, 0 ≤ qdist ν₁ i s) (hI₀ : ↑I₀ ⊆ I)
    (h6 : ∑' i : I, ENNReal.ofReal ((1 + qdist ν₁ i s) ^ (-((m : ℝ) - 1))) ≤
      ENNReal.ofReal C₆) :
    ∑ i ∈ I₀, (1 + qdist ν₁ i s) ^ (-((m : ℝ) - 1)) ≤ C₆ := by
  rw [← ENNReal.ofReal_le_ofReal_iff hC₆.le, ENNReal.ofReal_sum_of_nonneg
    (fun i _ ↦ Real.rpow_nonneg (by linarith [hq0 i]) _),
    ← Finset.tsum_subtype' I₀ (fun i ↦ ENNReal.ofReal ((1 + qdist ν₁ i s) ^ (-((m : ℝ) -
        1))))]
  exact (tsum_mono_subtype
    (fun i ↦ ENNReal.ofReal ((1 + qdist ν₁ i s) ^ (-((m : ℝ) - 1)))) hI₀).trans
    h6

/-- The column sums of the kernel `K` outside `S₀`, from the sum bound of Lemma 6. -/
private theorem lemma40_col {ν₁ : Measure ℂ} {S : Set ℂ} {S₀ : Finset ℂ} {i : ℂ} {C' C₆ R' : ℝ}
    {m : ℕ} {K : ℂ → ℂ → ℝ} (hC'0 : 0 ≤ C')
    (hKfar : ∀ a z, R' ≤ qdist ν₁ a z → K a z ≤ C' * (1 + qdist ν₁ a z) ^ (-((m : ℝ) - 1)))
    (hfar : ∀ s ∈ S, s ∉ S₀ → R' ≤ qdist ν₁ i s)
    (h6 : ∑' s : S, ENNReal.ofReal ((1 + qdist ν₁ i s) ^ (-((m : ℝ) - 1))) ≤
      ENNReal.ofReal C₆) :
    ∑' s : S, (if (s : ℂ) ∈ S₀ then 0 else ENNReal.ofReal (K i s)) ≤
      ENNReal.ofReal (C' * C₆) := by
  calc ∑' s : S, (if (s : ℂ) ∈ S₀ then 0 else ENNReal.ofReal (K i s))
      ≤ ∑' s : S, ENNReal.ofReal C' *
          ENNReal.ofReal ((1 + qdist ν₁ i s) ^ (-((m : ℝ) - 1))) := by
        refine tsum_le_tsum fun s ↦ ?_
        split_ifs with hs
        · exact bot_le
        · rw [← ENNReal.ofReal_mul hC'0]
          exact ENNReal.ofReal_le_ofReal (hKfar i s (hfar s s.property hs))
    _ = ENNReal.ofReal C' *
          ∑' s : S, ENNReal.ofReal ((1 + qdist ν₁ i s) ^ (-((m : ℝ) - 1))) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal C' * ENNReal.ofReal C₆ := by
        gcongr
    _ = ENNReal.ofReal (C' * C₆) := (ENNReal.ofReal_mul hC'0).symm

/-- **Lemma 40, general form, by a dimension argument** (paper, p. 903; used in §6 with
`ψ₁ = (1-ε)φ`, `ψ₂ = φ`, and in §8 with `ψ₁ = φ`, `ψ₂ = (1+ε)φ`).  Let `ψ₁` be a doubling weight
with Laplacian `ν₁`, `c > 1`, `ψ₂ = c ψ₁` with Laplacian `ν₂ = c ν₁`.  If `I ∈ Int F²_{ψ₁}` and
`S ∈ Samp F²_{ψ₂}` is `ρ`-separated, there are `A > 0` and `δ ∈ (0, 1)` with
`#(I ∩ D̄^t(z)) ≤ #(S ∩ D̄^{t + A(1+t)^{1-δ}}(z))` for all `z` and `t ≥ 0`, both for the discs of
`ρ_{ν₁}` and for those of `ρ_{ν₂}`.  There is no `(1 - ε)` loss. -/
theorem lemma40_general {ψ₁ ψ₂ : ℂ → ℝ} {ν₁ ν₂ : Measure ℂ} (h₁ : IsDoublingWeight ψ₁ ν₁)
    {c : ℝ} (hc : 1 < c) (hψ : ∀ z, ψ₂ z = c * ψ₁ z) (hν : ν₂ = ENNReal.ofReal c • ν₁)
    {I S : Set ℂ} (hI : IsInterpolating ψ₁ ν₁ 2 I) (hS : IsSampling ψ₂ ν₂ 2 S)
    (hSsep : IsRhoSeparated ν₂ S) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ < 1 ∧ ∀ (z : ℂ) (t : ℝ), 0 ≤ t →
      countRho ν₁ I z t ≤ countRho ν₁ S z (t + A * (1 + t) ^ (1 - δ)) ∧
        countRho ν₂ I z t ≤ countRho ν₂ S z (t + A * (1 + t) ^ (1 - δ)) := by
  have hc0 : 0 < c := by linarith
  have hψfun : ψ₂ = fun z ↦ c * ψ₁ z := funext hψ
  subst hψfun hν
  -- Step 1–2: doubling.
  obtain ⟨Cd, hμ₁⟩ := h₁.exists_isDoublingMeasure
  have hμ₂ : IsDoublingMeasure (ENNReal.ofReal c • ν₁) Cd :=
    hμ₁.smul (ENNReal.ofReal_pos.2 hc0).ne' ENNReal.ofReal_ne_top
  have h₂ := h₁.const_mul hc0
  -- Step 3: separation.
  have hIsep : IsRhoSeparated ν₁ I := lemma27a h₁ (by norm_num) hI
  have hIsep₂ : IsRhoSeparated (ENNReal.ofReal c • ν₁) I :=
    (isRhoSeparated_smul_iff hμ₁ hc0 I).2 hIsep
  obtain ⟨δI, hδI, hIδ⟩ := (isRhoSeparated_iff ν₁ I).1 hIsep
  obtain ⟨δS, hδS, hSδ⟩ :=
    (isRhoSeparated_iff ν₁ S).1 ((isRhoSeparated_smul_iff hμ₁ hc0 S).1 hSsep)
  have hδ₀ : 0 < min δI δS := lt_min hδI hδS
  have hIδ₀ := hIδ.mono (min_le_left δI δS) subset_rfl
  have hSδ₀ := hSδ.mono (min_le_right δI δS) subset_rfl
  -- Step 4: Lemma 6.
  obtain ⟨m₀, -, h6⟩ := lemma6 Cd (min δI δS) hδ₀
  set m : ℕ := ⌈m₀⌉₊ + 1 with hm
  have hm' : m₀ ≤ (m : ℝ) - 1 := by
    rw [hm, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; exact Nat.le_ceil m₀
  obtain ⟨C₆, hC₆, h6'⟩ := h6 ((m : ℝ) - 1) hm'
  -- Step 5: peak functions (Lemma 34).
  obtain ⟨C₃₄, g, hC₃₄, hgmem, hgdelta, -, hgbound, -, -⟩ :=
    lemma34 ψ₁ ν₁ h₁ 2 (by norm_num) I hI (c - 1) (by linarith) m
  have hc1 : 1 + (c - 1) = c := by ring
  rw [hc1] at hgmem hgbound
  -- Steps 6–7: Bessel and sampling.
  obtain ⟨B, hB⟩ := bessel_inequality (p := 2) h₂ (by norm_num) hIsep₂
  obtain ⟨L, -, hL⟩ := hS
  -- Step 8: radius comparison.
  obtain ⟨A₁, δ₁, η₁, hA₁, hδ₁, hδ₁1, -, hcmp⟩ := massRadius_comparison Cd
  obtain ⟨Ac, hAc, hAcmp⟩ := massRadius_smul_comparison Cd c hc0
  have hq0 : ∀ a b, 0 ≤ qdist ν₁ a b := fun a b ↦ div_nonneg dist_nonneg (massRadius_nonneg _ _)
  -- Step 9: the constants.
  set κ : ℝ := C₃₄ * 2 ^ m * C₆ with hκ
  set R' : ℝ := 2 * ((B : ℝ) * L * κ) with hR'
  have hR'0 : 0 ≤ R' := by positivity
  set C' : ℝ := C₃₄ * 2 ^ m * (1 + R')⁻¹ with hC'
  have hC'0 : 0 ≤ C' := by positivity
  set K : ℂ → ℂ → ℝ := fun a z ↦ C₃₄ * 2 ^ m * (1 + qdist ν₁ a z) ^ (-(m : ℝ))
  have hKfar : ∀ a z, R' ≤ qdist ν₁ a z →
      K a z ≤ C' * (1 + qdist ν₁ a z) ^ (-((m : ℝ) - 1)) :=
    fun a z haz ↦ lemma40_Kfar hC₃₄.le hR'0 haz
  have hbound : ∀ a ∈ I, ∀ z, ‖g a z‖ * Real.exp (-(c * ψ₁ z)) ≤
      Real.exp (-(c * ψ₁ a)) * K a z := lemma40_bound hC₃₄.le hgbound
  have hsmall : (B : ℝ) * L * (C' * C₆) < 1 := by
    have hy : (B : ℝ) * L * (C' * C₆) = (B * L * κ) / (1 + R') := by
      rw [hC', hκ]; field_simp
    rw [hy, div_lt_one (by positivity), hR']
    nlinarith [show 0 ≤ (B : ℝ) * L * κ by positivity]
  -- The dimension argument.
  have hcard : ∀ I₀ S₀ : Finset ℂ, ↑I₀ ⊆ I →
      (∀ i ∈ I₀, ∀ s ∈ S, s ∉ S₀ → R' ≤ qdist ν₁ i s) → I₀.card ≤ S₀.card := by
    intro I₀ S₀ hI₀ hfar
    refine card_le_card_of_tail (K := K) hgmem hgdelta hbound hB (fun f hf ↦ (hL f hf).2)
      (by positivity) hsmall I₀ S₀ hI₀ ?_ ?_
    · intro s hs hsS₀
      have hsum : ∑ i ∈ I₀, (1 + qdist ν₁ i s) ^ (-((m : ℝ) - 1)) ≤ C₆ :=
        lemma40_sum_le hC₆ (fun i ↦ hq0 i s) hI₀ (h6' ν₁ hμ₁ I hIδ₀ s).2
      calc ∑ i ∈ I₀, K i s ≤ ∑ i ∈ I₀, C' * (1 + qdist ν₁ i s) ^ (-((m : ℝ) - 1)) :=
            Finset.sum_le_sum fun i hi ↦ hKfar i s (hfar i hi s hs hsS₀)
        _ = C' * ∑ i ∈ I₀, (1 + qdist ν₁ i s) ^ (-((m : ℝ) - 1)) := by rw [Finset.mul_sum]
        _ ≤ C' * C₆ := mul_le_mul_of_nonneg_left hsum hC'0
    · intro i hi
      exact lemma40_col hC'0 hKfar (fun s hs hs0 ↦ hfar i hi s hs hs0) (h6' ν₁ hμ₁ S hSδ₀ i).1
  -- From finite subsets to counting functions, for the discs of any `ν` comparable to `ν₁`.
  have hcount : ∀ ν : Measure ℂ, (∀ z, 0 < massRadius ν z) →
      (∀ z i, massRadius ν₁ i ≤
        Ac * A₁ * massRadius ν z * (1 + dist z i / massRadius ν z) ^ (1 - δ₁)) →
      ∀ z t, 0 ≤ t → countRho ν I z t ≤
        countRho ν S z (t + Ac * A₁ * (R' + 1) * (1 + t) ^ (1 - δ₁)) :=
    fun ν hρ hcmpν z t _ ↦
      lemma40_count hμ₁ hR'0 (by linarith) (by linarith) hδ₁1 hcard ν hρ hcmpν z t
  refine ⟨Ac * A₁ * (R' + 1), δ₁, mul_pos (mul_pos (by linarith) (by linarith)) (by linarith),
    hδ₁, hδ₁1, fun z t ht ↦ ⟨?_, ?_⟩⟩
  · refine hcount ν₁ hμ₁.massRadius_pos (fun z i ↦ ?_) z t ht
    have hp : 0 ≤ (1 + qdist ν₁ z i) ^ (1 - δ₁) := Real.rpow_nonneg (by linarith [hq0 z i]) _
    exact (hcmp ν₁ hμ₁ z i).1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by linarith) hAc) (hμ₁.massRadius_pos z).le) hp)
  · refine hcount _ hμ₂.massRadius_pos (fun z i ↦ ?_) z t ht
    have h1 := (hAcmp ν₁ hμ₁ i).1
    have h2 := (hcmp _ hμ₂ z i).1
    have hAc0 : 0 < Ac := by linarith
    calc massRadius ν₁ i ≤ Ac * massRadius (ENNReal.ofReal c • ν₁) i := by
          rwa [inv_mul_le_iff₀ hAc0] at h1
      _ ≤ Ac * (A₁ * massRadius (ENNReal.ofReal c • ν₁) z *
            (1 + qdist (ENNReal.ofReal c • ν₁) z i) ^ (1 - δ₁)) :=
          mul_le_mul_of_nonneg_left h2 hAc0.le
      _ = _ := by rw [qdist]; ring

/-- `A (1 + |t|)^{1-δ} / t → 0` for `δ > 0`. -/
private theorem tendsto_mul_rpow_div {A δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℝ ↦ A * (1 + |t|) ^ (1 - δ) / t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ 1 + t⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
  have h2 : Tendsto (fun t : ℝ ↦ (1 + t) ^ (-δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h3 := (tendsto_const_nhds (x := A)).mul (h1.mul h2)
  rw [mul_zero, mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [abs_of_pos ht, show (1 : ℝ) - δ = 1 + -δ by ring, Real.rpow_add (by positivity),
    Real.rpow_one]
  field_simp
  ring

/-- **Lemma 40** (paper, p. 903), as printed: let `0 < ε < 1`, `I ∈ Int F²_{(1-ε)φ}` and
`S ∈ Samp F²_φ` `ρ`-separated.  There is a positive function `E(t)` with `E(t)/t → 0` such that
for every `η > 0` there is `t₀` with `(1 - η) #(I ∩ D̄^t(z)) ≤ #(S ∩ D̄^{t + E(t)}(z))` for all
`z ∈ ℂ` and `t ≥ t₀`.  (The paper says "`ε > 0`"; `ε < 1` is needed for `(1-ε)φ` to be a
weight.) -/
theorem lemma40 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) {I S : Set ℂ}
    (hI : IsInterpolating (fun z ↦ (1 - ε) * φ z) (ENNReal.ofReal (1 - ε) • μ) 2 I)
    (hS : IsSampling φ μ 2 S) (hSsep : IsRhoSeparated μ S) :
    ∃ E : ℝ → ℝ, (∀ t, 0 < E t) ∧ Tendsto (fun t ↦ E t / t) atTop (𝓝 0) ∧
      ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, ∀ (z : ℂ) (t : ℝ), t₀ ≤ t →
        ENNReal.ofReal (1 - η) * (countRho μ I z t : ℝ≥0∞) ≤ countRho μ S z (t + E t) := by
  have h1ε : 0 < 1 - ε := by linarith
  have hc : 1 < 1 / (1 - ε) := by rw [lt_div_iff₀ h1ε]; linarith
  have hψ : ∀ z, φ z = 1 / (1 - ε) * ((1 - ε) * φ z) := fun z ↦ by field_simp
  have hν : μ = ENNReal.ofReal (1 / (1 - ε)) • ENNReal.ofReal (1 - ε) • μ := by
    rw [smul_smul, ← ENNReal.ofReal_mul (div_pos one_pos h1ε).le, one_div,
      inv_mul_cancel₀ h1ε.ne', ENNReal.ofReal_one, one_smul]
  obtain ⟨A, δ, hA, hδ, -, h⟩ := lemma40_general (hφ.const_mul h1ε) hc hψ hν hI hS hSsep
  refine ⟨fun t ↦ A * (1 + |t|) ^ (1 - δ), fun t ↦ by positivity, tendsto_mul_rpow_div hδ,
    fun η _ ↦ ⟨0, fun z t ht ↦ ?_⟩⟩
  simp only [abs_of_nonneg ht]
  calc ENNReal.ofReal (1 - η) * (countRho μ I z t : ℝ≥0∞)
      ≤ 1 * (countRho μ I z t : ℝ≥0∞) := by
        gcongr
        exact ENNReal.ofReal_le_one.2 (by linarith)
    _ = countRho μ I z t := one_mul _
    _ ≤ countRho μ S z (t + A * (1 + t) ^ (1 - δ)) := ENat.toENNReal_le.2 (h z t ht).2

/-! ## Densities from counting (Lemma 11) -/

/-- `n_Λ(z, r)` is monotone in `r`. -/
private theorem countRho_mono_radius (μ : Measure ℂ) (Λ : Set ℂ) (z : ℂ) {r r' : ℝ}
    (h : r ≤ r') : countRho μ Λ z r ≤ countRho μ Λ z r' :=
  Set.encard_le_encard (inter_subset_inter_right _
    (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right h (massRadius_nonneg μ z))))

/-- `a / b ≤ k (a / c)` when `c ≤ k b` (`c ≠ 0, ∞`). -/
private theorem div_le_mul_div_of_le {a b c k : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞)
    (hcb : c ≤ k * b) : a / b ≤ k * (a / c) := by
  refine ENNReal.div_le_of_le_mul ?_
  calc a = a / c * c := (ENNReal.div_mul_cancel hc0 hc).symm
    _ ≤ a / c * (k * b) := mul_le_mul_right hcb _
    _ = k * (a / c) * b := by ring

/-- If `a ≤ (1 + η) b` for every `η > 0` then `a ≤ b`. -/
private theorem le_of_forall_ofReal_one_add_mul_le {a b : ℝ≥0∞}
    (h : ∀ η : ℝ, 0 < η → a ≤ ENNReal.ofReal (1 + η) * b) : a ≤ b := by
  have hm : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (1 + η)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun η : ℝ ↦ 1 + η) (𝓝[>] 0) (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [add_zero] at this
    simpa using ENNReal.tendsto_ofReal this
  have ht := ENNReal.Tendsto.mul_const hm (b := b) (Or.inl one_ne_zero)
  rw [one_mul] at ht
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun η hη ↦ h η hη)

/-- **Densities from a counting inequality** (end of the proofs of Theorems 39 and 44): if
`#(I ∩ D̄^t(z)) ≤ #(S ∩ D̄^{t + A(1+t)^{1-δ}}(z))` for all `z` and `t ≥ 0`, with `δ > 0`, then
`D⁻(I) ≤ D⁻(S)` and `D⁺(I) ≤ D⁺(S)` (Lemma 11). -/
theorem density_le_of_countRho_le {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {I S : Set ℂ} {A δ : ℝ} (hδ : 0 < δ)
    (hcount : ∀ (z : ℂ) (t : ℝ), 0 ≤ t →
      countRho μ I z t ≤ countRho μ S z (t + A * (1 + t) ^ (1 - δ))) :
    lowerDensity μ I ≤ lowerDensity μ S ∧ upperDensity μ I ≤ upperDensity μ S := by
  -- Step 0: reduction to `A ≥ 0`, `δ ≤ 1/2`, and a nondecreasing loss `E`.
  set δ' : ℝ := min δ (1 / 2)
  set A' : ℝ := max A 0
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' ≤ 1 / 2 := min_le_right _ _
  have hA'0 : 0 ≤ A' := le_max_right _ _
  set E : ℝ → ℝ := fun r ↦ A' * (1 + |r|) ^ (1 - δ') with hE
  have hEmono : ∀ r r', 0 ≤ r → r ≤ r' → E r ≤ E r' := by
    intro r r' hr hrr'
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by linarith)) hA'0
    rw [abs_of_nonneg hr, abs_of_nonneg (hr.trans hrr')]
    linarith
  have hE0 : ∀ r, 0 ≤ E r := fun r ↦ mul_nonneg hA'0 (Real.rpow_nonneg (by positivity) _)
  have hEt : Tendsto (fun r ↦ E r / r) atTop (𝓝 0) := tendsto_mul_rpow_div hδ'0
  have hcount' : ∀ z t, 0 ≤ t → countRho μ I z t ≤ countRho μ S z (t + E t) := by
    intro z t ht
    refine (hcount z t ht).trans (countRho_mono_radius μ S z ?_)
    simp only [hE, abs_of_nonneg ht]
    calc t + A * (1 + t) ^ (1 - δ) ≤ t + A' * (1 + t) ^ (1 - δ) := by
          gcongr
          exact le_max_left _ _
      _ ≤ t + A' * (1 + t) ^ (1 - δ') := by
          gcongr
          · linarith
          · exact min_le_left _ _
  -- the quotient comparison
  have hQ : ∀ (η : ℝ) (z : ℂ) (t s : ℝ), 0 < s → countRho μ I z t ≤ countRho μ S z s →
      μ (rhoBall μ z s) ≤ ENNReal.ofReal (1 + η) * μ (rhoBall μ z t) →
      densityQuot μ I t z ≤ ENNReal.ofReal (1 + η) * densityQuot μ S s z := by
    intro η z t s hs hc hm
    have hρ := hμ.massRadius_pos z
    have hc0 : μ (rhoBall μ z s) ≠ 0 := (hμ.measure_ball_pos z (mul_pos hs hρ)).ne'
    have hct : μ (rhoBall μ z s) ≠ ∞ := (hμ.measure_ball_lt_top z _).ne
    calc densityQuot μ I t z = (countRho μ I z t : ℝ≥0∞) / μ (rhoBall μ z t) := rfl
      _ ≤ (countRho μ S z s : ℝ≥0∞) / μ (rhoBall μ z t) :=
          ENNReal.div_le_div_right (ENat.toENNReal_le.2 hc) _
      _ ≤ ENNReal.ofReal (1 + η) * ((countRho μ S z s : ℝ≥0∞) / μ (rhoBall μ z s)) :=
          div_le_mul_div_of_le hc0 hct hm
      _ = ENNReal.ofReal (1 + η) * densityQuot μ S s z := rfl
  have key : ∀ η : ℝ, 0 < η →
      lowerDensity μ I ≤ ENNReal.ofReal (1 + η) * lowerDensity μ S ∧
        upperDensity μ I ≤ ENNReal.ofReal (1 + η) * upperDensity μ S := by
    intro η hη
    obtain ⟨R₀, hR₀, hL⟩ := lemma11 Cd E hEt η hη
    have hk0 : ENNReal.ofReal (1 + η) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
    have hkt : ENNReal.ofReal (1 + η) ≠ ∞ := ENNReal.ofReal_ne_top
    constructor
    · -- lower density
      have hev : ∀ᶠ s : ℝ in atTop, E s < s / 2 := by
        have := hEt.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
        filter_upwards [this, eventually_gt_atTop 0] with s hs hs0
        rw [div_lt_iff₀ hs0] at hs
        linarith
      have htt : Tendsto (fun s ↦ s - E s) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
        filter_upwards [hev] with s hs
        simp only [id]
        linarith
      calc lowerDensity μ I = liminf (fun r : ℝ ↦ ⨅ z : ℂ, densityQuot μ I r z) atTop := rfl
        _ ≤ liminf ((fun r : ℝ ↦ ⨅ z : ℂ, densityQuot μ I r z) ∘ fun s ↦ s - E s) atTop :=
            htt.liminf_le_liminf_comp
        _ ≤ liminf (fun s : ℝ ↦ ENNReal.ofReal (1 + η) * ⨅ z : ℂ, densityQuot μ S s z) atTop := by
            refine liminf_le_liminf ?_
            filter_upwards [hev, eventually_ge_atTop R₀, eventually_gt_atTop 0] with s hs hsR hs0
            rw [ENNReal.mul_iInf_of_ne hk0 hkt]
            refine le_iInf fun z ↦ (iInf_le _ z).trans ?_
            have ht0 : 0 ≤ s - E s := by linarith
            refine hQ η z (s - E s) s hs0 ?_ (hL μ hμ z s hsR).2
            refine (hcount' z _ ht0).trans (countRho_mono_radius μ S z ?_)
            linarith [hEmono (s - E s) s ht0 (by linarith [hE0 s])]
        _ = ENNReal.ofReal (1 + η) * lowerDensity μ S := ENNReal.liminf_const_mul_of_ne_top hkt
    · -- upper density
      have htt : Tendsto (fun t ↦ t + E t) atTop atTop :=
        tendsto_atTop_mono (fun t ↦ le_add_of_nonneg_right (hE0 t)) tendsto_id
      calc upperDensity μ I = limsup (fun r : ℝ ↦ ⨆ z : ℂ, densityQuot μ I r z) atTop := rfl
        _ ≤ limsup (fun t : ℝ ↦ ENNReal.ofReal (1 + η) *
              ((fun r : ℝ ↦ ⨆ z : ℂ, densityQuot μ S r z) ∘ fun t ↦ t + E t) t) atTop := by
            refine limsup_le_limsup ?_
            filter_upwards [eventually_ge_atTop R₀] with t htR
            simp only [Function.comp, ENNReal.mul_iSup]
            refine iSup_le fun z ↦ le_trans ?_ (le_iSup _ z)
            have ht0 : 0 < t := hR₀.trans_le htR
            exact hQ η z t (t + E t) (by linarith [hE0 t]) (hcount' z t ht0.le)
              (hL μ hμ z t htR).1
        _ = ENNReal.ofReal (1 + η) *
              limsup ((fun r : ℝ ↦ ⨆ z : ℂ, densityQuot μ S r z) ∘ fun t ↦ t + E t) atTop :=
            ENNReal.limsup_const_mul_of_ne_top hkt
        _ ≤ ENNReal.ofReal (1 + η) * upperDensity μ S := by
            gcongr
            exact htt.limsup_comp_le_limsup
  exact ⟨le_of_forall_ofReal_one_add_mul_le fun η hη ↦ (key η hη).1,
    le_of_forall_ofReal_one_add_mul_le fun η hη ↦ (key η hη).2⟩

/-- **Lemma 40 in density form** (Lemma 40 + Lemma 11): for
`0 < ε < 1`, if `I ∈ Int F²_{(1-ε)ψ}` and `S ∈ Samp F²_ψ` is `ρ`-separated, then
`D⁺_{Δψ}(I) ≤ D⁺_{Δψ}(S)` and `D⁻_{Δψ}(I) ≤ D⁻_{Δψ}(S)`.  (Only the doubling-weight part of
`IsRegularWeight` is used.) -/
theorem lemma40_density {ψ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} (hψ : IsRegularWeight ψ w Cd K)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {I S : Set ℂ}
    (hI : IsInterpolating (fun z ↦ (1 - ε) * ψ z) (ENNReal.ofReal (1 - ε) • densityMeasure w) 2 I)
    (hS : IsSampling ψ (densityMeasure w) 2 S) (hSsep : IsRhoSeparated (densityMeasure w) S) :
    upperDensity (densityMeasure w) I ≤ upperDensity (densityMeasure w) S ∧
      lowerDensity (densityMeasure w) I ≤ lowerDensity (densityMeasure w) S := by
  have h1ε : 0 < 1 - ε := by linarith
  have hc : 1 < 1 / (1 - ε) := by rw [lt_div_iff₀ h1ε]; linarith
  have hψ' : ∀ z, ψ z = 1 / (1 - ε) * ((1 - ε) * ψ z) := fun z ↦ by field_simp
  have hν : densityMeasure w =
      ENNReal.ofReal (1 / (1 - ε)) • ENNReal.ofReal (1 - ε) • densityMeasure w := by
    rw [smul_smul, ← ENNReal.ofReal_mul (div_pos one_pos h1ε).le, one_div,
      inv_mul_cancel₀ h1ε.ne', ENNReal.ofReal_one, one_smul]
  obtain ⟨A, δ, -, hδ, -, h⟩ :=
    lemma40_general (hψ.doublingWeight.const_mul h1ε) hc hψ' hν hI hS hSsep
  obtain ⟨hl, hu⟩ := density_le_of_countRho_le
    (hψ.doublingWeight.isDoublingMeasure hψ.doublingWith) hδ fun z t ht ↦ (h z t ht).2
  exact ⟨hu, hl⟩

/-- **Theorem 39** (paper, p. 903): if `Λ` is `ρ`-separated and `Λ ∈ Samp F²_φ`, then
`D⁻_{Δφ}(Λ) ≥ 1/2π`. -/
theorem theorem39 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hsep : IsRhoSeparated μ Λ) (hΛ : IsSampling φ μ 2 Λ) : criticalDensity ≤ lowerDensity μ Λ := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ENNReal.ofReal (1 - 2 * ε) * criticalDensity ≤ lowerDensity μ Λ := by
    intro ε hε hε2
    have h2ε : 0 < 1 - 2 * ε := by linarith
    have h1ε : 0 < 1 - ε := by linarith
    set ε' : ℝ := ε / (1 - 2 * ε) with hε'
    have hε'0 : 0 < ε' := div_pos hε h2ε
    -- the net `I` for `(1 - 2ε)φ`
    have h₀ := hφ.const_mul h2ε
    obtain ⟨I, hInet⟩ := exists_isNet h₀
    -- `I ∈ Int F²_{(1+ε')(1-2ε)φ} = Int F²_{(1-ε)φ}` (Lemma 38)
    have hIint := (lemma38 h₀ hInet hε'0 (p := 2) (by norm_num)).1
    have h₁ := h₀.const_mul (by linarith : (0 : ℝ) < 1 + ε')
    have hprod : (1 + ε') * (1 - 2 * ε) = 1 - ε := by
      rw [hε', add_mul, div_mul_cancel₀ _ h2ε.ne']; ring
    have hc : 1 < 1 / (1 - ε) := by rw [lt_div_iff₀ h1ε]; linarith
    have hψ : ∀ z, φ z = 1 / (1 - ε) * ((1 + ε') * ((1 - 2 * ε) * φ z)) := by
      intro z
      rw [← mul_assoc (1 + ε'), hprod]; field_simp
    have hscal : ENNReal.ofReal (1 / (1 - ε)) * ENNReal.ofReal (1 + ε') *
        ENNReal.ofReal (1 - 2 * ε) = 1 := by
      rw [← ENNReal.ofReal_mul (div_pos one_pos h1ε).le,
        ← ENNReal.ofReal_mul (mul_nonneg (div_pos one_pos h1ε).le (by linarith)), mul_assoc,
        hprod, one_div, inv_mul_cancel₀ h1ε.ne', ENNReal.ofReal_one]
    have hν : μ = ENNReal.ofReal (1 / (1 - ε)) •
        ENNReal.ofReal (1 + ε') • ENNReal.ofReal (1 - 2 * ε) • μ := by
      rw [smul_smul, smul_smul, hscal, one_smul]
    -- Lemma 40 and Lemma 11
    obtain ⟨A, δ, -, hδ, -, h⟩ := lemma40_general h₁ hc hψ hν hIint hΛ hsep
    have hdens := (density_le_of_countRho_le hμ hδ fun z t ht ↦ (h z t ht).2).1
    -- Lemma 37 and the scaling of densities
    have h37 := (lemma37 h₀ hInet).2
    rw [lowerDensity_smul hμ h2ε I] at h37
    have hI : lowerDensity μ I = ENNReal.ofReal (1 - 2 * ε) * criticalDensity := by
      rw [← h37, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 h2ε).ne'
        ENNReal.ofReal_ne_top, one_mul]
    rw [← hI]
    exact hdens
  refine ENNReal.le_of_forall_lt_one_mul_le fun a ha ↦ ?_
  have hat : a ≠ ∞ := ha.ne_top
  have ha1 : a.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hat ENNReal.one_ne_top).2 ha
  have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  have hle : a ≤ ENNReal.ofReal (1 - 2 * ((1 - a.toReal) / 4)) := by
    exact (ENNReal.ofReal_toReal hat).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  calc a * criticalDensity ≤ ENNReal.ofReal (1 - 2 * ((1 - a.toReal) / 4)) * criticalDensity := by
        gcongr
    _ ≤ lowerDensity μ Λ := key _ (by linarith) (by linarith)

end MMO
