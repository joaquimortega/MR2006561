import MarcoMassanedaOrtega.Integrals
import MarcoMassanedaOrtega.Foundations.NormalFamily
import MarcoMassanedaOrtega.Local.MeanValue
import MarcoMassanedaOrtega.Local.LogEstimates

/-!
# M07 — Local estimates for functions in `F^p_φ` (paper, §2.2 and §3.1, pp. 875, 883–884)

Blueprint: `blueprint/M07_Local.md`.

* **Lemma 13** (`lemma13`, `lemma13_holomorphic`, `lemma13_decomposition`): on `D^K(z)`,
  `φ = φ(z) + Re H_z + (p_z - p_z(z))` with `H_z` holomorphic, `H_z(z) = 0`, and `p_z` the
  logarithmic potential of `μ|D^K(z)` (`localPotential`), which is bounded and Hölder
  continuous at scale `ρ` with constants depending only on `Cd` (and `K`).
* **Lemma 19 (a), (c)** (`lemma19a`, `lemma19a_pow`, `lemma19c`), in root form, uniform in
  `p ∈ [1, ∞]` and in `Cd`.
* **Oscillation** (`oscillation`, `oscillation_small`): replaces the gradient estimate of
  Lemma 19(b); valid for every doubling weight.
* **Lemma 20** (`lemma20`, and `lemma20_radius` at any radius `s`).
* The weighted local maximum principle (`norm_mul_exp_le_of_sphere`).
* `F^p_φ ⊆ F^q_φ` for `p ≤ q` (`norm_le_fockNorm`, `fockNorm_top_le`, `fockNorm_le_of_le`,
  `MemFock.of_le`), domination (`MemFock.of_norm_le`), the Bessel inequality for `ρ`-separated
  sets (`bessel`, local form `bessel_local`, per-weight form `bessel_inequality`), completeness
  (`memFock_complete`), Fatou and normal families (`fockNorm_le_liminf`,
  `exists_subseq_tendsto_fock`).
* Basic API of `fockNorm` (`fockNorm_const_mul`, `fockNorm_add_le`, `fockNorm_top_eq_eLpNorm`) and
  of `seqNorm` (`seqNorm_mono`, `seqNorm_iUnion_le`, `seqNorm_union_le`, `ofReal_le_seqNorm`,
  `seqNorm_eq_zero_iff`, `seqNorm_const_mul`).

Every quantitative statement is uniform: the constants depend only on the doubling constant
`Cd` and the explicit parameters (README §2.6), so that §4 can apply them to the translated
weights `φ_x` and to `(1 + ε)φ`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Basic API of the norm `‖·‖_{F^p_φ}` -/

/-- Homogeneity of `fockNorm`. -/
theorem fockNorm_const_mul (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (c : ℂ) (f : ℂ → ℂ) :
    fockNorm φ μ p (fun z ↦ c * f z) = ‖c‖ₑ * fockNorm φ μ p f := by
  unfold fockNorm
  split_ifs with hp
  · rw [ENNReal.mul_iSup]
    congr 1; funext z
    rw [norm_mul, mul_assoc, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  · have : (fun z ↦ c * f z * (Real.exp (-φ z) : ℂ)) = c • fun z ↦ f z * (Real.exp (-φ z) : ℂ) := by
      funext z; simp [mul_assoc]
    rw [this, eLpNorm_const_smul]

/-- Triangle inequality for `fockNorm` (`1 ≤ p`, continuous data). -/
theorem fockNorm_add_le {φ : ℂ → ℝ} (μ : Measure ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hφ : Continuous φ)
    {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    fockNorm φ μ p (fun z ↦ f z + g z) ≤ fockNorm φ μ p f + fockNorm φ μ p g := by
  unfold fockNorm
  split_ifs with hp'
  · refine iSup_le fun z ↦ ?_
    calc ENNReal.ofReal (‖f z + g z‖ * Real.exp (-φ z))
        ≤ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z) + ‖g z‖ * Real.exp (-φ z)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le
      _ = ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) + ENNReal.ofReal (‖g z‖ * Real.exp (-φ z)) :=
          ENNReal.ofReal_add (by positivity) (by positivity)
      _ ≤ _ := add_le_add (le_iSup (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) z)
          (le_iSup (fun z ↦ ENNReal.ofReal (‖g z‖ * Real.exp (-φ z))) z)
  · have := eLpNorm_add_le (μ := sigmaMeasure μ) (f := fun z ↦ f z * (Real.exp (-φ z) : ℂ))
      (g := fun z ↦ g z * (Real.exp (-φ z) : ℂ)) hp
    convert this using 2
    funext z; simp [add_mul]

/-- For `p = ∞` the pointwise supremum in `fockNorm` is the essential supremum with respect to
`σ` (continuous `f`; `σ` has a positive continuous density). -/
theorem fockNorm_top_eq_eLpNorm {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {f : ℂ → ℂ} (hf : Continuous f) :
    fockNorm φ μ ∞ f = eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) ∞ (sigmaMeasure μ) := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have := hμ.isOpenPosMeasure_sigma
  set F : ℂ → ℂ := fun z ↦ f z * (Real.exp (-φ z) : ℂ) with hF
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hFc : Continuous F :=
    hf.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφc.neg))
  have hpt : ∀ z, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) = ‖F z‖ₑ := fun z ↦ by
    rw [← ofReal_norm, hF, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  simp only [fockNorm, ↓reduceIte, hpt]
  rw [eLpNorm_exponent_top hFc.aestronglyMeasurable, eLpNormEssSup]
  refine le_antisymm ?_ (essSup_le_of_ae_le _ (Eventually.of_forall fun z ↦
    le_iSup (fun z ↦ ‖F z‖ₑ) z))
  have hae := ENNReal.ae_le_essSup (μ := sigmaMeasure μ) (fun z ↦ ‖F z‖ₑ)
  have hd := Measure.dense_of_ae hae
  have huniv : {z | ‖F z‖ₑ ≤ essSup (fun z ↦ ‖F z‖ₑ) (sigmaMeasure μ)} = univ := by
    rw [← hd.closure_eq, (isClosed_le hFc.enorm continuous_const).closure_eq]
  exact iSup_le fun z ↦ (huniv.symm ▸ mem_univ z : z ∈ _)

/-! ## Basic API of the norm `‖·‖_{ℓ^p_φ(Λ)}` -/

/-- `‖v|Λ‖_{ℓ^p_φ}` is monotone in the set. -/
theorem seqNorm_mono {φ : ℂ → ℝ} {p : ℝ≥0∞} {Λ Λ' : Set ℂ} (h : Λ ⊆ Λ') (v : ℂ → ℂ) :
    seqNorm φ p Λ v ≤ seqNorm φ p Λ' v := by
  unfold seqNorm
  split_ifs with hp
  · exact biSup_mono h
  · exact ENNReal.rpow_le_rpow (ENNReal.tsum_mono_subtype
      (fun a ↦ ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ^ p.toReal) h) (by positivity)

/-- `(∑ i, a i)^e ≤ ∑ i, (a i)^e` for `0 < e ≤ 1`. -/
theorem ENNReal_rpow_sum_le {n : ℕ} (a : Fin n → ℝ≥0∞) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) :
    (∑ i, a i) ^ e ≤ ∑ i, a i ^ e := by
  induction n with
  | zero => simp [ENNReal.zero_rpow_of_pos he]
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact (ENNReal.rpow_add_le_add_rpow _ _ he.le he1).trans (add_le_add le_rfl (ih _))

/-- `‖v|Λ‖_{ℓ^p_φ}` is subadditive over finite unions (`p ≥ 1`). -/
theorem seqNorm_iUnion_le {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {n : ℕ} (Λs : Fin n → Set ℂ)
    (v : ℂ → ℂ) : seqNorm φ p (⋃ i, Λs i) v ≤ ∑ i, seqNorm φ p (Λs i) v := by
  unfold seqNorm
  split_ifs with htop
  · refine iSup₂_le fun a ha ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 ha
    calc ENNReal.ofReal (‖v a‖ * Real.exp (-φ a))
        ≤ ⨆ b ∈ Λs i, ENNReal.ofReal (‖v b‖ * Real.exp (-φ b)) :=
          le_iSup₂ (f := fun b (_ : b ∈ Λs i) ↦ ENNReal.ofReal (‖v b‖ * Real.exp (-φ b))) a hi
      _ ≤ ∑ j, ⨆ b ∈ Λs j, ENNReal.ofReal (‖v b‖ * Real.exp (-φ b)) :=
          Finset.single_le_sum (f := fun j ↦ ⨆ b ∈ Λs j, ENNReal.ofReal (‖v b‖ * Real.exp (-φ b)))
            (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  · have ht : 1 ≤ p.toReal := by
      rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono htop hp
    have he : 0 < 1 / p.toReal := by positivity
    have he1 : 1 / p.toReal ≤ 1 := by rw [div_le_one (by linarith)]; exact ht
    calc (∑' a : ↥(⋃ i, Λs i), ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ^ p.toReal) ^ (1 / p.toReal)
        ≤ (∑ i, ∑' a : Λs i, ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (ENNReal.tsum_iUnion_le
            (fun a ↦ ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ^ p.toReal) Λs) he.le
      _ ≤ _ := ENNReal_rpow_sum_le _ he he1

/-- `‖v|Λ ∪ Λ'‖_{ℓ^p_φ} ≤ ‖v|Λ‖_{ℓ^p_φ} + ‖v|Λ'‖_{ℓ^p_φ}` (`1 ≤ p`). -/
theorem seqNorm_union_le {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (Λ Λ' : Set ℂ) (v : ℂ → ℂ) :
    seqNorm φ p (Λ ∪ Λ') v ≤ seqNorm φ p Λ v + seqNorm φ p Λ' v := by
  have h := seqNorm_iUnion_le (φ := φ) hp ![Λ, Λ'] v
  have hU : (⋃ i, ![Λ, Λ'] i) = Λ ∪ Λ' := by
    ext x; simp [Fin.exists_fin_two]
  rw [hU, Fin.sum_univ_two] at h
  simpa using h

/-- One term is bounded by the `ℓ^p_φ` norm (`p ≠ 0`). -/
theorem ofReal_le_seqNorm {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0) {Λ : Set ℂ} {a : ℂ} (ha : a ∈ Λ)
    (v : ℂ → ℂ) : ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ≤ seqNorm φ p Λ v := by
  unfold seqNorm
  split_ifs with htop
  · exact le_iSup₂ (f := fun b _ ↦ ENNReal.ofReal (‖v b‖ * Real.exp (-φ b))) a ha
  · have ht : 0 < p.toReal := ENNReal.toReal_pos hp htop
    calc ENNReal.ofReal (‖v a‖ * Real.exp (-φ a))
        = (ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ^ p.toReal) ^ (1 / p.toReal) := by
          rw [one_div, ENNReal.rpow_rpow_inv ht.ne']
      _ ≤ _ := ENNReal.rpow_le_rpow (ENNReal.le_tsum
          (f := fun b : Λ ↦ ENNReal.ofReal (‖v b‖ * Real.exp (-φ b)) ^ p.toReal) ⟨a, ha⟩)
          (by positivity)

theorem seqNorm_eq_zero_iff {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0) {Λ : Set ℂ} {v : ℂ → ℂ} :
    seqNorm φ p Λ v = 0 ↔ ∀ a ∈ Λ, v a = 0 := by
  have hx : ∀ a, ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) = 0 ↔ v a = 0 := fun a ↦ by
    rw [ENNReal.ofReal_eq_zero]
    constructor
    · intro h
      have : ‖v a‖ ≤ 0 := by
        by_contra h'
        exact absurd h (not_le.2 (mul_pos (not_le.1 h') (Real.exp_pos _)))
      exact norm_le_zero_iff.1 this
    · intro h; simp [h]
  unfold seqNorm
  split_ifs with htop
  · simp only [ENNReal.iSup_eq_zero, hx]
  · have ht : 0 < p.toReal := ENNReal.toReal_pos hp htop
    rw [ENNReal.rpow_eq_zero_iff]
    simp only [one_div, inv_pos, ht, and_true, inv_neg'', not_lt.2 ht.le, and_false, or_false]
    constructor
    · intro h a ha
      have := ENNReal.tsum_eq_zero.1 h ⟨a, ha⟩
      rw [ENNReal.rpow_eq_zero_iff] at this
      simp only [ht, and_true, not_lt.2 ht.le, and_false, or_false] at this
      exact (hx a).1 this
    · intro h
      refine ENNReal.tsum_eq_zero.2 fun a ↦ ?_
      rw [(hx a).2 (h a a.2), ENNReal.zero_rpow_of_pos ht]

/-- Homogeneity of `seqNorm` (`p ≠ 0`). -/
theorem seqNorm_const_mul {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0) (Λ : Set ℂ) (c : ℂ) (v : ℂ → ℂ) :
    seqNorm φ p Λ (fun z ↦ c * v z) = ‖c‖ₑ * seqNorm φ p Λ v := by
  have hx : ∀ a, ENNReal.ofReal (‖c * v a‖ * Real.exp (-φ a)) =
      ‖c‖ₑ * ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) := fun a ↦ by
    rw [norm_mul, mul_assoc, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  unfold seqNorm
  split_ifs with htop
  · simp only [hx, ENNReal.mul_iSup]
  · have ht : 0 < p.toReal := ENNReal.toReal_pos hp htop
    simp only [hx]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ ht.le]
    rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
      ENNReal.rpow_rpow_inv ht.ne']

/-! ## The local logarithmic potential and Lemma 13 -/

/-- The logarithmic potential of `μ|D(z,R)`:
`p_{z,R}(w) = (2π)⁻¹ ∫_{D(z,R)} log|w - η| dμ(η)`.  (`Δ p_{z,R} = μ|D(z,R)`.) -/
def localPotential (μ : Measure ℂ) (z : ℂ) (R : ℝ) (w : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ η in ball z R, Real.log ‖w - η‖ ∂μ

/-- `|p(w) - p(x)| ≤ (2π)⁻¹ ∫_{D(z,R)} |log|w - η| - log|x - η|| dμ(η)`. -/
theorem abs_localPotential_sub_le_lintegral {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) (z : ℂ) (R : ℝ) (x w : ℂ) :
    |localPotential μ z R w - localPotential μ z R x| ≤ (2 * Real.pi)⁻¹ *
      (∫⁻ η in ball z R, ENNReal.ofReal |Real.log ‖w - η‖ - Real.log ‖x - η‖| ∂μ).toReal := by
  unfold localPotential
  rw [← mul_sub, ← integral_sub (integrableOn_log_norm_sub_ball hμ w z R)
    (integrableOn_log_norm_sub_ball hμ x z R), abs_mul, abs_of_pos (by positivity)]
  gcongr
  have := norm_integral_le_lintegral_norm (μ := μ.restrict (ball z R))
    (fun η ↦ Real.log ‖w - η‖ - Real.log ‖x - η‖)
  simpa only [Real.norm_eq_abs] using this

/-- Boundedness of the local potential on its disc (the estimate in the proof of Lemma 13):
`|p_{z,R}(w) - p_{z,R}(z)| ≤ C μ(D(z,R))` for `w ∈ D(z,R)`. -/
theorem abs_localPotential_sub_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z w : ℂ) (R : ℝ),
      w ∈ ball z R →
        |localPotential μ z R w - localPotential μ z R z| ≤ C * (μ (ball z R)).toReal := by
  obtain ⟨C₀, hC₀, hnear⟩ := lintegral_abs_log_sub_le_near Cd
  refine ⟨(2 * Real.pi)⁻¹ * (C₀ * max (Cd : ℝ) 1), by positivity, fun μ hμ z w R hw ↦ ?_⟩
  have hR : 0 < R := pos_of_mem_ball hw
  refine (abs_localPotential_sub_le_lintegral hμ z R z w).trans ?_
  rw [mul_assoc]
  gcongr
  have hN : ball z R ⊆ ball w (2 * R) := fun η hη ↦ by
    rw [mem_ball] at hη hw ⊢
    linarith [dist_triangle η z w, dist_comm w z]
  have h1 := hnear μ hμ z w (2 * R) (ball z R) (by positivity) measurableSet_ball
    (ball_subset_ball (by linarith)) hN
  have h2 : μ (ball z (2 * R)) ≤ (Cd : ℝ≥0∞) * μ (ball z R) := hμ.doublingWith z R hR
  have hfin : μ (ball z R) ≠ ∞ := (hμ.measure_ball_lt_top z R).ne
  have h3 : ∫⁻ η in ball z R, ENNReal.ofReal |Real.log ‖w - η‖ - Real.log ‖z - η‖| ∂μ ≤
      ENNReal.ofReal (C₀ * max (Cd : ℝ) 1 * (μ (ball z R)).toReal) := by
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC₀.le, ENNReal.ofReal_toReal hfin,
      mul_assoc]
    gcongr
    refine h2.trans ?_
    gcongr
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3

/-- **Hölder modulus of continuity of the local potential at scale `ρ`**: for `|w - x| ≤ ρ(x)/4`,
`|p_{z,R}(w) - p_{z,R}(x)| ≤ C (1 + μ(D(z,R))) (|w - x|/ρ(x))^κ`, with `C, κ` depending only on
`Cd`. -/
theorem abs_localPotential_sub_le_rpow (Cd : ℝ≥0) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ ≤ 1 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z : ℂ) (R : ℝ) (x w : ℂ), dist w x ≤ massRadius μ x / 4 →
        |localPotential μ z R w - localPotential μ z R x| ≤
          C * (1 + (μ (ball z R)).toReal) * (dist w x / massRadius μ x) ^ κ := by
  obtain ⟨C₀, hC₀, hnear⟩ := lintegral_abs_log_sub_le_near Cd
  obtain ⟨γ, A, hγ, hγ1, hA, hbd⟩ := measure_rhoBall_bounds Cd
  refine ⟨(2 * Real.pi)⁻¹ * max 2 (2 * A * C₀), γ / 2, by positivity, by positivity,
    by linarith, fun μ hμ z R x w hwx ↦ ?_⟩
  set ρ := massRadius μ x with hρdef
  have hρ : 0 < ρ := hμ.massRadius_pos x
  set t := dist w x with ht
  set B := ball z R with hB
  have hBfin : μ B ≠ ∞ := (hμ.measure_ball_lt_top z R).ne
  rcases (dist_nonneg : 0 ≤ t).eq_or_lt with ht0 | ht0
  · have hwx' : w = x := dist_eq_zero.1 ht0.symm
    rw [hwx', sub_self, abs_zero]
    positivity
  set s := t / ρ with hs
  have hs0 : 0 < s := div_pos ht0 hρ
  have hs4 : s ≤ 1 / 4 := by rw [hs, div_le_iff₀ hρ]; linarith
  set u := Real.sqrt s with hu
  have hu0 : 0 < u := Real.sqrt_pos.2 hs0
  have huu : u * u = s := Real.mul_self_sqrt hs0.le
  have hu2 : u ≤ 1 / 2 := by
    rw [hu, show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hs4
  set L := u * ρ with hL
  have hL0 : 0 < L := by positivity
  have htL : t = u * L := by rw [hL, ← mul_assoc, huu, hs, div_mul_cancel₀ _ hρ.ne']
  have h2tL : 2 * t ≤ L := by rw [htL]; nlinarith
  -- the far part
  have hfar : ∫⁻ η in B \ ball x L, ENNReal.ofReal |Real.log ‖w - η‖ - Real.log ‖x - η‖| ∂μ ≤
      ENNReal.ofReal (2 * u) * μ B := by
    calc ∫⁻ η in B \ ball x L, ENNReal.ofReal |Real.log ‖w - η‖ - Real.log ‖x - η‖| ∂μ
        ≤ ∫⁻ _ in B \ ball x L, ENNReal.ofReal (2 * u) ∂μ := by
          refine setLIntegral_mono measurable_const fun η hη ↦ ENNReal.ofReal_le_ofReal ?_
          have hxη : L ≤ ‖x - η‖ := by
            have := hη.2; rw [mem_ball, not_lt, dist_comm, dist_eq_norm] at this; exact this
          have hb : 0 < ‖x - η‖ := hL0.trans_le hxη
          have hab : |‖w - η‖ - ‖x - η‖| ≤ t := by
            rw [ht, dist_eq_norm]
            calc |‖w - η‖ - ‖x - η‖| ≤ ‖(w - η) - (x - η)‖ := abs_norm_sub_norm_le _ _
              _ = ‖w - x‖ := by congr 1; ring
          refine (abs_log_sub_log_le_of_two_mul_le hb hab (h2tL.trans hxη)).trans ?_
          rw [div_le_iff₀ hb, htL]
          nlinarith
      _ = ENNReal.ofReal (2 * u) * μ (B \ ball x L) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (2 * u) * μ B := by gcongr; exact sdiff_subset
  -- the near part
  set S := L + t with hS
  have hSρ : S ≤ 2 * u * ρ := by rw [hS, hL]; nlinarith
  have hnear' : ∫⁻ η in B ∩ ball x L, ENNReal.ofReal |Real.log ‖w - η‖ - Real.log ‖x - η‖| ∂μ ≤
      ENNReal.ofReal C₀ * ENNReal.ofReal (2 * A * u ^ γ) := by
    refine (hnear μ hμ x w S (B ∩ ball x L) (by positivity) (measurableSet_ball.inter
      measurableSet_ball) ((inter_subset_right).trans (ball_subset_ball (by linarith)))
      fun η hη ↦ ?_).trans ?_
    · have := hη.2
      rw [mem_ball] at this ⊢
      linarith [dist_triangle η x w, dist_comm x w]
    · gcongr
      have h2u : 2 * u ≤ 1 := by linarith
      calc μ (ball x S) ≤ μ (rhoBall μ x (2 * u)) := measure_mono (ball_subset_ball hSρ)
        _ ≤ ENNReal.ofReal (A * max ((2 * u) ^ γ) ((2 * u) ^ (1 / γ))) :=
            (hbd μ hμ x (2 * u) (by positivity)).2
        _ ≤ ENNReal.ofReal (2 * A * u ^ γ) := by
            apply ENNReal.ofReal_le_ofReal
            have hmax : max ((2 * u) ^ γ) ((2 * u) ^ (1 / γ)) = (2 * u) ^ γ := by
              refine max_eq_left (Real.rpow_le_rpow_of_exponent_ge (by positivity) h2u ?_)
              rw [le_div_iff₀ hγ]; nlinarith
            rw [hmax, Real.mul_rpow (by norm_num) hu0.le]
            have h2γ : (2 : ℝ) ^ γ ≤ 2 := by
              calc (2 : ℝ) ^ γ ≤ 2 ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1
                _ = 2 := Real.rpow_one 2
            have hup : 0 ≤ u ^ γ := by positivity
            have := mul_le_mul_of_nonneg_right h2γ (mul_nonneg hA.le hup)
            linarith
  -- total
  have htot : ∫⁻ η in B, ENNReal.ofReal |Real.log ‖w - η‖ - Real.log ‖x - η‖| ∂μ ≤
      ENNReal.ofReal (max 2 (2 * A * C₀) * (1 + (μ B).toReal) * s ^ (γ / 2)) := by
    rw [← lintegral_inter_add_sdiff _ B (measurableSet_ball (x := x) (ε := L))]
    refine (add_le_add hnear' hfar).trans ?_
    have hus : u ^ γ = s ^ (γ / 2) := by
      rw [hu, Real.sqrt_eq_rpow, ← Real.rpow_mul hs0.le]; ring_nf
    have hu1 : u ≤ s ^ (γ / 2) := by
      rw [show u = s ^ (1 / 2 : ℝ) by rw [hu, Real.sqrt_eq_rpow]]
      exact Real.rpow_le_rpow_of_exponent_ge hs0 (by linarith) (by linarith)
    rw [← ENNReal.ofReal_mul hC₀.le, ← ENNReal.ofReal_toReal hBfin,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hus]
    set m := max 2 (2 * A * C₀)
    have hm1 : 2 ≤ m := le_max_left _ _
    have hm2 : 2 * A * C₀ ≤ m := le_max_right _ _
    set μB := (μ B).toReal
    have hμB : 0 ≤ μB := ENNReal.toReal_nonneg
    set X := s ^ (γ / 2)
    have hsp : 0 ≤ X := by positivity
    have e1 : C₀ * (2 * A * X) ≤ m * X := by
      calc C₀ * (2 * A * X) = (2 * A * C₀) * X := by ring
        _ ≤ m * X := mul_le_mul_of_nonneg_right hm2 hsp
    have e2 : 2 * u * μB ≤ m * μB * X := by
      calc 2 * u * μB ≤ 2 * X * μB :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu1 (by norm_num)) hμB
        _ = 2 * (μB * X) := by ring
        _ ≤ m * (μB * X) := mul_le_mul_of_nonneg_right hm1 (mul_nonneg hμB hsp)
        _ = m * μB * X := by ring
    rw [ENNReal.toReal_ofReal hμB]
    calc C₀ * (2 * A * X) + 2 * u * μB ≤ m * X + m * μB * X := add_le_add e1 e2
      _ = m * (1 + μB) * X := by ring
  refine (abs_localPotential_sub_le_lintegral hμ z R x w).trans ?_
  rw [mul_assoc, mul_assoc]
  gcongr
  rw [← mul_assoc]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) htot

theorem continuous_localPotential {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    (z : ℂ) (R : ℝ) : Continuous (localPotential μ z R) := by
  obtain ⟨C, κ, hC, hκ, -, h⟩ := abs_localPotential_sub_le_rpow Cd
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  have hρ := hμ.massRadius_pos x
  have hcont : Continuous fun w ↦
      C * (1 + (μ (ball z R)).toReal) * (dist w x / massRadius μ x) ^ κ :=
    continuous_const.mul (((continuous_id.dist continuous_const).div_const _).rpow_const
      fun _ ↦ Or.inr hκ.le)
  have hlim := hcont.tendsto x
  simp only [dist_self, zero_div, Real.zero_rpow hκ.ne', mul_zero] at hlim
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hlim
  filter_upwards [Metric.closedBall_mem_nhds x (by positivity : 0 < massRadius μ x / 4)]
    with w hw
  rw [Real.dist_eq]
  exact h μ hμ z R x w hw

/-- `Δ p_{z,R} = μ|D(z,R)` in the sense of distributions. -/
theorem integral_localPotential_mul_laplacian {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) (z : ℂ) (R : ℝ) (χ : ℂ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hc : HasCompactSupport χ) :
    ∫ w, localPotential μ z R w * Laplacian.laplacian χ w = ∫ w in ball z R, χ w ∂μ := by
  have hfin : IsFiniteMeasure (μ.restrict (ball z R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hμ.measure_ball_lt_top z R⟩
  have hL : (μ.restrict (ball z R)) (closedBall z R)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_closedBall.compl]
    have : (closedBall z R)ᶜ ∩ ball z R = ∅ :=
      eq_empty_of_forall_notMem fun w hw ↦ hw.1 (ball_subset_closedBall hw.2)
    rw [this, measure_empty]
  have h := OC.integral_logPotential_mul_laplacian (μ.restrict (ball z R))
    (isCompact_closedBall z R) hL χ hχ hc
  unfold localPotential
  simp_rw [mul_assoc]
  rw [integral_const_mul, h, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- **Lemma 13, exact local decomposition** (per weight): on `D^K(z)`,
`φ(w) = φ(z) + Re H(w) + (p(w) - p(z))`, where `H` is holomorphic on `D^K(z)`, `H(z) = 0`,
and `p = localPotential μ z (Kρ(z))`. -/
theorem lemma13_decomposition {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) (K : ℝ)
    (z : ℂ) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (rhoBall μ z K) ∧ H z = 0 ∧
      ∀ w ∈ rhoBall μ z K, φ w = φ z + (H w).re +
        (localPotential μ z (K * massRadius μ z) w - localPotential μ z (K * massRadius μ z) z) := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  set R := K * massRadius μ z with hRdef
  have hball : rhoBall μ z K = ball z R := rfl
  rw [hball]
  rcases le_or_gt R 0 with hR | hR
  · refine ⟨0, ?_, rfl, ?_⟩
    · rw [ball_eq_empty.2 hR]; exact differentiableOn_empty
    · intro w hw; rw [ball_eq_empty.2 hR] at hw; exact absurd hw (notMem_empty w)
  set p := localPotential μ z R with hp
  have hpc : Continuous p := continuous_localPotential hμ z R
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hweak : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ ball z R → ∫ w, (φ w - p w) * Laplacian.laplacian χ w = 0 := by
    intro χ hχ hc hs
    have hΔc : Continuous (Laplacian.laplacian χ) :=
      OC.continuous_laplacian (hχ.of_le (WithTop.coe_le_coe.2 le_top))
    have hΔs : HasCompactSupport (Laplacian.laplacian χ) := OC.hasCompactSupport_laplacian hc
    have i1 : Integrable fun w ↦ φ w * Laplacian.laplacian χ w :=
      (hφc.mul hΔc).integrable_of_hasCompactSupport hΔs.mul_left
    have i2 : Integrable fun w ↦ p w * Laplacian.laplacian χ w :=
      (hpc.mul hΔc).integrable_of_hasCompactSupport hΔs.mul_left
    simp_rw [sub_mul]
    rw [integral_sub i1 i2, hφ.weight.laplacian_eq χ hχ hc (subset_univ _),
      integral_localPotential_mul_laplacian hμ z R χ hχ hc,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun w hw ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hw (hs h)), sub_self]
  have hharm := OC.harmonicOnNhd_of_weakHarmonic isOpen_ball (hφc.sub hpc).continuousOn hweak
  obtain ⟨F, hF, hFre⟩ := hharm.exists_analyticOnNhd_ball_re_eq
  refine ⟨fun w ↦ F w - F z, hF.differentiableOn.sub_const _, sub_self _, fun w hw ↦ ?_⟩
  have h1 : (F w).re = φ w - p w := hFre hw
  have h2 : (F z).re = φ z - p z := hFre (mem_ball_self hR)
  simp only [Complex.sub_re]
  linarith

/-- **Lemma 13, holomorphic form** (used in the proof of Lemma 19): `h_z = Re H_z` with `H_z`
holomorphic on `D^K(z)` and `H_z(z) = 0`. -/
theorem lemma13_holomorphic (Cd : ℝ≥0) (K : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ z : ℂ, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (rhoBall μ z K) ∧ H z = 0 ∧
        ∀ w ∈ rhoBall μ z K, |φ w - φ z - (H w).re| ≤ A := by
  obtain ⟨C₁, hC₁, hP1⟩ := abs_localPotential_sub_le Cd
  obtain ⟨γ, A, hγ, -, hA, hbd⟩ := measure_rhoBall_bounds Cd
  set m := A * max (|K| ^ γ) (|K| ^ (1 / γ)) with hm
  have hm0 : 0 ≤ m := by positivity
  refine ⟨C₁ * m + 1, by positivity, fun φ μ hφ hd z ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨H, hH, hH0, hdec⟩ := lemma13_decomposition hφ K z
  refine ⟨H, hH, hH0, fun w hw ↦ ?_⟩
  have hρ := hμ.massRadius_pos z
  have hK : 0 < K := by
    have := pos_of_mem_ball hw
    exact pos_of_mul_pos_left this hρ.le
  rw [hdec w hw, show φ z + (H w).re + (localPotential μ z (K * massRadius μ z) w -
    localPotential μ z (K * massRadius μ z) z) - φ z - (H w).re =
    localPotential μ z (K * massRadius μ z) w - localPotential μ z (K * massRadius μ z) z by ring]
  refine (hP1 μ hμ z w _ hw).trans ?_
  have hmeas : (μ (ball z (K * massRadius μ z))).toReal ≤ m := by
    have h := (hbd μ hμ z K hK).2
    rw [abs_of_pos hK] at hm
    rw [hm]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  nlinarith

/-- **Lemma 13** (paper, p. 875), uniform: for every `K` there is `A = A(Cd, K)` such that for every
`z` there is `h_z` harmonic in `D^K(z)` with `h_z(z) = 0` and `|φ - φ(z) - h_z| ≤ A` on `D^K(z)`. -/
theorem lemma13 (Cd : ℝ≥0) (K : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ z : ℂ, ∃ h : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd h (rhoBall μ z K) ∧ h z = 0 ∧
        ∀ w ∈ rhoBall μ z K, |φ w - φ z - h w| ≤ A := by
  obtain ⟨A, hA, h⟩ := lemma13_holomorphic Cd K
  refine ⟨A, hA, fun φ μ hφ hd z ↦ ?_⟩
  obtain ⟨H, hH, hH0, hb⟩ := h φ μ hφ hd z
  refine ⟨fun w ↦ (H w).re, fun x hx ↦ ?_, by simp [hH0], hb⟩
  exact (hH.analyticAt (isOpen_ball.mem_nhds hx)).harmonicAt_re

/-- **Weighted local maximum principle** (Lemma 13 with `K = 2` and the maximum modulus principle
for `f e^{-H}`): if `|f| e^{-φ} ≤ B` on the circle `|w - z₀| = r ρ(z₀)`, `0 < r ≤ 1`, then
`|f| e^{-φ} ≤ C B` on the closed disc, with `C = C(Cd)`. -/
theorem norm_mul_exp_le_of_sphere (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ (z₀ : ℂ) (r B : ℝ), 0 < r →
        r ≤ 1 → (∀ w ∈ sphere z₀ (r * massRadius μ z₀), ‖f w‖ * Real.exp (-φ w) ≤ B) →
        ∀ z ∈ closedBall z₀ (r * massRadius μ z₀), ‖f z‖ * Real.exp (-φ z) ≤ C * B := sorry

/-! ## Lemma 19 (a), (c): pointwise estimates -/

/-- **Lemma 19(a)** (paper, p. 883), root form, uniform in `p ∈ [1, ∞]` and `Cd`:
`|f(z)| e^{-φ(z)} ≤ C ‖f e^{-φ}‖_{L^p(σ|D^r(z))}` for `f` holomorphic on `D^r(z)`. -/
theorem lemma19a (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
          ENNReal.ofReal C * eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ z r)) := sorry

/-- **Lemma 19(a)** in the printed form, `1 ≤ p < ∞`:
`|f(z)|^p e^{-pφ(z)} ≤ C ∫_{D^r(z)} |f|^p e^{-pφ} dσ`. -/
theorem lemma19a_pow (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ^ p ≤
          ENNReal.ofReal C * ∫⁻ w in rhoBall μ z r,
            ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ^ p ∂(sigmaMeasure μ) := sorry

/-- **Lemma 19(c)** (paper, p. 883), root form: for `r < s` (and `0 < s`),
`|f(z)| e^{-φ(z)} ≤ C ‖f e^{-φ}‖_{L^p(σ|D^s(z) \ D^r(z))}`. -/
theorem lemma19c (Cd : ℝ≥0) (r s : ℝ) (hs : 0 < s) (hrs : r < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z s) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
          ENNReal.ofReal C * eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ z s \ rhoBall μ z r)) := sorry

/-! ## The oscillation estimate (replaces Lemma 19(b)) -/

/-- **Oscillation estimate** (replaces Lemma 19(b), README §2.9): for `|w - z| ≤ (r/2) ρ(z)`,
`||f(w)| e^{-φ(w)} - |f(z)| e^{-φ(z)}| ≤ C (|w - z|/ρ(z))^κ ‖f e^{-φ}‖_{L^p(σ|D^r(z))}`,
with `C, κ` depending only on `Cd` and `r`. -/
theorem oscillation (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ ≤ 1 ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ),
        DifferentiableOn ℂ f (rhoBall μ z r) → ∀ w : ℂ, dist w z ≤ r / 2 * massRadius μ z →
          ENNReal.ofReal |‖f w‖ * Real.exp (-φ w) - ‖f z‖ * Real.exp (-φ z)| ≤
            ENNReal.ofReal (C * (dist w z / massRadius μ z) ^ κ) *
              eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
                ((sigmaMeasure μ).restrict (rhoBall μ z r)) := sorry

/-- **Oscillation estimate, `ε`–`δ` form** (used for Lemma 27(a)). -/
theorem oscillation_small (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ∀ w : ℂ, dist w z ≤ δ * massRadius μ z →
          ENNReal.ofReal |‖f w‖ * Real.exp (-φ w) - ‖f z‖ * Real.exp (-φ z)| ≤
            ENNReal.ofReal ε * eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
              ((sigmaMeasure μ).restrict (rhoBall μ z r)) := sorry

/-! ## Lemma 20 -/

/-- **Lemma 20** (paper, p. 884), root form, uniform:
if `g(a) = 0` then `|g'(a)| e^{-φ(a)} ρ(a) ≤ C ‖g e^{-φ}‖_{L^p(σ|D(a))}`. -/
theorem lemma20 (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (g : ℂ → ℂ) (a : ℂ), DifferentiableOn ℂ g (rhoBall μ a 1) →
        g a = 0 →
        ENNReal.ofReal (‖deriv g a‖ * Real.exp (-φ a) * massRadius μ a) ≤
          ENNReal.ofReal C * eLpNorm (fun w ↦ g w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ a 1)) := sorry

/-- **Lemma 20 at radius `s`** (`lemma20` is the case `s = 1`; Theorem 31 uses `s = δ/2`):
if `g(a) = 0` then `|g'(a)| e^{-φ(a)} ρ(a) ≤ C ‖g e^{-φ}‖_{L^p(σ|D^s(a))}`, `C = C(Cd, s)`. -/
theorem lemma20_radius (Cd : ℝ≥0) (s : ℝ) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (g : ℂ → ℂ) (a : ℂ), DifferentiableOn ℂ g (rhoBall μ a s) →
        g a = 0 →
        ENNReal.ofReal (‖deriv g a‖ * Real.exp (-φ a) * massRadius μ a) ≤
          ENNReal.ofReal C * eLpNorm (fun w ↦ g w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ a s)) := sorry

/-! ## Inclusions `F^p_φ ⊆ F^q_φ` -/

/-- Pointwise bound in `F^p_φ`: `|f(z)| e^{-φ(z)} ≤ C ‖f‖_{F^p_φ}` (from Lemma 19(a), `r = 1`). -/
theorem norm_le_fockNorm (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ z : ℂ,
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C * fockNorm φ μ p f := sorry

/-- `F^p_φ ⊆ F^∞_φ` with `‖f‖_∞ ≤ C ‖f‖_p`. -/
theorem fockNorm_top_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : ℂ → ℂ, Differentiable ℂ f →
        fockNorm φ μ ∞ f ≤ ENNReal.ofReal C * fockNorm φ μ p f := sorry

/-- `F^p_φ ⊆ F^q_φ` for `1 ≤ p ≤ q ≤ ∞`, with `‖f‖_q ≤ C ‖f‖_p` (`C` independent of `p, q`). -/
theorem fockNorm_le_of_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p q : ℝ≥0∞, 1 ≤ p → p ≤ q → ∀ f : ℂ → ℂ, Differentiable ℂ f →
        fockNorm φ μ q f ≤ ENNReal.ofReal C * fockNorm φ μ p f := sorry

theorem MemFock.of_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p ≤ q) {f : ℂ → ℂ} (hf : MemFock φ μ p f) : MemFock φ μ q f := sorry

/-- An entire function dominated by a function of `F^p_φ` outside a disc is in `F^p_φ`
(every `p`). -/
theorem MemFock.of_norm_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞}
    {f g : ℂ → ℂ} (hf : MemFock φ μ p f) (hg : Differentiable ℂ g) {R C : ℝ}
    (hle : ∀ z, R ≤ ‖z‖ → ‖g z‖ ≤ C * ‖f z‖) : MemFock φ μ p g := sorry

/-! ## Bessel inequality for separated sequences -/

/-- **Bessel inequality**: for `Λ` `ρ`-separated with constant `δ`,
`‖f|Λ‖_{ℓ^p_φ(Λ)} ≤ C ‖f‖_{F^p_φ}`, `C = C(Cd, δ)`, for every `p ∈ [1, ∞]`. -/
theorem bessel (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ → ∀ p : ℝ≥0∞, 1 ≤ p →
        ∀ f : ℂ → ℂ, Differentiable ℂ f → seqNorm φ p Λ f ≤ ENNReal.ofReal C * fockNorm φ μ p f :=
  sorry

/-- **Local Bessel inequality** (Proposition 28): for `Λ` `ρ`-separated with constant `δ` and `f`
holomorphic on a set `U`, the points `a ∈ Λ` with `D^{δ/2}(a) ⊆ U` satisfy
`‖f|_{Λ_U}‖_{ℓ^p_φ} ≤ C ‖f e^{-φ}‖_{L^p(σ|U)}`, `C = C(Cd, δ)` (`bessel` is `U = ℂ`).
`U` need not be open or measurable. -/
theorem bessel_local (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ U : Set ℂ,
        ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U →
          seqNorm φ p {a ∈ Λ | rhoBall μ a (δ / 2) ⊆ U} f ≤
            ENNReal.ofReal C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p
              ((sigmaMeasure μ).restrict U) := sorry

/-- **Bessel (Carleson) inequality, per weight** (form used by M14, M16, M19). -/
theorem bessel_inequality {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) :
    ∃ B : ℝ≥0, ∀ f : ℂ → ℂ, MemFock φ μ p f → seqNorm φ p Λ f ≤ B * fockNorm φ μ p f := sorry

/-! ## Completeness, Fatou, normal families -/

/-- **Completeness of `F^p_φ`**: a Cauchy sequence converges, in norm and locally uniformly. -/
theorem memFock_complete {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : ℕ → ℂ → ℂ} (hf : ∀ n, MemFock φ μ p (f n))
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m, N ≤ m → ∀ n, N ≤ n →
      fockNorm φ μ p (fun z ↦ f m z - f n z) < ε) :
    ∃ g : ℂ → ℂ, MemFock φ μ p g ∧ TendstoLocallyUniformly f g atTop ∧
      Tendsto (fun n ↦ fockNorm φ μ p (fun z ↦ f n z - g z)) atTop (𝓝 0) := sorry

/-- **Fatou's lemma for `fockNorm` with varying weights**: if `f_n → g`, `φ_n → φ'` and
`ρ_{μ_n} → ρ_{μ'}` pointwise, then `‖g‖_{F^p_{φ'}} ≤ liminf ‖f_n‖_{F^p_{φ_n}}`. -/
theorem fockNorm_le_liminf {p : ℝ≥0∞} {φs : ℕ → ℂ → ℝ} {μs : ℕ → Measure ℂ}
    {fs : ℕ → ℂ → ℂ} {φ' : ℂ → ℝ} {μ' : Measure ℂ} {g : ℂ → ℂ}
    (hφc : ∀ n, Continuous (φs n)) (hfc : ∀ n, Continuous (fs n))
    (hφ : ∀ z, Tendsto (fun n ↦ φs n z) atTop (𝓝 (φ' z)))
    (hρ : ∀ z, Tendsto (fun n ↦ massRadius (μs n) z) atTop (𝓝 (massRadius μ' z)))
    (hg : ∀ z, Tendsto (fun n ↦ fs n z) atTop (𝓝 (g z))) :
    fockNorm φ' μ' p g ≤ liminf (fun n ↦ fockNorm (φs n) (μs n) p (fs n)) atTop := sorry

/-- **Montel, locally bounded form**: a sequence of entire functions that is uniformly bounded on
every disc `D̄(0, R)` has a locally uniformly convergent subsequence (limit entire). -/
theorem exists_subseq_tendstoLocallyUniformly_of_bounded {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n))
    (hb : ∀ R : ℝ, ∃ B : ℝ, ∀ n, ∀ z ∈ closedBall (0 : ℂ) R, ‖F n z‖ ≤ B) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      TendstoLocallyUniformly (fun k ↦ F (ns k)) g atTop := sorry

/-- **Normal families in `F^p` with varying weights** (used by Proposition 28, Lemma 29,
Theorem 36, Lemma 38): if `(φ_n, μ_n)` are doubling weights with a common constant `Cd`,
`φ_n → φ'` locally uniformly, `ρ_{μ_n} → ρ_{μ'}` pointwise, and `‖f_n‖_{F^p_{φ_n}} ≤ M`, then a
subsequence converges locally uniformly to an entire `g` with
`‖g‖_{F^p_{φ'}} ≤ liminf ‖f_n‖_{F^p_{φ_n}}`. -/
theorem exists_subseq_tendsto_fock (Cd : ℝ≥0) {p : ℝ≥0∞} (hp : 1 ≤ p) {φs : ℕ → ℂ → ℝ}
    {μs : ℕ → Measure ℂ} (hφs : ∀ n, IsDoublingWeight (φs n) (μs n))
    (hd : ∀ n, IsDoublingWith (μs n) Cd) {φ' : ℂ → ℝ} {μ' : Measure ℂ}
    (hφ' : TendstoLocallyUniformly φs φ' atTop)
    (hρ : ∀ z, Tendsto (fun n ↦ massRadius (μs n) z) atTop (𝓝 (massRadius μ' z)))
    {fs : ℕ → ℂ → ℂ} (hf : ∀ n, Differentiable ℂ (fs n)) {M : ℝ≥0}
    (hM : ∀ n, fockNorm (φs n) (μs n) p (fs n) ≤ M) :
    ∃ (ns : ℕ → ℕ) (g : ℂ → ℂ), StrictMono ns ∧ Differentiable ℂ g ∧
      TendstoLocallyUniformly (fun k ↦ fs (ns k)) g atTop ∧
      fockNorm φ' μ' p g ≤ liminf (fun n ↦ fockNorm (φs n) (μs n) p (fs n)) atTop := sorry

end MMO
