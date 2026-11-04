import MarcoMassanedaOrtega.Corona

/-!
# M08 (part 2) — Transfer between comparable weights

See `blueprint/M08_Regularization.md`, §4.1.  If `|φ - ψ| ≤ C` and `ρ_μ ≃ ρ_ν`, the spaces
`F^p_φ = F^p_ψ` and `ℓ^p_φ(Λ) = ℓ^p_ψ(Λ)` coincide with equivalent norms, so `Int`, `Samp`,
`ρ`-separation and finite unions of separated sequences are the same for both weights.
The densities need more: they are unchanged by a bounded rescaling of the radius function
(`densityWith_eq_of_comparable`), and by replacing `μ` by a measure `ν` that is asymptotically
equal to `μ` on large discs (`density_eq_of_sandwich`; this uses Lemma 11 of M04, `lemma11`).
The last section restates these facts in the forms used by M14–M19.

**Measurability.** The `F^p` part (`p < ∞`) needs `φ` and `ψ` measurable: `eLpNorm` is `∞` for a
function that is not `AEStronglyMeasurable`, and `f e^{-ψ}` need not be when `ψ` is an arbitrary
function with `|φ - ψ| ≤ C`.  The proved forms are the `*_of_measurable` lemmas; the scaffold forms
without measurability (`fockNorm_le`, `exists_fockNorm_le`, `memFock_iff`, `isSampling_iff`,
`isInterpolating_iff`, `isSampling_iff_of_comparable`, `isInterpolating_iff_of_comparable`) are
false and keep their `sorry` (blueprint M08, §7).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Comparable weights -/

/-- `(φ, μ)` and `(ψ, ν)` are *comparable with constant `C ≥ 1`*: `|φ - ψ| ≤ C` and
`C⁻¹ ρ_μ ≤ ρ_ν ≤ C ρ_μ`. -/
structure IsComparableWeight (φ : ℂ → ℝ) (μ : Measure ℂ) (ψ : ℂ → ℝ) (ν : Measure ℂ)
    (C : ℝ) : Prop where
  one_le : 1 ≤ C
  abs_sub_le : ∀ z, |φ z - ψ z| ≤ C
  massRadius_le : ∀ z, massRadius ν z ≤ C * massRadius μ z
  le_massRadius : ∀ z, massRadius μ z ≤ C * massRadius ν z

namespace IsComparableWeight

variable {φ ψ : ℂ → ℝ} {μ ν : Measure ℂ} {C : ℝ}

theorem symm (h : IsComparableWeight φ μ ψ ν C) : IsComparableWeight ψ ν φ μ C :=
  ⟨h.one_le, fun z ↦ by rw [abs_sub_comm]; exact h.abs_sub_le z, h.le_massRadius, h.massRadius_le⟩

theorem pos (h : IsComparableWeight φ μ ψ ν C) : 0 < C :=
  one_pos.trans_le h.one_le

/-- `e^{-ψ} ≤ e^C e^{-φ}` (from `φ - ψ ≤ C`). -/
theorem exp_neg_le (h : IsComparableWeight φ μ ψ ν C) (z : ℂ) :
    Real.exp (-ψ z) ≤ Real.exp C * Real.exp (-φ z) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [(abs_le.mp (h.abs_sub_le z)).2]

/-- `|v| e^{-ψ} ≤ e^C |v| e^{-φ}` in `ℝ≥0∞`. -/
theorem ofReal_norm_mul_exp_neg_le (h : IsComparableWeight φ μ ψ ν C) (x : ℝ) (hx : 0 ≤ x)
    (z : ℂ) :
    ENNReal.ofReal (x * Real.exp (-ψ z)) ≤
      ENNReal.ofReal (Real.exp C) * ENNReal.ofReal (x * Real.exp (-φ z)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos C).le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc x * Real.exp (-ψ z) ≤ x * (Real.exp C * Real.exp (-φ z)) := by
        gcongr; exact h.exp_neg_le z
    _ = Real.exp C * (x * Real.exp (-φ z)) := by ring

/-- `σ_ν ≤ C² σ_μ`: the densities satisfy `ρ_ν⁻² ≤ C² ρ_μ⁻²`. -/
theorem sigmaMeasure_le (h : IsComparableWeight φ μ ψ ν C) :
    sigmaMeasure ν ≤ ENNReal.ofReal (C ^ 2) • sigmaMeasure μ := by
  unfold sigmaMeasure
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_mono (Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hC := h.pos
  rcases (massRadius_nonneg ν z).eq_or_lt with h0 | h0
  · rw [← h0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, inv_zero]
    positivity
  · have hμpos : 0 < massRadius μ z := by
      by_contra hc
      have h1 := h.massRadius_le z
      have h2 : C * massRadius μ z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC.le (not_lt.mp hc)
      linarith
    have hle : massRadius μ z / C ≤ massRadius ν z := by
      rw [div_le_iff₀ hC]; linarith [h.le_massRadius z]
    calc (massRadius ν z ^ 2)⁻¹ ≤ ((massRadius μ z / C) ^ 2)⁻¹ := by gcongr
      _ = C ^ 2 * (massRadius μ z ^ 2)⁻¹ := by field_simp

/-- The case `p = ∞` of the comparison of norms (no measurability involved). -/
theorem fockNorm_top_le (h : IsComparableWeight φ μ ψ ν C) (f : ℂ → ℂ) :
    fockNorm ψ ν ∞ f ≤ ENNReal.ofReal (Real.exp C) * fockNorm φ μ ∞ f := by
  simp only [fockNorm, ↓reduceIte]
  rw [ENNReal.mul_iSup]
  exact iSup_mono fun z ↦ h.ofReal_norm_mul_exp_neg_le ‖f z‖ (norm_nonneg _) z

/-- The comparison of the `L^p(σ)` norms for `p < ∞`, under the measurability of `φ` and `ψ`
(needed: `eLpNorm` is `∞` for a non-`AEStronglyMeasurable` function). -/
theorem eLpNorm_le_of_measurable (h : IsComparableWeight φ μ ψ ν C) (hφ : Measurable φ)
    (hψ : Measurable ψ) {p : ℝ≥0∞} (hp : p ≠ ∞) (f : ℂ → ℂ) :
    eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p (sigmaMeasure ν) ≤
      ENNReal.ofReal (C ^ 2) ^ (1 / p).toReal * (ENNReal.ofReal (Real.exp C) *
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p (sigmaMeasure μ)) := by
  set g : ℂ → ℂ := fun z ↦ f z * (Real.exp (-φ z) : ℂ) with hg_def
  set g' : ℂ → ℂ := fun z ↦ f z * (Real.exp (-ψ z) : ℂ) with hg'_def
  by_cases hg : AEStronglyMeasurable g (sigmaMeasure μ)
  · have hg' : AEStronglyMeasurable g' (sigmaMeasure μ) := by
      have heq : g' = fun z ↦ g z * (Real.exp (φ z - ψ z) : ℂ) := by
        funext z
        simp only [g, g', mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 4
        ring
      rw [heq]
      exact hg.mul
        (Complex.measurable_ofReal.comp (Real.measurable_exp.comp (hφ.sub hψ))).aestronglyMeasurable
    calc eLpNorm g' p (sigmaMeasure ν)
        ≤ eLpNorm g' p (ENNReal.ofReal (C ^ 2) • sigmaMeasure μ) :=
          eLpNorm_mono_measure _ h.sigmaMeasure_le
      _ = ENNReal.ofReal (C ^ 2) ^ (1 / p).toReal * eLpNorm g' p (sigmaMeasure μ) := by
          rw [eLpNorm_smul_measure_of_ne_top hp _ _ hg', smul_eq_mul]
      _ ≤ _ := by
          gcongr
          refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hg' (Eventually.of_forall fun z ↦ ?_) p
          simp only [g, g', norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]
          calc ‖f z‖ * Real.exp (-ψ z) ≤ ‖f z‖ * (Real.exp C * Real.exp (-φ z)) := by
                gcongr; exact h.exp_neg_le z
            _ = Real.exp C * (‖f z‖ * Real.exp (-φ z)) := by ring
  · have h1 : ENNReal.ofReal (Real.exp C) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos C)).ne'
    have h2 : ENNReal.ofReal (C ^ 2) ^ (1 / p).toReal ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (pow_pos h.pos 2)) ENNReal.ofReal_ne_top).ne'
    rw [eLpNorm_of_not_aestronglyMeasurable hg, ENNReal.mul_top h1, ENNReal.mul_top h2]
    exact le_top

/-- `‖f‖_{F^p_ψ} ≤ (C²)^{1/p} e^C ‖f‖_{F^p_φ}` for `p < ∞`, `φ, ψ` measurable. -/
theorem fockNorm_le_of_ne_top (h : IsComparableWeight φ μ ψ ν C) (hφ : Measurable φ)
    (hψ : Measurable ψ) {p : ℝ≥0∞} (hp : p ≠ ∞) (f : ℂ → ℂ) :
    fockNorm ψ ν p f ≤
      ENNReal.ofReal (C ^ 2) ^ (1 / p).toReal * (ENNReal.ofReal (Real.exp C) * fockNorm φ μ p f) := by
  simp only [fockNorm, hp, ↓reduceIte]
  exact h.eLpNorm_le_of_measurable hφ hψ hp f

/-- `fockNorm_le` under the (necessary) measurability of `φ` and `ψ`. -/
theorem fockNorm_le_of_measurable (h : IsComparableWeight φ μ ψ ν C) (hφ : Measurable φ)
    (hψ : Measurable ψ) {p : ℝ≥0∞} (hp : 1 ≤ p) (f : ℂ → ℂ) :
    fockNorm ψ ν p f ≤ ENNReal.ofReal (Real.exp C * C ^ 2) * fockNorm φ μ p f := by
  have hC2 : 1 ≤ ENNReal.ofReal (C ^ 2) := ENNReal.one_le_ofReal.mpr (one_le_pow₀ h.one_le)
  rw [ENNReal.ofReal_mul (Real.exp_pos C).le]
  by_cases hpt : p = ∞
  · subst hpt
    calc fockNorm ψ ν ∞ f ≤ ENNReal.ofReal (Real.exp C) * fockNorm φ μ ∞ f := h.fockNorm_top_le f
      _ ≤ _ := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) hC2
  · have ht : (1 / p).toReal ≤ 1 := by
      have : 1 / p ≤ 1 := by rw [one_div]; exact ENNReal.inv_le_one.mpr hp
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top this
    calc _ ≤ _ := h.fockNorm_le_of_ne_top hφ hψ hpt f
      _ ≤ ENNReal.ofReal (C ^ 2) * (ENNReal.ofReal (Real.exp C) * fockNorm φ μ p f) := by
        gcongr
        simpa using ENNReal.rpow_le_rpow_of_exponent_le hC2 ht
      _ = _ := by ring

/-- `‖f‖_{F^p_ψ} ≤ e^C C² ‖f‖_{F^p_φ}` for `p ≥ 1`.
**False as stated** (kept `sorry`, reported): without measurability of the weights,
`eLpNorm` is `∞` for the non-`AEStronglyMeasurable` `f e^{-ψ}`; counterexample `φ = |z|²`,
`ψ = φ + 1_V` with `V` not Lebesgue measurable, `μ = ν = volume`, `C = 1` (M08 doc §7).  The
corrected form, with `Measurable` hypotheses, is `fockNorm_le_of_measurable`. -/
theorem fockNorm_le (h : IsComparableWeight φ μ ψ ν C) {p : ℝ≥0∞} (hp : 1 ≤ p) (f : ℂ → ℂ) :
    fockNorm ψ ν p f ≤ ENNReal.ofReal (Real.exp C * C ^ 2) * fockNorm φ μ p f := sorry

/-- `exists_fockNorm_le` under the (necessary) measurability of `φ` and `ψ`.  For `p = 0` the
constant is `1` (not `0`: `eLpNorm g 0 σ = ∞` if `g` is not `AEStronglyMeasurable`). -/
theorem exists_fockNorm_le_of_measurable (h : IsComparableWeight φ μ ψ ν C) (hφ : Measurable φ)
    (hψ : Measurable ψ) (p : ℝ≥0∞) :
    ∃ c : ℝ≥0, ∀ f : ℂ → ℂ, fockNorm ψ ν p f ≤ c * fockNorm φ μ p f := by
  by_cases hp : p = ∞
  · subst hp
    exact ⟨Real.toNNReal (Real.exp C), fun f ↦ h.fockNorm_top_le f⟩
  · refine ⟨(ENNReal.ofReal (C ^ 2) ^ (1 / p).toReal * ENNReal.ofReal (Real.exp C)).toNNReal,
      fun f ↦ ?_⟩
    rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
      ENNReal.toReal_nonneg ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top), mul_assoc]
    exact h.fockNorm_le_of_ne_top hφ hψ hp f

/-- For every `p` (with a `p`-dependent constant).
**False as stated** (kept `sorry`, reported): without measurability of the weights,
`eLpNorm` is `∞` for the non-`AEStronglyMeasurable` `f e^{-ψ}`; counterexample `φ = |z|²`,
`ψ = φ + 1_V` with `V` not Lebesgue measurable, `μ = ν = volume`, `C = 1` (M08 doc §7).  The
corrected form, with `Measurable` hypotheses, is `exists_fockNorm_le_of_measurable`. -/
theorem exists_fockNorm_le (h : IsComparableWeight φ μ ψ ν C) (p : ℝ≥0∞) :
    ∃ c : ℝ≥0, ∀ f : ℂ → ℂ, fockNorm ψ ν p f ≤ c * fockNorm φ μ p f := sorry

/-- `memFock_iff` under the (necessary) measurability of `φ` and `ψ`. -/
theorem memFock_iff_of_measurable (h : IsComparableWeight φ μ ψ ν C) (hφ : Measurable φ)
    (hψ : Measurable ψ) (p : ℝ≥0∞) (f : ℂ → ℂ) : MemFock ψ ν p f ↔ MemFock φ μ p f := by
  obtain ⟨c, hc⟩ := h.exists_fockNorm_le_of_measurable hφ hψ p
  obtain ⟨c', hc'⟩ := h.symm.exists_fockNorm_le_of_measurable hψ hφ p
  exact ⟨fun hf ↦ ⟨hf.1, (hc' f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2)⟩,
    fun hf ↦ ⟨hf.1, (hc f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2)⟩⟩

/-- **False as stated** (kept `sorry`, reported): without measurability of the weights,
`eLpNorm` is `∞` for the non-`AEStronglyMeasurable` `f e^{-ψ}`; counterexample `φ = |z|²`,
`ψ = φ + 1_V` with `V` not Lebesgue measurable, `μ = ν = volume`, `C = 1` (M08 doc §7).  The
corrected form, with `Measurable` hypotheses, is `memFock_iff_of_measurable`. -/
theorem memFock_iff (h : IsComparableWeight φ μ ψ ν C) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    MemFock ψ ν p f ↔ MemFock φ μ p f := sorry

theorem seqNorm_le (h : IsComparableWeight φ μ ψ ν C) (p : ℝ≥0∞) (Λ : Set ℂ) (v : ℂ → ℂ) :
    seqNorm ψ p Λ v ≤ ENNReal.ofReal (Real.exp C) * seqNorm φ p Λ v := by
  have hpt : ∀ a, ENNReal.ofReal (‖v a‖ * Real.exp (-ψ a)) ≤
      ENNReal.ofReal (Real.exp C) * ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) := fun a ↦
    h.ofReal_norm_mul_exp_neg_le _ (norm_nonneg _) a
  unfold seqNorm
  split_ifs with hp
  · simp only [ENNReal.mul_iSup]
    exact iSup₂_mono fun a _ ↦ hpt a
  · rcases (ENNReal.toReal_nonneg : 0 ≤ p.toReal).eq_or_lt with ht | ht
    · rw [← ht]
      simp only [ENNReal.rpow_zero, div_zero, mul_one]
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by linarith [h.one_le]))
    · set t := p.toReal
      calc (∑' a : Λ, ENNReal.ofReal (‖v a‖ * Real.exp (-ψ a)) ^ t) ^ (1 / t)
          ≤ (∑' a : Λ, ENNReal.ofReal (Real.exp C) ^ t *
              ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ^ t) ^ (1 / t) := by
            gcongr with a
            rw [← ENNReal.mul_rpow_of_nonneg _ _ ht.le]
            exact ENNReal.rpow_le_rpow (hpt a) ht.le
        _ = ENNReal.ofReal (Real.exp C) *
            (∑' a : Λ, ENNReal.ofReal (‖v a‖ * Real.exp (-φ a)) ^ t) ^ (1 / t) := by
            rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ← ENNReal.rpow_mul, mul_one_div_cancel ht.ne', ENNReal.rpow_one]

/-- Transfer of sampling, one direction, under the measurability of `φ` and `ψ`. -/
theorem isSampling_of_isSampling_of_measurable (h : IsComparableWeight φ μ ψ ν C)
    (hφ : Measurable φ) (hψ : Measurable ψ) {p : ℝ≥0∞} {Λ : Set ℂ}
    (hs : IsSampling φ μ p Λ) : IsSampling ψ ν p Λ := by
  obtain ⟨Cs, hCs, hs⟩ := hs
  obtain ⟨c, hc⟩ := h.exists_fockNorm_le_of_measurable hφ hψ p
  obtain ⟨c', hc'⟩ := h.symm.exists_fockNorm_le_of_measurable hψ hφ p
  set e : ℝ≥0 := Real.toNNReal (Real.exp C)
  have he : ∀ v, seqNorm ψ p Λ v ≤ e * seqNorm φ p Λ v := fun v ↦ h.seqNorm_le p Λ v
  have he' : ∀ v, seqNorm φ p Λ v ≤ e * seqNorm ψ p Λ v := fun v ↦ h.symm.seqNorm_le p Λ v
  set K : ℝ≥0 := max 1 (max (c * Cs * e) (e * Cs * c'))
  have hK0 : (K : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (lt_max_of_lt_left one_pos).ne'
  refine ⟨K, lt_max_of_lt_left one_pos, fun f hf ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hs f ((h.memFock_iff_of_measurable hφ hψ p f).mp hf)
  constructor
  · intro hp
    have h1' : seqNorm φ p Λ f ≤ Cs * fockNorm φ μ p f :=
      (ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.mpr hCs.ne') ENNReal.coe_ne_top).mp (h1 hp)
    rw [ENNReal.inv_mul_le_iff hK0 ENNReal.coe_ne_top]
    calc seqNorm ψ p Λ f ≤ e * seqNorm φ p Λ f := he f
      _ ≤ e * (Cs * (c' * fockNorm ψ ν p f)) := by
          gcongr; exact h1'.trans (by gcongr; exact hc' f)
      _ = ((e * Cs * c' : ℝ≥0) : ℝ≥0∞) * fockNorm ψ ν p f := by push_cast; ring
      _ ≤ K * fockNorm ψ ν p f := by
          gcongr; exact le_max_of_le_right (le_max_right _ _)
  · calc fockNorm ψ ν p f ≤ c * fockNorm φ μ p f := hc f
      _ ≤ c * (Cs * (e * seqNorm ψ p Λ f)) := by
          gcongr; exact h2.trans (by gcongr; exact he' f)
      _ = ((c * Cs * e : ℝ≥0) : ℝ≥0∞) * seqNorm ψ p Λ f := by push_cast; ring
      _ ≤ K * seqNorm ψ p Λ f := by
          gcongr; exact le_max_of_le_right (le_max_left _ _)

/-- `isSampling_iff` under the (necessary) measurability of `φ` and `ψ`. -/
theorem isSampling_iff_of_measurable (h : IsComparableWeight φ μ ψ ν C) (hφ : Measurable φ)
    (hψ : Measurable ψ) (p : ℝ≥0∞) (Λ : Set ℂ) : IsSampling ψ ν p Λ ↔ IsSampling φ μ p Λ :=
  ⟨h.symm.isSampling_of_isSampling_of_measurable hψ hφ,
    h.isSampling_of_isSampling_of_measurable hφ hψ⟩

/-- **False as stated** (kept `sorry`, reported): without measurability of the weights,
`eLpNorm` is `∞` for the non-`AEStronglyMeasurable` `f e^{-ψ}`; counterexample `φ = |z|²`,
`ψ = φ + 1_V` with `V` not Lebesgue measurable, `μ = ν = volume`, `C = 1` (M08 doc §7).  The
corrected form, with `Measurable` hypotheses, is `isSampling_iff_of_measurable`. -/
theorem isSampling_iff (h : IsComparableWeight φ μ ψ ν C) (p : ℝ≥0∞) (Λ : Set ℂ) :
    IsSampling ψ ν p Λ ↔ IsSampling φ μ p Λ := sorry

/-- Transfer of interpolation, one direction, under the measurability of `φ` and `ψ`. -/
theorem isInterpolating_of_isInterpolating_of_measurable (h : IsComparableWeight φ μ ψ ν C)
    (hφ : Measurable φ) (hψ : Measurable ψ) {p : ℝ≥0∞} {Λ : Set ℂ}
    (hi : IsInterpolating φ μ p Λ) : IsInterpolating ψ ν p Λ := by
  intro v hv
  obtain ⟨f, hf, hfv⟩ :=
    hi v ((h.symm.seqNorm_le p Λ v).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv))
  exact ⟨f, (h.memFock_iff_of_measurable hφ hψ p f).mpr hf, hfv⟩

/-- `isInterpolating_iff` under the (necessary) measurability of `φ` and `ψ`. -/
theorem isInterpolating_iff_of_measurable (h : IsComparableWeight φ μ ψ ν C)
    (hφ : Measurable φ) (hψ : Measurable ψ) (p : ℝ≥0∞) (Λ : Set ℂ) :
    IsInterpolating ψ ν p Λ ↔ IsInterpolating φ μ p Λ :=
  ⟨h.symm.isInterpolating_of_isInterpolating_of_measurable hψ hφ,
    h.isInterpolating_of_isInterpolating_of_measurable hφ hψ⟩

/-- **False as stated** (kept `sorry`, reported): without measurability of the weights,
`eLpNorm` is `∞` for the non-`AEStronglyMeasurable` `f e^{-ψ}`; counterexample `φ = |z|²`,
`ψ = φ + 1_V` with `V` not Lebesgue measurable, `μ = ν = volume`, `C = 1` (M08 doc §7).  The
corrected form, with `Measurable` hypotheses, is `isInterpolating_iff_of_measurable`. -/
theorem isInterpolating_iff (h : IsComparableWeight φ μ ψ ν C) (p : ℝ≥0∞) (Λ : Set ℂ) :
    IsInterpolating ψ ν p Λ ↔ IsInterpolating φ μ p Λ := sorry

end IsComparableWeight

/-! ## Separation only depends on `ρ` up to constants -/

theorem isRhoSeparatedWith_of_massRadius_le {μ ν : Measure ℂ} {C δ : ℝ} (hC : 0 < C)
    (h : ∀ z, massRadius ν z ≤ C * massRadius μ z) {Λ : Set ℂ} (hΛ : IsRhoSeparatedWith μ δ Λ) :
    IsRhoSeparatedWith ν (δ / C) Λ := by
  intro a ha b hb hab
  have hd := hΛ a ha b hb hab
  rcases le_or_gt 0 δ with hδ | hδ
  · calc δ / C * max (massRadius ν a) (massRadius ν b)
        ≤ δ / C * (C * max (massRadius μ a) (massRadius μ b)) := by
          gcongr
          rw [mul_max_of_nonneg _ _ hC.le]
          exact max_le_max (h a) (h b)
      _ = δ * max (massRadius μ a) (massRadius μ b) := by field_simp
      _ ≤ dist a b := hd
  · have : δ / C * max (massRadius ν a) (massRadius ν b) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hδ.le hC.le)
        (le_max_of_le_left (massRadius_nonneg ν a))
    exact this.trans dist_nonneg

theorem isRhoSeparated_iff_of_massRadius_le {μ ν : Measure ℂ} {C : ℝ}
    (h₁ : ∀ z, massRadius ν z ≤ C * massRadius μ z) (h₂ : ∀ z, massRadius μ z ≤ C * massRadius ν z)
    (Λ : Set ℂ) : IsRhoSeparated ν Λ ↔ IsRhoSeparated μ Λ := by
  rcases le_or_gt C 0 with hC | hC
  · -- both radius functions vanish identically
    have hzero : ∀ (μ₁ μ₂ : Measure ℂ), (∀ z, massRadius μ₁ z ≤ C * massRadius μ₂ z) →
        ∀ z, massRadius μ₁ z = 0 := fun μ₁ μ₂ h z ↦
      le_antisymm ((h z).trans (mul_nonpos_of_nonpos_of_nonneg hC (massRadius_nonneg μ₂ z)))
        (massRadius_nonneg μ₁ z)
    have hsep : ∀ μ' : Measure ℂ, (∀ z, massRadius μ' z = 0) → IsRhoSeparated μ' Λ :=
      fun μ' h0 ↦ ⟨1, one_pos, fun a _ b _ _ ↦ by simp [h0, dist_nonneg]⟩
    exact ⟨fun _ ↦ hsep μ (hzero μ ν h₂), fun _ ↦ hsep ν (hzero ν μ h₁)⟩
  · constructor
    · rintro ⟨δ, hδ, hs⟩
      exact ⟨δ / C, div_pos hδ hC, isRhoSeparatedWith_of_massRadius_le hC h₂ hs⟩
    · rintro ⟨δ, hδ, hs⟩
      exact ⟨δ / C, div_pos hδ hC, isRhoSeparatedWith_of_massRadius_le hC h₁ hs⟩

theorem isFiniteUnionRhoSeparated_iff_of_massRadius_le {μ ν : Measure ℂ} {C : ℝ}
    (h₁ : ∀ z, massRadius ν z ≤ C * massRadius μ z) (h₂ : ∀ z, massRadius μ z ≤ C * massRadius ν z)
    (Λ : Set ℂ) : IsFiniteUnionRhoSeparated ν Λ ↔ IsFiniteUnionRhoSeparated μ Λ := by
  unfold IsFiniteUnionRhoSeparated
  simp_rw [isRhoSeparated_iff_of_massRadius_le h₁ h₂]

/-! ## Comparable measures -/

/-- Comparable measures `a μ ≤ ν ≤ b μ` (with `μ` doubling) have comparable mass radii, with a
constant depending only on `Cd, a, b`. -/
theorem massRadius_comparison_of_comparable_measure (Cd : ℝ≥0) (a b : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ μ ν : Measure ℂ, IsDoublingMeasure μ Cd →
      ENNReal.ofReal a • μ ≤ ν → ν ≤ ENNReal.ofReal b • μ →
        ∀ z, massRadius ν z ≤ C * massRadius μ z ∧ massRadius μ z ≤ C * massRadius ν z := by
  obtain ⟨Aa, hAa, hA⟩ := massRadius_smul_comparison Cd a ha
  by_cases hb : 0 < b
  swap
  · -- `ν ≤ 0`, incompatible with `a μ ≤ ν`, `μ ≠ 0`
    refine ⟨Aa, hAa, fun μ ν hμ h₁ h₂ z ↦ ?_⟩
    exfalso
    rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hb), zero_smul] at h₂
    have h0 : ENNReal.ofReal a • μ = 0 := le_antisymm (h₁.trans h₂) (Measure.zero_le _)
    apply hμ.ne_zero
    rw [← Measure.measure_univ_eq_zero]
    have := congrArg (fun m : Measure ℂ ↦ m univ) h0
    simp only [Measure.smul_apply, smul_eq_mul, Measure.coe_zero, Pi.zero_apply,
      mul_eq_zero] at this
    exact this.resolve_left (ENNReal.ofReal_pos.mpr ha).ne'
  obtain ⟨Ab, hAb, hB⟩ := massRadius_smul_comparison Cd b hb
  refine ⟨max Aa Ab, le_max_of_le_left hAa, fun μ ν hμ h₁ h₂ z ↦ ?_⟩
  have hμa : IsDoublingMeasure (ENNReal.ofReal a • μ) Cd :=
    hμ.smul (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top
  have hr := hμa.massRadius_pos z
  have h1 : 1 ≤ (ENNReal.ofReal a • μ) (ball z (massRadius (ENNReal.ofReal a • μ) z)) :=
    (hμa.one_le_measure_ball_iff z).mpr le_rfl
  have hνa : massRadius ν z ≤ massRadius (ENNReal.ofReal a • μ) z :=
    massRadius_antitone_measure h₁ ⟨_, hr, h1⟩
  have hbν : massRadius (ENNReal.ofReal b • μ) z ≤ massRadius ν z :=
    massRadius_antitone_measure h₂ ⟨_, hr, h1.trans (Measure.le_iff'.mp h₁ _)⟩
  have hρμ := massRadius_nonneg μ z
  have hρν := massRadius_nonneg ν z
  obtain ⟨-, ha2⟩ := hA μ hμ z
  obtain ⟨hb1, -⟩ := hB μ hμ z
  constructor
  · calc massRadius ν z ≤ Aa * massRadius μ z := hνa.trans ha2
      _ ≤ max Aa Ab * massRadius μ z := by gcongr; exact le_max_left _ _
  · have : massRadius μ z ≤ Ab * massRadius (ENNReal.ofReal b • μ) z :=
      (inv_mul_le_iff₀ (by linarith)).mp hb1
    calc massRadius μ z ≤ Ab * massRadius ν z := this.trans (by gcongr)
      _ ≤ max Aa Ab * massRadius ν z := by gcongr; exact le_max_right _ _

/-- A measure comparable to a doubling measure is doubling. -/
theorem isDoublingWith_of_comparable_measure {μ ν : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingWith μ Cd) {a b : ℝ} (ha : 0 < a) (h₁ : ENNReal.ofReal a • μ ≤ ν) (h₂ : ν ≤ ENNReal.ofReal b • μ) :
    IsDoublingWith ν (Cd * Real.toNNReal (b / a)) := by
  intro z r hr
  rcases le_or_gt b 0 with hb | hb
  · have h0 : ν (ball z (2 * r)) = 0 := by
      have := Measure.le_iff'.mp h₂ (ball z (2 * r))
      rwa [Measure.smul_apply, ENNReal.ofReal_eq_zero.mpr hb, zero_smul,
        nonpos_iff_eq_zero] at this
    rw [h0]
    exact zero_le
  · have hA : ν (ball z (2 * r)) ≤ ENNReal.ofReal b * μ (ball z (2 * r)) :=
      Measure.le_iff'.mp h₂ _
    have hB : ENNReal.ofReal a * μ (ball z r) ≤ ν (ball z r) := Measure.le_iff'.mp h₁ _
    have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
    calc ν (ball z (2 * r)) ≤ ENNReal.ofReal b * μ (ball z (2 * r)) := hA
      _ ≤ ENNReal.ofReal b * (Cd * μ (ball z r)) := by gcongr; exact hμ z r hr
      _ = Cd * ENNReal.ofReal (b / a) * (ENNReal.ofReal a * μ (ball z r)) := by
          rw [ENNReal.ofReal_div_of_pos ha]
          conv_lhs => rw [← ENNReal.div_mul_cancel ha0 ENNReal.ofReal_ne_top (b := ENNReal.ofReal b)]
          ring
      _ ≤ Cd * ENNReal.ofReal (b / a) * ν (ball z r) := by gcongr
      _ = ((Cd * Real.toNNReal (b / a) : ℝ≥0) : ℝ≥0∞) * ν (ball z r) := by
          rw [ENNReal.coe_mul]; rfl

/-! ## Densities with respect to a general radius function -/

/-- The density quotient with respect to the measure `μ` and an arbitrary radius function `ρ`:
`#(Λ ∩ D̄(z, rρ(z))) / μ(D(z, rρ(z)))`. -/
def densityQuotWith (μ : Measure ℂ) (ρ : ℂ → ℝ) (Λ : Set ℂ) (r : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ((Λ ∩ closedBall z (r * ρ z)).encard : ℝ≥0∞) / μ (ball z (r * ρ z))

/-- `limsup_{r → ∞} sup_z` of `densityQuotWith`. -/
def upperDensityWith (μ : Measure ℂ) (ρ : ℂ → ℝ) (Λ : Set ℂ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ⨆ z : ℂ, densityQuotWith μ ρ Λ r z) atTop

/-- `liminf_{r → ∞} inf_z` of `densityQuotWith`. -/
def lowerDensityWith (μ : Measure ℂ) (ρ : ℂ → ℝ) (Λ : Set ℂ) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ⨅ z : ℂ, densityQuotWith μ ρ Λ r z) atTop

theorem upperDensity_eq_upperDensityWith (μ : Measure ℂ) (Λ : Set ℂ) :
    upperDensity μ Λ = upperDensityWith μ (massRadius μ) Λ := rfl

theorem lowerDensity_eq_lowerDensityWith (μ : Measure ℂ) (Λ : Set ℂ) :
    lowerDensity μ Λ = lowerDensityWith μ (massRadius μ) Λ := rfl

/-- Rescaling the radius inside the density quotient: `Q_{ρ'}(r, z) = Q_ρ(r ρ'(z)/ρ(z), z)`. -/
theorem densityQuotWith_eq_rescale (μ : Measure ℂ) {ρ : ℂ → ℝ} (ρ' : ℂ → ℝ) (Λ : Set ℂ)
    {z : ℂ} (hz : ρ z ≠ 0) (r : ℝ) :
    densityQuotWith μ ρ' Λ r z = densityQuotWith μ ρ Λ (r * ρ' z / ρ z) z := by
  simp only [densityQuotWith, div_mul_cancel₀ _ hz]

/-- One half of `densityWith_eq_of_comparable`: if `ρ ≤ C ρ'` (so the `ρ'`-discs of radius `r`
are `ρ`-discs of radius `≥ r / C`), then `D⁺_{ρ'} ≤ D⁺_ρ` and `D⁻_ρ ≤ D⁻_{ρ'}`. -/
theorem densityWith_le_of_le {μ : Measure ℂ} {ρ ρ' : ℂ → ℝ} {C : ℝ} (hC : 0 < C)
    (hρ : ∀ z, 0 < ρ z) (h : ∀ z, ρ z ≤ C * ρ' z) (Λ : Set ℂ) :
    upperDensityWith μ ρ' Λ ≤ upperDensityWith μ ρ Λ ∧
      lowerDensityWith μ ρ Λ ≤ lowerDensityWith μ ρ' Λ := by
  have key : ∀ R r : ℝ, max (C * R) 0 ≤ r → ∀ z, R ≤ r * ρ' z / ρ z := by
    intro R r hr z
    have hr0 : 0 ≤ r := (le_max_right _ _).trans hr
    have hCR : C * R ≤ r := (le_max_left _ _).trans hr
    rw [le_div_iff₀ (hρ z)]
    nlinarith [mul_le_mul_of_nonneg_left hCR (hρ z).le, mul_nonneg hr0 (sub_nonneg.mpr (h z))]
  constructor
  · unfold upperDensityWith
    rw [limsup_eq, limsup_eq]
    refine sInf_le_sInf fun a ha ↦ ?_
    simp only [Set.mem_ofPred_eq, eventually_atTop] at ha ⊢
    obtain ⟨R, hR⟩ := ha
    refine ⟨max (C * R) 0, fun r hr ↦ iSup_le fun z ↦ ?_⟩
    rw [densityQuotWith_eq_rescale μ ρ' Λ (hρ z).ne']
    exact (le_iSup (fun z' ↦ densityQuotWith μ ρ Λ (r * ρ' z / ρ z) z') z).trans
      (hR _ (key R r hr z))
  · unfold lowerDensityWith
    rw [liminf_eq, liminf_eq]
    refine sSup_le_sSup fun a ha ↦ ?_
    simp only [Set.mem_ofPred_eq, eventually_atTop] at ha ⊢
    obtain ⟨R, hR⟩ := ha
    refine ⟨max (C * R) 0, fun r hr ↦ le_iInf fun z ↦ ?_⟩
    rw [densityQuotWith_eq_rescale μ ρ' Λ (hρ z).ne']
    exact (hR _ (key R r hr z)).trans
      (iInf_le (fun z' ↦ densityQuotWith μ ρ Λ (r * ρ' z / ρ z) z') z)

/-- **Bounded rescaling of the radius does not change the densities**: if
`C⁻¹ ρ ≤ ρ' ≤ C ρ` with `ρ > 0`, then `limsup_r sup_z` and `liminf_r inf_z` of the density
quotients for `ρ` and `ρ'` coincide (the measure `μ` in the denominator is the same). -/
theorem densityWith_eq_of_comparable {μ : Measure ℂ} {ρ ρ' : ℂ → ℝ} {C : ℝ} (hC : 0 < C)
    (hρ : ∀ z, 0 < ρ z) (h₁ : ∀ z, ρ' z ≤ C * ρ z) (h₂ : ∀ z, ρ z ≤ C * ρ' z) (Λ : Set ℂ) :
    upperDensityWith μ ρ' Λ = upperDensityWith μ ρ Λ ∧
      lowerDensityWith μ ρ' Λ = lowerDensityWith μ ρ Λ := by
  have hρ' : ∀ z, 0 < ρ' z := fun z ↦ pos_of_mul_pos_right ((hρ z).trans_le (h₂ z)) hC.le
  have H₁ := densityWith_le_of_le (μ := μ) hC hρ h₂ Λ
  have H₂ := densityWith_le_of_le (μ := μ) hC hρ' h₁ Λ
  exact ⟨le_antisymm H₁.1 H₂.1, le_antisymm H₂.2 H₁.2⟩

/-- `x ≤ a y` implies `N / y ≤ a (N / x)` in `ℝ≥0∞` (for `a ≠ 0, ∞`). -/
theorem ENNReal_div_le_mul_div_of_le_mul {a x y : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ∞)
    (h : x ≤ a * y) (N : ℝ≥0∞) : N / y ≤ a * (N / x) := by
  have h' : a⁻¹ * x ≤ y := (ENNReal.inv_mul_le_iff ha0 hat).mpr h
  calc N / y ≤ N / (a⁻¹ * x) := ENNReal.div_le_div_left h' N
    _ = a * (N / x) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hat))
        (Or.inl (ENNReal.inv_ne_top.mpr ha0)), inv_inv]
      ring

/-- If `x ≤ (1 + η) y` for every `η > 0`, then `x ≤ y` (in `ℝ≥0∞`). -/
theorem ENNReal_le_of_forall_le_one_add_mul {x y : ℝ≥0∞}
    (h : ∀ η : ℝ, 0 < η → x ≤ ENNReal.ofReal (1 + η) * y) : x ≤ y := by
  have h1 : Tendsto (fun η : ℝ ↦ 1 + η) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun η : ℝ ↦ 1 + η) (𝓝 0) (𝓝 (1 + 0)) := tendsto_const_nhds.add tendsto_id
    simpa using this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (1 + η) * y) (𝓝[>] 0) (𝓝 y) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inl (by simp))
  exact ge_of_tendsto h2 (eventually_nhdsWithin_of_forall fun η hη ↦ h η hη)

/-- **Asymptotically equal measures have the same densities** (with the radius `ρ_μ`): if
`μ(D^{s-ε(s)}_μ(z)) ≤ ν(D^s_μ(z)) ≤ μ(D^{s+ε(s)}_μ(z))` with `ε(s) = o(s)`, then the densities
of `Λ` computed with `ν` and the radius `ρ_μ` equal those of `μ` (Lemma 11 of M04). -/
theorem densityWith_eq_of_sandwich {μ ν : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {ε : ℝ → ℝ} (hε : Tendsto (fun s ↦ ε s / s) atTop (𝓝 0))
    (hsand : ∀ (z : ℂ) (s : ℝ), 0 < s →
      μ (rhoBall μ z (s - ε s)) ≤ ν (rhoBall μ z s) ∧ ν (rhoBall μ z s) ≤ μ (rhoBall μ z (s + ε s)))
    (Λ : Set ℂ) :
    upperDensityWith ν (massRadius μ) Λ = upperDensity μ Λ ∧
      lowerDensityWith ν (massRadius μ) Λ = lowerDensity μ Λ := by
  have key : ∀ η : ℝ, 0 < η →
      (upperDensityWith ν (massRadius μ) Λ ≤ ENNReal.ofReal (1 + η) * upperDensity μ Λ ∧
        upperDensity μ Λ ≤ ENNReal.ofReal (1 + η) * upperDensityWith ν (massRadius μ) Λ) ∧
      (lowerDensityWith ν (massRadius μ) Λ ≤ ENNReal.ofReal (1 + η) * lowerDensity μ Λ ∧
        lowerDensity μ Λ ≤ ENNReal.ofReal (1 + η) * lowerDensityWith ν (massRadius μ) Λ) := by
    intro η hη
    obtain ⟨R₀, hR₀, hR⟩ := lemma11 Cd ε hε η hη
    set a := ENNReal.ofReal (1 + η) with ha_def
    have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hat : a ≠ ∞ := ENNReal.ofReal_ne_top
    -- pointwise comparison of the quotients for `s ≥ R₀`
    have hpt : ∀ s, R₀ ≤ s → ∀ z,
        densityQuotWith ν (massRadius μ) Λ s z ≤ a * densityQuot μ Λ s z ∧
          densityQuot μ Λ s z ≤ a * densityQuotWith ν (massRadius μ) Λ s z := by
      intro s hs z
      obtain ⟨h1, h2⟩ := hR μ hμ z s hs
      obtain ⟨h3, h4⟩ := hsand z s (hR₀.trans_le hs)
      have hμν : μ (rhoBall μ z s) ≤ a * ν (rhoBall μ z s) := h2.trans (by gcongr)
      have hνμ : ν (rhoBall μ z s) ≤ a * μ (rhoBall μ z s) := h4.trans h1
      exact ⟨ENNReal_div_le_mul_div_of_le_mul ha0 hat hμν _,
        ENNReal_div_le_mul_div_of_le_mul ha0 hat hνμ _⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · unfold upperDensityWith upperDensity
      rw [← ENNReal.limsup_const_mul_of_ne_top hat]
      refine limsup_le_limsup ?_
      filter_upwards [eventually_ge_atTop R₀] with s hs
      rw [ENNReal.mul_iSup]
      exact iSup_mono fun z ↦ (hpt s hs z).1
    · unfold upperDensityWith upperDensity
      rw [← ENNReal.limsup_const_mul_of_ne_top hat]
      refine limsup_le_limsup ?_
      filter_upwards [eventually_ge_atTop R₀] with s hs
      rw [ENNReal.mul_iSup]
      exact iSup_mono fun z ↦ (hpt s hs z).2
    · unfold lowerDensityWith lowerDensity
      rw [← ENNReal.liminf_const_mul_of_ne_zero_of_ne_top ha0 hat]
      refine liminf_le_liminf ?_
      filter_upwards [eventually_ge_atTop R₀] with s hs
      rw [ENNReal.mul_iInf_of_ne ha0 hat]
      exact iInf_mono fun z ↦ (hpt s hs z).1
    · unfold lowerDensityWith lowerDensity
      rw [← ENNReal.liminf_const_mul_of_ne_zero_of_ne_top ha0 hat]
      refine liminf_le_liminf ?_
      filter_upwards [eventually_ge_atTop R₀] with s hs
      rw [ENNReal.mul_iInf_of_ne ha0 hat]
      exact iInf_mono fun z ↦ (hpt s hs z).2
  exact ⟨le_antisymm (ENNReal_le_of_forall_le_one_add_mul fun η hη ↦ (key η hη).1.1)
      (ENNReal_le_of_forall_le_one_add_mul fun η hη ↦ (key η hη).1.2),
    le_antisymm (ENNReal_le_of_forall_le_one_add_mul fun η hη ↦ (key η hη).2.1)
      (ENNReal_le_of_forall_le_one_add_mul fun η hη ↦ (key η hη).2.2)⟩

/-- **Densities of comparable doubling measures** (Remark 5 in general form): if `ρ_ν ≃ ρ_μ` and
`ν` is asymptotically equal to `μ` on large discs, then `D^±_ν(Λ) = D^±_μ(Λ)` for every `Λ`. -/
theorem density_eq_of_sandwich {μ ν : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {C : ℝ} (h₁ : ∀ z, massRadius ν z ≤ C * massRadius μ z)
    (h₂ : ∀ z, massRadius μ z ≤ C * massRadius ν z)
    {ε : ℝ → ℝ} (hε : Tendsto (fun s ↦ ε s / s) atTop (𝓝 0))
    (hsand : ∀ (z : ℂ) (s : ℝ), 0 < s →
      μ (rhoBall μ z (s - ε s)) ≤ ν (rhoBall μ z s) ∧ ν (rhoBall μ z s) ≤ μ (rhoBall μ z (s + ε s)))
    (Λ : Set ℂ) :
    upperDensity ν Λ = upperDensity μ Λ ∧ lowerDensity ν Λ = lowerDensity μ Λ := by
  have hC : 0 < C := by
    by_contra hc
    have h0 := (hμ.massRadius_pos 0).trans_le (h₂ 0)
    have : C * massRadius ν 0 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) (massRadius_nonneg ν 0)
    linarith
  have hcomp := densityWith_eq_of_comparable (μ := ν) hC hμ.massRadius_pos h₁ h₂ Λ
  have hsw := densityWith_eq_of_sandwich hμ hε hsand Λ
  exact ⟨hcomp.1.trans hsw.1, hcomp.2.trans hsw.2⟩

/-- **Densities for a multiple of the measure** (used in M19 for the weights `(1 ± ε) φ`):
`D^±_{cμ}(Λ) = c⁻¹ D^±_μ(Λ)`, although `ρ_{cμ} ≠ ρ_μ`. -/
theorem density_smul {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {c : ℝ}
    (hc : 0 < c) (Λ : Set ℂ) :
    upperDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * upperDensity μ Λ ∧
      lowerDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * lowerDensity μ Λ := by
  set c' := ENNReal.ofReal c with hc'_def
  have hc0 : c' ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hct : c' ≠ ∞ := ENNReal.ofReal_ne_top
  have hi0 : c'⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hct
  have hit : c'⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hc0
  obtain ⟨A, hA1, hA⟩ := massRadius_smul_comparison Cd c hc
  have hA0 : 0 < A := one_pos.trans_le hA1
  have hcomp := densityWith_eq_of_comparable (μ := μ) (ρ := massRadius μ)
    (ρ' := massRadius (c' • μ)) hA0 hμ.massRadius_pos (fun z ↦ (hA μ hμ z).2)
    (fun z ↦ (inv_mul_le_iff₀ hA0).mp (hA μ hμ z).1) Λ
  have hq : ∀ r z, densityQuot (c' • μ) Λ r z =
      c'⁻¹ * densityQuotWith μ (massRadius (c' • μ)) Λ r z := by
    intro r z
    simp only [densityQuot, densityQuotWith, Measure.smul_apply, smul_eq_mul]
    rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hc0) (Or.inl hct)]
    ring
  constructor
  · calc upperDensity (c' • μ) Λ
        = limsup (fun r : ℝ ↦ c'⁻¹ * ⨆ z, densityQuotWith μ (massRadius (c' • μ)) Λ r z)
            atTop := by
          simp only [upperDensity, hq, ENNReal.mul_iSup]
      _ = c'⁻¹ * upperDensityWith μ (massRadius (c' • μ)) Λ :=
          ENNReal.limsup_const_mul_of_ne_top hit
      _ = c'⁻¹ * upperDensity μ Λ := by rw [hcomp.1]; rfl
  · calc lowerDensity (c' • μ) Λ
        = liminf (fun r : ℝ ↦ c'⁻¹ * ⨅ z, densityQuotWith μ (massRadius (c' • μ)) Λ r z)
            atTop := by
          simp only [lowerDensity, hq, ENNReal.mul_iInf_of_ne hi0 hit]
      _ = c'⁻¹ * lowerDensityWith μ (massRadius (c' • μ)) Λ :=
          ENNReal.liminf_const_mul_of_ne_zero_of_ne_top hi0 hit
      _ = c'⁻¹ * lowerDensity μ Λ := by rw [hcomp.2]; rfl

/-! ## Corollaries in the forms used downstream (M14–M19) -/

/-- `D⁺_{cμ}(Λ) = c⁻¹ D⁺_μ(Λ)` (first half of `density_smul`). -/
theorem upperDensity_smul {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {c : ℝ}
    (hc : 0 < c) (Λ : Set ℂ) :
    upperDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * upperDensity μ Λ :=
  (density_smul hμ hc Λ).1

/-- `D⁻_{cμ}(Λ) = c⁻¹ D⁻_μ(Λ)` (second half of `density_smul`). -/
theorem lowerDensity_smul {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {c : ℝ}
    (hc : 0 < c) (Λ : Set ℂ) :
    lowerDensity (ENNReal.ofReal c • μ) Λ = (ENNReal.ofReal c)⁻¹ * lowerDensity μ Λ :=
  (density_smul hμ hc Λ).2

/-- Separation does not depend on a scaling of the measure (`ρ_{cμ} ≃ ρ_μ`). -/
theorem isRhoSeparated_smul_iff {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {c : ℝ} (hc : 0 < c) (Λ : Set ℂ) :
    IsRhoSeparated (ENNReal.ofReal c • μ) Λ ↔ IsRhoSeparated μ Λ := by
  obtain ⟨A, hA1, hA⟩ := massRadius_smul_comparison Cd c hc
  exact isRhoSeparated_iff_of_massRadius_le (fun z ↦ (hA μ hμ z).2)
    (fun z ↦ (inv_mul_le_iff₀ (one_pos.trans_le hA1)).mp (hA μ hμ z).1) Λ

/-- Separation for comparable radius functions `C⁻¹ ρ₁ ≤ ρ₂ ≤ C ρ₁` (`C > 0` is necessary: for
`C = 0` the hypothesis only says `ρ₂ ≡ 0`). -/
theorem isRhoSeparated_iff_of_comparable {μ₁ μ₂ : Measure ℂ} {C : ℝ}
    (hρ : ∀ z, C⁻¹ * massRadius μ₁ z ≤ massRadius μ₂ z ∧ massRadius μ₂ z ≤ C * massRadius μ₁ z)
    (hC : 0 < C) (Λ : Set ℂ) : IsRhoSeparated μ₁ Λ ↔ IsRhoSeparated μ₂ Λ :=
  (isRhoSeparated_iff_of_massRadius_le (fun z ↦ (hρ z).2)
    (fun z ↦ (inv_mul_le_iff₀ hC).mp (hρ z).1) Λ).symm

/-- The hypotheses of `isSampling_iff_of_comparable` give `IsComparableWeight` with the
constant `max C 1`. -/
theorem isComparableWeight_of_comparable {φ₁ φ₂ : ℂ → ℝ} {μ₁ μ₂ : Measure ℂ} {C : ℝ}
    (hC : 0 < C) (hφ : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (hρ : ∀ z, C⁻¹ * massRadius μ₁ z ≤ massRadius μ₂ z ∧ massRadius μ₂ z ≤ C * massRadius μ₁ z) :
    IsComparableWeight φ₁ μ₁ φ₂ μ₂ (max C 1) where
  one_le := le_max_right _ _
  abs_sub_le z := (hφ z).trans (le_max_left _ _)
  massRadius_le z :=
    (hρ z).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (massRadius_nonneg μ₁ z))
  le_massRadius z := ((inv_mul_le_iff₀ hC).mp (hρ z).1).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (massRadius_nonneg μ₂ z))

/-- `isSampling_iff_of_comparable` under the (necessary) measurability of `φ₁` and `φ₂`. -/
theorem isSampling_iff_of_comparable_of_measurable {φ₁ φ₂ : ℂ → ℝ} {μ₁ μ₂ : Measure ℂ} {C : ℝ}
    (hC : 0 < C) (hφ : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (hρ : ∀ z, C⁻¹ * massRadius μ₁ z ≤ massRadius μ₂ z ∧ massRadius μ₂ z ≤ C * massRadius μ₁ z)
    (hm₁ : Measurable φ₁) (hm₂ : Measurable φ₂) (p : ℝ≥0∞) (Λ : Set ℂ) :
    IsSampling φ₁ μ₁ p Λ ↔ IsSampling φ₂ μ₂ p Λ :=
  ((isComparableWeight_of_comparable hC hφ hρ).isSampling_iff_of_measurable hm₁ hm₂ p Λ).symm

/-- `isInterpolating_iff_of_comparable` under the (necessary) measurability of `φ₁` and `φ₂`. -/
theorem isInterpolating_iff_of_comparable_of_measurable {φ₁ φ₂ : ℂ → ℝ} {μ₁ μ₂ : Measure ℂ}
    {C : ℝ} (hC : 0 < C) (hφ : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (hρ : ∀ z, C⁻¹ * massRadius μ₁ z ≤ massRadius μ₂ z ∧ massRadius μ₂ z ≤ C * massRadius μ₁ z)
    (hm₁ : Measurable φ₁) (hm₂ : Measurable φ₂) (p : ℝ≥0∞) (Λ : Set ℂ) :
    IsInterpolating φ₁ μ₁ p Λ ↔ IsInterpolating φ₂ μ₂ p Λ :=
  ((isComparableWeight_of_comparable hC hφ hρ).isInterpolating_iff_of_measurable hm₁ hm₂ p
    Λ).symm

/-- Sampling for comparable weights `|φ₁ - φ₂| ≤ C`, `C⁻¹ ρ₁ ≤ ρ₂ ≤ C ρ₁` (no doubling needed;
`C > 0` excludes the degenerate `ρ₂ ≡ 0`).
**False as stated** (kept `sorry`, reported): without measurability of the weights,
`eLpNorm` is `∞` for the non-`AEStronglyMeasurable` `f e^{-ψ}`; counterexample `φ = |z|²`,
`ψ = φ + 1_V` with `V` not Lebesgue measurable, `μ = ν = volume`, `C = 1` (M08 doc §7).  The
corrected form, with `Measurable` hypotheses, is `isSampling_iff_of_comparable_of_measurable`. -/
theorem isSampling_iff_of_comparable {φ₁ φ₂ : ℂ → ℝ} {μ₁ μ₂ : Measure ℂ} {C : ℝ} (hC : 0 < C)
    (hφ : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (hρ : ∀ z, C⁻¹ * massRadius μ₁ z ≤ massRadius μ₂ z ∧ massRadius μ₂ z ≤ C * massRadius μ₁ z)
    (p : ℝ≥0∞) (Λ : Set ℂ) : IsSampling φ₁ μ₁ p Λ ↔ IsSampling φ₂ μ₂ p Λ := sorry

/-- Interpolation for comparable weights (as `isSampling_iff_of_comparable`).
**False as stated** (kept `sorry`, reported): without measurability of the weights,
`eLpNorm` is `∞` for the non-`AEStronglyMeasurable` `f e^{-ψ}`; counterexample `φ = |z|²`,
`ψ = φ + 1_V` with `V` not Lebesgue measurable, `μ = ν = volume`, `C = 1` (M08 doc §7).  The
corrected form, with `Measurable` hypotheses, is `isInterpolating_iff_of_comparable_of_measurable`. -/
theorem isInterpolating_iff_of_comparable {φ₁ φ₂ : ℂ → ℝ} {μ₁ μ₂ : Measure ℂ} {C : ℝ}
    (hC : 0 < C) (hφ : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (hρ : ∀ z, C⁻¹ * massRadius μ₁ z ≤ massRadius μ₂ z ∧ massRadius μ₂ z ≤ C * massRadius μ₁ z)
    (p : ℝ≥0∞) (Λ : Set ℂ) : IsInterpolating φ₁ μ₁ p Λ ↔ IsInterpolating φ₂ μ₂ p Λ := sorry

end MMO
