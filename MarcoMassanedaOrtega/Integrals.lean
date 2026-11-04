import MarcoMassanedaOrtega.Doubling.Basic

/-!
# M03 — Integrability of doubling measures and sums over separated sequences
(paper, §2.1, pp. 870–871): core API

Pre-agreed interface (blueprint `M00_Defs.md` §4, `M03_Integrals.md`).  The paper's
`1/(1 + d_φ(z, ζ)^m)` is replaced by `(1 + |z - ζ|/ρ(z))^{-m}` (blueprint §2.5).  All constants
depend only on the doubling constant `Cd` and the explicit parameters.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Lemma 5 (a): the logarithmic integral -/

/-- **Lemma 5(a)** (p. 870; [Chr91, Lemma 2.3]), at every scale:
`∫_{D(z,r)} log(2r/|z - ζ|) dμ(ζ) ≤ C μ(D(z, r))`. -/
theorem lemma5a (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (r : ℝ), 0 < r →
      ∫⁻ ζ in ball z r, ENNReal.ofReal (Real.log (2 * r / dist z ζ)) ∂μ ≤
        ENNReal.ofReal C * μ (ball z r) := sorry

/-- **Lemma 5(a), off-centre**: for every `w ∈ ℂ`,
`∫_{D(z,r)} log(2r/|w - ζ|) dμ(ζ) ≤ C μ(D(z, r))` (used for Green functions and log-potentials
of pieces of `μ`, M06; the integrand vanishes off `D(w, 2r)`). -/
theorem lemma5a_offCenter (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z w : ℂ) (r : ℝ),
      ∫⁻ ζ in ball z r, ENNReal.ofReal (Real.log (2 * r / dist w ζ)) ∂μ ≤
        ENNReal.ofReal C * μ (ball z r) := sorry

/-- `ζ ↦ log |w - ζ|` is locally integrable for a doubling measure (log-potentials of compactly
supported pieces of `μ` are well defined). -/
theorem IsDoublingMeasure.locallyIntegrable_log_norm_sub {μ : Measure ℂ} {Cd : ℝ≥0}
    (h : IsDoublingMeasure μ Cd) (w : ℂ) :
    LocallyIntegrable (fun ζ ↦ Real.log ‖w - ζ‖) μ := sorry

/-! ## Lemma 5 (b) and Remark 2 -/

/-- **Comparison of the two orientations of `qdist`**:
`(1 + |z-ζ|/ρ(z))^δ ≤ A (1 + |z-ζ|/ρ(ζ))`, with `A, δ` depending only on `Cd`.  (Applied to
`(ζ, z)` it gives the reverse comparison; it converts every decay estimate `(1 + qdist μ z ζ)^{-m}`
into one for `(1 + qdist μ ζ z)^{-m/δ}` and back.) -/
theorem one_add_qdist_rpow_le (Cd : ℝ≥0) :
    ∃ A δ : ℝ, 1 ≤ A ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ z ζ : ℂ, (1 + qdist μ z ζ) ^ δ ≤ A * (1 + qdist μ ζ z) := sorry

/-- **Lemma 5(b)** (p. 870): for `m` large, `sup_z ∫ (1 + |z-ζ|/ρ(z))^{-m} dμ(ζ) < ∞`. -/
theorem lemma5b (Cd : ℝ≥0) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ,
      IsDoublingMeasure μ Cd → ∀ z : ℂ,
        ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-m)) ∂μ ≤ ENNReal.ofReal C := sorry

/-- **Lemma 5(b)** with the decay measured from the variable of integration:
`sup_z ∫ (1 + |z-ζ|/ρ(ζ))^{-m} dμ(ζ) < ∞`. -/
theorem lemma5b' (Cd : ℝ≥0) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ,
      IsDoublingMeasure μ Cd → ∀ z : ℂ,
        ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-m)) ∂μ ≤ ENNReal.ofReal C := sorry

/-- **Lemma 5(b) for `dσ = ρ⁻² dm`**: `sup_z ∫ (1 + |z-ζ|/ρ(z))^{-m} dσ(ζ) < ∞`, and the same with
`ρ(ζ)`.  (The paper uses `σ ≃ Δφ` for regularised weights; this form holds for every doubling
weight.) -/
theorem lemma5b_sigma (Cd : ℝ≥0) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ,
      IsDoublingMeasure μ Cd → ∀ z : ℂ,
        ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-m)) ∂(sigmaMeasure μ) ≤ ENNReal.ofReal C ∧
          ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-m)) ∂(sigmaMeasure μ) ≤
            ENNReal.ofReal C := sorry

/-- `σ(D^r(z)) ≃ r²` for `r ≤ R₀` (bounded scales): `ρ` is comparable to `ρ(z)` on `D^r(z)`. -/
theorem sigma_rhoBall_bounds (Cd : ℝ≥0) (R₀ : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (r : ℝ), 0 < r →
      r ≤ R₀ → ENNReal.ofReal (A⁻¹ * r ^ 2) ≤ sigmaMeasure μ (rhoBall μ z r) ∧
        sigmaMeasure μ (rhoBall μ z r) ≤ ENNReal.ofReal (A * r ^ 2) := sorry

/-- `σ = ρ⁻² dm` is finite on discs (so it is locally finite and σ-finite). -/
theorem IsDoublingMeasure.sigmaMeasure_ball_lt_top {μ : Measure ℂ} {Cd : ℝ≥0}
    (h : IsDoublingMeasure μ Cd) (z : ℂ) (r : ℝ) : sigmaMeasure μ (ball z r) < ∞ := sorry

/-- **Remark 2, (b')** (p. 870): `lim_{r → ∞} sup_z ∫_{|ζ - z| ≥ rρ(z)} dμ(ζ)/d_φ^m(z,ζ) = 0`,
with `1/d_φ^m` replaced by `(1 + |z-ζ|/ρ(z))^{-m}` (comparable to `(ρ(z)/|z-ζ|)^m` on the domain
of integration), in the form: for every `ε > 0` there is `R` with the tail integral `≤ ε` for all
`z` and all `μ`. -/
theorem remark2 (Cd : ℝ≥0) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ,
        ∫⁻ ζ in (rhoBall μ z R)ᶜ, ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-m)) ∂μ ≤
          ENNReal.ofReal ε := sorry

/-- **Remark 2, decay measured at the variable of integration**: the tails
`∫_{|z-ζ| ≥ Rρ(ζ)} (1 + |z-ζ|/ρ(ζ))^{-m} dμ(ζ)` tend to `0` as `R → ∞`, uniformly in `z` and
`μ`. -/
theorem remark2' (Cd : ℝ≥0) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ,
        ∫⁻ ζ in {ζ | R * massRadius μ ζ ≤ dist z ζ}, ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-m)) ∂μ ≤
          ENNReal.ofReal ε := sorry

/-! ## Separated sequences: Lemma 6, Corollary 7, counting -/

/-- Separation with an explicit constant `δ`. -/
def IsRhoSeparatedWith (μ : Measure ℂ) (δ : ℝ) (Λ : Set ℂ) : Prop :=
  ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ * max (massRadius μ a) (massRadius μ b) ≤ dist a b

theorem isRhoSeparated_iff (μ : Measure ℂ) (Λ : Set ℂ) :
    IsRhoSeparated μ Λ ↔ ∃ δ : ℝ, 0 < δ ∧ IsRhoSeparatedWith μ δ Λ := sorry

theorem IsRhoSeparatedWith.mono {μ : Measure ℂ} {δ δ' : ℝ} {Λ Λ' : Set ℂ}
    (h : IsRhoSeparatedWith μ δ Λ) (hδ : δ' ≤ δ) (hΛ : Λ' ⊆ Λ) : IsRhoSeparatedWith μ δ' Λ' :=
  sorry

/-- The discs `D^{δ/2}(λ)`, `λ ∈ Λ`, are pairwise disjoint. -/
theorem IsRhoSeparatedWith.pairwiseDisjoint {μ : Measure ℂ} {δ : ℝ} {Λ : Set ℂ}
    (h : IsRhoSeparatedWith μ δ Λ) : Λ.PairwiseDisjoint fun a ↦ rhoBall μ a (δ / 2) := sorry

/-- A `ρ`-separated sequence is countable. -/
theorem IsRhoSeparatedWith.countable {μ : Measure ℂ} {Cd : ℝ≥0} {δ : ℝ} {Λ : Set ℂ}
    (hμ : IsDoublingMeasure μ Cd) (hδ : 0 < δ) (h : IsRhoSeparatedWith μ δ Λ) : Λ.Countable :=
  sorry

/-- **Lemma 6** (p. 870): for a `ρ`-separated `Λ` and `m` large,
`sup_z ∑_{λ ∈ Λ} (1 + |z-λ|/ρ(z))^{-m} < ∞` (and the same with `ρ(λ)`); the bound depends only
on `Cd`, `δ`, `m`. -/
theorem lemma6 (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ,
      IsDoublingMeasure μ Cd → ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ → ∀ z : ℂ,
        ∑' a : Λ, ENNReal.ofReal ((1 + qdist μ z a) ^ (-m)) ≤ ENNReal.ofReal C ∧
          ∑' a : Λ, ENNReal.ofReal ((1 + qdist μ a z) ^ (-m)) ≤ ENNReal.ofReal C := sorry

/-- **Corollary 7** (p. 871): the tails of the sums of Lemma 6 tend to `0` uniformly. -/
theorem corollary7 (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ →
        ∀ z : ℂ, ∑' a : ↥(Λ \ rhoBall μ z R), ENNReal.ofReal ((1 + qdist μ z a) ^ (-m)) ≤
          ENNReal.ofReal ε := sorry

/-- **Corollary 7, decay measured at the summation point**: the sums
`∑_{λ : |z-λ| ≥ Rρ(λ)} (1 + |z-λ|/ρ(λ))^{-m}` over a `δ`-separated `Λ` tend to `0` as `R → ∞`,
uniformly in `z`, `Λ` and `μ`. -/
theorem corollary7' (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ →
        ∀ z : ℂ, ∑' a : ↥{a ∈ Λ | R * massRadius μ a ≤ dist z a},
          ENNReal.ofReal ((1 + qdist μ a z) ^ (-m)) ≤ ENNReal.ofReal ε := sorry

/-- Counting for separated sequences: `#(Λ ∩ D̄^r(z)) ≤ C r^s` for `r ≥ 1`. -/
theorem countRho_le (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C s : ℝ, 0 < C ∧ 0 < s ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ Λ : Set ℂ, IsRhoSeparatedWith μ δ Λ → ∀ (z : ℂ) (r : ℝ), 1 ≤ r →
        (countRho μ Λ z r : ℝ≥0∞) ≤ ENNReal.ofReal (C * r ^ s) := sorry

/-- **Bounded overlap**: a point lies in at most `N(Cd, δ, r)` of the discs `D^r(λ)`,
`λ ∈ Λ` (used for Bessel-type inequalities `∑_λ ∫_{D^r(λ)} ≤ N ∫`). -/
theorem encard_setOf_mem_rhoBall_le (Cd : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (r : ℝ) :
    ∃ N : ℕ, ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ Λ : Set ℂ,
      IsRhoSeparatedWith μ δ Λ → ∀ z : ℂ, {a ∈ Λ | z ∈ rhoBall μ a r}.encard ≤ N := sorry

end MMO
