import MarcoMassanedaOrtega.Peak
import MarcoMassanedaOrtega.NoSampInt
import MarcoMassanedaOrtega.Regularization

/-!
# M14 — Inclusions between spaces of interpolating and sampling sequences
(paper, §4.3–4.4, pp. 897–901)

Blueprint: `blueprint/M14_Inclusions.md`.

* Division by simple zeros (`exists_differentiable_eq_mul_of_simple_zeros`).
* Synthesis `v ↦ ∑ v_a g_a` for families with fast decay (`synthesis`), peak families built from a
  dual family (`exists_peakFamily_of_dualFamily`), interpolation from a dual family
  (`isInterpolating_of_dualFamily`).
* **Lemma 34** (`lemma34`) and **Theorem 35** (`theorem35`), for general doubling weights.
* Sampling from a pointwise domination (`isSampling_of_forall_le_tsum`); a sampling set for
  `F^p` is a uniqueness set for `F^∞` (`IsSampling.isUniquenessSet_top`).
* **Theorem 36**: steps (a), (b) for regular weights (`theorem36a`, `theorem36b`, via the weak
  limits of M12–M13), step (c) for general doubling weights without duality (`theorem36c`), the
  regular form (`theorem36_regular`) and the main statement (`theorem36`, via the transfer of M08).

Imports: M09 (`theorem18`, `remark6`), M13 (Lemma 27(a), the interpolation constant, Corollary 32,
Proposition 28(a), Lemma 29, `IsUniquenessSet`), M08 (Theorem 14, transfer).  M13 must not import
this file (Theorem 31 and Corollary 32 are proved there without Theorems 35 and 36).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MMO

/-! ## Division by simple zeros -/

/-- If `g` is entire with only simple zeros and `F` is entire and vanishes at the zeros of `g`,
then `F = Q g` with `Q` entire. -/
theorem exists_differentiable_eq_mul_of_simple_zeros {F g : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hg : Differentiable ℂ g) (hsimple : ∀ a, g a = 0 → deriv g a ≠ 0)
    (hFg : ∀ a, g a = 0 → F a = 0) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ ∀ z, F z = Q z * g z := sorry

/-! ## Synthesis with families of fast decay -/

/-- **Synthesis estimate** (proofs of Lemma 34(d) and Theorem 35).  Let `Λ` be `ρ`-separated.
For `m` large, if the entire functions `g a` (`a ∈ Λ`) satisfy
`|g_a(z)| ≤ C e^{φ(z) - φ(a)} / (1 + (|z - a|/ρ(a))^m)`, then for every `p ∈ [1, ∞]` and every
`v ∈ ℓ^p_φ(Λ)` the series `∑ v_a g_a(z)` converges absolutely, its sum is in `F^p_φ`, and
`‖∑ v_a g_a‖_{F^p_φ} ≤ C' ‖v‖_{ℓ^p_φ(Λ)}`. -/
theorem synthesis {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Λ : Set ℂ}
    (hsep : IsRhoSeparated μ Λ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (C : ℝ) (g : ℂ → ℂ → ℂ),
      (∀ a ∈ Λ, Differentiable ℂ (g a)) →
      (∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤
        C * Real.exp (φ z - φ a) / (1 + (dist z a / massRadius μ a) ^ m)) →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∃ C' : ℝ, 0 < C' ∧ ∀ v : ℂ → ℂ, seqNorm φ p Λ v < ∞ →
        (∀ z, Summable fun a : Λ ↦ v a * g a z) ∧
        MemFock φ μ p (fun z ↦ ∑' a : Λ, v a * g a z) ∧
        fockNorm φ μ p (fun z ↦ ∑' a : Λ, v a * g a z) ≤
          ENNReal.ofReal C' * seqNorm φ p Λ v := sorry

/-- **Peak family from a dual family** (proof of Lemma 34): if the entire functions `f a`
(`a ∈ Λ`) satisfy `f_a(b) = δ_{ab}` on `Λ` and `|f_a(z)| ≤ M e^{φ(z) - φ(a)}`, then
`g_a = f_a P_a`, with `P_a` the peak function of Theorem 18 for `ε`, satisfy (a) and
`|g_a(z)| ≤ C e^{(1+ε)(φ(z) - φ(a))} / (1 + (|z - a|/ρ(a))^m)`. -/
theorem exists_peakFamily_of_dualFamily {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {Λ : Set ℂ} {M : ℝ} {f : ℂ → ℂ → ℂ} (hf : ∀ a ∈ Λ, Differentiable ℂ (f a))
    (hδ : ∀ a ∈ Λ, ∀ b ∈ Λ, f a b = if a = b then 1 else 0)
    (hM : ∀ a ∈ Λ, ∀ z, ‖f a z‖ ≤ M * Real.exp (φ z - φ a)) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ (C : ℝ) (g : ℂ → ℂ → ℂ), 0 < C ∧ (∀ a ∈ Λ, Differentiable ℂ (g a)) ∧
      (∀ a ∈ Λ, ∀ b ∈ Λ, g a b = if a = b then 1 else 0) ∧
      ∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤
        C * Real.exp ((1 + ε) * (φ z - φ a)) / (1 + (dist z a / massRadius μ a) ^ m) := sorry

/-- **Interpolation from a dual family** (proofs of Theorem 35 and Lemma 38): if `Λ` is
`ρ`-separated and there are entire `f a` with `f_a(b) = δ_{ab}` on `Λ` and
`|f_a(z)| ≤ M e^{φ(z) - φ(a)}`, then `Λ ∈ Int F^p_{(1+ε)φ}` for every `ε > 0`, `p ∈ [1, ∞]`. -/
theorem isInterpolating_of_dualFamily {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ) {M : ℝ} {f : ℂ → ℂ → ℂ}
    (hf : ∀ a ∈ Λ, Differentiable ℂ (f a))
    (hδ : ∀ a ∈ Λ, ∀ b ∈ Λ, f a b = if a = b then 1 else 0)
    (hM : ∀ a ∈ Λ, ∀ z, ‖f a z‖ ≤ M * Real.exp (φ z - φ a)) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsInterpolating (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p Λ := sorry

/-! ## Lemma 34 and Theorem 35 -/

/-- **Lemma 34** (paper, p. 897): peak functions for an interpolating sequence.  Let
`Λ ∈ Int F^p_φ`, `1 ≤ p ≤ ∞`.  Given `ε > 0` and `m ∈ ℕ` there are `C > 0` and
`g_λ ∈ F^p_{(1+ε)φ}` with
(a) `g_λ(λ') = δ_λ^{λ'}`;
(b) `‖g_λ‖_{F^p_{(1+ε)φ}} ≃ e^{-(1+ε)φ(λ)}`;
(c) `|g_λ(z)| ≲ e^{(1+ε)(φ(z) - φ(λ))} / (1 + (|z - λ|/ρ(λ))^m)`;
(d) `‖v‖_{ℓ^p_{(1+ε)φ}} ≲ ‖∑ v_λ g_λ‖_{F^p_{(1+ε)φ}} ≲ ‖v‖_{ℓ^p_{(1+ε)φ}}` for
`v ∈ ℓ^p_{(1+ε)φ}(Λ)`;
(e) for `p < ∞`, `sup_λ e^{p(1+ε)φ(λ)} ∫_{ℂ ∖ D^r(λ)} |g_λ|^p e^{-p(1+ε)φ} dσ → 0` as `r → ∞`.
(The paper's `d_φ(z, λ)^m` is replaced by `(|z - λ|/ρ(λ))^m`; (e) is meaningful only for
`p < ∞`.) -/
theorem lemma34 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (Λ : Set ℂ) (hΛ : IsInterpolating φ μ p Λ) (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃ (C : ℝ) (g : ℂ → ℂ → ℂ), 0 < C ∧
      (∀ a ∈ Λ, MemFock (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p (g a)) ∧
      -- (a)
      (∀ a ∈ Λ, ∀ b ∈ Λ, g a b = if a = b then 1 else 0) ∧
      -- (b)
      (∀ a ∈ Λ, ENNReal.ofReal (C⁻¹ * Real.exp (-((1 + ε) * φ a))) ≤
          fockNorm (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p (g a) ∧
        fockNorm (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p (g a) ≤
          ENNReal.ofReal (C * Real.exp (-((1 + ε) * φ a)))) ∧
      -- (c)
      (∀ a ∈ Λ, ∀ z, ‖g a z‖ ≤
        C * Real.exp ((1 + ε) * (φ z - φ a)) / (1 + (dist z a / massRadius μ a) ^ m)) ∧
      -- (d)
      (∀ v : ℂ → ℂ, seqNorm (fun z ↦ (1 + ε) * φ z) p Λ v < ∞ →
        (∀ z, Summable fun a : Λ ↦ v a * g a z) ∧
        MemFock (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p
          (fun z ↦ ∑' a : Λ, v a * g a z) ∧
        ENNReal.ofReal C⁻¹ * seqNorm (fun z ↦ (1 + ε) * φ z) p Λ v ≤
          fockNorm (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p
            (fun z ↦ ∑' a : Λ, v a * g a z) ∧
        fockNorm (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p
            (fun z ↦ ∑' a : Λ, v a * g a z) ≤
          ENNReal.ofReal C * seqNorm (fun z ↦ (1 + ε) * φ z) p Λ v) ∧
      -- (e)
      (p ≠ ∞ → ∀ η : ℝ, 0 < η → ∃ R : ℝ, 0 < R ∧ ∀ a ∈ Λ,
        ENNReal.ofReal (Real.exp (p.toReal * ((1 + ε) * φ a))) *
          ∫⁻ z in (rhoBall μ a R)ᶜ,
            ENNReal.ofReal (‖g a z‖ * Real.exp (-((1 + ε) * φ z))) ^ p.toReal
              ∂(sigmaMeasure (ENNReal.ofReal (1 + ε) • μ)) ≤ ENNReal.ofReal η) := sorry

/-- **Theorem 35** (paper, p. 898): `Int F^p_φ ⊆ Int F^{p'}_{(1+ε)φ}` for all `ε > 0` and
`1 ≤ p, p' ≤ ∞`.  The weight `(1+ε)φ` has Laplacian `(1+ε)μ`. -/
theorem theorem35 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (ε : ℝ) (hε : 0 < ε)
    (p p' : ℝ≥0∞) (hp : 1 ≤ p) (hp' : 1 ≤ p') (Λ : Set ℂ) (hΛ : IsInterpolating φ μ p Λ) :
    IsInterpolating (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p' Λ := sorry

/-! ## Sampling from a pointwise domination; uniqueness -/

/-- **Sampling from a pointwise domination** (proofs of Theorem 36(c) and Lemma 38).  Let `Λ` be
`ρ`-separated and suppose that for every `m` there is `C` with
`|f(z)| e^{-φ(z)} ≤ C ∑_{a ∈ Λ} |f(a)| e^{-φ(a)} / (1 + (|a - z|/ρ(z))^m)` for all `f ∈ F^∞_φ`
and `z ∈ ℂ`.  Then `Λ ∈ Samp F^p_φ` for every `p ∈ [1, ∞]`.  (The sum is in `ℝ≥0∞`, so the
hypothesis is void for the small `m` for which it diverges.) -/
theorem isSampling_of_forall_le_tsum {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ)
    (hdom : ∀ m : ℕ, ∃ C : ℝ, ∀ f : ℂ → ℂ, MemFock φ μ ∞ f → ∀ z : ℂ,
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C *
        ∑' a : Λ, ENNReal.ofReal
          (‖f a‖ * Real.exp (-φ a) / (1 + (dist (a : ℂ) z / massRadius μ z) ^ m)))
    {p : ℝ≥0∞} (hp : 1 ≤ p) : IsSampling φ μ p Λ := sorry

/-- A sampling set for `F^p_φ` is a uniqueness set for `F^∞_φ` (proof of Theorem 36(a); for
`p < ∞` it uses Corollary 32: `f/((z - λ₁)⋯(z - λ_m)) ∈ F^p_φ` vanishes on the sampling set
`Λ ∖ {λ₁, …, λ_m}`).  This is the form of the hypothesis of M13's `lemma29`. -/
theorem IsSampling.isUniquenessSet_top {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {Λ : Set ℂ}
    (hφ : IsDoublingWeight φ μ) (hp : 1 ≤ p) (hΛ : IsSampling φ μ p Λ) :
    IsUniquenessSet φ μ ∞ Λ := sorry

/-! ## Theorem 36 -/

/-- **Theorem 36, step (a)** (paper, p. 899), regular weights: a `ρ`-separated
`Λ ∈ Samp F^p_φ` is in `Samp F^∞_φ`. -/
theorem theorem36a {Cd : ℝ≥0} {K : ℝ} {φ w : ℂ → ℝ} (hφ : IsRegularWeight φ w Cd K)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ} (hsep : IsRhoSeparated (densityMeasure w) Λ)
    (hΛ : IsSampling φ (densityMeasure w) p Λ) : IsSampling φ (densityMeasure w) ∞ Λ := sorry

/-- **Theorem 36, step (b)** (paper, pp. 899–900), regular weights: a `ρ`-separated
`Λ ∈ Samp F^∞_φ` is in `Samp F^∞_{(1+ε)φ}` for some `ε > 0`. -/
theorem theorem36b {Cd : ℝ≥0} {K : ℝ} {φ w : ℂ → ℝ} (hφ : IsRegularWeight φ w Cd K)
    {Λ : Set ℂ} (hsep : IsRhoSeparated (densityMeasure w) Λ)
    (hΛ : IsSampling φ (densityMeasure w) ∞ Λ) :
    ∃ ε : ℝ, 0 < ε ∧
      IsSampling (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • densityMeasure w) ∞ Λ :=
  sorry

/-- **Theorem 36, step (c)** (paper, pp. 900–901), general doubling weights: if a `ρ`-separated
`Λ` is in `Samp F^∞_{(1+ε)φ}` for some `ε > 0`, then `Λ ∈ Samp F^p_φ` for every `p ∈ [1, ∞]`.
(Proved without duality: apply the `F^∞_{(1+ε)φ}` sampling inequality to `f P_z`.) -/
theorem theorem36c {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {ε : ℝ} (hε : 0 < ε)
    {Λ : Set ℂ} (hsep : IsRhoSeparated μ Λ)
    (hΛ : IsSampling (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) ∞ Λ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : IsSampling φ μ p Λ := sorry

/-- **Theorem 36 for regular weights**: if `Λ ∈ Samp F^p_φ` is `ρ`-separated, there is `ε > 0`
with `Λ ∈ Samp F^{p'}_{(1+ε)φ}` for all `p' ∈ [1, ∞]`. -/
theorem theorem36_regular {Cd : ℝ≥0} {K : ℝ} {φ w : ℂ → ℝ} (hφ : IsRegularWeight φ w Cd K)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ} (hΛ : IsSampling φ (densityMeasure w) p Λ)
    (hsep : IsRhoSeparated (densityMeasure w) Λ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p' : ℝ≥0∞, 1 ≤ p' →
      IsSampling (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • densityMeasure w) p' Λ :=
  sorry

/-- **Theorem 36** (paper, p. 899): if `Λ ∈ Samp F^p_φ` is `ρ`-separated, there is `ε > 0` such
that `Λ ∈ Samp F^{p'}_{(1+ε)φ}` for all `p' ∈ [1, ∞]`. -/
theorem theorem36 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (Λ : Set ℂ) (hΛ : IsSampling φ μ p Λ) (hsep : IsRhoSeparated μ Λ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p' : ℝ≥0∞, 1 ≤ p' →
      IsSampling (fun z ↦ (1 + ε) * φ z) (ENNReal.ofReal (1 + ε) • μ) p' Λ := sorry

end MMO
