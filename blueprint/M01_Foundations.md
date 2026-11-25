# M01 — Foundations: what is reused (vendored OC library, Mathlib, companion projects)

**Lean files:**
- vendored, namespace `OC`: `OrtegaCerdaMultipliers/**` (see `OrtegaCerdaMultipliers/VENDORED.md`; copy of
  MR1949832 at commit `0b811f4`, modified only by lint fixes (unused hypotheses removed) and the module conversion); bridge `MarcoMassanedaOrtega/Bridge.lean`;
- new, **fully proved**, namespace `MMO`: `MarcoMassanedaOrtega/Foundations/NormalFamily.lean` (Montel, Arzelà–Ascoli).

**Paper:** none (tools used throughout).

**Depends on:** Mathlib only (the vendored files import only Mathlib; `NormalFamily.lean` imports `Defs.lean`). The M02
and M03 names quoted in §5, §7, §9 and §10 (`IsDoublingMeasure.*`, `measure_rhoBall_bounds`, `lemma5a`,
`encard_setOf_mem_rhoBall_le`) describe how a *consumer* discharges the hypotheses of an `OC` lemma for a doubling
measure; they are not dependencies of M01's files.

**Used by:** M02, M03 (vendored local doubling theory), M04–M13, M15, M17, M20 (see each module's dependency list). This
document is the reference for the exact signatures; every name below was copied from the source and every Mathlib name
checked with `grep` in `.lake/packages/mathlib/Mathlib`.

**How to use the vendored library.** `import MarcoMassanedaOrtega.Bridge` (it imports `OrtegaCerdaMultipliers`; so does
`MarcoMassanedaOrtega.Doubling.Basic`, hence every module importing M02/M03 already sees `OC.*`). The statement-level
definitions coincide definitionally:

| `MMO` | `OC` | bridge lemma |
|---|---|---|
| `MMO.dbar` | `OC.dbar` | `MMO.dbar_eq_oc : dbar = OC.dbar` (`rfl`) |
| `MMO.IsWeakDbarSol` | `OC.IsWeakDbarSol` | `MMO.isWeakDbarSol_eq_oc` (`rfl`) |
| `MMO.massRadius` | `OC.massRadius = OC.massRadiusM` | `MMO.massRadius_eq_oc` (`rfl`), `OC.massRadius_eq` (`rfl`) |
| `MMO.IsSubharmonicWeight` | `OC.IsSubharmonicWeight` (a different structure with the same fields) | `MMO.isSubharmonicWeight_iff_oc` |
| `MMO.IsDoubling` | `OC.IsDoubling` | `MMO.isDoubling_iff_oc` (`Iff.rfl`) |

So an `MMO.IsWeakDbarSol` hypothesis can be passed to an `OC` lemma directly, and an `MMO.IsSubharmonicWeight` must be
converted with `isSubharmonicWeight_iff_oc.1`. Call the `OC` lemma by its full name (`OC.IsWeakDbarSol.sub h₁ h₂`):
dot notation `h₁.sub` on `h₁ : MMO.IsWeakDbarSol …` searches the namespace `MMO.IsWeakDbarSol`, not
`OC.IsWeakDbarSol`. All vendored files are `sorry`-free and axiom-free (`grep` finds no `sorry`/`axiom`). They emit some linter warnings when rebuilt (unused variables, deprecated `push_neg`); these are
harmless and are not in our files.

**Conventions of the vendored library.** `Laplacian.laplacian` is the *standard* Laplacian `∂²_x + ∂²_y` (Mathlib's
`InnerProductSpace` Laplacian); `OC.lap φ = (1/4) Δφ = ∂∂̄φ` (`OC.laplacian_eq_four_mul_lap`).
`OC.dbar f = ½(∂_x f + i ∂_y f)`, `OC.dz f = ½(∂_x f − i ∂_y f)`; `OC.cplx φ = (φ · : ℂ)`.
Test functions are `ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ` (`⊤ : ℕ∞` is `C^∞`, not analytic).

---

## 1. Wirtinger calculus (`Foundations/Wirtinger.lean`)

```lean
def OC.dz (f : ℂ → ℂ) (z : ℂ) : ℂ := (1 / 2 : ℂ) * (fderiv ℝ f z 1 - I * fderiv ℝ f z I)
def OC.cplx (φ : ℂ → ℝ) : ℂ → ℂ := fun z ↦ (φ z : ℂ)
theorem OC.fderiv_apply_eq_dz_dbar (f : ℂ → ℂ) (z w : ℂ) :
    fderiv ℝ f z w = dz f z * w + dbar f z * conj w
theorem OC.differentiableAt_iff_dbar_eq_zero {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℂ f z ↔ dbar f z = 0
theorem OC.dbar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) : dbar f z = 0
theorem OC.dz_eq_deriv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) : dz f z = deriv f z
theorem OC.dbar_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) : …  -- Leibniz
theorem OC.dbar_cexp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) : …                              -- chain rule for exp
theorem OC.dz_dbar_eq_laplacian {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    dz (dbar f) z = (1 / 4 : ℂ) * Laplacian.laplacian f z
theorem OC.dz_dbar_cplx {φ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) : dz (dbar (cplx φ)) z = (lap φ z : ℂ)
theorem OC.fderiv_real_eq_two_re_dz (φ : ℂ → ℝ) (z w : ℂ) :
    fderiv ℝ φ z w = 2 * (dz (cplx φ) z * w).re
theorem OC.lap_comp_normSq {F : ℝ → ℝ} {z : ℂ} (hF : ContDiffAt ℝ 2 F (‖z‖ ^ 2)) : …   -- radial Laplacian
theorem OC.lap_log_normSq {z : ℂ} (hz : z ≠ 0) : lap (fun w ↦ Real.log (‖w‖ ^ 2)) z = 0
theorem OC.contDiff_dbar {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (dbar f)
theorem OC.hasCompactSupport_dbar {f : ℂ → ℂ} (hf : HasCompactSupport f) : HasCompactSupport (dbar f)
```
Also `dbar_add/sub/const_mul/conj`, `dz_add/sub/mul/conj/const_mul`, `dbar_comp_sub`, `dz_comp_sub`, `lap_comp_sub`,
`lap_add`, `lap_const_mul`, `lap_congr`, `dbar_congr`, `continuousOn_lap`, `continuousOn_dbar`, `continuousOn_dz`,
`integrable_mul_of_tsupport_subset`.

## 2. Cauchy transform and the Cauchy–Pompeiu formula (`Foundations/Pompeiu.lean`)

```lean
def OC.cauchyTransform (f : ℂ → ℂ) (w : ℂ) : ℂ := (1 / Real.pi : ℂ) * ∫ z, f z / (w - z)
theorem OC.pompeiu {α : ℂ → ℂ} (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α) (w : ℂ) :
    cauchyTransform (dbar α) w = α w
theorem OC.integral_dbar_div_eq {α : ℂ → ℂ} (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α) (w : ℂ) :
    ∫ z, dbar α z / (w - z) = Real.pi * α w
theorem OC.isWeakDbarSol_cauchyTransform {f : ℂ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    IsWeakDbarSol Set.univ (cauchyTransform f) f                    -- ∂̄ C[f] = f weakly
theorem OC.dbar_cauchyTransform {β : ℂ → ℂ} (hβ : ContDiff ℝ (⊤ : ℕ∞) β) (hc : HasCompactSupport β) (w : ℂ) :
    dbar (cauchyTransform β) w = β w                                 -- pointwise, for smooth β
theorem OC.contDiff_cauchyTransform {β : ℂ → ℂ} (hβ : ContDiff ℝ (⊤ : ℕ∞) β) (hc : HasCompactSupport β) :
    ContDiff ℝ (⊤ : ℕ∞) (cauchyTransform β)
theorem OC.continuous_cauchyTransform {f : ℂ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (cauchyTransform f)
theorem OC.norm_cauchyTransform_le {f : ℂ → ℂ} {M R : ℝ} {c w : ℂ} (hM : ∀ z, ‖f z‖ ≤ M)
    (hsupp : tsupport f ⊆ Metric.closedBall c R) (hw : w ∈ Metric.closedBall c R) :
    ‖cauchyTransform f w‖ ≤ 4 * M * R
theorem OC.differentiableOn_cauchyTransform {f : ℂ → ℂ} (hf : Integrable f) {U : Set ℂ}
    (hdisj : Disjoint (tsupport f) U) : DifferentiableOn ℂ (cauchyTransform f) U
theorem OC.integral_mul_cauchyTransform_comm {f g : ℂ → ℂ} (hf : Integrable f) (hg : Continuous g)
    (hgc : HasCompactSupport g) : ∫ w, g w * cauchyTransform f w = -∫ z, f z * cauchyTransform g z
lemma OC.lintegral_inv_norm_sub_le_of_set (K : Set ℂ) (z : ℂ) :
    ∫⁻ w in K, ENNReal.ofReal ‖w - z‖⁻¹ ≤ ENNReal.ofReal (2 * Real.pi) + volume K
lemma OC.locallyIntegrable_inv_complex : LocallyIntegrable (fun z : ℂ ↦ z⁻¹)
```
`cauchyTransform f = (1/π) (z⁻¹ ⋆ f)` (`OC.cauchyTransform_eq_convolution`). (The hypotheses `hf` of
`norm_cauchyTransform_le` and `hc`, `hU` of `differentiableOn_cauchyTransform` in MR1949832 were unused and have been
removed from the vendored copy; see `VENDORED.md`.)

## 3. Weyl's lemma for `∂̄` and weak solutions (`Foundations/Weyl.lean`)

```lean
theorem OC.weyl_dbar {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ} (hu : LocallyIntegrableOn u Ω)
    (h : ∀ α : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) α → HasCompactSupport α → tsupport α ⊆ Ω →
      ∫ z, u z * dbar α z = 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H Ω ∧ ∀ᵐ z ∂(volume.restrict Ω), u z = H z
theorem OC.IsWeakDbarSol.exists_holomorphic {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ}
    (h : IsWeakDbarSol Ω u 0) : ∃ H : ℂ → ℂ, DifferentiableOn ℂ H Ω ∧ ∀ᵐ z ∂(volume.restrict Ω), u z = H z
theorem OC.differentiableOn_of_isWeakDbarSol_zero {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ}
    (hc : ContinuousOn u Ω) (h : IsWeakDbarSol Ω u 0) : DifferentiableOn ℂ u Ω
theorem OC.IsWeakDbarSol.sub {Ω : Set ℂ} {u₁ u₂ g₁ g₂ : ℂ → ℂ} (h₁ : IsWeakDbarSol Ω u₁ g₁)
    (h₂ : IsWeakDbarSol Ω u₂ g₂) : IsWeakDbarSol Ω (u₁ - u₂) (g₁ - g₂)
theorem OC.IsWeakDbarSol.mono {Ω Ω' : Set ℂ} {u g : ℂ → ℂ} (h : IsWeakDbarSol Ω u g) (hΩ : Ω' ⊆ Ω) :
    IsWeakDbarSol Ω' u g
theorem OC.IsWeakDbarSol.congr {Ω : Set ℂ} (hΩ : IsOpen Ω) {u g g' : ℂ → ℂ}
    (h : IsWeakDbarSol Ω u g) (hg : Set.EqOn g g' Ω) : IsWeakDbarSol Ω u g'
theorem OC.removable_of_lintegral_div_normSq {u : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : DifferentiableOn ℂ u (Metric.ball a R \ {a}))
    (hL2 : ∫⁻ z in Metric.ball a R, ENNReal.ofReal (‖u z‖ ^ 2 / ‖z - a‖ ^ 2) < ∞) :
    ∃ U : ℂ → ℂ, DifferentiableOn ℂ U (Metric.ball a R) ∧ U a = 0 ∧ ∀ z ∈ Metric.ball a R \ {a}, U z = u z
```
Typical use (Theorem C ⇒ holomorphic corrections, §4): if `h₁ : IsWeakDbarSol univ u₁ g` and
`h₂ : IsWeakDbarSol univ u₂ g`, then `OC.IsWeakDbarSol.congr isOpen_univ (OC.IsWeakDbarSol.sub h₁ h₂) (fun z _ ↦ by simp) :
IsWeakDbarSol univ (u₁ - u₂) 0` and `OC.IsWeakDbarSol.exists_holomorphic isOpen_univ` give an entire `H` with
`u₁ − u₂ = H` a.e.; with continuous data use `OC.differentiableOn_of_isWeakDbarSol_zero`.
There is **no** product rule for weak solutions (`∂̄(χu)`) in the vendored files; for smooth `χ` and `u = f` holomorphic,
`∂̄(χ f) = f ∂̄χ` pointwise follows from `OC.dbar_mul` and `OC.dbar_eq_zero_of_differentiableAt`.

## 4. Weyl's lemma for `Δ`; harmonic functions and weights (`Potential/Weyl.lean`)

```lean
theorem OC.harmonicOnNhd_of_weakHarmonic {Ω : Set ℂ} (hΩ : IsOpen Ω) {φ : ℂ → ℝ} (hφ : ContinuousOn φ Ω)
    (h : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
      ∫ z, φ z * Laplacian.laplacian χ z = 0) :
    InnerProductSpace.HarmonicOnNhd φ Ω                         -- continuous + weakly harmonic ⇒ harmonic
theorem OC.exists_harmonicOnNhd_ae_eq_of_weakHarmonic {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℝ}
    (hf : LocallyIntegrableOn f U)
    (h : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ U →
      ∫ z, f z * Laplacian.laplacian χ z = 0) :
    ∃ u : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd u U ∧ ∀ᵐ z ∂(volume.restrict U), f z = u z
theorem OC.IsSubharmonicWeight.harmonicOnNhd_sub {Ω : Set ℂ} (hΩ : IsOpen Ω) {φ₁ φ₂ : ℂ → ℝ}
    {μ : Measure ℂ} (h₁ : IsSubharmonicWeight Ω φ₁ μ) (h₂ : IsSubharmonicWeight Ω φ₂ μ) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ φ₁ z - φ₂ z) Ω     -- same Laplacian ⇒ difference harmonic
theorem OC.IsSubharmonicWeight.add_harmonic {Ω : Set ℂ} (hΩ : IsOpen Ω) {φ H : ℂ → ℝ} {μ : Measure ℂ}
    (h : IsSubharmonicWeight Ω φ μ) (hH : InnerProductSpace.HarmonicOnNhd H Ω) :
    IsSubharmonicWeight Ω (fun z ↦ φ z + H z) μ
theorem OC.isSubharmonicWeight_of_contDiffOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hpos : ∀ z ∈ Ω, 0 ≤ Laplacian.laplacian u z) :
    IsSubharmonicWeight Ω u (volume.withDensity (Ω.indicator fun z ↦ ENNReal.ofReal (Laplacian.laplacian u z)))
theorem OC.IsSubharmonicWeight.sub_contDiffOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ u : ℂ → ℝ}
    {ν₀ : Measure ℂ} {g : ℂ → ℝ≥0∞} (hg : Measurable g)
    (h : IsSubharmonicWeight Ω ψ (ν₀ + volume.withDensity g)) (hu : ContDiffOn ℝ 2 u Ω)
    (hΔ : ∀ z ∈ Ω, 0 ≤ Laplacian.laplacian u z ∧ ENNReal.ofReal (Laplacian.laplacian u z) ≤ g z) :
    IsSubharmonicWeight Ω (fun z ↦ ψ z - u z)
      (ν₀ + volume.withDensity (fun z ↦ g z - Ω.indicator (fun z ↦ ENNReal.ofReal (Laplacian.laplacian u z)) z))
theorem OC.IsSubharmonicWeight.integrable_mul {Ω : Set ℂ} (hΩ : IsOpen Ω) {φ : ℂ → ℝ} {μ : Measure ℂ}
    (h : IsSubharmonicWeight Ω φ μ) {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ω) : Integrable (fun z ↦ φ z * f z)
theorem OC.IsSubharmonicWeight.sigmaFinite {Ω : Set ℂ} (hΩ : IsOpen Ω) {φ : ℂ → ℝ} {μ : Measure ℂ}
    (h : IsSubharmonicWeight Ω φ μ) : SigmaFinite μ
theorem OC.IsSubharmonicWeight.measure_ball_lt_top {φ : ℂ → ℝ} {μ : Measure ℂ}
    (h : IsSubharmonicWeight univ φ μ) (z : ℂ) (r : ℝ) : μ (ball z r) < ∞      -- in Doubling/Export.lean
```
Smoothing kernels (same file): `OC.bumpKernel s` (smooth, radial, supported in `ball 0 s`, integral 1,
`bumpKernel_le`, `le_bumpKernel`), `OC.eq_integral_bumpKernel_of_weakHarmonic` (mean-value form of weakly harmonic
functions), `OC.ae_tendsto_integral_bumpKernel_mul` (Lebesgue points), `OC.twoRadiiTest`.

**Weyl hypotheses of `LogModulus` are discharged** (`LogModulusWeak.lean`):
`OC.weylLaplacian : WeylLaplacianStmt` and `OC.logKernel : LogKernelStmt` (proved from the two lemmas above and
§5). Use the unconditional entry point `OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus` (§6).

## 5. The logarithmic kernel and log-potentials (`Potential/Fundamental.lean`, `Potential/Local.lean`)

```lean
theorem OC.locallyIntegrable_log_norm_sub (ζ : ℂ) : LocallyIntegrable (fun z : ℂ ↦ Real.log ‖z - ζ‖)
theorem OC.integral_log_norm_sub_mul_laplacian {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (ζ : ℂ) :
    ∫ z, Real.log ‖z - ζ‖ * Laplacian.laplacian χ z = 2 * Real.pi * χ ζ          -- Δ log|·−ζ| = 2π δ_ζ
theorem OC.integral_log_normSq_sub_mul_laplacian {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (ζ : ℂ) :
    ∫ z, Real.log (‖z - ζ‖ ^ 2) * Laplacian.laplacian χ z = 4 * Real.pi * χ ζ
theorem OC.integral_logPotential_mul_laplacian (ν : Measure ℂ) [IsFiniteMeasure ν] {L : Set ℂ}
    (hL : IsCompact L) (hνL : ν Lᶜ = 0) (χ : ℂ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) :
    ∫ z, (∫ ζ, Real.log ‖z - ζ‖ ∂ν) * Laplacian.laplacian χ z = 2 * Real.pi * ∫ ζ, χ ζ ∂ν
                                         -- Δ (∫ log|·−ζ| dν(ζ)) = 2π ν for finite, compactly carried ν
theorem OC.integrableOn_log_norm_sub_uniform {K K' : Set ℂ} (hK : IsCompact K) (hK' : IsCompact K') :
    ∃ M : ℝ, ∀ a ∈ K', IntegrableOn (fun z ↦ Real.log ‖z - a‖) K ∧ ∫ z in K, |Real.log ‖z - a‖| ≤ M
theorem OC.integral_mul_laplacian_of_contDiffOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {U χ : ℂ → ℝ}
    (hU : ContDiffOn ℝ 2 U Ω) (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    ∫ z, U z * Laplacian.laplacian χ z = ∫ z, Laplacian.laplacian U z * χ z      -- integration by parts
theorem OC.integral_mul_laplacian_eq_zero_of_harmonicOnNhd {Ω : Set ℂ} (hΩ : IsOpen Ω) {U χ : ℂ → ℝ}
    (hU : InnerProductSpace.HarmonicOnNhd U Ω) (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Ω) : ∫ z, U z * Laplacian.laplacian χ z = 0
theorem OC.integral_log_pseudoHyp_mul_laplacian {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ 𝔻) {ζ : ℂ} (hζ : ζ ∈ 𝔻) :
    ∫ z, Real.log (pseudoHyp ζ z) * Laplacian.laplacian χ z = 2 * Real.pi * χ ζ   -- Green function of 𝔻
theorem OC.hasCompactSupport_laplacian {χ : ℂ → ℝ} (hc : HasCompactSupport χ) : HasCompactSupport (Laplacian.laplacian χ)
theorem OC.continuous_laplacian {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ) : Continuous (Laplacian.laplacian χ)
```
The Green function of a disc `D(c, R)` is obtained from `log pseudoHyp` by the affine change of variables
`z ↦ (z − c)/R` (not packaged).

**Local potentials** (`Potential/Local.lean`): for a measure `σ` on an open `Ω` and a radius function `s`,
```lean
def OC.localPot (σ : Measure ℂ) (s : ℂ → ℝ) (z : ℂ) : ℝ := ∫ ζ, bumpPot (s ζ) (z - ζ) ∂σ
def OC.smoothedDensity (σ : Measure ℂ) (s : ℂ → ℝ) (x : ℂ) : ℝ≥0∞ := ∫⁻ ζ, ENNReal.ofReal (bumpKernel (s ζ) (x - ζ)) ∂σ
structure OC.IsLocalPotData (Ω : Set ℂ) (σ : Measure ℂ) (s : ℂ → ℝ) : Prop  -- isOpen, measurable s, 0 < s on Ω,
  -- s bounded, ball ζ (s ζ) ⊆ Ω, σ Ωᶜ = 0, SFinite σ, no atoms, local finiteness, uniform smallness of
  -- ∫_{ball z δ} (1 + log(1/|z−ζ|)) dσ on compacts
theorem OC.IsLocalPotData.integral_localPot_mul_laplacian (h : IsLocalPotData Ω σ s) {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    ∫ z, localPot σ s z * Laplacian.laplacian χ z =
      ∫ z, χ z ∂(volume.withDensity (smoothedDensity σ s)) - ∫ z, χ z ∂σ          -- Δ V = σ̃ − σ
theorem OC.IsLocalPotData.continuousOn_localPot (h : IsLocalPotData Ω σ s) : ContinuousOn (localPot σ s) Ω
theorem OC.exists_localPot_le : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (Ω : Set ℂ) (σ : Measure ℂ) (s : ℂ → ℝ),
    IsLocalPotData Ω σ s → ∀ z : ℂ, ENNReal.ofReal (localPot σ s z) ≤
      ∫⁻ ζ in {ζ | dist z ζ < s ζ}, ENNReal.ofReal ((4 * Real.pi)⁻¹ * (Real.log (s ζ ^ 2 / ‖z - ζ‖ ^ 2) + C₀)) ∂σ
```
(`bumpPot s ≥ 0`, `= 0` off `ball 0 s`, `Δ bumpPot = bumpKernel − δ₀`.) The first two lemmas live in namespace
`OC.IsLocalPotData`, so dot notation `h.integral_localPot_mul_laplacian`, `h.continuousOn_localPot` works;
`OC.exists_localPot_le` is in `OC`. For a doubling `μ` (with `Ω = univ`) the field `OC.IsLocalPotData.logSmall`
(`∫_{B(z,δ)} (1 + log(1/|z−ζ|)) dσ ≤ η` for `z ∈ K`, `δ` small) needs two ingredients:
1. Lemma 5(a) (M03, `lemma5a` at radius `δ`): since `log(1/|z−ζ|) = log(2δ/|z−ζ|) + log(1/(2δ))`, for `δ ≤ 1/2`,
   `∫_{B(z,δ)} (1 + log(1/|z−ζ|)) dμ ≤ μ(B(z,δ)) (1 + C_{5a} + log(1/(2δ)))`;
2. `μ(B(z,δ)) log(1/δ) → 0` uniformly for `z ∈ K`: `ρ` is continuous and positive
   (`IsDoublingMeasure.continuous_massRadius`, `IsDoublingMeasure.massRadius_pos`, M02; not `OC.massRadius_pos`, which
   assumes `ρ` bounded), so `ρ_K := min_K ρ > 0`, and for `δ ≤ ρ_K` the small-scale half of `measure_rhoBall_bounds`
   (M02) gives `μ(B(z,δ)) = μ(D^{δ/ρ(z)}(z)) ≤ A (δ/ρ_K)^γ`.

**Global kernels** (`Potential/GlobalKernels.lean`; documentation in OC, not used there):
```lean
def OC.kPlane (z ζ : ℂ) : ℝ :=
  (4 * Real.pi)⁻¹ * Real.log (‖z - ζ‖ ^ 2) -
    (2 * Real.pi)⁻¹ * (if 1 ≤ ‖ζ‖ then
      Real.log ‖ζ‖ - (z / ζ).re - (z ^ 2 / (2 * ζ ^ 2)).re else 0)
theorem OC.abs_kPlane_le {z ζ : ℂ} (hζ : 1 ≤ ‖ζ‖) (hzζ : 2 * ‖z‖ ≤ ‖ζ‖) :
    |kPlane z ζ| ≤ (3 * Real.pi)⁻¹ * (‖z‖ / ‖ζ‖) ^ 3
```
That is, for `|ζ| ≥ 1`, `kPlane z ζ = (2π)⁻¹ (log|z−ζ| − log|ζ| + Re(z/ζ) + Re(z²/2ζ²))` (and `(2π)⁻¹ log|z−ζ|` for
`|ζ| < 1`): the kernel `(2π)⁻¹ log|z−ζ|` minus its Taylor polynomial of degree 2 in `z` at `0`, since
`log|z−ζ| = log|ζ| + Re log(1 − z/ζ) = log|ζ| − Re(z/ζ) − Re(z²/2ζ²) − …`; the Taylor terms cancel, whence the cubic
decay of `abs_kPlane_le`. Note the factor `1/2π` and the **signs** `+ Re(z/ζ) + Re(z²/2ζ²)`: the paper's kernel `κ`
(p. 886) has the opposite signs, which do not cancel the Taylor terms (sign error B7 of `fixed/SOURCE_DIFFERENCES.md`).
This is the type of kernel used in §3.4 (kernel `κ`, M11), with the Taylor degree fixed at 2.

## 6. Holomorphic functions with prescribed modulus (`LogModulus.lean`, `LogModulusWeak.lean`)

```lean
structure OC.IsWeakLogModulus (Ω : Set ℂ) (n : ℂ → ℕ) (v : ℂ → ℝ) : Prop where
  finite_support : ∀ K ⊆ Ω, IsCompact K → (K ∩ Function.support n).Finite
  locallyIntegrableOn : LocallyIntegrableOn v Ω
  continuousOn : ContinuousOn v (Ω \ Function.support n)
  laplacian_eq : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
    ∫ z, v z * Laplacian.laplacian χ z = 2 * Real.pi * ∑ᶠ ζ, (n ζ : ℝ) * χ ζ
theorem OC.exists_analytic_norm_eq_exp_of_isWeakLogModulus {Ω : Set ℂ} {c : ℂ}
    (hΩ : ∀ z ∈ Ω, ∃ r, dist z c < r ∧ closedBall c r ⊆ Ω)
    {n : ℂ → ℕ} {v : ℂ → ℝ} (hd : IsWeakLogModulus Ω n v) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h Ω ∧ (∀ z ∈ Ω, n z = 0 → ‖h z‖ = Real.exp (v z)) ∧
      ∀ z ∈ Ω, analyticOrderAt h z = n z
```
For `Ω = univ`, `c = 0`, the hypothesis `hΩ` is `fun z _ ↦ ⟨‖z‖ + 1, by simp, subset_univ _⟩`. This is the step
"`Δ(φ − (1/2π)∫ log|z−ζ|(Δφ − 2π Σδ_λ)) = 2πΣ δ_λ` ⇒ there is an entire `g` with `log|g| = …`" of Theorems 14, 17, 41.
The conditional versions `OC.exists_analytic_norm_eq_exp_of_weak (hweyl : WeylLaplacianStmt) (hker : LogKernelStmt) …`
and `OC.IsWeakLogModulus.ballwise` take the two hypotheses
`OC.WeylLaplacianStmt` (Weyl's lemma for Δ, as in §4) and `OC.LogKernelStmt` (`log|· − a|` locally integrable with
`Δ log|·−a| = 2πδ_a`); **both are proved**: `OC.weylLaplacian`, `OC.logKernel` (`LogModulusWeak.lean`). Pointwise
alternative: `OC.LogModulusLocal Ω n v` (locally `v = u_a + n(a) log|z − a|` with `u_a` harmonic) and
`OC.exists_analytic_norm_eq_exp` (needs `LogModulusBallwise`, obtained from `LogModulusLocal.ballwise`).

## 7. Partition into rectangles (`Partition/Rectangles.lean`)

```lean
def OC.rect (x₁ x₂ y₁ y₂ : ℝ) : Set ℂ := {w : ℂ | w.re ∈ Ico x₁ x₂ ∧ w.im ∈ Ico y₁ y₂}
def OC.IsRectLE (L x₁ x₂ y₁ y₂ : ℝ) : Prop :=
  x₁ < x₂ ∧ y₁ < y₂ ∧ x₂ - x₁ ≤ L * (y₂ - y₁) ∧ y₂ - y₁ ≤ L * (x₂ - x₁)
def OC.midThird (x₁ x₂ y₁ y₂ : ℝ) : Set ℂ   -- middle third along the longer side
def OC.rectRatioBound (C₀ : ℕ) (C_E κ : ℝ) : ℝ
theorem OC.exists_rect_partition {ν : Measure ℂ} (hre : ∀ x : ℝ, ν {w | w.re = x} = 0)
    (him : ∀ y : ℝ, ν {w | w.im = y} = 0)
    (P : ℝ → ℝ → ℝ → ℝ → Prop)
    (hP : ∀ x₁ x₂ y₁ y₂ x₁' x₂' y₁' y₂' : ℝ, P x₁ x₂ y₁ y₂ → x₁ ≤ x₁' → x₂' ≤ x₂ → y₁ ≤ y₁' →
      y₂' ≤ y₂ → P x₁' x₂' y₁' y₂')
    (C₀ : ℕ) (hC₀ : ∀ x₁ x₂ y₁ y₂ : ℝ, IsRectLE 3 x₁ x₂ y₁ y₂ → P x₁ x₂ y₁ y₂ →
      (C₀ : ℝ≥0∞) < ν (rect x₁ x₂ y₁ y₂) → 1 < ν (midThird x₁ x₂ y₁ y₂))
    (σ : ℝ → ℝ → ℝ → ℝ → ℝ) (C_E κ : ℝ) (hκ : 0 < κ)
    (hσ : ∀ x₁ x₂ y₁ y₂ : ℝ, IsRectLE 3 x₁ x₂ y₁ y₂ → P x₁ x₂ y₁ y₂ →
      κ * max (x₂ - x₁) (y₂ - y₁) ≤ σ x₁ x₂ y₁ y₂ ∧
      ∀ w ∈ rect x₁ x₂ y₁ y₂, ∀ r : ℝ, 0 < r → r ≤ σ x₁ x₂ y₁ y₂ →
        ν (ball w (4 * r)) ≤ ENNReal.ofReal C_E * ν (ball w (r / 2))) :
    ∀ (n : ℕ) (x₁ x₂ y₁ y₂ : ℝ), 1 ≤ n → IsRectLE 3 x₁ x₂ y₁ y₂ →
      P x₁ x₂ y₁ y₂ → ν (rect x₁ x₂ y₁ y₂) = n →
      ∃ q : Fin n → ℝ × ℝ × ℝ × ℝ,
        Pairwise (Function.onFun Disjoint fun i ↦ rect (q i).1 (q i).2.1 (q i).2.2.1 (q i).2.2.2) ∧
        (⋃ i, rect (q i).1 (q i).2.1 (q i).2.2.1 (q i).2.2.2) = rect x₁ x₂ y₁ y₂ ∧
        ∀ i, ν (rect (q i).1 (q i).2.1 (q i).2.2.1 (q i).2.2.2) = 1 ∧
          IsRectLE (rectRatioBound C₀ C_E κ) (q i).1 (q i).2.1 (q i).2.2.1 (q i).2.2.2 ∧
          ∃ x₁' x₂' y₁' y₂' : ℝ, IsRectLE 3 x₁' x₂' y₁' y₂' ∧ P x₁' x₂' y₁' y₂' ∧
            ν (rect x₁' x₂' y₁' y₂') ≤ C₀ ∧
            rect (q i).1 (q i).2.1 (q i).2.2.1 (q i).2.2.2 ⊆ rect x₁' x₂' y₁' y₂'
```
A rectangle of integer mass `n`, of side ratio `≤ 3`, is cut into `n` rectangles of mass 1 with side ratio bounded by
`rectRatioBound C₀ C_E κ`, each inside a "parent" of mass `≤ C₀`. For a global doubling μ (M05): `hre`, `him` are
`IsDoublingMeasure.measure_re_eq/im_eq`; `P := fun _ _ _ _ ↦ True` works; `hσ` holds
with `σ := max (x₂ − x₁) (y₂ − y₁)`, `κ = 1`, `C_E = Cd³` (`ν(B(w,4r)) ≤ Cd³ ν(B(w,r/2))`,
`IsDoublingMeasure.measure_ball_two_pow_le` with `k = 3`, `2³ (r/2) = 4r`)
at all scales; `hC₀` (a heavy rectangle has heavy middle third) is the content of the paper's stopping argument.
Supporting lemmas: `measure_rect_add_x/y`, `continuous_measure_rect_right`, `rectCore_slice_x/y` (slicing a rectangle
of integer mass into mass-one strips), `rectCore_bisect_x/y`, `exists_strip_cuts`, `rect_inner_outer`.

## 8. Normal families and Arzelà–Ascoli (`MarcoMassanedaOrtega/Foundations/NormalFamily.lean`, new, proved)

Copied from OCS (`OrtegaCerdaSeip/Bernstein/NormalFamily.lean`, commit `3ac0194`, itself from
`BOC.exists_holomorphic_clusterPt`), namespace `OCS → MMO`, with the second half of the Montel proof factored out as
`tendstoLocallyUniformlyOn_of_tendsto_of_lipschitz` (pointwise limits + local equi-Lipschitz bounds ⇒ locally uniform
limits, via a finite `δ`-net), which is also the core of Arzelà–Ascoli. Subsequences are extracted with the compact-open
topology on `C(ℂ, E)` (first countable, `ContinuousMap.tendsto_iff_tendstoLocallyUniformly`,
`MapClusterPt.tendsto_subseq`). Statements: see §13 below. Typical uses: weak limits of functions in `F^p_φ` (M07,
M12, M13: Montel with the bound `M(z) = C e^{φ(z)}`, continuous since φ is), and limits of the densities of translated
regular weights (M12, Lemma 24: Arzelà–Ascoli for `w_{x_n}`, equi-Lipschitz on compacts by the regular class).

**Locally bounded Montel.** With varying weights (`|f_n| ≤ C e^{φ_n}`,
`φ_n → φ*` locally uniformly) there is no single continuous majorant, only bounds uniform in `n` on each compact set.
`exists_tendstoLocallyUniformlyOn_of_ultrafilter_of_locallyBounded` (open `U`, hypothesis
`∀ K ⊆ U, IsCompact K → ∃ B, ∀ i, ∀ z ∈ K, ‖F i z‖ ≤ B`) is proved like the majorant version: pointwise limits use the
bound on the compact `{z}` (an ultrafilter on the compact `D̄(0,B)` converges); the Cauchy estimates use the bound on
the compact `D̄(x, 2r) ⊆ U` (derivative `≤ B/r` on `D(x, r)`, hence `B/r`-Lipschitz there); then
`tendstoLocallyUniformlyOn_of_tendsto_of_lipschitz` and `TendstoLocallyUniformlyOn.differentiableOn`. The sequential
form `exists_subseq_tendstoLocallyUniformly_of_locallyBounded` (entire functions, bounds on compact sets) extracts a
subsequence as above, and `exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall` (bounds on the discs
`D̄(0, R)`) follows because a compact set lies in some `D̄(0, R)` (`Bornology.IsBounded.subset_closedBall`).
M07's `exists_subseq_tendstoLocallyUniformly_of_bounded` (`Local.lean`, which imports `NormalFamily.lean`) is the same
statement up to the names of bound variables, and is proved in one line as
`exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall hF hb` (the two names differ because both files are
imported by the library root). M12 uses `exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall` directly
(`exists_subseq_tendsto_of_norm_mul_exp_le`, M12 §4.14).

**Mathlib's Arzelà–Ascoli** (`Mathlib/Topology/UniformSpace/Ascoli.lean`: `ArzelaAscoli.compactSpace_of_isClosedEmbedding`,
`ArzelaAscoli.isCompact_closure_of_isClosedEmbedding`, `ArzelaAscoli.isCompact_of_equicontinuous`;
`Mathlib/Topology/ContinuousMap/Bounded/ArzelaAscoli.lean`: `BoundedContinuousFunction.arzela_ascoli` — compact domain)
is stated for compactness of sets of functions in the compact-open / `UniformOnFun` topologies; extracting a
subsequence from it requires the same `C(ℂ,E)` argument, so the direct proof is shorter.
**Mathlib's Montel:** not available as such (there is `TendstoLocallyUniformlyOn.differentiableOn` for limits:
`Mathlib/Analysis/Complex/LocallyUniformLimit.lean`, needs `[φ.NeBot]` and eventual holomorphy; and Cauchy estimates
`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`).

## 9. Quadrature (`Quadrature.lean`) and the Schur test (`ModelKernels.lean`)

```lean
def OC.msPsum (Z : Multiset ℂ) (j : ℕ) : ℂ              -- power sum ∑_{z∈Z} z^j
theorem OC.exists_multiset_psum (m : ℕ) (q : ℕ → ℂ) (r : ℝ) (hr : 0 ≤ r) (hq : ∀ j, ‖q j‖ ≤ m * r ^ j) :
    ∃ Z : Multiset ℂ, Multiset.card Z = m ∧ (∀ j, 1 ≤ j → j ≤ m → msPsum Z j = q j) ∧ ∀ z ∈ Z, ‖z‖ ≤ 2 * m * r
theorem OC.lemma5 (m k : ℕ) (hm : 0 < m) (hk : m ≤ k) (μ : Measure ℂ) (c : ℂ) (r : ℝ)
    (hr : 0 ≤ r) (hsupp : μ (closedBall c r)ᶜ = 0)
    (hmass : μ Set.univ = ((m * k : ℕ) : ENNReal)) (B : ℝ) (hB : 0 ≤ B) :
    ∃ Λ K : Multiset ℂ, Multiset.card Λ = m * k ∧ Multiset.card K = m * k ∧
      (∀ w ∈ Λ, ‖w - c‖ ≤ 2 * m * r) ∧
      (∀ w ∈ K, B * r ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ (B + 4 * m) * r) ∧
      ∀ p : ℂ[X], p.natDegree < m →
        ∫ z, p.eval z ∂μ = (Λ.map fun w => p.eval w).sum ∧ ∫ z, p.eval z ∂μ = (K.map fun w => p.eval w).sum
theorem OC.lemma5_moments …                              -- same, with ∫ z^j dμ = ∑ w^j, j < m
theorem OC.integral_eval_eq_of_moments {μ : Measure ℂ} [IsFiniteMeasure μ] {c : ℂ} {r : ℝ}
    (hsupp : μ (closedBall c r)ᶜ = 0) (Λ : Multiset ℂ) (m : ℕ)
    (h : ∀ t < m, ∫ z, (z - c) ^ t ∂μ = (Λ.map fun w => (w - c) ^ t).sum)
    (p : ℂ[X]) (hp : p.natDegree < m) : ∫ z, p.eval z ∂μ = (Λ.map fun w => p.eval w).sum
```
`OC.lemma5` is OC's Lemma 5 (points of total mass `mk` with the first `m` moments of a compactly supported measure,
inside `D̄(c, 2mr)`, and a second set `K` in an annulus `[Br, (B+4m)r]`). In this paper it is the core of **Lemma 15**
(M06): multisets are allowed to repeat points; separation (Lemma 15's "ρ-separated union") is not provided and must be
obtained by M06 (e.g. by choosing `B` large and perturbing).

```lean
theorem OC.schur_test {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {k : X → X → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) {A B : ℝ≥0∞}
    (hA : ∀ᵐ x ∂ν, ∫⁻ y, k x y ∂ν ≤ A) (hB : ∀ᵐ y ∂ν, ∫⁻ x, k x y ∂ν ≤ B)
    {F : X → ℝ≥0∞} (hF : AEMeasurable F ν) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫⁻ y, k x y * F y ∂ν) p ν ≤ A ^ (1 - p⁻¹.toReal) * B ^ p⁻¹.toReal * eLpNorm F p ν
theorem OC.schur_test_le_max {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {k : X → X → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) {A : ℝ≥0∞}
    (hA : ∀ᵐ x ∂ν, ∫⁻ y, k x y ∂ν ≤ A) (hB : ∀ᵐ y ∂ν, ∫⁻ x, k x y ∂ν ≤ A)
    {F : X → ℝ≥0∞} (hF : AEMeasurable F ν) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫⁻ y, k x y * F y ∂ν) p ν ≤ A * eLpNorm F p ν
```
(Valid for `p = ∞` too; `schur_test_of_measurable` is the version with `Measurable F`.) This replaces Marcinkiewicz
interpolation in Theorem C (M10). For a doubling measure `ν = μ`, `SFinite` follows from `IsDoublingMeasure.sigmaFinite`
(M02); for Lebesgue measure it is automatic. Kernels `k x y` of the form `ofReal((1+qdist)^{−m}) ·…` are measurable since
`massRadius` is continuous.

## 10. Other vendored tools

- **Mean-value estimates** (`Foundations/LocalEstimates.lean`): `OC.norm_sq_le_lintegral_ball (hr : 0 < r)
  (hg : DifferentiableOn ℂ g (ball a r)) : ofReal (π r² ‖g a‖²) ≤ ∫⁻ z in ball a r, ofReal (‖g z‖²)`;
  `OC.norm_deriv_sq_le` (Cauchy estimate in `L²`); `OC.integral_re_ball` (mean value of `Re G`);
  `OC.ofReal_two_pi_mul_norm_sq_le_lintegral_circle`. (Only `p = 2`; the `L^p` sub-mean value property for
  holomorphic `f` — Lemma 13/19(a) — must be done in M07, e.g. from subharmonicity of `|f|^p` or from Mathlib's
  `circleAverage` mean value for `log‖f‖`/harmonic functions.)
- **Euclidean separated sets** (`Foundations/Separated.lean`): `OC.IsSeparated`, `OC.pairwiseDisjoint_ball_of_sep`,
  `OC.card_le_of_sep`, `OC.IsSeparated.countable`, `OC.tsum_lintegral_ball_le_of_card_le [Countable Γ] … :
  ∑' a : Γ, ∫⁻ z in ball a R, F z ≤ N * ∫⁻ z, F z`, `OC.IsSeparated.exists_tsum_lintegral_ball_le` (Euclidean radii;
  for `ρ`-discs use M03's `encard_setOf_mem_rhoBall_le`).
- **Local doubling theory** (`Doubling/Abstract.lean`, `Plane.lean`, `Export.lean`): used by M02 for null porous sets,
  continuity of `r ↦ μ(D(z,r))` and the mass radius; see M02 "Depends on" for exact signatures and the warning about
  the bounded-`ρ` hypothesis `hm`.
- **Hyperbolic disc** (`Foundations/Hyperbolic*.lean`, `DiscGeometry.lean`, `Doubling/HypDisc.lean`): not needed here.

## 11. Mathlib facts the later modules need (checked)

- **Harmonic conjugates.** `InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_univ_re_eq {f : ℂ → ℝ}
  (hf : HarmonicOnNhd f univ) : ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F univ ∧ (fun z ↦ (F z).re) = f`
  (`Mathlib/Analysis/Complex/Harmonic/Analytic.lean`); ball version
  `InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`;
  `HarmonicAt.analyticAt` (harmonic ⇒ real analytic). So a harmonic `h` on ℂ is `Re F` with `F` entire and
  `e^{h} = |e^{F}|`. With `OC.IsSubharmonicWeight.harmonicOnNhd_sub` this gives: two weights with the same Laplacian
  differ by `Re F`, and `f ↦ f e^{F}` is an isometry `F^p_φ → F^p_{φ + Re F}`.
- **Harmonic functions:** `InnerProductSpace.HarmonicOnNhd.circleAverage_eq` (mean value on circles),
  `AnalyticAt.harmonicAt_log_norm` (`log |g|` harmonic where `g ≠ 0`), Liouville
  (`Mathlib/Analysis/Complex/Harmonic/Liouville.lean`), Poisson (`…/Harmonic/Poisson.lean`).
- **Jensen's formula** (`Mathlib/Analysis/Complex/JensenFormula.lean`):
  ```lean
  theorem AnalyticOnNhd.circleAverage_log_norm {c : ℂ} {R : ℝ} {f : ℂ → ℂ} (hR : R ≠ 0)
      (h₁f : AnalyticOnNhd ℂ f (closedBall c |R|)) (h₂f : f c ≠ 0) :
      circleAverage (Real.log ‖f ·‖) c R
        = ∑ᶠ u, divisor f (closedBall c |R|) u * Real.log (R * ‖c - u‖⁻¹) + Real.log ‖f c‖
  theorem AnalyticOnNhd.sum_divisor_le {c : ℂ} {r R M : ℝ} {f : ℂ → ℂ} (r_pos : 0 < |r|)
      (r_lt_R : |r| < |R|) (hM : 1 ≤ M) (h₁f : AnalyticOnNhd ℂ f (closedBall c |R|)) (h₂f : f c ≠ 0)
      (f_bound : ∀ z ∈ sphere c |R|, ‖f z‖ ≤ M) :
      ∑ᶠ u, divisor f (closedBall c |r|) u ≤ Real.log (M / ‖f c‖) / Real.log (R / r)
  ```
  plus the meromorphic version `MeromorphicOn.circleAverage_log_norm` and `AnalyticOnNhd.circleAverage_log_norm_of_ne_zero`.
  Here `divisor f U : Function.locallyFinsuppWithin U ℤ` (`MeromorphicOn.divisor`), `divisor f U u` is the order of the
  zero at `u` (for analytic `f`, `MeromorphicOn.AnalyticOnNhd.divisor_apply (hf : AnalyticOnNhd 𝕜 f U) (hz : z ∈ U) :
  divisor f U z = (ENat.map Nat.cast (analyticOrderAt f z)).untop₀`), and
  `circleAverage g c R = (2π)⁻¹ ∫_0^{2π} g(c + Re^{iθ})`.
  `AnalyticOnNhd.sum_divisor_le` is the counting bound "`#zeros in D(c,r) ≤ log(M/|f(c)|)/log(R/r)`"; the formula
  `AnalyticOnNhd.circleAverage_log_norm` is used in §5 (M15). The paper's form
  `∫_0^{R} n(t)/t dt = circleAverage log|f| − log|f(c)|` is obtained from the first formula via `∑ᶠ u, ord_u · log(R/|c−u|)`; the conversion to an integral of the counting
  function is not in Mathlib (`Mathlib/Analysis/Complex/ValueDistribution/LogCounting/Basic.lean` has
  `Function.locallyFinsuppWithin.logCounting`, the logarithmic counting function of a divisor, which is that integral in disguise).
- **Liouville / Cauchy:** `Differentiable.apply_eq_apply_of_bounded`, `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`,
  `DiffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul` (Cauchy integral formula).

## 12. Companion projects (not vendored; copy with a provenance line if needed)

- `../MR1340337` (BOC): Hörmander's `L²` estimate `BOC.hormander` (`BerndtssonOrtegaCerda/Dbar/Hormander.lean`;
  needed only for the Appendix, not formalized), Fock-space tools, `BOC.exists_holomorphic_clusterPt` (copied, §8).
- `../MR1682065` (OCS): normal families (copied, §8); Beurling-type weak limits; `OCS.jensenKernel` tools
  (`OrtegaCerdaSeip/Necessity/Density.lean`) for the Landau-type density arguments.
- `../MR1949832` (OC): the full library (only a subset is vendored); its blueprint documents in detail the proofs of
  the vendored statements.

## 13. Lean statements (verbatim copy of `MarcoMassanedaOrtega/Foundations/NormalFamily.lean`, proofs omitted)

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Defs

/-!
# M01 (Foundations) — Normal families (Montel) and Arzelà–Ascoli

See `blueprint/M01_Foundations.md`, §8.  All proofs in this file are complete.  The file imports
`Defs.lean` only to inherit `Mathlib` (it uses none of the project definitions).

* `tendstoLocallyUniformlyOn_of_tendsto_of_lipschitz`: pointwise convergence plus local
  equi-Lipschitz bounds give locally uniform convergence (the common core of Montel and
  Arzelà–Ascoli).
* **Montel**: `exists_tendstoLocallyUniformlyOn_of_ultrafilter` (ultrafilter form, on an open
  set), `exists_holomorphic_clusterPt` (cluster point along any non-trivial filter),
  `exists_subseq_tendstoLocallyUniformly_of_differentiable` (sequences of entire functions), all
  with a continuous majorant; and the **locally bounded** forms (uniform bounds on compact sets,
  no majorant): `exists_tendstoLocallyUniformlyOn_of_ultrafilter_of_locallyBounded` (ultrafilter
  form, on an open set), `exists_subseq_tendstoLocallyUniformly_of_locallyBounded` (sequences of
  entire functions) and `exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall` (bounds on
  the discs `D̄(0, R)`).
* **Arzelà–Ascoli** for maps `ℂ → E` (`E` a proper normed group, e.g. `ℝ` or `ℂ`), pointwise
  bounded and locally equi-Lipschitz: `exists_tendstoLocallyUniformly_of_ultrafilter_of_lipschitz`
  (ultrafilter form) and `exists_subseq_tendstoLocallyUniformly_of_lipschitz` (sequences).

**Provenance.** `exists_tendstoLocallyUniformlyOn_of_ultrafilter` and
`exists_holomorphic_clusterPt` are copied from `OrtegaCerdaSeip/Bernstein/NormalFamily.lean` of
the companion project `../MR1682065` (commit `3ac0194`, same author, Apache-2.0; itself a copy of
`BOC.exists_holomorphic_clusterPt` of `../MR1340337`), namespace `OCS` → `MMO`.  The second half
of the original proof (pointwise limits + Lipschitz bounds ⇒ locally uniform limits) is factored
out as `tendstoLocallyUniformlyOn_of_tendsto_of_lipschitz`; the subsequence lemmas follow the
pattern of `OCS.MemBernstein.exists_subseq_tendstoLocallyUniformly`.
-/

open Metric Set Filter Topology

noncomputable section

namespace MMO

/-- A function that is Lipschitz on a ball around every point is continuous. -/
theorem continuous_of_forall_lipschitz_ball {E : Type*} [PseudoMetricSpace E] {f : ℂ → E}
    (h : ∀ x : ℂ, ∃ r > 0, ∃ L : ℝ, ∀ y ∈ ball x r, ∀ y' ∈ ball x r,
      dist (f y) (f y') ≤ L * dist y y') :
    Continuous f := by
  …

/-- **Pointwise limits with local equi-Lipschitz bounds are locally uniform.**  If `F i → H`
pointwise on the open set `U` along a non-trivial filter, and every point of `U` has a ball on
which all the `F i` are `L`-Lipschitz (same `L`), then `F i → H` locally uniformly on `U`. -/
theorem tendstoLocallyUniformlyOn_of_tendsto_of_lipschitz {ι E : Type*} [PseudoMetricSpace E]
    {l : Filter ι} [l.NeBot] {U : Set ℂ} (hU : IsOpen U) {F : ι → ℂ → E} {H : ℂ → E}
    (hlim : ∀ z ∈ U, Tendsto (fun i ↦ F i z) l (𝓝 (H z)))
    (hlip : ∀ x ∈ U, ∃ r > 0, ∃ L : ℝ, ∀ i, ∀ y ∈ ball x r, ∀ y' ∈ ball x r,
      dist (F i y) (F i y') ≤ L * dist y y') :
    TendstoLocallyUniformlyOn F H l U := by
  …

/-! ## Montel's theorem -/

/-- **Montel, ultrafilter form** (copied from
`OCS.exists_tendstoLocallyUniformlyOn_of_ultrafilter`):
a family of holomorphic functions on `U` bounded by a continuous function converges locally
uniformly on `U` along any ultrafilter, to a holomorphic function with the same bound. -/
theorem exists_tendstoLocallyUniformlyOn_of_ultrafilter {ι : Type*} (𝒰 : Ultrafilter ι)
    {U : Set ℂ} (hU : IsOpen U) {F : ι → ℂ → ℂ} (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    {M : ℂ → ℝ} (hM : ContinuousOn M U) (hFM : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ M z) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧ (∀ z ∈ U, ‖H z‖ ≤ M z) ∧
      TendstoLocallyUniformlyOn F H (𝒰 : Filter ι) U := by
  …

/-- **Normal families** (Montel; copied from `OCS.exists_holomorphic_clusterPt`): a family of
holomorphic functions on `U` bounded by a continuous function has, along any non-trivial filter, a
holomorphic cluster point (pointwise), with the same bound. -/
theorem exists_holomorphic_clusterPt {ι : Type*} {l : Filter ι} [l.NeBot] {U : Set ℂ}
    (hU : IsOpen U) {F : ι → ℂ → ℂ} (hF : ∀ i, DifferentiableOn ℂ (F i) U) {M : ℂ → ℝ}
    (hM : ContinuousOn M U) (hFM : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ M z) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧ (∀ z ∈ U, ‖H z‖ ≤ M z) ∧
      ∀ z ∈ U, ∀ ε > 0, ∃ᶠ i in l, ‖F i z - H z‖ < ε := by
  …

/-- **Montel, sequential form, entire functions**: a sequence of entire functions bounded by a
continuous function has a subsequence converging locally uniformly on `ℂ` to an entire function
with the same bound. -/
theorem exists_subseq_tendstoLocallyUniformly_of_differentiable {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n)) {M : ℂ → ℝ} (hM : Continuous M)
    (hFM : ∀ n z, ‖F n z‖ ≤ M z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z, ‖f z‖ ≤ M z) ∧
      TendstoLocallyUniformly (fun n ↦ F (φ n)) f atTop := by
  …

/-- **Montel, locally bounded form, ultrafilter version**: a family of holomorphic functions on
the open set `U` that is uniformly bounded on every compact subset of `U` converges locally
uniformly on `U` along any ultrafilter, to a holomorphic function.  (No continuous majorant is
needed: this is the form used for weak limits with varying weights, `|f_n| ≤ C e^{φ_n}`.) -/
theorem exists_tendstoLocallyUniformlyOn_of_ultrafilter_of_locallyBounded {ι : Type*}
    (𝒰 : Ultrafilter ι) {U : Set ℂ} (hU : IsOpen U) {F : ι → ℂ → ℂ}
    (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    (hbd : ∀ K ⊆ U, IsCompact K → ∃ B : ℝ, ∀ i, ∀ z ∈ K, ‖F i z‖ ≤ B) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧ TendstoLocallyUniformlyOn F H (𝒰 : Filter ι) U := by
  …

/-- **Montel, locally bounded form, sequences of entire functions**: a sequence of entire
functions that is uniformly bounded on every compact set has a subsequence converging locally
uniformly on `ℂ` to an entire function. -/
theorem exists_subseq_tendstoLocallyUniformly_of_locallyBounded {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n))
    (hbd : ∀ K : Set ℂ, IsCompact K → ∃ B : ℝ, ∀ n, ∀ z ∈ K, ‖F n z‖ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      TendstoLocallyUniformly (fun n ↦ F (φ n)) f atTop := by
  …

/-- **Montel, sequential form with bounds on discs** (convenience version, the hypothesis form of
M07): a sequence of entire functions that is uniformly bounded on every disc `D̄(0, R)` has a
subsequence converging locally uniformly on `ℂ` to an entire function. -/
theorem exists_subseq_tendstoLocallyUniformly_of_bounded_closedBall {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n))
    (hbd : ∀ R : ℝ, ∃ B : ℝ, ∀ n, ∀ z ∈ closedBall (0 : ℂ) R, ‖F n z‖ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      TendstoLocallyUniformly (fun n ↦ F (φ n)) f atTop := by
  …

/-! ## Arzelà–Ascoli -/

/-- **Arzelà–Ascoli, ultrafilter form.**  A pointwise bounded, locally equi-Lipschitz family of
maps `ℂ → E` (`E` a proper normed group, e.g. `ℝ` or `ℂ`) converges locally uniformly along any
ultrafilter, to a continuous limit. -/
theorem exists_tendstoLocallyUniformly_of_ultrafilter_of_lipschitz {ι E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] (𝒰 : Ultrafilter ι) {F : ι → ℂ → E}
    (hbd : ∀ z, ∃ B : ℝ, ∀ i, ‖F i z‖ ≤ B)
    (hlip : ∀ x : ℂ, ∃ r > 0, ∃ L : ℝ, ∀ i, ∀ y ∈ ball x r, ∀ y' ∈ ball x r,
      dist (F i y) (F i y') ≤ L * dist y y') :
    ∃ H : ℂ → E, Continuous H ∧ TendstoLocallyUniformly F H (𝒰 : Filter ι) := by
  …

/-- **Arzelà–Ascoli, sequential form.**  A pointwise bounded, locally equi-Lipschitz sequence of
maps `ℂ → E` (`E` a proper normed group, e.g. `ℝ`) has a subsequence converging locally uniformly
on `ℂ` to a continuous function. -/
theorem exists_subseq_tendstoLocallyUniformly_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {F : ℕ → ℂ → E} (hbd : ∀ z, ∃ B : ℝ, ∀ n, ‖F n z‖ ≤ B)
    (hlip : ∀ x : ℂ, ∃ r > 0, ∃ L : ℝ, ∀ n, ∀ y ∈ ball x r, ∀ y' ∈ ball x r,
      dist (F n y) (F n y') ≤ L * dist y y') :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℂ → E, Continuous g ∧
      TendstoLocallyUniformly (fun n ↦ F (φ n)) g atTop := by
  …

/-- **Arzelà–Ascoli, sequential form with bounds on discs** (convenience version): if on every
disc `D̄(0, R)` the `F n` are uniformly bounded and uniformly Lipschitz, a subsequence converges
locally uniformly to a continuous function. -/
theorem exists_subseq_tendstoLocallyUniformly_of_lipschitz_closedBall {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] {F : ℕ → ℂ → E}
    (hbd : ∀ R : ℝ, ∃ B : ℝ, ∀ n, ∀ z ∈ closedBall (0 : ℂ) R, ‖F n z‖ ≤ B)
    (hlip : ∀ R : ℝ, ∃ L : ℝ, ∀ n, ∀ y ∈ closedBall (0 : ℂ) R, ∀ y' ∈ closedBall (0 : ℂ) R,
      dist (F n y) (F n y') ≤ L * dist y y') :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℂ → E, Continuous g ∧
      TendstoLocallyUniformly (fun n ↦ F (φ n)) g atTop := by
  …

end MMO
```

## 14. Implementation notes

- `NormalFamily.lean` is complete (no `sorry`), imports only `MarcoMassanedaOrtega.Defs` (to inherit `Mathlib` without
  the module-system warning that a direct `import Mathlib` triggers), and builds without warnings.
- When a later module needs a vendored lemma for `MMO.IsSubharmonicWeight`, convert with
  `isSubharmonicWeight_iff_oc`; for `IsWeakDbarSol`, `dbar`, `massRadius` no conversion is needed.
- No vendored file may be modified (VENDORED.md); new general-purpose lemmas go to `MarcoMassanedaOrtega/Foundations/`.
- The locally bounded Montel lemmas (§8) have no `sorry` and every binder is used; `NormalFamily.lean` still builds
  without warnings.
