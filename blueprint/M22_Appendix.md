# M22 — Appendix: alternative construction of peak functions (pp. 911–914)

**Lean file:** `MarcoMassanedaOrtega/Appendix.lean` (helpers may go to `MarcoMassanedaOrtega/Appendix/*.lean`).
**Vendored:** `OrtegaCerdaMultipliers/Dbar/Duality.lean`, `OrtegaCerdaMultipliers/Dbar/Hormander.lean` (Hörmander's
`L²` theorem, from the companion project MR1340337).

**Paper:** Appendix, "Alternative construction of peak functions (Theorem 18)", journal pp. 911–914, TeX
l. 3761–3925.

**Statements covered** (frozen, see §3): `appendixCutoff`, `appendixF` (definitions), `appendix_lemma`,
`appendix_claim`, `appendix_peak`, `appendix_reduction`, `theorem18_appendix`.

**Independence constraint.** `Appendix.lean` and its helpers must **not** import `MarcoMassanedaOrtega.Multiplier`,
`MarcoMassanedaOrtega.Peak`, `MarcoMassanedaOrtega.TheoremC` or anything that imports them. The Appendix is a proof of
Theorem 18 that does not use the multiplier of Theorem 17; the formal proof must keep that property. Allowed: `Defs`,
`Basic`, `Bridge`, `Doubling/Basic`, `Integrals`, `Corona`, `Transfer`, `Regularization(+Kernel)`, `Local(+subfiles)`,
`Metric`, the vendored `OrtegaCerdaMultipliers`.

**Depends on** (names checked in the current tree).
- **M02** `Doubling/Basic.lean`: `lemma2`, `massRadius_comparison` (`ρ(ζ) ≤ Aρ(z)(1+|z−ζ|/ρ(z))^{1−δ}`,
  `ρ(z) ≤ Aρ(ζ)(1+|z−ζ|/ρ(z))^η`), `massRadius_smul_comparison`, `IsDoublingWeight.const_mul`,
  `isDoublingWith_smul`, `IsDoublingWeight.isDoublingMeasure`, `IsDoublingMeasure.massRadius_pos`,
  `measure_rhoBall_bounds`.
- **M07** `Local.lean`: `lemma13_holomorphic` (`H` holomorphic on `D^K(z)`, `H(z) = 0`, `|φ − φ(z) − Re H| ≤ A`),
  `norm_mul_exp_le_of_sphere` (weighted maximum principle on `D̄(z₀, rρ(z₀))`, `r ≤ 1`).
- **M08** `Regularization.lean`: `theorem14_regular` (smooth `φ̃ = φ + smoothingPot μ`, `w̃ = smoothedDens μ`,
  `IsRegularWeight φ̃ w̃ Cd' K`, `IsComparableWeight φ μ φ̃ (densityMeasure w̃) C`, `ContDiff ℝ ⊤ φ̃`, `ContDiff ℝ ⊤ w̃`);
  `Transfer.lean`: the fields of `IsComparableWeight` (`abs_sub_le`, `massRadius_le`, `le_massRadius`).
- **OC (vendored)** `Foundations/Weyl.lean`: `IsWeakDbarSol.exists_holomorphic`, `IsWeakDbarSol.sub`,
  `IsWeakDbarSol.mono`, `removable_of_lintegral_div_normSq` (`u` holomorphic on `D(a,R)∖{a}` and
  `∫_{D(a,R)} |u|²/|z−a|² < ∞` ⇒ `u` extends holomorphically with `u(a) = 0`);
  `Foundations/Wirtinger.lean`: `isWeakDbarSol_of_contDiffOn` (`C¹` ⇒ weak solution of `∂̄u = dbar u`);
  `Foundations/Pompeiu.lean`: `pompeiu` (`α(w) = −(1/π)∫ ∂̄α(ζ)/(ζ−w)` for `α ∈ C¹_c`);
  `Potential/Fundamental.lean`: `integral_mul_laplacian_of_contDiffOn` (`∫ U Δχ = ∫ ΔU χ`);
  `Foundations/Basic.lean`: `lap` (`= ¼Δ`).
- **Vendored here** `Dbar/Hormander.lean`: `OC.hormander` (statement below).
- **Mathlib:** `Real.smoothTransition` (`contDiff`, `zero_of_nonpos`, `one_of_one_le`, bounds), `ContDiff.cexp`,
  `DifferentiableOn.contDiffOn`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` (du Bois-Reymond),
  `InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane`, `Complex.differentiableOn_update_limUnder_of_bddAbove`,
  `HasDerivAt`/`deriv` of products, `Real.rpow` monotonicity.

**Used by.** Nothing downstream (the main proof of Theorem 18 is in `Peak.lean`). `theorem18_appendix` has the
statement of `theorem18` and is listed in the README; it is not a comparator entry (same statement).

---

## 1. The paper

**Opening (p. 911).** "It will be enough to prove that for any `φ` there exist `C, δ > 0` such that for all `η ∈ ℂ`
there is `P_η` holomorphic with `P_η(η) = 1` and `|P_η(z)| ≤ C e^{φ(z)−φ(η)} min{1, (ρ(η)/|z−η|)^δ}`, since then we
can apply this to `εδ/m φ(z)`, take the `m`-th power and use Lemma 4 to conclude."

**Claim.** "there exists `f_η` holomorphic with `f_η(η) = 0`, `f'_η(η) = 1` and
`|f_η(z)| ≲ e^{φ(z)−φ(η)} ρ²(η)/ρ(z)`. Once this is proved we take `P_η(z) = f_η(z)/(z−η)` and use Lemma 2 to deduce
that `|P_η(z)| ≲ e^{φ(z)−φ(η)} (ρ(η)/|z−η|)(|z−η|/ρ(η))^{1−δ} = e^{φ(z)−φ(η)} (ρ(η)/|z−η|)^δ`, `z ∉ D(η)`."

**Construction.** `F(z) = (z−η) 𝒳(|z−η|²/ρ²(η)) e^{H_η(z)}`, `Re H_η = h_η` (Lemma 13), `𝒳 ≡ 1` on `[0,1)`, `≡ 0` on
`[2,∞)`, `|𝒳'|` bounded. Then `ρ(z)|F(z)|e^{−φ(z)} ≲ ρ²(η)e^{−φ(η)}`.

**Lemma.** "There exists `u` solution to `∂̄u = ∂̄F` such that `u(η) = ∂u(η) = 0` and
`‖u e^{−φ} ρ‖_{L^∞(ℂ)} ≤ C ρ²(η) e^{−φ(η)}`." Then `f_η = F − u`.

**Proof of the Lemma.** Hörmander: for `ψ` subharmonic there is `u` with `∂̄u = ∂̄F` and
`∫|u|²e^{−2ψ} ≤ C∫|∂̄F|² e^{−2ψ}/Δψ`. Take `ψ = φ + 2v`,
`v(z) = log|z−η| − (1/μ(D^s(η)))∫_{D^s(η)} log|z−ζ| dΔφ(ζ)`, `μ(D^s(η)) = 8π`; then
`Δψ ≥ Δφ − (4π/μ(D^s(η)))Δφ = ½Δφ ≃ ρ^{−2}`. `v` is bounded above, `−v ≤ C` on `supp ∂̄F`, `|∂̄F| ≲ e^{h_η}`, so
`∫|u|²e^{−2φ} ≤ ∫|u|²e^{−2ψ} ≲ ∫_{D²(η)∖D(η)} e^{2h_η}e^{−2ψ}ρ² ≲ ρ⁴(η)e^{−2φ(η)}`; since
`e^{−2ψ} ≃ |z−η|^{−4}` near `η`, `u(η) = ∂u(η) = 0`. `L^∞`: for `z ∈ supp(∂̄F)` put `U = Kρ(z)u/(ρ²(η)e^{−φ(η)})`;
(a) `ρ^{−2}(z)∫_{D(z)}|U|²e^{−2φ} ≤ 1`, (b) `ρ(z) sup_{D(z)} |∂̄U| e^{−φ} ≤ 1`; then [Be, Lemma 3.1] applied to
`V(ζ) = u(ρ(z)ζ + z)` gives `|U(z)|e^{−φ(z)} ≤ C`.

### 1.1 Problems [NOTEBOOK]

- **[E, N-167 = referee F12] the opening reduction.** Applying the display to `(εδ/m)φ` and taking the `m`-th power
  gives `e^{εδ(φ(z)−φ(η))}` (not `e^{ε(φ(z)−φ(η))}`) and decay `(ρ(η)/|z−η|)^{mδ}`, too little for `d_φ^{−m}` after the
  correction of Lemma 4(b). Correct: apply it to `(ε/N)φ` and take the `N`-th power, `Nδ ≥ m/δ′`. In the Lean
  statement the decay is measured by `(1 + |z−η|/ρ(η))^{−m}` (as in `theorem18`), so `Nδ ≥ m`. The `δ` must be the same
  for all multiples `cφ` (it is: the `δ` of Lemma 2 depends only on the doubling constant, which `cφ` shares).
- **[E, N-168] the bound of `P_η`.** Lemma 2 gives `ρ(η)/ρ(z) ≲ (|z−η|/ρ(z))^{1−δ}` (with `ρ(z)`, the radius at the
  far point, in the denominator), not `(|z−η|/ρ(η))^{1−δ}`. The printed inequality is false: for `φ = |z|^{12}`,
  `η = 0`, `ρ(z) ≃ |z|^{−5}` at infinity and `ρ(0)/ρ(z) ≃ |z|^5` (Lean: `appendix_lemma2_step_false`, M23). From
  `|f_η| ≲ e^{φ−φ(η)}ρ²(η)/ρ` alone, `|P_η(z)| ≲ e^{φ(z)−φ(η)} |z|^4` only. The same misuse of Lemma 2 as in
  Lemma 4(b) (N-16). **Fix (used here):** put a polynomial factor in Hörmander's weight,
  `ψ = φ + 2v − (N/2) log(1 + |z−η|²/(Rρ(η))²)`, `R = R(N, C_μ)` large. Its Laplacian loses
  `2N/(R²ρ²(η)(1+s²)²)` (`s = |z−η|/(Rρ(η))`), which is `≤ ¼Δφ ≃ ρ^{−2}` for `R` large by
  `ρ(z) ≲ ρ(η)(1+|z−η|/ρ(η))^{1−δ}`. Then `∫|u|²e^{−2φ}(1+|z−η|/ρ(η))^{2N} ≲ ρ⁴(η)e^{−2φ(η)}`, the `L^∞` step gives
  `|u(z)|e^{−φ(z)}ρ(z) ≲ ρ²(η)e^{−φ(η)}(1+|z−η|/ρ(η))^{−N}`, and with `ρ(η)/ρ(z) ≲ (1+|z−η|/ρ(η))^γ` (Corollary 3,
  `massRadius_comparison`) `|P_η(z)| ≲ e^{φ(z)−φ(η)}(1+|z−η|/ρ(η))^{γ+1−N}`.
- **[G, N-169] `Δψ ≥ ½Δφ ≃ ρ^{−2}`.** `Δφ` is a measure, possibly singular; Hörmander's estimate needs a density.
  Apply the Appendix to the regularised weight `φ̃` of Theorem 14 (`|φ − φ̃| ≤ C`, `Δφ̃ = w̃ dm`, `w̃ ≃ ρ^{−2}`, `ρ̃ ≃ ρ`)
  and transfer back (constants change by `e^{2C}` and the comparability constants of `ρ`).
- **[G, N-172] `u(η) = ∂u(η) = 0`.** `∂̄u = ∂̄F = 0` on `D(η)`, so `u` is (a.e. equal to) a holomorphic function there;
  `∫_{D(η)}|u|²|z−η|^{−4} < ∞` then forces a zero of order 2. Not said.
- **[T, N-170] the `L^∞` step.** "For any `z ∈ supp(∂̄F)`" → "for any `z ∈ ℂ`" (if `D(z)` misses `supp ∂̄F`,
  (b) is trivial; otherwise `ρ(z) ≃ ρ(η)`); `V(ζ) = u(ρ(z)ζ+z)` → `U(ρ(z)ζ+z)`; `sup_{w∈D(η)}` → `sup_{w∈D(z)}`;
  `|∂̄U(w)|²e^{−2φ(w)}ρ(z)` → `ρ²(z)`; `|V(0)|²e^{−φ_z(0)}` → `e^{−2φ_z(0)}`; `Δφ_η` → `Δφ_z`.
- **[S, N-171] [Be, Lemma 3.1].** Not needed: the elementary local estimate of §2.4 (Cauchy–Pompeiu on `D(z, ρ(z))`
  after multiplying by `e^{−H_z}`, Lemma 13 at `z`) gives the same bound.
- **[S] the function `v`.** The log-potential of `Δφ|_{D^s(η)}` can be replaced by the explicit
  `log|z−η| − ½ log(|z−η|² + R²ρ²(η))` (harmonic off `η` up to the explicit second term), which avoids potentials and
  the bound "`v` bounded above, `−v ≤ C` on `supp ∂̄F`" (both are immediate for the explicit function).

---

## 2. Proof plan (Lean)

Notation: `(φ, w)` regular (`IsRegularWeight φ w Cd K`) and `ContDiff ℝ 2 φ`; `ν = densityMeasure w`; `ρ = massRadius ν`;
`t(z) = |z−η|/ρ(η)`.

### 2.1 Vendoring Hörmander

Copy `../MR1340337/BerndtssonOrtegaCerda/Dbar/Duality.lean` and `Dbar/Hormander.lean` (commit `9710d41`) to
`OrtegaCerdaMultipliers/Dbar/`, namespace `BOC` → `OC`, imports → `OrtegaCerdaMultipliers.Foundations.Wirtinger`
(+ `Foundations.Basic`, which has `lap` and the other BOC definitions). Add them to `OrtegaCerdaMultipliers.lean`.
Fix lint warnings in the code (no `set_option`). Record in `OrtegaCerdaMultipliers/VENDORED.md` (second source:
MR1340337 @ `9710d41`), with a provenance paragraph in each file like `Foundations/Wirtinger.lean`. The result:

```lean
theorem OC.hormander {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ Λ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    (hΛ : ContinuousOn Λ Ω) (hΛ0 : ∀ z ∈ Ω, 0 < Λ z) (hΛψ : ∀ z ∈ Ω, Λ z ≤ lap ψ z)
    {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hI : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / Λ z) < ∞) :
    ∃ U : ℂ → ℂ, ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / Λ z) ∧ IsWeakDbarSol Ω U g
```
(convention: weight `e^{−ψ}`, `lap = ¼Δ`; the paper's `e^{−2ψ}` is `ψ_BOC = 2ψ`).

### 2.2 The pointwise Laplacian of a smooth regular weight

`laplacian_eq_of_regular`: `IsRegularWeight φ w Cd K → ContDiff ℝ 2 φ → ∀ z, Laplacian.laplacian φ z = w z`.
Proof: for test `χ`, `∫ (Δφ − w) χ = ∫ φΔχ − ∫ χ dν = 0` (`integral_mul_laplacian_of_contDiffOn`, the field
`laplacian_eq` of `IsSubharmonicWeight`, `integral_withDensity`), so `Δφ = w` a.e. (du Bois-Reymond), hence
everywhere (both continuous: `continuous_laplacian`-type lemma for `C²` functions, `IsRegularWeight.continuous`).

### 2.3 The singular weight

Fix `N ≥ 0`, `R ≥ 1` (chosen in §2.5). On `Ω = ℂ ∖ {η}`, with `s = |z−η|/(Rρ(η))`,
```
Ψ(z) = 2φ(z) + 4 log s − (2 + N) log(1 + s²).
```
- `Ψ ∈ C²(Ω)`.
- `lap Ψ = ½w − (2+N)/(R²ρ(η)²(1+s²)²)` on `Ω` (`log s` harmonic off `η`; `Δ log(1+|x|²/c²) = 4c²/(c²+|x|²)²`).
- `Λ := w/4` is continuous and positive, and `Λ ≤ lap Ψ` on `Ω` once
  `(2+N)/(R²ρ(η)²(1+s²)²) ≤ w/4`, i.e. (with `w ≥ K^{−1}ρ^{−2}`) `4K(2+N)ρ(z)² ≤ R²ρ(η)²(1+s²)²`. By
  `massRadius_comparison`, `ρ(z) ≤ Aρ(η)(1 + Rs)^{1−δ}`; for `s ≤ 1` the left side is `≤ 4K(2+N)A²(2R)^{2−2δ}ρ(η)²`,
  for `s ≥ 1` it is `≤ 4K(2+N)A²(2Rs)^{2−2δ}ρ(η)² ≤ … s⁴`. Both are `≤ R²ρ(η)²(1+s²)²` if
  `16K(2+N)A²R^{−2δ} ≤ 1`. Choose `R` so.
- `e^{−Ψ} = e^{−2φ} s^{−4}(1+s²)^{2+N} ≥ e^{−2φ}(1+s²)^N` everywhere on `Ω` (`(1+s²)²/s⁴ ≥ 1`), and
  `≥ e^{−2φ} s^{−4}` near `η`.
- On `supp ∂̄F ⊂ {ρ(η) ≤ |z−η| ≤ √2 ρ(η)}` (`s ∈ [1/R, √2/R]`): `e^{−Ψ} ≤ e^{−2φ} R⁴ 3^{2+N}`.

### 2.4 The local `∂̄` estimate (replaces [Be, Lemma 3.1])

`local_dbar_estimate (Cd) : ∃ C > 0, ∀ φ μ doubling weight with constant Cd, ∀ u ∈ C¹(ℂ), ∀ z, ∀ I B ≥ 0,`
`(∫⁻_{D(z,ρ(z))} |u|² e^{−2φ} ≤ I) → (∀ ζ ∈ D(z,ρ(z)), |∂̄u(ζ)| e^{−φ(ζ)} ≤ B) →`
`|u(z)| e^{−φ(z)} ≤ C (ρ(z)^{−1} √I + ρ(z) B)`.

Proof. `H_z` from `lemma13_holomorphic Cd 1` (holomorphic on `D(z,ρ(z))`, `H_z(z) = 0`, `|φ − φ(z) − Re H_z| ≤ A`).
`ũ = u e^{−H_z}` is `C¹` on `D(z, ρ(z))`, `∂̄ũ = (∂̄u) e^{−H_z}`, `|ũ| ≤ |u|e^{−φ+φ(z)+A}`,
`|∂̄ũ| ≤ |∂̄u|e^{−φ+φ(z)+A}`. Let `r = ρ(z)`, `χ` a smooth cut-off `= 1` on `D(z, r/2)`, supported in `D(z, 3r/4)`,
`|∇χ| ≤ 8/r` (e.g. `Real.smoothTransition` of `|ζ−z|/r`, or `ContDiffBump`). `pompeiu` for `α = χ ũ` (extended by 0)
at `w = z`: `ũ(z) = −(1/π)∫ (∂̄χ ũ + χ ∂̄ũ)(ζ)/(ζ − z)`. First term: `|∂̄χ| ≤ 8/r` on `r/2 ≤ |ζ−z| ≤ 3r/4`, where
`1/|ζ−z| ≤ 2/r`, so `≤ (16/(πr²)) ∫_{D(z,r)} |ũ| ≤ (16/(πr²)) √(πr²) √(∫|ũ|²)`. Second term:
`≤ (1/π) sup|∂̄ũ| ∫_{D(z,r)} dm/|ζ−z| = 2r sup|∂̄ũ|`. Multiply by `e^{−φ(z)}`.

(The cut-off avoids boundary terms; any version with `C = C(Cd)` is fine. If a `C¹`-on-a-disc version is easier,
weaken the hypothesis to `ContDiffOn ℝ 1 u (ball z ρ(z))`.)

### 2.5 The Lemma (`appendix_lemma`)

Given `Cd, K, A, M`: `N := max M 0` (or any `N ≥ M`), `R` as in §2.3. Fix `η`, `H`.
1. **`F` is smooth**, `F = 0` off `D̄(η, √2ρ(η))`, `F` holomorphic on `D(η, ρ(η))` (there `𝒳(·) = 1`),
   `F(η) = 0`, `F'(η) = e^{H(η)} = 1`, and `g := dbar F = (z−η)² ρ(η)^{−2} 𝒳′(|z−η|²/ρ²(η)) e^{H}` — compute or just
   bound: `|g| ≤ C₁ e^{Re H}` with `C₁ = 2 sup|𝒳′| · (const)` and `supp g ⊆ {ρ(η) ≤ |z−η| ≤ √2ρ(η)}`.
   On `supp g`: `Re H ≤ φ − φ(η) + A`, so `|g| e^{−φ} ≤ C₁ e^{A} e^{−φ(η)}`.
2. **Hörmander** on `Ω = {η}ᶜ` with `Ψ`, `Λ = w/4`, `g`: the right side is
   `∫ |g|² e^{−Ψ} · 4/w ≤ C₁² e^{2A} e^{−2φ(η)} R⁴ 3^{2+N} · 4K max_{supp g} ρ² · area ≲ ρ(η)⁴ e^{−2φ(η)}`
   (`ρ ≃ ρ(η)` on `D(η, 2ρ(η))` by `massRadius_comparison`). Get `U`, `IsWeakDbarSol Ω U g`,
   `∫_Ω |U|² e^{−Ψ} ≤ C₂ ρ(η)⁴ e^{−2φ(η)}`.
3. **The entire function.** `F − U` is a weak solution of `∂̄ = 0` on `Ω` (`isWeakDbarSol_of_contDiffOn`, `.sub`), so it
   is a.e. equal on `Ω` to a holomorphic `G₀` on `Ω` (`exists_holomorphic`). On `D(η, ρ(η)) ∖ {η}`:
   `D := (G₀ − F)/(z − η)` is holomorphic and `∫ |D|²/|z−η|² = ∫ |U|²/|z−η|⁴ ≤ C ∫ |U|² e^{−Ψ} < ∞`
   (`e^{−Ψ} ≥ c s^{−4}` there, `φ` bounded on the disc). `removable_of_lintegral_div_normSq` extends `D` with
   `D(η) = 0`. Define `f := G₀` off `η`, `f(η) := 0`; `f = F + (z−η)D̃` on the disc, so `f` is entire, `f(η) = 0`,
   `f′(η) = F′(η) + D̃(η) = 1`. Put `u := F − f`: smooth, `F − u = f` entire, `u(η) = 0`, and `Du(η) = 0`
   (`u = −(z−η)D̃` near `η`, `D̃(η) = 0`). Also `u = U` a.e. on `ℂ` (`{η}` is null).
4. **Weighted `L²` with decay.** `∫ |u|² e^{−2φ}(1+s²)^N ≤ ∫ |u|² e^{−Ψ} ≤ C₂ ρ(η)⁴ e^{−2φ(η)}`.
5. **`L^∞`.** For `z ∈ ℂ` apply §2.4 to `u` on `D(z, ρ(z))`: `∂̄u = g`. On `D(z,ρ(z))`, `1 + s ≥ c(1 + t(z))/R`
   (`ρ(z) ≤ Aρ(η)(1+t(z))^{1−δ}` makes `|ζ − η| ≥ |z−η| − ρ(z) ≥ |z−η|/2 − C ρ(η)`), so
   `∫_{D(z)} |u|² e^{−2φ} ≲ (1 + t(z))^{−2N} ρ(η)⁴ e^{−2φ(η)}`. If `D(z,ρ(z))` meets `supp g` then `ρ(z) ≃ ρ(η)`,
   `t(z) ≲ 1` and `ρ(z) sup |g|e^{−φ} ≲ ρ(η) e^{−φ(η)} ≃ ρ(η)²e^{−φ(η)}/ρ(z)`; otherwise `B = 0`. Hence
   `|u(z)| e^{−φ(z)} ρ(z) ≲ ρ(η)² e^{−φ(η)} (1 + t(z))^{−N} ≤ … (1 + t(z))^{−M}`.

### 2.6 The claim (`appendix_claim`)

`theorem14_regular` gives `(φ̃, w̃)` regular, smooth, comparable to `(φ, μ)` (`|φ − φ̃| ≤ C`, `ρ̃ ≃ ρ`). Take `H` from
`lemma13_holomorphic Cd' 2` for `φ̃`, apply `appendix_lemma` (for `φ̃`) with `M`, `f := F − u`. Bound: `|f| ≤ |F| + |u|`,
`|F(z)| ≤ √2 ρ̃(η) e^{Re H(z)} ≤ √2ρ̃(η)e^{φ̃(z) − φ̃(η) + A}` on `supp F` where `ρ̃(z) ≃ ρ̃(η)` and `t ≲ 1`; transfer
`e^{φ̃(z) − φ̃(η)} ≤ e^{2C} e^{φ(z) − φ(η)}` and `ρ̃ ≃ ρ` (powers of comparability constants, also inside `(1+t)^{−M}`).

### 2.7 Peak functions (`appendix_peak`)

`appendix_claim` with `M := δ + γ + 1` (`γ`, `A` from `massRadius_comparison`:
`ρ(η) ≤ Aρ(z)(1 + |z−η|/ρ(η))^γ`, after swapping the roles). `P := dslope f η` (`= f(z)/(z−η)`, `P(η) = f′(η) = 1`),
entire. For `|z−η| ≥ ρ(η)`: `|P| ≤ |f|/|z−η| ≤ C e^{φ(z)−φ(η)} (ρ(η)/|z−η|)(ρ(η)/ρ(z))(1+t)^{−M}
≲ e^{φ(z)−φ(η)}(1+t)^{−δ}`. For `|z−η| ≤ ρ(η)`: the weighted maximum principle `norm_mul_exp_le_of_sphere` on
`D̄(η, ρ(η))` with the bound on the circle (where `1 + t = 2`).

### 2.8 Reduction and Theorem 18 (`appendix_reduction`, `theorem18_appendix`)

`appendix_reduction`: `N := ⌈m/δ⌉₊ ⊔ 1`, `c := ε/N`, `P := (P_c)^N`; `|P| ≤ C^N e^{ε(φ(z)−φ(η))}(1+t)^{−Nδ}`,
`(1+t)^{−Nδ} ≤ (1+t)^{−m} ≤ 2/(1 + t^m)` (as at the end of `Peak.lean`). Note `C ≥ 0` (evaluate at `z = η`).
`theorem18_appendix`: `hpeak` from `appendix_peak` applied to `(cφ, ofReal c • μ)` (`IsDoublingWeight.const_mul`)
with `δ = 1`, and `massRadius_smul_comparison` to replace `ρ_{cμ}` by `ρ_μ` in `(1 + t)^{−1}`.

---

## 3. Frozen statements (copied from `Appendix.lean`)

See `MarcoMassanedaOrtega/Appendix.lean` (scaffold, `sorry`): `appendixCutoff`, `appendixF`, `appendix_lemma`,
`appendix_claim`, `appendix_peak`, `appendix_reduction`, `theorem18_appendix`. Changing a frozen statement needs an
entry in `scripts/check_statements.py` (APPROVED) and in the NOTEBOOK implementation log.

## 4. Risks

- Smoothness of `F` across the boundary of `D(η, 2ρ(η))`, where `H` is not controlled: use that `F = 0` on the open set
  `{|z−η| > √2ρ(η)}` and is a product of smooth functions on `D(η, 2ρ(η))`; `ContDiff` from `contDiffOn` on an open
  cover (`contDiff_iff_contDiffAt`).
- Measurability/AEStronglyMeasurable of `g` (continuous) and of `U` (from Hörmander: `IsWeakDbarSol` gives local
  integrability on `Ω`).
- The du Bois-Reymond step (§2.2) might already exist in `Regularization.lean` for `smoothingPot` (search before
  writing).
- Constants: everything uniform in `η`; keep `R`, `N`, `C₁`, `C₂` explicit functions of `(Cd, K, A, M)`.
