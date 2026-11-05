# M22 — Appendix: alternative construction of peak functions (pp. 910–912)

**Lean files:** `MarcoMassanedaOrtega/Appendix/Basic.lean` (+ `Appendix/Tools.lean`; the definitions `appendixCutoff`, `appendixF`, `appendixWeight`
and the tools of §2.2–§2.3, §2.5 step 1), `MarcoMassanedaOrtega/Appendix.lean` (+ `Appendix/Main.lean`; the Lemma and its consequences).
**Vendored:** `OrtegaCerdaMultipliers/Dbar/Duality.lean`, `OrtegaCerdaMultipliers/Dbar/Hormander.lean` (Hörmander's
`L²` theorem, from the companion project MR1340337).

**Paper:** Appendix, "Alternative construction of peak functions (Theorem 18)", journal pp. 910–912 (PDF pages 49–51;
the claim and Lemma 47 are on p. 911), TeX l. 3761–3925.

**Statements covered** (frozen, see §3): `appendixCutoff`, `appendixF` (definitions), `appendix_lemma`,
`appendix_claim`, `appendix_peak`, `appendix_reduction`, `theorem18_appendix`.

**Independence constraint.** `Appendix.lean` and its helpers must **not** import `MarcoMassanedaOrtega.Multiplier`,
`MarcoMassanedaOrtega.Peak`, `MarcoMassanedaOrtega.TheoremC` or anything that imports them. The Appendix is a proof of
Theorem 18 that does not use the multiplier of Theorem 17; the formal proof must keep that property. Allowed: `Defs`,
`Basic`, `Bridge`, `Doubling/Basic`, `Integrals`, `Corona`, `Transfer`, `Regularization(+Kernel)`, `Local(+subfiles)`,
`Metric`, the vendored `OrtegaCerdaMultipliers`.

**Depends on** (names checked in the current tree).
- **M02** `Doubling/Basic.lean`: `massRadius_comparison` (`ρ(ζ) ≤ Aρ(z)(1+|z−ζ|/ρ(z))^{1−δ}`,
  `ρ(z) ≤ Aρ(ζ)(1+|z−ζ|/ρ(z))^η`), `massRadius_smul_comparison`, `IsDoublingWeight.const_mul`,
  `isDoublingWith_smul`, `IsDoublingWeight.isDoublingMeasure`, `IsDoublingMeasure.massRadius_pos`,
  `measure_rhoBall_bounds`.
- **M07** `Local.lean`: `lemma13_holomorphic` (`H` holomorphic on `D^K(z)`, `H(z) = 0`, `|φ − φ(z) − Re H| ≤ A`),
  `norm_mul_exp_le_of_sphere` (weighted maximum principle on `D̄(z₀, rρ(z₀))`, `r ≤ 1`), `lemma19a_pow`
  (`(|f(z)|e^{−φ(z)})^p ≤ C ∫_{D^r(z)} (|f|e^{−φ})^p dσ` for `f` holomorphic on `D^r(z)`).
- **M08** `Regularization.lean`: `theorem14_regular` (smooth `φ̃ = φ + smoothingPot μ`, `w̃ = smoothedDens μ`,
  `IsRegularWeight φ̃ w̃ Cd' K`, `IsComparableWeight φ μ φ̃ (densityMeasure w̃) C`, `ContDiff ℝ ⊤ φ̃`, `ContDiff ℝ ⊤ w̃`);
  `Transfer.lean`: the fields of `IsComparableWeight` (`abs_sub_le`, `massRadius_le`, `le_massRadius`).
- **OC (vendored)** `Foundations/Weyl.lean`: `IsWeakDbarSol.exists_holomorphic`, `IsWeakDbarSol.sub`,
  `IsWeakDbarSol.mono`, `IsWeakDbarSol.congr` (turn the right side `dbar F − dbar F` into `0`),
  `removable_of_lintegral_div_normSq` (`u` holomorphic on `D(a,R)∖{a}` and
  `∫_{D(a,R)} |u|²/|z−a|² < ∞` ⇒ `u` extends holomorphically with `u(a) = 0`);
  `Foundations/Wirtinger.lean`: `isWeakDbarSol_of_contDiffOn` (`C¹` ⇒ weak solution of `∂̄u = dbar u`), the `lap`
  calculus (`lap_comp_normSq` — with `F(t) = log(c² + t)` it gives `c²/(c²+t)²` —, `lap_log_normSq`, `lap_comp_sub`,
  `lap_add`, `lap_const_mul`, `lap_congr`, `continuousOn_lap`) and the `dbar` calculus (`dbar_mul`,
  `dbar_eq_zero_of_differentiableAt`, `dbar_cplx_comp_normSq` (`∂̄[G(|w|²)] = G′(|w|²)·w`), `dbar_comp_sub`);
  `Potential/Fundamental.lean`: `integral_mul_laplacian_of_contDiffOn` (`∫ U Δχ = ∫ ΔU χ`), `continuous_laplacian`;
  `Foundations/Basic.lean`: `lap` (`= ¼Δ`), `laplacian_eq_four_mul_lap`.
- **Bridge** `Bridge.lean`: `dbar_eq_oc`, `isWeakDbarSol_eq_oc` (`rfl` lemmas between `MMO.*` and `OC.*`).
- **Vendored here** `Dbar/Hormander.lean`: `OC.hormander` (statement below).
- **Mathlib:** `Real.smoothTransition` (`contDiff`, `zero_of_nonpos`, `one_of_one_le`, `le_one`, `nonneg`; Mathlib
  has no bound on its derivative: bound `deriv appendixCutoff`, continuous with support in `[1,2]`, by
  `HasCompactSupport.exists_bound_of_continuous`), `ContDiff.cexp`, `DifferentiableOn.contDiffOn`,
  `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` (du Bois-Reymond), `Complex.differentiableOn_dslope`,
  `dslope_same` (`P := dslope f η`, as in `Inclusions.lean`), `HasDerivAt`/`deriv` of products, `Real.rpow`
  monotonicity.

**Used by.** Nothing downstream (the main proof of Theorem 18 is in `Peak.lean`). `theorem18_appendix` has the
statement of `theorem18` and will be listed in the README; it is not a comparator entry (same statement).

**Build wiring.** `Appendix.lean` imports `OrtegaCerdaMultipliers.Dbar.Hormander` explicitly. Both files are added to
the root `MarcoMassanedaOrtega.lean` when proved. `scripts/check_appendix_independence.py` checks that the import
closure of `MarcoMassanedaOrtega.Appendix` avoids `MarcoMassanedaOrtega.{Multiplier,Peak,TheoremC}`. The statements
are frozen at the tag `scaffold-reviewed-2`.

---

## 1. The paper

**Opening (p. 910).** "It will be enough to prove that for any `φ` there exist `C, δ > 0` such that for all `η ∈ ℂ`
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
  gives `e^{εδ(φ(z)−φ(η))}` (not `e^{ε(φ(z)−φ(η))}`) and decay `(ρ(η)/|z−η|)^{mδ}`. This is too little already for
  `φ = |z|²` (where `d_φ ≃ |z−η|/ρ(η)`, so `1/(1+d_φ^m)` needs decay of order `m`), and more so with the printed
  Lemma 4(b). Correct: apply it to `(ε/N)φ` and take the `N`-th power, `Nδ ≥ m/δ′` (`δ′` the exponent of Lemma 4(b));
  the decay of `P` for `(ε/N)φ` is measured with `ρ_{(ε/N)φ} ≃ ρ_φ` (`massRadius_smul_comparison`). In the Lean statement
  the decay is `(1 + |z−η|/ρ(η))^{−m}` (as in `theorem18`), so `Nδ ≥ m`. The `δ` must be the same for all `cφ` (it is:
  the `δ` of Lemma 2 depends only on the doubling constant, which `cφ` shares).
- **[E, N-168] the bound of `P_η`.** Lemma 2 gives `ρ(η)/ρ(z) ≲ (|z−η|/ρ(z))^{1−δ}` (with `ρ(z)`, the radius at the
  far point, in the denominator), not `(|z−η|/ρ(η))^{1−δ}`. The printed inequality is false: for `φ = |z|^{12}`,
  `η = 0`, `ρ(z) ≃ |z|^{−5}` at infinity and `ρ(0)/ρ(z) ≃ |z|^5` (Lean: `appendix_lemma2_step_false`, M23). From
  `|f_η| ≲ e^{φ−φ(η)}ρ²(η)/ρ` alone, `|P_η(z)| ≲ e^{φ(z)−φ(η)} |z|^4` only. (The printed chain *is* the correct Lemma 2,
  with the roles `(z, η)`, if the claim read `|f_η| ≲ e^{φ−φ(η)}ρ(z)`; but the Lemma only gives `ρ²(η)/ρ(z)`, so the
  gap is real under either reading.) It is the same misuse of Lemma 2 as in Lemma 4(b) (N-16). **Fix (used here):**
  put a polynomial factor in Hörmander's weight, `ψ = φ + 2v − (N/2) log(1 + |z−η|²/(Rρ(η))²)`, `R = R(N, C_μ)` large.
  Its Laplacian loses `2N/(R²ρ²(η)(1+s²)²)` (`s = |z−η|/(Rρ(η))`), which is `≤ ¼Δφ ≃ ρ^{−2}` for `R` large by
  `ρ(z) ≲ ρ(η)(1+|z−η|/ρ(η))^{1−δ}`. Then `∫|u|²e^{−2φ}(1+|z−η|/ρ(η))^{2N} ≲ ρ⁴(η)e^{−2φ(η)}`, the `L^∞` step gives
  `|f_η(z)|e^{−φ(z)}ρ(z) ≲ ρ²(η)e^{−φ(η)}(1+|z−η|/ρ(η))^{−N}`, and with `ρ(η)/ρ(z) ≲ (1+|z−η|/ρ(η))^γ` (Lemma 2 and
  Remark 1, `massRadius_comparison`) `|P_η(z)| ≲ e^{φ(z)−φ(η)}(1+|z−η|/ρ(η))^{γ−1−N}`. (With `N ≥ 2γ` the claim
  `|f_η| ≲ e^{φ−φ(η)}ρ(z)` also holds and the printed chain becomes valid.)
- **[not an erratum] `Δψ ≥ ½Δφ ≃ ρ^{−2}`.** Remark 5 (p. 876) makes `φ ∈ C^∞`, `Δφ ≃ ρ^{−2}`, `|∇Δφ| ≲ ρ^{−3}` a
  standing assumption from Theorem 14 on, so the Appendix may use it. The formal proof makes the transfer explicit
  (§2.6), as for §§3.4–8 (N-02-type divergence, no new entry).
- **[G, minor, N-169] `u(η) = ∂u(η) = 0`.** The print says "for `|z−η| ≤ ρ(η)`" (the TeX: `ερ(η)`). Left implicit: `∂̄u =
  ∂̄F = 0` on `D(η)`, so `u` has a holomorphic representative near `η`, and `∫_{D(η)}|u|²|z−η|^{−4} < ∞` then forces a
  zero of order 2.
- **[T, existing N-150] the `L^∞` step.** The typos of the rescaling argument (`z ∈ supp(∂̄F)` → `z ∈ ℂ`,
  `V = U(ρ(z)ζ+z)`, `D(η)` → `D(z)`, `ρ(z)` → `ρ²(z)`, `e^{−φ_z(0)}` → `e^{−2φ_z(0)}`, `Δφ_η` → `Δφ_z`,
  `ψ(z)` → `ψ(ζ)`, a missing `K²`) are N-150, already applied in the corrected TeX.
- **[S, N-170] [Be, Lemma 3.1] is not needed.** The `L^∞` step follows from the paper's own Lemma 19(a) applied to the
  entire `f_η = F − u` (§2.4): the local `L²` norm of `f_η` is bounded by those of `F` and `u`.
- **[S] the function `v`.** The log-potential of `Δφ|_{D^s(η)}` can be replaced by the explicit
  `log|z−η| − ½ log(|z−η|² + R²ρ²(η))`, which avoids potentials and the bounds "`v` bounded above, `−v ≤ C` on
  `supp ∂̄F`" (both are immediate for the explicit function). Recorded in N-170.

---

## 2. Proof plan (Lean)

Notation: `(φ, w)` regular (`IsRegularWeight φ w Cd K`) and `ContDiff ℝ 2 φ`; `ν = densityMeasure w`; `ρ = massRadius ν`;
`t(z) = |z−η|/ρ(η)`; `A, δ, γ` from `massRadius_comparison Cd`:
`ρ(ζ) ≤ Aρ(z)(1+|z−ζ|/ρ(z))^{1−δ}` and `ρ(z) ≤ Aρ(ζ)(1+|z−ζ|/ρ(z))^γ`.

**Division of labour.** `Appendix/Basic.lean` holds the definitions and the tools §2.2, §2.3 and §2.5 step 1, with
the statements fixed in the scaffold (they are the interface for `Appendix.lean`). `Appendix.lean` holds §2.4–§2.8.

### 2.1 Vendoring Hörmander (done, commit `faf2dc5`)

`OrtegaCerdaMultipliers/Dbar/{Duality,Hormander}.lean`, copied from MR1340337 @ `9710d41` (namespace `OC`, imports
redirected; no other change; warning-free). `Appendix.lean` imports `OrtegaCerdaMultipliers.Dbar.Hormander`
explicitly.

```lean
theorem OC.hormander {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ Λ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω)
    (hΛ : ContinuousOn Λ Ω) (hΛ0 : ∀ z ∈ Ω, 0 < Λ z) (hΛψ : ∀ z ∈ Ω, Λ z ≤ lap ψ z)
    {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hI : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / Λ z) < ∞) :
    ∃ U : ℂ → ℂ, ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / Λ z) ∧ IsWeakDbarSol Ω U g
```
(convention: weight `e^{−ψ}`, `lap = ¼Δ`; the paper's `e^{−2ψ}` is `ψ_BOC = 2ψ`).

### 2.2 The pointwise Laplacian of a smooth regular weight (`laplacian_eq_of_isRegularWeight`)

For test `χ`, `∫ (Δφ − w) χ = ∫ φΔχ − ∫ χ dν = 0` (`OC.integral_mul_laplacian_of_contDiffOn`, the field
`laplacian_eq` of `IsSubharmonicWeight`, `integral_withDensity_eq_integral_toReal_smul` or its `₀` variant), so
`Δφ = w` a.e. (du Bois-Reymond, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`), hence everywhere (both
continuous: `OC.continuous_laplacian`, `IsRegularWeight.continuous`). Search `Regularization.lean` first: a similar
step may exist for `smoothingPot`.

### 2.3 The singular weight (`appendixWeight`, `contDiffOn_appendixWeight`, `lap_appendixWeight`, `exists_R_appendixWeight`)

On `Ω = ℂ ∖ {η}`, with `s = |z−η|/(Rρη)`, `Ψ(z) = 2φ(z) + 4 log s − (2 + N) log(1 + s²)`.
- `Ψ ∈ C²(Ω)`.
- `lap Ψ = ½Δφ − (2+N)/((Rρη)²(1+s²)²)` on `Ω` (`log s` harmonic off `η`: `OC.lap_log_normSq`;
  `OC.lap_comp_normSq` with `F(t) = log(c² + t)` gives `c²/(c²+t)²`; `OC.lap_comp_sub`, `lap_add`, `lap_const_mul`).
- `Λ := w/4` is continuous and positive, and `Λ ≤ lap Ψ` on `Ω` once
  `(2+N)/(R²ρ(η)²(1+s²)²) ≤ w/4`, i.e. (with `w ≥ K^{−1}ρ^{−2}`) `4K(2+N)ρ(z)² ≤ R²ρ(η)²(1+s²)²`. By
  `massRadius_comparison`, `ρ(z) ≤ Aρ(η)(1 + Rs)^{1−δ}`; for `s ≤ 1` the left side is `≤ 4K(2+N)A²(2R)^{2−2δ}ρ(η)²`,
  for `s ≥ 1` it is `≤ 4K(2+N)A²(2Rs)^{2−2δ}ρ(η)²`. Both are `≤ R²ρ(η)²(1+s²)²` if `16K(2+N)A²R^{−2δ} ≤ 1`.
- `e^{−Ψ} = e^{−2φ} s^{−4}(1+s²)^{2+N} ≥ e^{−2φ}(1+s²)^N` on `Ω` (`(1+s²)²/s⁴ ≥ 1`), and `≥ e^{−2φ} s^{−4}` near `η`.
- On `supp ∂̄F ⊂ {ρ(η) ≤ |z−η| ≤ √2 ρ(η)}` (`s ∈ [1/R, √2/R]`): `e^{−Ψ} ≤ e^{−2φ} R⁴ 3^{2+N}`.

### 2.4 Weighted `L²` and the mean value property give the `L^∞` bound (replaces [Be, Lemma 3.1]; review rv9 F6)

Once the entire `f` with `u := F − f` and `∫|u|²e^{−2φ}(1+s²)^N ≤ C₂ρ(η)⁴e^{−2φ(η)}` is built (§2.5 steps 2–4):
1. **Weighted `L²` of `f`.** `supp F ⊆ D̄(η, √2ρ(η))`, `|F|e^{−φ} ≤ √2ρ(η)e^{A}e^{−φ(η)}` there,
   `(1+s²)^N ≤ 3^N` there, area `2πρ(η)²`. Hence `∫|f|²e^{−2φ}(1+s²)^N ≤ 2∫|F|²… + 2∫|u|²… ≲ ρ(η)⁴e^{−2φ(η)}`.
2. **Decay on `D(z, ρ(z))`.** For `ζ ∈ D(z,ρ(z))`, `t(ζ) ≥ t(z) − ρ(z)/ρ(η) ≥ t(z) − A(1+t(z))^{1−δ}`. If
   `1 + t(z) ≥ (2A)^{1/δ}` then `A(1+t)^{1−δ} ≤ (1+t)/2`; otherwise use `t(ζ) ≥ 0`. In both cases
   `1 + t(ζ) ≥ (1+t(z))/(2A)^{1/δ}`, so `1 + s(ζ)² ≥ (1+t(z))²/(2R²(2A)^{2/δ})` and
   `∫_{D(z,ρ(z))}|f|²e^{−2φ} ≲ (1+t(z))^{−2N}ρ(η)⁴e^{−2φ(η)}`.
3. **Mean value.** `lemma19a_pow Cd 1 one_pos 2` gives `(|f(z)|e^{−φ(z)})² ≤ C ∫_{D(z,ρ(z))}(|f|e^{−φ})² dσ`; on
   `D(z, ρ(z))`, `ρ ≥ ρ(z)/(A2^γ)`, so `dσ ≤ C′ρ(z)^{−2}dm`. Hence
   `|f(z)|e^{−φ(z)}ρ(z) ≲ ρ(η)²e^{−φ(η)}(1+t(z))^{−N}` (the claim, for a regular weight).
4. **Back to `u`.** `|u| ≤ |F| + |f|`, and `|F(z)|e^{−φ(z)}ρ(z) ≲ ρ(η)²e^{−φ(η)}` with `t(z) ≤ √2` on `supp F`.

### 2.5 The Lemma (`appendix_lemma`)

Given `Cd, K, A, M`: `N := max M 0`, `R` from `exists_R_appendixWeight`. Fix `η`, `H`.
1. **`F`** (`Appendix/Basic.lean`): smooth, `= 0` off `D̄(η, √2ρ(η))`, `= (z−η)e^{H}` on `D(η, ρ(η))`, `F(η) = 0`,
   `F′(η) = 1`, `supp ∂̄F ⊆ {ρ(η) ≤ |z−η| ≤ √2ρ(η)}`, `|∂̄F| ≤ C₁e^{Re H}` (`C₁` absolute: `deriv appendixCutoff`
   is continuous with compact support, `HasCompactSupport.exists_bound_of_continuous`; compute `∂̄F` with
   `OC.dbar_cplx_comp_normSq`, `OC.dbar_comp_sub`, `OC.dbar_mul`, `OC.dbar_eq_zero_of_differentiableAt`). On
   `supp ∂̄F`, `Re H ≤ φ − φ(η) + A`, so `|∂̄F|e^{−φ} ≤ C₁e^{A}e^{−φ(η)}`.
2. **Hörmander** on `Ω = {η}ᶜ` with `Ψ`, `Λ = w/4`, `g = ∂̄F`: the right side is
   `∫ |g|² e^{−Ψ} · 4/w ≤ C₁² e^{2A} e^{−2φ(η)} R⁴ 3^{2+N} · 4K max_{supp g} ρ² · area ≲ ρ(η)⁴ e^{−2φ(η)}`
   (`ρ ≃ ρ(η)` on `D(η, 2ρ(η))` by `massRadius_comparison`). Get `U`, `IsWeakDbarSol Ω U g`,
   `∫_Ω |U|² e^{−Ψ} ≤ C₂ ρ(η)⁴ e^{−2φ(η)}`.
3. **The entire function.** `F − U` is a weak solution of `∂̄ = 0` on `Ω` (`isWeakDbarSol_of_contDiffOn`, `.sub`,
   `.congr`), so it is a.e. equal on `Ω` to a holomorphic `G₀` on `Ω` (`exists_holomorphic`). On
   `D(η, ρ(η)) ∖ {η}`: `D := (G₀ − F)/(z − η)` is holomorphic and `∫ |D|²/|z−η|² = ∫ |U|²/|z−η|⁴ ≤ C ∫ |U|² e^{−Ψ} < ∞`
   (`e^{−Ψ} ≥ c s^{−4}` there, `φ` bounded on the disc). `removable_of_lintegral_div_normSq` extends `D` with
   `D(η) = 0`. Define `f := G₀` off `η`, `f(η) := 0`; `f = F + (z−η)D̃` on the disc, so `f` is entire, `f(η) = 0`,
   `f′(η) = F′(η) + D̃(η) = 1`. Put `u := F − f`: smooth, `F − u = f` entire, `u(η) = 0`, and `Du(η) = 0`
   (`u = −(z−η)D̃` near `η`, `D̃(η) = 0`). Also `u = U` a.e. on `ℂ` (`{η}` is null).
4. **Weighted `L²` with decay.** `∫ |u|² e^{−2φ}(1+s²)^N ≤ ∫ |u|² e^{−Ψ} ≤ C₂ ρ(η)⁴ e^{−2φ(η)}`.
5. **`L^∞`**: §2.4.

### 2.6 The claim (`appendix_claim`)

`theorem14_regular` gives `(φ̃, w̃)` regular, smooth, comparable to `(φ, μ)` (`|φ − φ̃| ≤ C`, `ρ̃ ≃ ρ`). This is
Remark 5 of the paper (the standing assumption `φ ∈ C^∞`, `Δφ ≃ ρ^{−2}` from Theorem 14 on). Take `H` from
`lemma13_holomorphic Cd' 2` for `φ̃`, apply §2.4–§2.5 (or `appendix_lemma`) to `φ̃` with `M`, and `f := F − u`.
Transfer `e^{φ̃(z) − φ̃(η)} ≤ e^{2C} e^{φ(z) − φ(η)}` and `ρ̃ ≃ ρ` (powers of the comparability constants, also inside
`(1+t)^{−M}`).

### 2.7 Peak functions (`appendix_peak`)

First `δ ≥ 0`; for `δ < 0` use `(1+t)^{−δ} ≥ (1+t)^0` (base `≥ 1`). `appendix_claim` with `M := δ + γ − 1` (any
`M ≥ δ + γ − 1`). `P := dslope f η` (`= f(z)/(z−η)`, `P(η) = f′(η) = 1`), entire (`Complex.differentiableOn_dslope`).
For `|z−η| ≥ ρ(η)`: `|P| ≤ |f|/|z−η| ≤ C e^{φ(z)−φ(η)} t^{−1}(ρ(η)/ρ(z))(1+t)^{−M} ≤ 2AC e^{φ(z)−φ(η)}(1+t)^{γ−1−M}`
(`ρ(η) ≤ Aρ(z)(1+t)^γ`, `massRadius_comparison` with `(z, ζ) := (η, z)`). For `|z−η| ≤ ρ(η)`: the weighted maximum
principle `norm_mul_exp_le_of_sphere` (`r = 1`) on `D̄(η, ρ(η))` with the bound on the circle (where `1 + t = 2`).

### 2.8 Reduction and Theorem 18 (`appendix_reduction`, `theorem18_appendix`)

`appendix_reduction`: proved in review rv9, Annex (60 lines, no hypothesis on `φ, μ`): `N := ⌈m/δ⌉₊ ⊔ 1`,
`c := ε/N`, `P := (P_c)^N`; `|P| ≤ C^N e^{ε(φ(z)−φ(η))}(1+t)^{−Nδ}`, `(1+t)^{−Nδ} ≤ (1+t)^{−m} ≤ 2/(1 + t^m)`. Note
`C ≥ 0` (evaluate at `z = η`). `theorem18_appendix`: `hpeak` from `appendix_peak` applied to `(cφ, ofReal c • μ)`
(`IsDoublingWeight.const_mul`) with `δ = 1`, and `massRadius_smul_comparison` to replace `ρ_{cμ}` by `ρ_μ` in
`(1 + t)^{−1}`.

---

## 3. Frozen statements

`MarcoMassanedaOrtega/Appendix/Basic.lean`: `appendixCutoff`, `appendixF`, `appendixWeight` and the tool lemmas
(`appendixF_eq_zero`, `contDiff_appendixF`, `appendixF_eq_of_mem_ball`, `appendixF_self`, `hasDerivAt_appendixF_self`,
`norm_appendixF_le`, `dbar_appendixF`, `laplacian_eq_of_isRegularWeight`, `contDiffOn_appendixWeight`,
`lap_appendixWeight`, `exists_R_appendixWeight`). `MarcoMassanedaOrtega/Appendix.lean`: `appendix_lemma`,
`appendix_claim`, `appendix_peak`, `appendix_reduction`, `theorem18_appendix`. Frozen at the tag `scaffold-reviewed-2`. Changing a frozen statement needs an
entry in `scripts/check_statements.py` (APPROVED) and in the NOTEBOOK implementation log.

## 4. Risks

- Check scaffolds with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false <file>` or `lake build`
  (plain `lake env lean` ignores the lakefile options).
- Smoothness of `F` across the boundary of `D(η, 2ρ(η))`, where `H` is not controlled: use that `F = 0` on the open set
  `{|z−η| > √2ρ(η)}` and is a product of smooth functions on `D(η, 2ρ(η))`; `ContDiff` from `contDiffOn` on an open
  cover (`contDiff_iff_contDiffAt`).
- Measurability/AEStronglyMeasurable of `g` (continuous) and of `U` (from Hörmander: `IsWeakDbarSol` gives local
  integrability on `Ω`).
- The du Bois-Reymond step (§2.2) might already exist in `Regularization.lean` for `smoothingPot` (search before
  writing).
- Constants: everything uniform in `η`; keep `R`, `N`, `C₁`, `C₂` explicit functions of `(Cd, K, A, M)`.

---

## 5. Implementation notes (im-app-tools)

Branch `impl/im-app-tools`. All eleven tool lemmas of `Appendix/Basic.lean` are proved (`appendixF_eq_zero`,
`contDiff_appendixF`, `appendixF_eq_of_mem_ball`, `appendixF_self`, `hasDerivAt_appendixF_self`, `norm_appendixF_le`,
`dbar_appendixF`, `laplacian_eq_of_isRegularWeight`, `contDiffOn_appendixWeight`, `lap_appendixWeight`,
`exists_R_appendixWeight`). Each depends only on `propext`, `Classical.choice` and `Quot.sound`. No frozen statement
changed, and the file builds without warnings. `Basic.lean` gains one import, `MarcoMassanedaOrtega.Appendix.Tools`,
and the import closure still avoids `Multiplier`, `Peak` and `TheoremC`.

**Auxiliary lemmas** (new file `MarcoMassanedaOrtega/Appendix/Tools.lean`, namespace `MMO`; it imports only
`Regularization` and `Local`). They are stated for `t ↦ Real.smoothTransition (2 - t)`, which is
`appendixCutoff` by `rfl`, so that `Tools.lean` does not need `Basic.lean`.
- Cut-off: `contDiff_smoothTransition_two_sub`, `smoothTransition_two_sub_eq_one` (`t ≤ 1`),
  `smoothTransition_two_sub_eq_zero` (`2 ≤ t`), `deriv_smoothTransition_two_sub_eq_zero` (`t < 1 ∨ 2 < t`: the
  function is locally constant there), `exists_bound_mul_deriv_smoothTransition_two_sub` (`∃ B ≥ 0, ∀ t,
  |t 𝒳'(t)| ≤ B`).
- `∂̄`: `dbar_sub_mul_comp_normSq_mul_cexp`:
  `∂̄[(w−η) G(|w−η|²) e^{H(w)}](z) = (z−η)² G′(|z−η|²) e^{H(z)}` for `G` differentiable at `|z−η|²` and `H`
  holomorphic at `z`. It is proved with `OC.dbar_mul`, `OC.dbar_eq_zero_of_differentiableAt`, `OC.dbar_comp_sub` and
  `OC.dbar_cplx_comp_normSq`.
- Weight: `contDiffAt_log_norm_sub_div` (`z ≠ η`, `c ≠ 0`), `contDiff_log_one_add_sq_norm_sub_div`, `lap_const`,
  `lap_log_norm_sub_div` (`lap log(|w−η|/c) = 0` off `η`), `lap_log_one_add_normSq_div`
  (`lap log(1 + |w|²/c²) = c²/(c² + |w|²)²`), `lap_log_one_add_sq_norm_sub_div`
  (`= 1/(c²(1 + (|z−η|/c)²)²)`).
- Choice of `R`: `four_mul_sq_le_of_le_rpow`. If `r ≤ Aρ(1 + Rs)^{1−δ}`, `R ≥ 1` and `16K(2+N)A² ≤ R^{2δ}`, then
  `4K(2+N)r² ≤ R²ρ²(1+s²)²`.

**Deviations from the plan.**
- §2.5 step 1, the constant `C₁`. The proof does not use `HasCompactSupport.exists_bound_of_continuous` on
  `deriv appendixCutoff`. It bounds the continuous function `t ↦ t 𝒳′(t)` on the compact interval `[1, 2]`
  (`IsCompact.exists_bound_of_continuousOn`) and uses `𝒳′ = 0` off `[1, 2]`. The result is `C₁ = B + 1` with
  `B = sup |t 𝒳′(t)| ≤ 2 sup |𝒳′|`.
- §2.5 step 1, the support of `∂̄F`. Both conjuncts of `dbar_appendixF` come from one computation. On `D(η, 2ρ)`,
  `∂̄F = (z−η)² ρ^{−2} 𝒳′(|z−η|²/ρ²) e^{H}`, so `∂̄F(z) ≠ 0` forces `𝒳′(t) ≠ 0`, that is `t ∈ [1, 2]`. Off `D(η, 2ρ)`,
  `F ≡ 0` on the open set `{|w−η|² > 2ρ²}`, so `∂̄F = 0` there (`OC.dbar_congr`).
- §2.5 step 1, smoothness. `contDiff_appendixF` uses the open cover planned in §4: `contDiff_iff_contDiffAt`, with
  `D(η, 2ρ)` and `{|w−η|² > 2ρ²}`.
- §2.2. The proof uses the global du Bois-Reymond lemma `ae_eq_zero_of_integral_contDiff_smul_eq_zero` (`μ = volume`)
  instead of the `IsOpen` version, together with `integral_densityMeasure` (`Regularization.lean`),
  `OC.integral_mul_laplacian_of_contDiffOn isOpen_univ` and `Continuous.ae_eq_iff_eq`.
- §2.3, `lap Ψ`. The term `log s` is replaced near `z` by `½ log|w−η|² − log(Rρη)` (`OC.lap_congr`, `Real.log_div`),
  and then `OC.lap_log_normSq` applies. For `log(1+s²)` the proof applies `OC.lap_comp_normSq` to
  `F(t) = log(1 + t/c²)` directly, with `F′ = (c²+t)^{−1}` near `t₀` and `F″(t₀) = −(c²+t₀)^{−2}` (the pattern of
  `OC.lap_neg_log_one_sub_normSq`). The result is `c²/(c²+t)²`, as planned. `lap_add` and `lap_const_mul` then
  assemble `lap Ψ` after the body is rewritten as `(2φ + 4 log s) + (−(2+N)) log(1+s²)`; there is no `OC.lap_sub`.
- §2.3, the choice of `R`. The proof takes `R = max(1, (16K(2+N)A²)^{1/(2δ)})`, where `A, δ` come from
  `massRadius_comparison Cd` (first conjunct, at `(η, z)`, so that `qdist μ η z = Rs`). It needs no split into
  `s ≤ 1` and `s ≥ 1`. With `m = max(1, s)` one has `1 + Rs ≤ 2mR`, `(2m)^{1−δ} ≤ 2m` and `m ≤ 1 + s²`, so
  `ρ(z) ≤ 2Aρ(η) R^{1−δ}(1+s²)`. Then `R^{2δ}(R^{1−δ})² = R²` closes the bound.

**Hypotheses of the frozen statements.** The linter reports no unused hypothesis, and every hypothesis is used by
its proof. Two kinds of hypothesis are used but not needed mathematically:
- `hρ`, `hR` of `contDiffOn_appendixWeight` and `lap_appendixWeight`. They give `Rρη ≠ 0`. With `Rρη = 0`, Lean's
  junk values (`x/0 = 0`, `log 0 = 0`) make `Ψ = 2φ`, and both statements still hold.
- `hN` of `exists_R_appendixWeight`. It makes `16K(2+N)A² ≥ 0`.

**Paper.** No new mistakes or gaps. The formula `∂̄F = (z−η)² ρ^{−2} 𝒳′(|z−η|²/ρ²) e^{H}` confirms the paper's
`|∂̄F| ≲ e^{h_η}` on `{ρ(η) ≤ |z−η| ≤ √2 ρ(η)}`.

---

## 6. Implementation notes (im-app-main)

Branch `impl/im-app-main` (merged with `impl/im-app-tools` to build against the proved tools). The five theorems of
`Appendix.lean` are proved: `appendix_lemma`, `appendix_claim`, `appendix_peak`, `appendix_reduction`,
`theorem18_appendix`. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. No frozen statement changed
(`check_statements.py scaffold-reviewed-2`), both files build without warnings, and the import closure of
`Appendix` (17 project modules) avoids `Multiplier`, `Peak` and `TheoremC`. `Appendix.lean` now imports
`MarcoMassanedaOrtega.Appendix.Main` (which imports `Appendix.Basic` and `OrtegaCerdaMultipliers.Dbar.Hormander`).

**Auxiliary lemmas** (new file `MarcoMassanedaOrtega/Appendix/Main.lean`, namespace `MMO`).
- Real inequalities: `appendix_one_add_ge` (§2.4 step 2, the two-case split: `1 + t(ζ) ≥ (1+t(z))/(2A)^{1/δ}`),
  `appendix_rpow_neg_le` (`x^{−M} ≤ C^{|M|} y^{−M}` for comparable bases, any real `M`),
  `appendix_one_add_rpow_neg_le` (`(1+t)^{−N} ≤ (1+t)^{−M}`, `M ≤ N`), `appendix_exp_neg_sq`.
- The weight `Ψ` (§2.3): `appendixWeight_lower_decay` (`e^{−2φ}(1+t)^{2N} ≤ (2R²)^N e^{−Ψ}` off `η`),
  `appendixWeight_lower_sing` (`e^{−2φ}(Rρη)⁴/|z−η|⁴ ≤ e^{−Ψ}`), `appendixWeight_upper` (`e^{−Ψ} ≤ e^{−2φ}R⁴3^{2+N}`
  on the annulus).
- `F`: `norm_sub_lt_of_appendixF_ne_zero`, `appendix_sqrt_two_lt_two`, `norm_appendixF_mul_exp_le`
  (`|F|e^{−φ} ≤ √2 e^A ρη e^{−φ(η)}`), `lintegral_appendixF_le` (weighted `L²` of `F`), `appendixF_pointwise`
  (`|F|e^{−φ}ρ ≤ 3√2 e^A 3^N ρη² e^{−φ(η)}(1+t)^{−N}`).
- Regular weights: `IsRegularWeight.appendix_isDoublingMeasure`, `.appendix_density_pos`, `.appendix_inv_density_le`.
- §2.5 step 2: `appendix_hormander_integrand`, `appendix_hormander_step` (`OC.hormander` on `{η}ᶜ`, `Λ = w/4`).
- §2.5 step 3: `appendix_entire_step` (the entire `f` with `f(η) = 0`, `f′(η) = 1`, `F − f = U` a.e. on `{η}ᶜ`).
- §2.5 step 4 and §2.4 step 1: `appendix_L2_u`, `appendix_continuous_decay`, `appendix_L2_f`.
- §2.4 steps 2–3: `appendix_setLIntegral_sigmaMeasure` (`σ = ρ^{−2}dm` on a set, any integrand; a public copy of the
  private recipe of `TheoremC.lean`, which may not be imported), `appendix_pointwise` (Lemma 19(a) + decay).
- `appendix_core`: Lemma 47 for both `f` and `F − f`, with one constant `C(Cd, K, A, M)`.

**Deviations from the plan.**
- *Structure.* `appendix_core` returns the entire `f` with `HasDerivAt f 1 η` and the bounds for `|f|` and `|F − f|`.
  `appendix_lemma` takes `u := F − f` (`fderiv ℝ u η = 0` from `HasDerivAt (F − f) 0 η` and `restrictScalars`);
  `appendix_claim` uses `f` from `appendix_core` directly instead of going back from `u` through `appendix_lemma`
  (no need to recover `f′(η)` from `fderiv ℝ u η`, nor to bound `F` twice).
- *§2.5 step 2.* On `supp ∂̄F` the upper bound `ρ(z) ≤ ρ(η) + |z−η| ≤ 3ρ(η)` is the 1-Lipschitz property
  (`massRadius_le_add_dist`, no doubling); only this direction is needed (`1/Λ = 4/w ≤ 4Kρ²`). The integrand is bounded by
  an indicator of `D(η, 2ρ(η))` (area `4πρ(η)²`), so the right side of Hörmander is `≤ 144πKC₁²e^{2A}R⁴3^{2+N}
  ρ(η)⁴e^{−2φ(η)}`.
- *§2.5 step 3.* `f := if z = η then 0 else G₀ z`, shown equal to `F + (z−η)D̃` on all of `D(η, ρ(η))`. The bound of
  `φ` on `D̄(η, ρ(η))` needed for `∫|D|²/|z−η|² < ∞` comes from compactness and continuity of `φ`
  (`IsCompact.exists_bound_of_continuousOn`), not from `H`.
- *Decay weight.* The weighted `L²` bounds are written with `(1 + |z−η|/ρ(η))^{2N}` instead of `(1+s²)^N`
  (`(1+t)² ≤ 2R²(1+s²)`, `R ≥ 1`), which is the form the `L^∞` step and the statement need.
- *§2.4 step 3.* On `D(z, ρ(z))`, `ρ(ζ) ≥ ρ(z)/(A2^γ)` (second conjunct of `massRadius_comparison` at `(z, ζ)`), so
  `dσ ≤ (A2^γ)²ρ(z)^{−2}dm` there. The `L^∞` constant is `√(C₁₉(A2^γ)²((2A)^{1/δ})^{2N}) · √B_f`.
- *§2.6.* The transfer gives the constant `C e^{2C_c} C_c³ C_c^{|M|}` (`C_c` the comparability constant of
  `theorem14_regular`); the factor `(1+t̃)^{−M}` is transferred by `appendix_rpow_neg_le`, for both signs of `M`.
- *§2.7.* No separate `δ ≥ 0` lemma: the proof works with `δ' = max δ 0` throughout (`M := δ' + γ − 1`) and uses
  `(1+t)^{−δ'} ≤ (1+t)^{−δ}` at the end. The far bound is `2A C₀ e^{φ(z)−φ(η)}(1+t)^{−δ'}` (`1/t ≤ 2/(1+t)`); the near
  bound is `norm_mul_exp_le_of_sphere` with `r = 1` and the circle bound at `t = 1` (factor `2^{−δ'}`); the constant is
  `max(1, C_mp) · 2AC₀`.
- *§2.8.* The Annex proof of `appendix_reduction` is used with two lint fixes (the unused `with` names dropped,
  `massRadius_nonneg` instead of unfolding `massRadius`). `theorem18_appendix` follows §2.8 (`appendix_peak` for
  `(cφ, ofReal c • μ)` with `δ = 1`, then `massRadius_smul_comparison`).

**Hypotheses of the frozen statements.** The linter reports no unused hypothesis, and every hypothesis is used. One
is not needed mathematically: `H η = 0` in `appendix_lemma` (used to get `F′(η) = 1`; without it the same construction
gives `f′(η) = F′(η) = e^{H(η)}`, and the conclusion, which only asks `u(η) = 0`, `Du(η) = 0`, still holds). It is
needed for `appendix_claim` (`f′(η) = 1`), so it is natural to keep.

**Paper.** No new mistakes or gaps beyond N-167–N-170 (and N-150). The formal proof confirms the corrected plan: the
polynomial factor in Hörmander's weight (N-168), the removability at `η` (N-169) and the `L^∞` step by Lemma 19(a)
applied to the entire `f_η` (N-170).
