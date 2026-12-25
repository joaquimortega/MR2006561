# Formalization notebook

**Source:** N. Marco, X. Massaneda and J. Ortega-Cerdà, *Interpolating and sampling sequences for entire functions*,
Geom. Funct. Anal. 13 (2003), 862–914. Page numbers are the journal's.

This notebook records what we noticed in the source while formalizing it: mistakes, gaps, clarifications,
simplifications and deliberate divergences.

**Status (2026-11-05).** The formalization is complete: the Lean library `MarcoMassanedaOrtega` has no `sorry`, and
every numbered statement of §§1–8 of the paper is proved, in the corrected form recorded here. Lemma 19(b) is proved
in the gradient-free form of N-155, and Lemma 21 as `remark6`. The Appendix is also formalized (M22: Lemma 47, the
claim, the peak functions and `theorem18_appendix`, a proof of Theorem 18 that does not use Theorem 17), and so are
the claims of the introduction about its examples (M23: `|z|^β`, `|z|k(arg z)`, bounded `Δφ`, `𝓕_G`, `α = −2`).
What remains unformalized is listed in N-160 (cited results and remarks that are not claims). The 13 main theorems
(Theorems A, B, C, 14, 17, 18, 31, 35, 36, Remark 6 and the weighted spaces of §2.3) are checked by `lake comparator`
against the self-contained statement file `MMOChallenge.lean`: same statements, axioms only `propext`,
`Classical.choice`, `Quot.sound`, accepted by the Lean kernel (`comparator/README.md`, run of 2026-11-05). The findings of the
implementation phase are summarised at the end, in "Log of issues found during the Lean implementation".

**Verification.** Every claim about what the paper prints is checked against renders of the publisher's PDF
(`literature/s00039-003-0434-7.pdf`, PDF page N = journal page 861 + N). OCR text is not trusted for formulas.
Quotations are taken from the authors' TeX file `literature/ph46.tex`. A page-by-page comparison
(`fixed/SOURCE_DIFFERENCES.md`) found that the print is this TeX file after copy-editing: no formula, hypothesis or
argument differs, except for the items of the section "Differences between the TeX preprint and the printed version".
So every entry below is present in both versions. Every corrected statement that has a *Lean* name is now proved, so
the formal proofs confirm the corrections of those entries. The proofs check the corrected statements, not the
wording of the suggested *TeX* changes, which were checked by hand.

**Entry types:**
- **E**: erratum (false as printed);
- **G**: gap or implicit step;
- **T**: typo;
- **S**: simplification;
- **D**: formalization divergence.

**How to read an entry.**
- *Printed*: what the paper says, quoted from the TeX (= print), with the TeX line numbers.
- *Correct*: the correction or the missing argument. *Why*: the justification (a counterexample for E).
- *Status*: who checked it.
  - `B-xx`: item of `fixed/SOURCE_DIFFERENCES.md` §3 (comparison of the TeX with renders of every printed page).
  - `Mxx`: the blueprint module `blueprint/Mxx_*.md`, whose author checked the render.
  - `rvN`: the independent referee report `reviews/rvN_*.md`, which re-checked the item against the PDF.
  - "Added while compiling": found while compiling this notebook, checked against the TeX and the PDF render, but not
    by a referee.
  - "Confirmed by the Lean proof (Mxx, `name`)": found or confirmed during the implementation phase. The route is the
    one of the formal proof, recorded in the implementation notes of `blueprint/Mxx_*.md`.
- *Lean*: the statement that formalizes the corrected form. All of them are proved (no `sorry`). The names were frozen
  at the scaffold stage, and only the approved changes of I-01–I-04 were made afterwards.
- *TeX*: the minimal change to `literature/ph46.tex` for the corrected version, with its line numbers. For structural
  errors the entry gives the change of the statement and points to the blueprint section with the corrected proof.

**Numbering.** N-01, N-02 and N-03 keep the numbers of the first version of this notebook, because the blueprint cites
them. All other entries are numbered from N-04 in the order of the paper. N-01 sits at its place in §2.1; N-02 and N-03
open the section "Formalization divergences". Refuted claims are R-xx. N-161–N-166 were added after the implementation
phase, N-167–N-173 while formalizing the Appendix and the examples of the introduction (M22, M23). Like N-01, each
sits in its section of the paper, next to the entry it complements.

---

## Main errata at a glance

| Entry | Place | What |
|---|---|---|
| N-16 (E) | Lemma 4(b), p. 869 | The upper bound `d_φ ≲ (\|z−ζ\|/ρ(z))^{2−δ}` is false (`φ = \|z\|^β`, `β ≥ 4`); the right exponent is `1/δ`. Harmless downstream. |
| N-23 (E) | Lemma 9, p. 873 | `ε(s) = cr/s^{γ²}` makes (a) false already for Lebesgue measure; the proof gives `c r s^{1−γ²}`. |
| N-60 (E) | Lemma 19(b), p. 883 | A factor `1/ρ(z)` is missing in the statement; three steps of the proof fail. |
| N-143 (E) | Lemmas 45–46, pp. 909–910 | "`#Σ ∩ D^{1/ε}(z) ≤ C` independent of `ε`" is false; the proof of the strict inequality in Theorem B needs restructuring. |
| N-108 (E) | Theorem 36(b), p. 900 | Wrong translation operator (`T^φ` for the weight `(1+ε_n)φ`) and missing normalisation. |
| N-05 (E) | Introduction, p. 863 | The weighted space with `ρ^α` is `F^p_ψ` with `e^{−pψ} ≃ e^{−pφ}ρ^{α+2}`, not `ρ^α`. |
| N-22, N-24 (E) | Proofs of Theorem 8(c), Lemma 12 | A reversed inequality; a doubling comparison of sectors that fails. The statements are true. |
| N-33 (E) | Lemma 15, p. 876 | The quoted [Or, Lemma 5] (nodes inside the rectangle) is false in general. |
| N-98 (E) | Lemma 33, p. 896 | `M(Λ ∪ {z}) ≤ CM(Λ)` fails for `Λ = ∅` (degenerate). |
| N-168 (E) | Appendix, p. 911 | The bound of the peak functions `P_η = f_η/(z−η)` misuses Lemma 2 (as Lemma 4(b) does); false for `φ = \|z\|^{12}`. Repaired by applying the (true) printed claim to the modified weight `φ − (N/2)log(1+\|z−η\|²/(Rρ(η))²)`. |

The most consequential gaps: N-63 (Theorem C is used with `L^p(σ)` norms but stated with `L^p(dm)`), N-88 (the scale
of the translations of `(1+ε_n)φ` in Lemma 29), N-90 (the function `F` of Theorem 31 need not exist), N-134 (`m_k ∈ ℕ`
in Theorem 41), N-114 and N-119 (the reductions of §§5–6 and the scaling of densities).

---

## 1. Introduction (pp. 862–868)

### N-04 (G, minor) — p. 862: existence and uniqueness of `ρ`
- **Printed** (l. 109–111): "`ρ_φ(z)` … denotes the positive radius such that `$\mu(D(z,\rho(z))=1$`. Such a radius
  exists because doubling measures have no mass on circles."
- **Correct:** existence and uniqueness use three facts:
  - `r ↦ μ(D(z,r))` is continuous (no mass on circles);
  - it is strictly increasing, because a nonzero doubling measure charges every disc (if `μ(D(z,r)) = 0` then
    `μ(D(z,2^k r)) = 0` for every `k`);
  - it tends to `0` and to `∞` (no atoms; reverse doubling).
- **Status:** M00 §1.2, M02. Not a referee item.
- **Lean:** `IsDoublingMeasure.measure_ball_massRadius`, `strictMonoOn_measure_ball`.
- **TeX:** l. 110–111: "Such a radius exists because doubling measures have no mass on circles." → "Such a radius
  exists and is unique, because $r\mapsto\mu(D(z,r))$ is continuous (doubling measures have no mass on circles),
  strictly increasing, and tends to $0$ and $\infty$." (The missing parenthesis of l. 110 is repaired in print.)

### N-05 (E) — p. 863: the weighted spaces of the introduction have the wrong normalisation
- **Printed** (l. 117–131): the space `$\{f\in H(\C) : \int_{\C}|f|^p e^{-p\phi} \rho^{\alpha}<\infty\}$` coincides
  with `$\mathcal F^p_\psi$`, where `$\psi$` satisfies
  `$C^{-1} e^{-p\phi}\rho^\alpha \le e^{-p\psi} \le C e^{-p\phi}\rho^\alpha$` and
  `$C^{-1}\rho_\psi\le \rho_\phi\le C\rho_\psi$`.
- **Correct:** the norm of `F^p_ψ` is `∫|f|^p e^{−pψ}ρ_ψ^{−2} dm`. So the identification needs
  `e^{−pψ}ρ_ψ^{−2} ≃ e^{−pφ}ρ^α`, i.e. `e^{−pψ} ≃ e^{−pφ}ρ^{α+2}`. With the printed display, `F^p_ψ` is the space with
  weight `ρ^{α−2}`.
- **Why:** the two spaces differ unless `ρ` is bounded above and below.
  - Example (added while compiling): `φ = |z|⁴`, so `ρ(z) ≃ |z|^{−1}` for `|z| ≥ 1`, and `g` the multiplier of
    Theorem 17, with `|g|e^{−φ} ≃ dist(z, Z)/ρ(z)`. Then `g` lies in the space with `ρ³` (`∫|z|^{−3}dm < ∞` at infinity)
    but not in the space with `ρ¹`.
  - The next paragraph of the paper confirms the corrected reading: `α = −2` should give `F^p_φ` itself.
  - §2.3 is consistent: its space has the weight `ρ^{αp−2}` and `e^{−ψ} ≃ e^{−φ}ρ^α`. The introduction's `α` is
    §2.3's `αp − 2`.
- **Status:** confirmed — M20; rv4 ("the displayed inequality is achievable, but 'therefore the weighted space
  coincides with `F^p_ψ`' is false").
- **Lean:** `weightedSpace` (comparator) states `e^{−pψ}ρ_ν^{−2} ≃ e^{−pφ}ρ_μ^α`.
- **TeX:** l. 126–127: `C^{-1} e^{-p\phi}\rho^\alpha \le e^{-p\psi} \le C e^{-p\phi}\rho^\alpha` →
  `C^{-1} e^{-p\phi}\rho^{\alpha+2} \le e^{-p\psi} \le C e^{-p\phi}\rho^{\alpha+2}`.

### N-06 (G) — p. 863: the case `α = −2`
- **Printed** (l. 136–141): "The second case arises when `$\alpha=-2$`; the standard `$\Fpa$` spaces, they coincide
  with `$\{f\in H(\C) : \int_{\C} |f|^p e^{-p\phi}\Delta\phi <\infty\}$`."
- **Correct:**
  - With the normalisation of N-05, `α = −2` gives `F^p_φ` by definition.
  - The identification with `∫|f|^p e^{−pφ} dΔφ < ∞` needs `Δφ ≃ ρ^{−2}dm`. This holds for regularised weights
    (Theorem 14), but there for `Δψ`, not `Δφ`.
  - For a general, possibly singular, doubling `Δφ`, the bound `∫|f|^p e^{−pφ}dΔφ ≲ ‖f‖^p` follows from Lemma 19(a)
    and Fubini.
  - The converse is not proved in the paper; it would need a Remez- or Cartan-type estimate for doubling measures.
- **Status:** confirmed as unproved — M20; rv4. The two provable directions are formalized (M23; rv10). Whether the
  converse holds for every doubling `Δφ` is left open here.
- **Lean:** `alpha_neg_two_le` (`∫|f|^pe^{−pφ}dΔφ ≲ ‖f‖^p`, every doubling weight), `alpha_neg_two_ge` (the converse
  when `ρ^{−2}dm ≤ KΔφ`), `alpha_neg_two_regular` (regular weights).
- **TeX:** l. 136–141 → "The second case arises when $\alpha=-2$, which gives the spaces $\Fpa$ themselves; when
  $\Delta\phi\simeq\rho^{-2}dm$ (for instance for the regularised weights of Theorem~\ref{regularitzacio}) they
  coincide with …".

### N-07 (T) — p. 863: the Smirnov norm
- **Printed** (l. 148): `\|f\|_{E^2(G)} = \int_{\partial G} |f(z)|^2|dz|`. **Correct:** `\|f\|_{E^2(G)}^2 = …`.
- **Status:** B20 (source check on the render of p. 863).
- **TeX:** l. 148: `\|f\|_{E^2(G)}` → `\|f\|_{E^2(G)}^2`.

### N-171 (G) — p. 863: `ρ(z) ≃ √|z|` for the weights `|z|k(arg z)`
- **Printed** (l. 161–162): "since `$\phi(z)=|z|k(\arg(z))$` has doubling Laplacian and `$\rho(z)\simeq\sqrt{|z|}$`".
- **Correct:** `Δφ = (k + k″)(arg z)|z|^{−1}dm` with `k + k″ ≃ 1`, so `ρ(z) ≃ (1 + |z|)^{1/2}`; `ρ(z) ≃ √|z|` holds only
  for `|z| ≥ 1` (or `|z| ≥ c`): `ρ(0) > 0`. For the same reason the weight `|z|^{−1/2}` of `𝓕_G` is `≃ ρ^{−1}` only for
  `|z| ≥ 1`, so `𝓕_G` is not literally the space with weight `ρ^{−1}`. The norms are still equivalent on entire
  functions: near `0`, `∫_{D(0,1)}|f|²e^{−2φ}|z|^{−1/2} ≲ sup_{D(0,1)}|f|² ≲ ∫_{D(0,2)}|f|²` (sub-mean value property).
  The claim "`𝓕_G` is of the sort we consider" is true.
- **Status:** M23; rv10; confirmed by the Lean proof (M23).
- **Lean:** `example_homogeneous` (`ρ(z) ≃ (1+|z|)^{1/2}`), `example_homogeneous_sqrt` (`|z| ≥ 1`), `example_FG`.
- **TeX:** l. 162: `$\rho(z)\simeq\sqrt{|z|}$` → `$\rho(z)\simeq\sqrt{|z|}$ for $|z|\ge 1$`.
- **TeX (final audit):** after "for $|z|\ge 1$" add ", so that $|z|^{-1/2}\simeq\rho^{-1}$ there (on $D(0,1)$, replacing $|z|^{-1/2}$ by $\rho^{-1}$ gives an equivalent norm on entire functions, by the sub-mean value property of $|f|^2$)".

### N-173 (T) — p. 863: "By the isometry"
- **Printed** (l. 157): "By the isometry, the description of frames or Riesz families …" (print: "By isometry").
- **Correct:** "By the isomorphism": the map of the previous sentence identifies the spaces with equivalent norms, not
  equal ones. Frames and Riesz families are preserved by isomorphisms, so the argument is unaffected.
- **Status:** rv10 (F10).
- **TeX:** l. 157: `By the isometry` → `By this isomorphism`.

### N-08 (G, minor) — p. 864: the interpolation constant
- **Printed** (l. 200–204): "An application of the closed graph theorem shows that when `Λ ∈ Int F^p_φ` there is
  `M > 0` such that … `$||f||_{\Fpa} \leq M||v||_{ \ellpa(\Lambda)}$`."
- **Correct:** the argument needs `F^p_φ` to be complete. This is true, and not shown: by Lemma 19(a), convergence in
  `F^p_φ` gives locally uniform convergence. The cleanest form is the open mapping theorem for the restriction map on
  `{f ∈ F^p_φ : f|Λ ∈ ℓ^p_φ(Λ)}`.
- **Status:** S-31 (M13); rv7 ("confirmed (G, minor)").
- **Lean:** `IsInterpolating.exists_isInterpolatingWith`, proved by Baire's theorem in `ℓ^p(Λ)` instead.
- **TeX:** l. 200: after "closed graph theorem" add "($\Fpa$ is a Banach space by Lemma~\ref{estimacio-puntual}(a))".

### N-09 (T) — p. 865: the frame inequality
- **Printed** (l. 242): `\| f\|_{\Fdosa}\simeq \sum_{\lambda \in\Lambda} |\langle k_{\phi}(\lambda,\cdot),f \rangle|^2`.
  **Correct:** `\|f\|_{\Fdosa}^2`.
- **Status:** B21 (source check, crop of p. 865).
- **TeX:** l. 242: `\| f\|_{\Fdosa}` → `\| f\|_{\Fdosa}^2`.

### N-10 (G, clarification) — the Laplacian and the critical density `1/2π`
- **Printed:** the paper never says which Laplacian `Δ` is.
- **Correct:** every internal factor requires the standard Laplacian `Δ = ∂²_x + ∂²_y`, with `Δ log|z| = 2πδ₀`:
  - `μ(R_p) = 2πmN` and `log|g| = φ − (1/2π)∫log|z−ζ|(Δφ − 2πΣδ_λ)` (p. 880);
  - `μ̃ = (1/2π)Δ((1−ε)φ − log|g|)` and `Δv = 2πΣδ_σ` (pp. 907–908);
  - `Δψ ≥ Δφ − (4π/μ(D^s(η)))Δφ` (p. 912).
- **Why it matters:** with this Laplacian the critical density `1/2π` is right. For `φ = |z|²`, `Δφ = 4`, so
  `D^±_{Δφ} > 1/2π` means more than `2/π` points per unit area: Seip's threshold for the weight `e^{−2|z|²}`.
- **Status:** M00 §1.3; rv3 §2.
- **TeX:** at the start of §2 (l. 403) or after Definition 4 (l. 287), add "Here $\Delta$ denotes the usual Laplacian,
  so that $\Delta\log|z|=2\pi\delta_0$."

---

## 2.1 Doubling measures (pp. 868–875)

### N-11 (S) — Lemma 1 and (4), p. 868
- **Printed** (l. 441–456): Lemma 1 for discs "of respective radius `$r(D)>r(D')$` with `$D\cap D'\neq\emptyset$`";
  (4): "for all `z ∈ ℂ` and `r > 1`, `$r^\gamma\lesssim \mu(D^r(z))\lesssim r^{1/\gamma}$`".
- **Remarks:**
  - `r(D) ≥ r(D′)` suffices.
  - Necessarily `γ ≤ 1`: take `D′ = D(0,1)` and `r(D) → ∞`. Display (4) uses this implicitly (`r^γ ≤ r^{1/γ}`).
  - The constants depend only on `C_μ`, and the lemma holds at all scales.
  - For `0 < r ≤ 1` the same argument gives `r^{1/γ} ≲ μ(D^r(z)) ≲ r^γ`, which the formalization uses.
  - "In particular, the support of `μ` has positive Hausdorff dimension" is not used later.
- **Status:** M02; rv1.
- **Lean:** `lemma1`, `measure_rhoBall_bounds`.
- **TeX (optional):** l. 443: "There exists $\gamma>0$" → "There exists $\gamma\in(0,1]$, depending only on $C_\mu$,".

### N-12 (G) — (6), p. 869: the proof of the Lipschitz bound
- **Printed** (l. 481–486): "there is no loss of generality in assuming that `z,ζ ∈ ℝ`, `ζ < z` and `ρ(ζ) < ρ(z)`.
  Then `ζ − ρ(ζ) < z − ρ(z)`, since otherwise `D(ζ) ⊂ D(z)`, contradicting the fact that `μ(D(z)) = μ(D(ζ)) = 1`."
- **Gap:**
  - The reduction needs a rigid motion of the plane *and of `μ`*.
  - The contradiction needs strict monotonicity of `r ↦ μ(D(z,r))` (N-04).
- **Simpler proof** (no reduction, no doubling): `D(z,ρ(z)) ⊂ D(ζ, ρ(z) + |z−ζ|)`, so
  `μ(D(ζ, ρ(z)+|z−ζ|)) ≥ 1` and `ρ(ζ) ≤ ρ(z) + |z−ζ|`. Exchange `z` and `ζ`.
- **Status:** M02; rv1.
- **Lean:** `lipschitzWith_massRadius`, `massRadius_le_add_dist`.
- **TeX:** l. 481–486 → "Indeed, $D(z,\rho(z))\subset D(\zeta,\rho(z)+|z-\zeta|)$, hence
  $\mu(D(\zeta,\rho(z)+|z-\zeta|))\geq 1$ and $\rho(\zeta)\leq\rho(z)+|z-\zeta|$; now exchange $z$ and $\zeta$."

### N-13 (S) — Lemma 2, p. 869 (cited from [C, p. 205])
- **Printed** (l. 487–495): "If `ζ ∉ D(z)` then `ρ(z)/ρ(ζ) ≲ (|z−ζ|/ρ(ζ))^{1−δ}`", only cited.
- **Remark:**
  - A short proof from Lemma 1 gives `ρ(z) ≤ A|z−ζ|^{1−δ}ρ(ζ)^δ` whenever `|z−ζ| ≥ ρ(ζ)`.
  - In general it gives `ρ(z)/ρ(ζ) ≤ A(1 + |z−ζ|/ρ(ζ))^{1−δ}` for all `z, ζ`, with `A, δ` depending only on `C_μ`.
  - The printed orientation (hypothesis `ζ ∉ D(z)`, denominators `ρ(ζ)`) is correct. This settles the doubt raised
    in `fixed/SOURCE_DIFFERENCES.md` §3c (R-11).
- **Two-line proof** (found by the formal proof; the blueprint's version needed an auxiliary radius and a case
  split). Let `d = |z−ζ| ≥ ρ(ζ)`. Both small discs `D(ζ,ρ(ζ))` and `D(z,ρ(z))` have mass `1` and lie in `D(z,2d)`.
  - Reverse doubling for `D(ζ,ρ(ζ)) ⊂ D(z,2d)` gives `(d/ρ(ζ))^{δ₀} ≲ μ(D(z,2d))`.
  - Doubling for `D(z,ρ(z)) ⊂ D(z,2d)` gives `μ(D(z,2d)) ≲ (d/ρ(z))^s`.
  - Hence `ρ(z)/ρ(ζ) ≲ (d/ρ(ζ))^{1−δ₀/s}`. Here `s` and `δ₀` are the doubling and reverse doubling exponents, and
    both inequalities are the two halves of Lemma 1.
- **Status:** M02 (proof in §4.4.2); rv1 (re-derived); confirmed by the Lean proof (M02 §6.1, `massRadius_le_core`,
  `lemma2`, `massRadius_comparison`), with the two-line proof above.
- **Lean:** `lemma2`, `massRadius_comparison`.

### N-14 (T) — Corollary 3, p. 869: wrong equation cited
- **Printed** (l. 497): "As a consequence of Lemma~\ref{discs} and \eqref{cota-rho}", i.e. "(5)".
- **Correct:** (4).
- **Why:** Corollary 3 is local and scale-invariant, while (5) holds only for `|z| > 1`, with constants depending on
  `ρ(0)`. Lemma 1 applied to `D(ζ, 2rρ(z)) ⊃ D(z)` and `D(ζ)`, with `μ(D^{3r}(z)) ≲ r^{1/γ}` from (4), gives both
  bounds.
- **Status:** B22; M02; rv1.
- **TeX:** l. 497: `\eqref{cota-rho}` → `\eqref{cota-inferior}`.

### N-15 (S) — Corollary 3, p. 869: `γ` does not depend on `r`
- **Printed** (l. 499–505): "For every `r > 1` there exists `γ > 0` such that if `ζ ∈ D^r(z)` then
  `1/r^γ ≲ ρ(z)/ρ(ζ) ≲ r^γ`."
- **Remark:**
  - With `γ` allowed to depend on `r`, this only says `ρ(z) ≃_r ρ(ζ)`.
  - One `γ = γ(C_μ)` works for all `r > 1`, with constants depending only on `C_μ` (Lemma 2 in the general form of
    N-13).
  - Later uses (Lemma 9, Theorem 14) need this uniform form.
- **Status:** M02; rv1.
- **Lean:** `corollary3`, `massRadius_comparison`.
- **TeX:** l. 500: "For every $r>1$ there exists $\gamma>0$ such that" → "There exists $\gamma>0$ such that for every
  $r>1$,".

### N-16 (E) — Lemma 4(b), pp. 869–870: the upper bound is false
- **Printed** (l. 517–521): `C_r^{-1}(\frac{|z-\zeta|}{\rho(z)})^\delta \leq d_\phi(z,\zeta)\leq C_r(\frac{|z-\zeta|}{\rho(z)})^{2-\delta}`
  if `|z−ζ| > rρ(z)`. Proof (l. 538–545): "take `γ(t) = z + t(ζ − z)` and use Lemma 2; then
  `d_\phi(z,\zeta)\leq |\zeta-z|\int_0^1 \frac{dt}{\rho(\gamma(t))}\lesssim\int_0^1\frac{ (t|\zeta-z|)^{1-\delta}}{(\rho(z))^{2-\delta}} dt\lesssim(\frac{|z-\zeta|}{\rho(z)})^{2-\delta}`".
- **Correct:** `d_φ(z,ζ) ≤ C_r(|z−ζ|/ρ(z))^{1/δ}` for `|z−ζ| > rρ(z)`.
  - `δ ∈ (0,1)` is the `δ` of Lemma 2, decreased if necessary so that it also serves the lower bound; it depends only
    on `C_μ`.
  - No exponent below a threshold that depends on `C_μ` is possible.
- **Why (counterexample):** take `φ = |z|^β`.
  - Then `Δφ = β²|z|^{β−2}dm` is doubling, `ρ(w) ≃ |w|^{1−β/2}` for `|w| ≥ 1`, and `ρ(0) ≃ 1`.
  - Every path from `0` to `ζ` crosses the annuli `{s ≤ |w| ≤ s + ds}`, so
    `d_φ(0,ζ) ≳ ∫_1^{|ζ|} s^{β/2−1}ds ≃ |ζ|^{β/2}`.
  - The printed bound gives `d_φ(0,ζ) ≲ |ζ|^{2−δ}`. This fails for every `β ≥ 4`: `β = 6` gives `|ζ|³`, and
    `β = 12` (`μ = |w|^{10}dm`) gives `|ζ|⁶`.
- **Diagnosis of the proof:**
  - It applies Lemma 2 to the pair `z, γ(t)` with `ρ(z)` where `ρ(γ(t))` belongs.
  - The middle term also drops the factor `|ζ − z|`. With the factor restored the display is consistent with the
    misuse, so the dropped factor is a typo and the misuse of Lemma 2 is the error.
  - Done correctly, Lemma 2 for `z` and `γ(t) ∉ D(z)` gives `ρ(γ(t))^{−1} ≲ |z−γ(t)|^{(1−δ)/δ}ρ(z)^{−1/δ}`, and
    integrating gives the exponent `1/δ`.
- **Consequences:** none for the paper's results.
  - Every later use of Lemma 4(b) needs either the lower bound or only *some* polynomial upper bound, "for `m` large
    enough". The uses are the proofs of Lemma 5(b) and Lemma 6, the estimate `I₁` of Theorem 14, the end of
    Theorem 18, Lemma 38, Lemma 45(c) and Lemma 46.
  - See also N-03 and N-57.
- **Status:** confirmed — B1; M21; rv1 (strengthened from `β > 4` to `β ≥ 4`; diagnosis of the proof).
- **Lean:** `lemma4b` (M21) states the corrected exponent.
- **TeX:**
  - l. 520: `\right)^{2-\delta}` → `\right)^{1/\delta}`.
  - l. 538–545: replace "and use Lemma~\ref{christ}; then [display]" by: "For $\gamma(t)\in D(z)$ we have
    $\rho(\gamma(t))\simeq\rho(z)$ by Corollary~\ref{rho}; otherwise Lemma~\ref{christ}, applied to $z$ and
    $\gamma(t)$, gives $\rho(\gamma(t))^{-1}\lesssim|z-\gamma(t)|^{(1-\delta)/\delta}\rho(z)^{-1/\delta}$. Hence
    `d_\phi(z,\zeta)\leq |\zeta-z|\int_0^1 \frac{dt}{\rho(\gamma(t))}\lesssim \frac{|\zeta-z|}{\rho(z)}+|\zeta-z|\int_0^1\frac{(t|\zeta-z|)^{(1-\delta)/\delta}}{\rho(z)^{1/\delta}}\,dt\lesssim\left(\frac{|z-\zeta|}{\rho(z)}\right)^{1/\delta}`."
  - After the display (added after refereeing the corrected TeX): "Decreasing $\delta$ if necessary, the same $\delta$
    serves in both inequalities of (b) (Lemma~\ref{christ} remains true for a smaller $\delta$, since there
    $|z-\zeta|\geq\rho(\zeta)/2$ by \eqref{lipschitz})."

### N-17 (S) — Lemma 4: the lower bounds and the constants
- **Printed** (l. 535): "The lower inequalities are contained in [C, Lemma 3.1] and its proof."
- **Remark:**
  - Self-contained proof: Lemma 2 gives an envelope `ρ(w) ≤ U(|w−z|)`. Integrating `1/U` along any path gives
    `d_φ(z,ζ) ≥ q/(A(1+q)^{1−δ})`, `q = |z−ζ|/ρ(z)`, which contains both lower bounds.
  - `δ` depends only on `C_μ` and `C_r` only on `C_μ` and `r`; for (a), `C_r = A(1 + max(r,1))^{max(η, 1−δ)}`.
- **Status:** M21; rv1.
- **Lean:** `lemma4a`, `lemma4b`.

### N-18 (S) — Lemma 5, p. 870
- **(a)** is cited from [C, Lemma 2.3]. A two-line proof: `log(2r/|z−ζ|) ≤ log 2 · Σ_k 1_{D(z, r/2^k)}(ζ)` plus
  reverse doubling gives `C = log 2 · (2 + C_μ³)`, at all scales. "for any `r > 0`" refers to (a) only.
- **(b):**
  - The proof (l. 566–587) can use the dyadic annuli `D^{2^{k+1}}(z) ∖ D^{2^k}(z)` instead of Fubini.
  - Only the large-radius half of (4) is used.
  - Any `m > 1/γ` works, and the bound depends only on `C_μ` and `m`.
- **Status:** M03; rv1.
- **Lean:** `lemma5a`, `lemma5b`, `lemma5b'`, `lemma5b_sigma`.

### N-19 (G) — Lemma 6, proof, p. 871
- **Printed** (l. 612–631): "Take `δ > 0` such that the balls `{B(λ,δ)}` are pairwise disjoint. By Corollary 3
  `\sum_{\lambda\notin B(z,r)}(\frac{\rho(\lambda)}{|z-\lambda|})^m \lesssim \sum_{\lambda\notin B(z,r)}\int_{B(\lambda,\delta)}(\frac{\rho(\zeta)}{|z-\zeta|})^m d\mu(\zeta)\lesssim\int\limits_{\lambda\notin B(z,r)}(\frac{\rho(\zeta)}{|z-\zeta|})^m d\mu (\zeta)`.
  Lemma 5(b) implies that the integral is bounded."
- **Three implicit steps:**
  1. The comparison for `ζ ∈ B(λ,δ)` needs `r ≫ δ`, so that `|z−ζ| ≃ |z−λ|` and `ρ(ζ) ≃ ρ(λ)`. It also needs
     `μ(B(λ,δ)) ≳ c(δ, C_μ) > 0`: `B(λ,δ) ⊃ D^{δ/C}(λ)`, whose mass is `≳ (δ/C)^{1/γ}`.
  2. The last integral is over `ζ ∉ B(z, r − δ)`. The printed domain "`λ ∉ B(z,r)`" uses the wrong variable.
  3. The integrand measures the decay with `ρ(ζ)`, while Lemma 5(b) and its proof use `ρ(z)`. Changing the
     orientation needs the symmetry of `d_φ` and Lemma 4(b) at `ζ`, or Lemma 2, and changes the exponent
     (`m ↦ mδ`).
- **Status:** B23 (step 2); M03; rv1 (all three; wording of step 1).
- **Lean:** `lemma6` (both orientations), `one_add_qdist_rpow_le`.
- **TeX:** l. 628: `\int\limits_{\lambda\notin B(z,r)}` → `\int_{\zeta\notin B(z,r-\delta)}`; l. 631: "Lemma
  \ref{integrals}(b) implies" → "Lemma~\ref{integrals}(b), with the symmetry of $d_\phi$, implies".
- **TeX (step 1, after the audit):** "let $r\gg\delta$, so that $|z-\zeta|\simeq|z-\lambda|$ …; moreover $\mu(B(\lambda,\delta))\gtrsim c(\delta)>0$".
- **TeX (step 3, final audit):** after "implies that the integral is bounded" add ": if $\delta'$ is the exponent of Lemma~\ref{distance}(b), that lemma at $\zeta$ gives $(\rho(\zeta)/|z-\zeta|)^m\lesssim d_\phi^{-m\delta'}(z,\zeta)$ …".

### N-01 (T) — Theorem 8(c), p. 871
- **Printed** (l. 661): "There exists `$C<0$` such that `$C^{-1}\rho(a_k)\leq diam(R_k) \leq C \rho(a_k)$`".
  **Correct:** `C > 0`.
- **Status:** B2; M05; rv5. The first version of this notebook gave p. 872; Theorem 8 is on p. 871.
- **Lean:** `IsQuasiSquarePartition.diam_le`, `IsQuasiSquarePartition.le_diam`.
- **TeX:** l. 661: `$C<0$` → `$C>0$`.

### N-20 (T) — p. 871: "constant entire mass"
- **Printed** (l. 673): "It is enough to partition the plane in quasi-squares of constant entire mass".
- **Correct:** "of integer mass". The masses built on p. 872 are integers ("entire" = French *entier*) but not
  constant.
- **Status:** M05; rv5.
- **TeX:** l. 673: "of constant entire mass" → "of integer mass"; "entire mass" → "integer mass" in l. 678, 699, 703,
  942, 946, and "its mass is entire" → "its mass is an integer" in l. 685.

### N-21 (G) — Theorem 8, the construction, pp. 871–873
- **Printed** (l. 676–948): a recursive construction ending with "All in all, we obtain a new quasi-square
  `Q₃ := A₃B₃C₃D₃` with ratio of sides lying in `[1/2,2]` which is a disjoint union of 5 quasi-squares of entire mass.
  From here we repeat the process".
- **Gap:**
  - The ratio of `Q₃` is not checked.
  - Nor is it checked that the inequalities of the first step persist for the next steps (`l^{1−β} ≥ 12√2C₀`, and
    `λ ∈ R′` with `|λ| ≲ l`).
  - The "partition" (d) is up to boundaries.
- **Fix used here** (M05 §3.1): a construction by cyclic strips with explicit invariants (ratio in `[1/2, 6/5]`, then
  `[1, 11/5]`, then `[1/2, 22/21]`), which gives an exact partition into half-open boxes.
- **(S)** With a globally doubling `μ` the hypotheses of the stopping-time argument of [O, Lemma 4] hold with
  scale-free constants (`C₀ = ⌈C_μ⁵⌉`, `C_E = C_μ³`), so the ratio `e` depends only on `C_μ`, as claimed.
- **Status:** M05; rv5.
- **Lean:** `theorem8`, `remark3`.
- **The printed construction is correct** (checked by hand for the corrected TeX, 2026-11-05). Let `l ≤ L ≤ 2l` be
  the sides of the current quasi-square `Q`, `c` its centre, and `Q₁` the square of side `3L` centred at `c`.
  - `|AA′| = 3L/2 − l/2 ∈ [L, 5L/4]`. The sides of `R₁, R₂` orthogonal to `AB` lie in `[|AA′|, 2|AA′|]`, and the sides
    of `R₃, R₄` parallel to `AB` lie in `[L, 2L]`.
  - So `Q₃` has sides in `[3L, 5L]` and `[3L, 11L/2]`, hence ratio in `[1/2, 2]`. The five pieces have ratio in
    `[2/11, 11/2]`. Moreover `Q₃ ⊃ D(c, 3L/2)`, its longer side is `≥ 3L`, and its centre moves by `≤ L`.
  - The longer sides grow by a factor `≥ 3`, so every centre lies within `L/2` of `0` and the quasi-squares exhaust
    `ℂ`.
  - The points of the added strips `R′` (both stages) satisfy `L ≤ |λ| ≤ 4.22L ≤ 6√2 l`, and their sides are `≥ L`.
    So the chain `ρ(λ)/l ≤ 6√2ρ(λ)/|λ| ≤ … ≤ 1/2` holds at every step, and `l^{1−β} ≥ 12√2C₀` persists.
- **TeX:** after l. 945–947 ("…By construction we have (a), (b) and (d).") insert the verification paragraph "Let us
  check that the process can indeed be repeated. …" (`fixed/CHANGES.md`, N-21), which states the bounds above;
  refereed (`fixed/REFEREE_REPORT_2.md`: correct, checked also by simulation; the bound `|λ| ≤ 6√2 l` has a 0.6%
  margin), with two pre-existing slips fixed in passing (the disc of radius `ρ(λ)` is centred at the centre of `R′`;
  doubling measures do not charge segments).

### N-22 (E) — Theorem 8, proof of (c), p. 873: a reversed inequality
- **Printed** (l. 950–954): "Here `$R\subset D(a,L\sqrt 2)$`, hence `$\rho(a) \gtrsim L \gtrsim diam(R)$`. Also,
  `$D(a,l) \subset R$` and `$diam(R)\lesssim l \lesssim \rho(a)$`."
- **Correct:**
  - `R ⊂ D(a, L√2)` and `μ(R) = 1` give `μ(D(a, L√2)) ≥ 1`, i.e. `ρ(a) ≤ L√2 ≲ diam(R)`. The first chain is
    reversed.
  - `D(a, l) ⊄ R`, since `l` is the shorter side. Instead `D(a, l/2) ⊂ R` gives `μ(D(a, l/2)) ≤ 1`, so `l/2 ≤ ρ(a)`
    and `diam(R) ≲ l ≲ ρ(a)`.
- **Why:** as printed, both chains give `diam(R) ≲ ρ(a)`, and the lower bound `diam(R) ≳ ρ(a)` is never proved. The
  statement (c) is true.
- **Status:** M05; rv5.
- **Lean:** `IsQuasiSquarePartition.diam_le`, `le_diam` (proof in M05 §3.3).
- **TeX:** l. 951–954 → "Here $R\subset D(a,L\sqrt 2)$, hence $\rho(a)\leq L\sqrt2\lesssim diam(R)$. Also,
  $D(a,l/2)\subset R$, hence $l/2\leq\rho(a)$ and $diam(R)\lesssim l\lesssim\rho(a)$."

### N-23 (E) — Lemma 9, p. 873: the function `ε(s)`
- **Printed** (l. 971–1003): "There exists `c > 0` such that if `$\epsilon(s)=c\; r/s^{\gamma^2}$`, for all `z ∈ ℂ`
  and `s > r` we have (a) `G_r(z,s) ⊂ D^{s+ε(s)}(z)`. (b) `D^{s−ε(s)}(z) ⊂ F_r(z,s)`." Proof: "(a) If `ζ ∈ D^s(z)` we
  have `$s\rho(z)+r\rho(\zeta)\leq s\rho(z)(1+c r/s^{\gamma^2})$`".
- **Correct:** `ε(s) = c r s^{1−γ²}`. The proof gives `sρ(z)(1 + cr/s^{γ²}) = (s + c r s^{1−γ²})ρ(z)`, so a factor
  `s` is lost; part (b) of the proof is consistent with the corrected `ε`.
- **Why:** as printed, (a) is false already for Lebesgue measure. There `ρ ≡ π^{−1/2}` and `G_r(z,s) = D^{s+r}(z)`,
  which is not contained in `D^{s+cr/s^{γ²}}(z)` as soon as `c s^{−γ²} < 1`.
- **Consequences:** none.
  - Later only `ε(s)/s → 0` is used: Corollary 10, Remark 5, Theorem 14, Lemma 27(d), Lemma 37, Lemma 40 and
    Theorem 43.
  - Lemma 40 (p. 904) itself writes "`ε(t) = ct^{1−δ}`", the corrected form.
- **Also:**
  - (S) The restriction `s > r` is not needed: with Lemma 2 in the form of N-13, `ε(s) = A r (1+s)^{1−δ}` works for
    all `r, s ≥ 0`.
  - (T, minor) The first display of the proof uses (4), which holds for radii `> 1`. As written, the proof needs
    `s > 1`, and its constant depends on `r`.
- **Status:** B3; M04; M08; rv4; rv5.
- **Lean:** `lemma9`, with `ε(s) = A r (1+s)^{1−δ}`.
- **TeX:** l. 972–973: `$\epsilon(s)=c\; r/s^{\gamma^2}$, for all $z\in\C$ and $s>r$` →
  `$\epsilon(s)=c\, r\, s^{1-\gamma^2}$, for all $z\in\C$ and $s>\max(r,1)$`.

### N-24 (E) — Lemma 12, proof, p. 874: the sectors
- **Printed** (l. 1061–1080): "Split `A^{2r}_z(x)` into `$k:=[\frac {2\pi}{4r}]$` sectors `S_j` … Being `μ` doubling
  there exists `K > 0` such that `$\mu(S_j)\leq K C_\mu\; \mu(\tilde S_j)$`, where `S̃_j` is half the sector".
- **What fails:**
  - `k` does not depend on `x`, and it compares an angle with a length.
  - The sectors have opening `≈ 4r` radians. At distance `x` from `z` each has radial width `4r` and arc length
    `≈ 4rx`, so its shape is not uniformly controlled.
  - No doubling comparison of `S_j` with `S̃_j` holds with `K` independent of `x`.
  - Moreover `k = 0` for `r > π/2`, and for `x < 2r` all "sectors" contain points near `z`.
- **Counterexample** (added while compiling, not referee-checked):
  - Take `μ = |ζ − p|^{−3/2}dm`, which is doubling, with `p` on the angular edge of `S_j`, at distance `x` from `z`.
  - Then `μ(S_j) ≳ r^{1/2}` and `μ(S̃_j) ≲ r^{1/2}x^{−1/2}`, so the ratio grows like `x^{1/2}`.
- **Correct proof** (M04 §3.3):
  - For `x < 2r`: `A^r` contains a disc `D(w, r)` with `|w−z| = x`, and `A^{2r} ⊂ D(w, 6r)`.
  - For `x ≥ 2r`: cover `A^{2r}` by the discs `D(w, 3r)`, `w` running over a maximal `r`-separated subset of the
    circle `|w − z| = x`. The discs `D(w, r/2)` are disjoint and lie in `A^r`.
  - This gives `C_{ν_z} ≤ C_μ³`, so the statement holds with `K = C_μ²`.
- **Status:** B18 (classified T there, "k ≃ x/r intended"); M04; rv5 (the arc/width ratio is `≈ x`; no uniform
  constant). The formal proof uses a third, simpler covering argument (N-161).
- **Lean:** `lemma12`, `lemma12_gauge`.
- **TeX:** l. 1063–1078: replace the sector argument by the covering argument above.

### N-161 (S) — Lemma 12, proof, p. 874: Vitali's covering lemma
- **Where:** the proof that `ν_z` is doubling (l. 1061–1084). The paper splits `A^{2r}_z(x)` into sectors, which fails
  (N-24). The repair of N-24 uses a maximal `r`-separated subset of the circle `|w−z| = x` and two cases, `x < 2r`
  and `x ≥ 2r`.
- **Simpler:** apply Vitali's covering lemma to the family of discs `D(w, r/2)`, `|w−z| = x`.
  - It gives a disjoint subfamily `{D(b, r/2)}_{b∈B}` such that every `D(w, r/2)` meets some `D(b, r/2)`, i.e.
    `|w−b| < r`. `B` is countable because the discs are disjoint and open.
  - Radial projection onto the circle then shows `A^{2r}_z(x) ⊂ ⋃_B D(b,3r)`, also for `x < 2r`: the point `ζ = z`
    projects to any point of the circle. The disjoint discs `D(b,r/2)` lie in `A^r_z(x)`.
  - So there is no case distinction and no maximal separated set, and the constant is the same, `C_{ν_z} ≤ C_μ³`.
- The same proof works for every gauge comparable to `|·|` (Remark 4, N-29), with constant `C_μ^k`, `6c² ≤ 2^k`.
- **Status:** confirmed by the Lean proof (M04 §5.1, `gaugeProj_ball_two_mul_le`, `lemma12`, `lemma12_gauge`).

### N-25 (T) — Lemma 12, proof, p. 874
- **Printed** (l. 1079): `\nu_z(I^{2r})(x)`. **Correct:** `\nu_z(I^{2r}(x))`.
- **Status:** B24; M04; rv5.

### N-26 (T) — Lemma 11, proof, p. 875
- **Printed** (l. 1097, 1103): denominator `\nu_z((0,r))`. **Correct:** `\nu_z((0,r\rho(z)))`, since
  `μ(D^r(z)) = ν_z([0, rρ(z)))`.
- **Status:** B25; M04; rv5.

### N-27 (G) — Lemma 11, proof, p. 875
- **Printed** (l. 1088–1106): "It is enough to see that `lim μ(D^{r+ε(r)}(z) ∖ D^r(z))/μ(D^r(z)) = 0` … by the
  corresponding version of Lemma 1 for doubling measures in `ℝ⁺` …".
- **Gaps:**
  - The outer annulus covers only the first limit. The second limit needs the inner annulus
    `D^r(z) ∖ D^{r−ε(r)}(z)`, which the same estimate handles.
  - "The corresponding version of Lemma 1 … in `ℝ⁺`" is not in [C] in this form (Christ's Lemma 2.1 is for `ℂ`).
    Annular decay `ν_z((R, R+h))/ν_z((0,R)) ≤ K(h/R)^γ` for doubling measures on the line is standard, but needs a
    proof or a reference.
- **Status:** M04; rv5 (second point rephrased).
- **Lean:** `lemma11`, `interval_decay`, `annular_decay`, `lemma11_quant`, `lemma11_ratio`.
- **TeX:** l. 1088–1090: add "(the inner annulus $D^r(z)\setminus D^{r-\epsilon(r)}(z)$ is treated in the same way)".
- **TeX (gap 2, final audit):** the one-line proof of the annular decay on $\mathbb R^+$ is added in parentheses (doubling gives $\nu_z((x,x+2h))\geq(1+C_{\nu_z}^{-2})\nu_z((x,x+h))$; iterate).

### N-28 (T) — Remark 4, p. 875: two identical limits
- **Printed** (l. 1126–1128): both limits are `\frac{\mu (R_\alpha^{r+\epsilon(r)}(z))}{\mu(R_\alpha^{r}(z))}`.
  **Correct:** the second one has `R_\alpha^{r-\epsilon(r)}(z)`, as in Lemma 11.
- **Status:** B26; M04; rv5.

### N-29 (S) — Remark 4: rectangles are balls of a norm
- `Q^t_α(z)` is the ball of radius `t` for the gauge `N_α(w) = max(|Re w|, |Im w|/α)`, which is comparable to `|w|`
  with constant `2e` for `α ∈ [e^{−1}, e]`.
- So Remark 4 is Lemma 11 for another norm. Lemmas 9, 11 and 12 hold verbatim for such gauges, uniformly in the
  comparability constant.
- **Status:** M04; rv5.
- **Lean:** `remark4`, `lemma9_gauge`, `lemma12_gauge`.

---

## 2.2 Local behaviour and regularisation of `φ` (pp. 875–879)

### N-30 (G) — Lemma 13, proof, p. 875
- **Printed** (l. 1145–1159): decomposition (7)
  `\phi(w)=\phi(z)+h_z(w)+\int_{D^K(z)} (G(w,\eta)-G(z,\eta))\Delta\phi(\eta)`, then "By Lemma 5(a)
  `\sup_{z\in\C} \int_{D^K(z)} \log\frac{K\rho(z)}{|z-\eta|}\Delta\phi(\eta)<\infty` and the result holds."
- **Gap:**
  - The display bounds only the term `∫G(z,η)Δφ(η)`.
  - The term `∫G(w,η)Δφ(η)`, `w ∈ D^K(z)`, needs Lemma 5(a) centred at `w`, on a disc of comparable radius
    (`D(w, 2Kρ(z)) ⊃ D^K(z)`), and doubling.
- **Status:** M07; rv6 ("confirmed in part": the second half of the original item is a formalization issue, see
  R-12).
- **Lean:** `lemma13`. The blueprint proof (M07 §4.2) uses the logarithmic potential of `μ|D^K(z)` and Weyl's lemma.
- **TeX:** l. 1157–1159: after the display add "and, since $D^K(z)\subset D(w,2K\rho(z))$ for $w\in D^K(z)$, the same
  bound for $\int_{D^K(z)}\log\frac{2K\rho(z)}{|w-\eta|}\Delta\phi(\eta)$".

### N-31 (S) — p. 876: Hölder continuity of `φ`
- **Printed** (l. 1161–1164): "because of Lemma 1, `φ` is Hölder continuous of some positive order on every bounded
  subset of `ℂ` (see [C, Lemma 2.8])".
- **Remark:** a local, scale-invariant version holds with constants depending only on `C_μ`.
  - On `D^K(z)`, `φ = φ(z) + Re H + (p − p(z))`, with `H` holomorphic and `p` the potential of `μ|D^K(z)`.
  - `|p(w) − p(x)| ≤ C(1 + μ(D^K(z)))(|w−x|/ρ(x))^{γ/2}`.
  - It is the basis of the oscillation estimate of N-155.
- **Status:** M07; rv6.
- **Lean:** `abs_localPotential_sub_le_rpow`.

### N-32 (G) — Remark 5, p. 876
- **Printed** (l. 1175–1185): "It follows from the construction below and Lemma 9 that
  `D⁺_{Δφ}(Λ) = D⁺_{Δψ}(Λ)` and `D⁻_{Δφ}(Λ) = D⁻_{Δψ}(Λ)` … Since the spaces of functions and sequences considered do
  not change if `φ` is replaced by `ψ`, from now on we will assume that `φ ∈ C^∞(ℂ)`, `Δφ ≃ 1/ρ²` and
  `|∇(Δφ)| ≲ 1/ρ³`."
- **Gaps:**
  1. Lemma 9 alone does not give equal densities. One needs the sandwich
     `μ(D^{s−ε(s)}(a)) ≤ Δψ(D^s(a)) ≤ μ(D^{s+ε(s)}(a))`, which uses the exact mass identity `ν̃_p(ℂ) = μ(R_p)` and
     Corollary 10 for the enlarged cells `R_p ∪ supp ν̃_p`, and then Lemma 11 (ratio `→ 1`).
  2. `D^±_{Δψ}` is computed with the discs `D(a, sρ_ψ(a))`, not `D(a, sρ_φ(a))`. One must show that a bounded
     rescaling of the radius function (`ρ_ψ ≃ ρ_φ`) does not change `limsup_s sup_a` and `liminf_s inf_a` of the
     density quotient.
  3. "The spaces do not change": `F^p`, `ℓ^p`, `Int`, `Samp` (with modified constants), `ρ`-separation and finite
     unions of separated sequences are invariant, because `|ψ − φ| ≤ C` and `ρ_ψ ≃ ρ_φ`. This is not written.
- **Status:** M08; rv4; M19 (N19-3); rv3.
- **Lean:** `remark5`, `densityWith_eq_of_comparable`, `densityWith_eq_of_sandwich`, `exists_regularWeight_transfer`.
- **TeX:** l. 1176: `Lemma~\ref{flors}` → `Lemmas~\ref{flors} and \ref{corona-zero}`; after l. 1179 add "(the
  densities do not change if $\rho$ is replaced by a comparable function)".
- **TeX (gaps 1 and 3, final audit):** the sandwich $\mu(D^{s-\epsilon(s)}(a))\leq\Delta\psi(D^s(a))\leq\mu(D^{s+\epsilon(s)}(a))$ (mass identity, Corollary~\ref{flors-quadrats} for the dilated cells) and "(the norms are replaced by equivalent ones and $\rho$-separation is preserved, since $|\psi-\phi|\leq C$ and $\rho_\psi\simeq\rho_\phi$)" are added.

### N-33 (E, inherited from [Or]) — Lemma 15, proof, p. 876: the quoted quadrature lemma
- **Printed** (l. 1205–1210): "By Lemma 5 of [Or], there exists `k ∈ ℕ` such that for all measure `μ_p` supported in
  a rectangle `R_p` with total mass `mk`, there are points `$\sigma_1^{(p)},\ldots \sigma_k^{(p)}\in R_p$` such that
  `μ_p` and `m Σ_j δ_{σ_j}` have the same first `m` moments."
- **Correct:** as quoted, this is false.
  - Counterexample (companion formalization MR1949832, its NOTEBOOK N-13): `μ = N(wδ₋₁ + (1−w)δ₁)` on
    `R = [−1,1]²` with irrational `w`. No equal-weight nodes in `R` match the moments of order `≤ 2`.
  - For `μ|R_p` with `μ` doubling, nodes inside `R_p` are unproved, not refuted.
  - What holds, and suffices because Lemma 15 only claims `λ ∈ CR_p`: nodes within distance `2m·r` of the centre,
    `r` the radius of a disc containing the support.
- **Status:** M06; rv5 ("confirmed as worded"); MR1949832.
- **Lean:** `lemma15` (nodes in `D̄(c_p, Bρ(c_p))`).
- **TeX:** l. 1208: `\in R_p` → `\in C_m R_p`, adding "where $C_m$ depends only on $m$". After refereeing the
  corrected TeX, since the corrected form is not literally in [Or]: l. 1205 "By Lemma 5 of \cite{Or}" → "By (the
  proof of) Lemma 5 of \cite{Or} (see also the construction after this proof)".

### N-34 (T) — Lemma 15, proof, p. 876
- **Printed** (l. 1217–1218): "for all polynomials `p` of degree less than `m−1`". **Correct:** "less than `m`".
- **Why:** the averaging identity `Σ_{l<m}(σ + τe^{2πil/m})^t = mσ^t` holds for `t < m`, which is what "the same first
  `m` moments" needs.
- **Status:** B27; M06; rv5.
- **TeX:** l. 1218: `m-1` → `m`.

### N-35 (G) — Lemma 15, proof, p. 877: the choice of the radii `τ`
- **Printed** (l. 1222–1238): "We will be done as soon as we see that the `τ` can be chosen uniformly bounded and so
  that `Λ` is `ρ`-separated. For this we use a Besicovitch's lemma … For the first family … it is easy to choose `τ` …".
- **Gap:**
  - The `k` nodes of [Or, Lemma 5] may coincide or be close, so circles around coinciding base points need distinct
    radii.
  - Later families must avoid earlier ones with uniformly bounded `τ`.
  - Both points are only sketched.
- **Fix used here:** an explicit one-cell lemma (distinct radii, pigeonhole choice of the rotations), applied greedily
  cell after cell (M06 §4).
- **Status:** M06; rv5.
- **Lean:** `exists_separated_psum`, `lemma15`.

### N-36 (T) — Lemma 15, proof, p. 877
- **Printed** (l. 1234): "so that `$\Gamma_2 \cap \Gamma_1$` is `ρ`-separated". **Correct:** `\Gamma_2 \cup \Gamma_1`.
- **Status:** B28; M06; rv5.

### N-37 (S) — Theorem 14 by smoothing `μ` (pp. 876–879)
- **Simplification:** the discretisation (Theorem 8, Lemma 15, moments, the far field `I₁`) can be avoided.
  - Put `ν = ∫k_{s(ζ)}(· − ζ)dμ(ζ)`, with `k_s` a smooth radial probability density in `D(0,s)` and
    `s(ζ) ≃ ρ(ζ)`.
  - `k_s − δ₀` is radial with mass `0`, so its logarithmic potential vanishes outside `D(0,s)` (Newton).
  - Hence `ψ = φ + ∫G_{s(ζ)}(· − ζ)dμ(ζ)` has `Δψ = ν`, with `ν ≃ ρ^{−2}dm` and `|∇ν| ≲ ρ^{−3}`.
  - Moreover `0 ≤ ψ − φ ≲ ∫_{D(z,ρ(z))}log(2ρ(z)/|z−ζ|)dμ ≤ C` by Lemma 5(a).
  - Doubling and the equality of densities (Remark 5) follow from the sandwich
    `μ(D^{s−ε(s)}) ≤ ν(D^s) ≤ μ(D^{s+ε(s)})`.
- This is [Or02, Lemma 6] with a variable radius. Entries N-38–N-44 concern the printed proof, which the formalization
  does not use.
- **Status:** M08; rv4 (every step checked); confirmed by the Lean proof (M08 §7.2, `theorem14`). The doubling of `ν`
  and `ρ_ν ≃ ρ_μ` need even less than the sandwich (N-162).
- **Lean:** `theorem14` (comparator), `theorem14_regular`, `remark5`.

### N-38 (G) — Theorem 14, proof, p. 877: the moments of `ν̃_p`
- **Printed** (l. 1250, 1265–1270): "for any `p ∈ ℕ` and `i ≤ k`"; "Notice that `ν̃_p` and `μ_p` have the first `M`
  moments. Indeed, by the mean value property `\int_{\C} z^l d\tilde\nu_p=\sum_{i=1}^{Mk} (\lambda_j^{(p)})^l`,
  `l = 0, …, M−1`."
- **Missing argument:** for a radial probability density `k`, `∫z^l k(z−λ)dm(z) = λ^l`, because the average of the
  holomorphic `z^l` over each circle `|z − λ| = t` is `λ^l`. Only holomorphic moments are needed (N-42).
- **Typos (B29):**
  - "have the first `M` moments" → "have the same first `M` moments";
  - `\sum_{i=1}^{Mk}` → `\sum_{j=1}^{Mk}`;
  - "`i ≤ k`" → "`j ≤ Mk`".
- **Status:** B29; M08; rv4.
- **TeX:** l. 1250: `$i\leq k$` → `$j\leq Mk$`; l. 1265: "have the first" → "have the same first", and add "(on each
  circle $|z-\lambda_j^{(p)}|=t$, applied to the holomorphic function $z^l$)"; l. 1268: `\sum_{i=1}^{Mk}` →
  `\sum_{j=1}^{Mk}`.

### N-39 (G) — Theorem 14, proof, p. 877: "`ν̃(z)` is a sum of at most `q` terms"
- **Printed** (l. 1251–1254, 1279–1283): "by construction of `{R_p}` there exists `q ∈ ℕ` such that any `z` lies in at
  most `q` disks `D^r(λ_j)`"; "`ν̃(z)` is a sum of at most `q` terms of order `1/ρ²(λ_j)`, with `z ∈ D^r(λ_j)`".
- **Gap:**
  - The bumps are supported in `D^{2r}(λ_j)` (`X(t) = 0` only for `|t| > 2`), not `D^r(λ_j)`.
  - The bound comes from the `ρ`-separation of `Λ` (Lemma 15(b)) and counting, not from the construction of `{R_p}`:
    `#{λ : z ∈ D^{2r}(λ)} ≤ #(Λ ∩ D^{2rA}(z)) ≤ q(C_μ, δ, r)`.
  - The lower bound `ν̃(z) ≳ ρ(z)^{−2}` needs every `z` to lie in the plateau of some bump:
    `z ∈ R_p ⊂ CR_p ⊂ D^r(λ_j^{(p)})`.
- **Status:** M08; rv4.

### N-40 (G) — Theorem 14, proof, p. 877: the definition of `ψ`
- **Printed** (l. 1271–1279): `\psi(z)=\phi(z)+\frac 1{2\pi}\int_{\C}\log |z-\zeta| (\tilde\nu-\Delta\phi)(\zeta)`;
  "By definition `Δψ = ν̃`."
- **Gap:**
  - The integral does not converge absolutely; it must be read as the series
    `(2π)^{−1}Σ_p ∫log|z−ζ|d(ν̃_p − μ_p)`.
  - Its terms are continuous, with Laplacian `ν̃_p − μ_p`.
  - The far-field estimate `I₁`, uniform on compact sets, gives locally uniform convergence, hence the continuity of
    `ψ` and `Δψ = ν̃`.
  - `ψ ∈ C^∞` (claimed in Theorem 14) then follows from Weyl's lemma, since `Δψ` has a smooth density. This step is
    standard (R-15).
- **Status:** M08; rv4.

### N-41 (G) — Theorem 14, proof, p. 878: the near cells `I_{p₀}` and estimate (8)
- **Printed** (l. 1294–1310): "Assume `z ∈ R_{p₀}` and let `I_{p_0} = \{ p\in \N : d_\phi(a_p,a_{p_0}) \leq 10r \}`
  … for `p ∉ I_{p₀}` … `|\zeta-a_p|\leq 3 r\rho(a_p) \leq \frac{3}{10} |a_p-a_{p_0}|`"; (8) ends with
  "`z\in I_{p_0}`".
- **(T, B30):** "`z ∈ I_{p₀}`" → "`z ∈ R_{p₀}`": `I_{p₀}` is a set of indices.
- **(G):** `d_φ(a_p, a_{p₀}) > 10r` does not give `|a_p − a_{p₀}| ≥ 10rρ(a_p)`, since by Lemma 4(a)
  `d_φ ≤ C(r)|·|/ρ` with `C(r) > 1`. Define instead `I_{p₀} = {p : |a_p − a_{p₀}| < 10r max(ρ(a_p), ρ(a_{p₀}))}`.
  - For `p ∉ I_{p₀}`, (8) holds with `0.4|a_p − a_{p₀}| ≤ |z−ζ| ≤ 1.6|a_p − a_{p₀}|`.
  - For `p ∈ I_{p₀}`, Lemma 2 gives `ρ(a_p) ≃ ρ(a_{p₀})`, so `#I_{p₀}` is bounded.
- **Status:** B30; M08; rv4.
- **TeX:** l. 1296: `d_\phi(a_p,a_{p_0}) \leq 10r` → `|a_p-a_{p_0}|<10r\max(\rho(a_p),\rho(a_{p_0}))`; l. 1308:
  `z\in I_{p_0}` → `z\in R_{p_0}`.

### N-42 (G) — Theorem 14, proof, p. 878: the far term `I₁`
- **Printed** (l. 1318–1335): "Let `p_M` denote the `M`-th Taylor polynomial of `log(|z−ζ|/ρ(z))`. Since `ν̃_p − μ_p`
  have vanishing moments of order less or equal to `M`, we can estimate `I₁ ≤ Σ_{p∉I_{p₀}} ∫ (ρ(z)/|z−ζ|)^M (ν̃_p + μ_p)(ζ)`."
- **(T, B31):** only the moments of order `0, …, M−1` agree. It should be the `(M−1)`-th Taylor polynomial and
  "order less than `M`".
- **(G):**
  - The expansion is in `ζ` around the centre `a_p` of `R_p`:
    `log|z−ζ| = log|z−a_p| − Re Σ_{j≥1}((ζ−a_p)/(z−a_p))^j/j`.
  - Its truncations are real parts of holomorphic polynomials, the only ones the complex moments kill.
  - The remainder is `O((ρ(a_p)/|z−a_p|)^M)`, not `(ρ(z)/|z−ζ|)^M`.
  - The sum over the far cells is then `Σ_p(1 + |z−a_p|/ρ(a_p))^{−M}`, bounded by Lemma 6 for the separated centres
    (or, as printed, via Lemma 2 and `d_φ^{−δM}`).
  - The same applies to `S₁` in Theorem 17 and to the far cells in Theorem 41.
- **Status:** B31; M06; M08; rv4; rv5.
- **TeX:**
  - l. 1318–1319: "the $M$-th Taylor polynomial of $\log(|z-\zeta|/\rho(z))$" → "the real part of the Taylor
    polynomial of degree $M-1$ of $\zeta\mapsto\log(z-\zeta)$ at $a_p$".
  - l. 1320: "of order less or equal to $M$" → "of order less than $M$".
  - l. 1326–1327: `\bigl(\frac{\rho(z)}{|z-\zeta|}\bigr)^M` → `\bigl(\frac{\rho(a_p)}{|z-a_p|}\bigr)^M`; conclude
    with Lemma~\ref{suma} for the centres $\{a_p\}$.

### N-43 (S) — Theorem 14, proof, p. 878: the near term `I₂`
- **Printed** (l. 1337–1353): "For the remaining term we use again the moment condition …".
- **Remark:**
  - Only the zeroth moment (`ν̃_p(ℂ) = μ_p(ℂ)`) is used, to replace `log|z−ζ|` by `log(2γρ(z)/|z−ζ|)`.
  - Lemma 5(a) is then applied to `μ` and to `ν̃`. For `ν̃` its bounded density `≲ ρ^{−2}` on `D^γ(z)` suffices;
    its doubling is proved only later.
- **Status:** M06; M08; rv4; rv5.

### N-44 (T) — Theorem 14, proof, p. 879: doubling of `ν̃`
- **Printed** (l. 1366, 1392): "Since `$\tinu(R_p) \simeq \int_{R_p} d\sigma/\rho^2 \simeq \mu(R_p)$`"; "there exists
  `s₀` such that `$\tinu(D^s(a))\leq 2C_{\Delta\phi}\; \tinu(D^{s/2}(a))$`".
- **Correct:**
  - `∫_{R_p}dσ`: `dσ = dm/ρ²` already.
  - The chain uses `ν̃(G) ≃ μ(G)` and `ν̃(F) ≃ μ(F)`, so the constant is `C·C_Δφ`, with `C` the implicit constant,
    not `2C_Δφ`. Harmless.
  - The `≃`-chain does prove doubling. The exact sandwich of N-32 is needed only for the equality of densities in
    Remark 5 (R-07).
  - Left implicit: the small scales (Corollary 3 for `s ≤ s₀`, with `s₀ = s₀(C_μ)`) and the gluing of the two
    regimes.
- **Status:** B32; M08; rv4.
- **TeX:** l. 1366: `\int_{R_p} d\sigma/\rho^2` → `\int_{R_p} d\sigma`; l. 1392: `2C_{\Delta\phi}` → `C\,C_{\Delta\phi}`.

### N-162 (S) — Theorem 14, p. 879: the doubling of the regularised measure needs no Lemma 11
- **Where:** "We prove now that `ν̃` is doubling" (l. 1355–1395). The paper compares `ν̃` with `μ` on the unions of
  cells `F(a,s)`, `G(a,s)` of Corollary 10. It needs `ε(s)/s → 0` and Lemma 11 (the quotient
  `μ(D^{(s+ε(s))/2})/μ(D^{s/2−ε(s/2)}) → 1`) for `s ≥ s₀`, and Corollary 3 for `s < s₀`.
- **Simpler:** doubling only needs comparisons with a constant loss in the radius, which doubling of `μ` absorbs.
  Lemma 11 is needed only for the equality of the densities (Remark 5, N-32). Take the smoothed measure `ν` of N-37.
  It satisfies `μ(D(a,t/3)) ≤ ν(D(a,t))` for `t ≥ ρ(a)` and `ν(D(a,t)) ≤ μ(D(a,2t+ρ(a)))`, and its density is
  `≃ ρ(a)^{−2}` near `a`. This gives three regimes:
  - `t ≥ ρ(a)`: `ν(D(a,2t)) ≤ μ(D(a,5t)) ≤ C_μ⁴μ(D(a,t/3)) ≤ C_μ⁴ν(D(a,t))`;
  - `t < ρ(a)/4`: the density of `ν` is `≃ ρ(a)^{−2}` on `D(a,2t)`, so the ratio is bounded;
  - `ρ(a)/4 ≤ t < ρ(a)`: `ν(D(a,2t)) ≤ μ(D(a,5ρ(a))) ≤ C_μ³` and `ν(D(a,t)) ≳ 1`.
- Likewise `ρ_ν ≃ ρ_μ` follows from the definition of `ρ` alone, before the doubling of `ν`. `ν(D(z,2ρ(z))) ≥ 1` gives
  `ρ_ν ≤ 2ρ_μ`, and the density bound gives `ν(D(z,ρ(z)/(4K))) < 1`, hence `ρ_ν ≥ ρ_μ/(4K)`.
- The same remark shortens the printed argument for `ν̃`, though less. For `s ≥ s₀`, Corollary 10 still gives
  `G(a,s) ⊂ D^{2s}(a)` and `F(a,s/2) ⊃ D^{s/4}(a)`, and doubling of `μ` then replaces Lemma 11.
- **Status:** confirmed by the Lean proof (M08 §7.2, `isDoublingMeasure_smoothed`, `massRadius_smoothed`, `theorem14`).

---

## 2.3 Generalised weighted spaces (pp. 879–880)

### N-45 (T) — p. 879, the inequality after Lemma 16
- **Printed** (l. 1421–1426): "If we have a `φ` already regularised by the above process, then `ψ = φ − α log ρ'`
  will satisfy `(1-\alpha\epsilon)\Delta\phi \leq \Delta\psi \leq (1+\alpha\epsilon)\Delta\phi`."
- **Correct:** `(1 − C|α|ε)Δφ ≤ Δψ ≤ (1 + C|α|ε)Δφ`.
- **Why:** as printed, the inequality is impossible for `α < 0`. A constant is needed because a regularised `φ` only
  has `Δφ ≥ C^{−1}ρ^{−2}`: `|αΔlog ρ'| ≤ |α|ερ^{−2} ≤ C|α|εΔφ`.
- **Status:** B33; M20; rv4.
- **Lean:** `lemma16_weight`.
- **TeX:** l. 1424–1425: `(1-\alpha\epsilon)` → `(1-C|\alpha|\epsilon)`, `(1+\alpha\epsilon)` → `(1+C|\alpha|\epsilon)`.

### N-46 (G) — §2.3: implicit regularity
- `Δ log ρ'` must be a function: `ρ'` must be `C²`, which holds for the locally finite sum `Σρ_r(λ)χ_λ`, and
  `Δψ = Δφ − αΔlog ρ'` as distributions.
- "`Δψ` is a doubling measure" needs `Δψ ≥ 0`, i.e. `ε < 1/(C|α|)`. Then `Δψ ≃ Δφ`, and `ρ_ψ ≃ ρ_φ` because comparable
  doubling measures have comparable radius functions.
- **Status:** M20; rv4.
- **Lean:** `lemma16`, `lemma16_weight`, `massRadius_comparison_of_comparable_measure`.
- **TeX:** (after the audit of the corrected TeX) "then $\rho'$ is $\mathcal C^2$ (… a locally finite sum of smooth functions), and $\psi=\phi-\alpha\log\rho'$ will satisfy, in the sense of distributions"; "$\Delta\psi\simeq\Delta\phi$ is a doubling measure"; "$\rho_\psi\simeq\rho_\phi$, the latter because comparable doubling measures have comparable radius functions".

### N-47 (T) — Lemma 16, proof, p. 880: the cut-off
- **Printed** (l. 1445–1449): "Let `χ` be a smooth real function with compact support in `D(0,1)` such that `χ = 1`
  on `D(0,1/2)` and such that `|∇χ| ≤ 2`, `|∇²χ| ≤ 4`"; `\chi_\lambda (z) = \chi(\frac{|z-\lambda|}{\rho_r(\lambda)})`.
- **Correct:**
  - No such `χ` exists. A radial drop of `1` over a length `< 1/2` forces `|χ′| > 2` somewhere, and then `|χ″| > 16`
    somewhere.
  - Any fixed bounds `M₁, M₂` work.
  - `χ` is applied to a real number, so take `χ` radial.
- **Status:** M20; rv4.
- **TeX:** l. 1445–1447: "smooth real function" → "smooth radial function"; `$|\nabla\chi| \leq 2$,
  $|\nabla^2\chi|\le 4$` → `$|\nabla\chi| \leq M_1$, $|\nabla^2\chi|\le M_2$`; l. 1465: `\frac{4}{ \rho_r(\lambda)}` →
  `\frac{M_2}{\rho_r(\lambda)}`.

### N-48 (T) — Lemma 16, proof, p. 880: the gradient estimates
- **Printed** (l. 1459–1471): sums over `\lambda\in\Lambda:\ z\in D(\lambda)`, and
  `|\Delta\log \rho'_r| \leq \frac{|\nabla \rho_r|^2}{{\rho_r}^2}+\frac{|\nabla^2\rho_r|}{{\rho}}`.
- **Correct:**
  - The sums run over `λ` with `z ∈ D(λ, ρ_r(λ))`, since `ρ_r ≫ ρ`.
  - `|Δlog ρ'_r| ≤ |∇ρ'_r|²/ρ'^2_r + |∇²ρ'_r|/ρ'_r ≤ C/ρ_r²`: primes are missing and one denominator is wrong.
  - The claim "`|∇ρ'_r| ≤ C` with `C` independent of `r`" is correct: `ρ_r(λ) ≃ ρ_r(z)`, the overlap is bounded, and
    `μ/r` has the doubling constant of `μ`.
- **Status:** B34; M20; rv4.
- **TeX:** l. 1461, 1463, 1465: `z\in D(\lambda)` → `z\in D(\lambda,\rho_r(\lambda))`; l. 1470–1471:
  `\frac{|\nabla \rho_r|^2}{{\rho_r}^2}+\frac{|\nabla^2\rho_r|}{{\rho}}` →
  `\frac{|\nabla \rho'_r|^2}{{\rho'_r}^2}+\frac{|\nabla^2\rho'_r|}{\rho'_r}`.

### N-49 (S) — Lemma 16 via the smoothing of N-37
- Take `ρ' = w_r^{−1/2}`, with `w_r` the smoothed density of `μ/r`.
- Then `w_r ≃ ρ_r^{−2}`, `|∇w_r| ≲ ρ_r^{−3}` and `|∇²w_r| ≲ ρ_r^{−4}`, which give `|Δ log ρ'| = ½|Δ log w_r| ≲ ρ_r^{−2}`
  directly, with no covering and no partition of unity.
- Estimate (9) is correct (`ε = γ`, `m = 1/γ`, for `r ≥ 1`); only its letter `ε` clashes with the `ε` of Lemma 16
  (R-06).
- **Status:** M20; rv4.
- **Lean:** `lemma16`.

---

## 2.4 The multiplier (pp. 880–883)

### N-50 (T) — Theorem 17, proof, p. 880; Lemma 37, p. 901
- **Printed** (l. 1499): "Take a partition `{R_p}` of `ℂ` with `$\mu(R_p)=2\pi mN$`"; Lemma 37 (l. 3081–3086): "quasi-squares
  `R_p` of `μ(R_p) = 2πmN` and `mN` associated points … `n(z,tρ(z)) ≥ mN#{p : …}`".
- **Correct:** `N` is undefined; it is the `k` of Lemma 15 (`2πmk`, `mk`).
- **Status:** B35; M06; M09; M14; rv2; rv5; rv6.
- **TeX:** l. 1499: `2\pi mN` → `2\pi mk`; l. 3081–3087: `mN` → `mk` (four times).

### N-51 (G) — Theorem 17, proof, p. 880 (and `h` on p. 908): existence of `g`
- **Printed** (l. 1509–1514): "Let `g` be a holomorphic function satisfying
  `\log|g| = \phi- \frac 1{2\pi}\int_\C\log|z-\zeta| (\Delta\phi-2\pi \sum_{\lambda \in \Lambda} \delta_\lambda)`,
  which exists because the Laplacian of the term at the right hand side is a sum of Dirac masses." Similarly
  l. 3560–3562 for `h`.
- **Needed:**
  - the integral does not converge absolutely; it must be read as the series of cell potentials, which converges
    absolutely;
  - continuity off `Λ` and local integrability;
  - the distributional identity `Δ(φ − U) = 2πΣδ_λ`;
  - then a Weierstrass-type theorem: a continuous `v` with `Δv = 2πΣδ_λ` off `Λ`, locally finite, is `log|g|` for an
    entire `g` with simple zeros at `Λ`.
- **Status:** M06; rv5.
- **Lean:** `balancedCells_farField`, `balancedCells_continuousOn`, `balancedCells_locallyIntegrable`,
  `balancedCells_laplacian`, `exists_multiplier_of_balancedCells` (via the vendored `LogModulus` of MR1949832).
- **TeX:** (Theorem 17, completed after the audit of the corrected TeX) the series of cell potentials is harmonic near a point up to finitely many terms and converges locally uniformly, "so the right hand side is continuous off $\Lambda$, locally integrable, and its Laplacian is $2\pi\sum\delta_\lambda$ in the sense of distributions; such a function is $\log|g|$ for an entire $g$ with simple zeros exactly at $\Lambda$"; the same remark for `w` and `h` in §8.

### N-52 (G) — Theorem 17, proof, p. 881: the upper bound for `S₂`
- **Printed** (l. 1538–1545):
  `S_2(z) = \sum_{p\in I_{p_0}}\int_\C \log\frac{2\gamma\rho(z)}{|z-\zeta|}(\mu_p-\nu_p)\leq \int_{D^\gamma(z)}\log\frac{2\gamma\rho(z)}{|z-\zeta|}d\mu(\zeta) - \log\frac{2\gamma\rho(z)}{|z-\Lambda|}\leq C_2 + \log\frac{|z-\Lambda|}{\rho(z)}`.
- **Implicit step:** the bound keeps one point `λ′ ∈ Λ` of the near cells and replaces `|z − λ′|` by `|z − Λ|`. This
  is right, but needs:
  - If `λ` lies in a far cell `R_p` (`2R_p ∩ R_{p₀} = ∅`, the `R_p` being the dilated cells) and `z ∈ R_{p₀}`, then
    `|z−λ| ≳ diam R_p ≃ ρ(a_p)` and `ρ(z) ≤ ρ(λ) + |z−λ| ≲ ρ(a_p) + |z−λ|`, so `|z−λ| ≳ ρ(z)`.
  - Hence either the nearest point of `Λ` lies in a near cell, or `|z − Λ| ≳ ρ(z)`. In the second case any
    `λ′ ∈ R_{p₀}` gives `log(|z−λ′|/ρ(z)) ≤ log γ ≤ log(|z−Λ|/ρ(z)) + C`.
- **Status:** M09; rv6 (F6). The first blueprint draft claimed that the printed definition of the near cells fails
  (R-03). The missing factor `1/2π` in front of `∫dμ` is not an error (R-02).
- **TeX:** after l. 1545 add the two-line argument above.

### N-53 (G) — Theorem 17, p. 880: the prescribed zero
- **Printed** (l. 1493–1495): "The function `g` can be chosen so that, moreover, it vanishes on a prescribed
  `z₀ ∈ ℂ`." No proof is given.
- **Two proofs:**
  - in Lemma 15, put `z₀` among the nodes of its cell (a prescribed atom) and make the other nodes avoid it;
  - or move the zero of `g` nearest to `z₀` onto `z₀`, multiplying by `(z−z₀)/(z−σ)`, with constants depending only
    on `C_μ`.
- **Status:** M06; M09; rv5; rv6 (both routes valid).
- **Lean:** `theorem17` (comparator) includes `g(z₀) = 0`; `IsMultiplierWith.replace_zero`.
- **TeX:** before l. 1571 (end of the proof) add one of the two arguments.

### N-54 (G) — Theorem 18, proof, p. 882: the multiplier must avoid `η`
- **Printed** (l. 1584–1586): "Let `h` be a multiplier for `εφ` (constructed as in Theorem 17) with zero sequence `Σ`
  and such that `{η} ∪ Σ` is `ρ`-separated."
- **Gap:**
  - Theorem 17 does not provide this.
  - The construction allows it (free choice of the `m`-gons in Lemma 15), but uniformly in `η` this needs Lemma 15
    with avoidance of a given separated set.
  - §§7–8 need the same (N-135, N-142).
- **Status:** M09; rv6.
- **Lean:** `theorem17_strong` (avoidance of a separated `Λ₀`), `theorem18_strong`.

### N-55 (G) — Theorem 18, proof, p. 882: many zeros near every point
- **Printed** (l. 1587–1589): "It follows from the construction of the multiplier that for each `M ∈ ℕ` there exists
  `r > 0` such that `#(Σ ∩ B(λ,r)) ≳ M` for all `λ ∈ ℂ`."
- **Gap:** this needs an argument. Two possibilities:
  - the counting bound `n_Σ(λ, tρ(λ)) ≥ (1/2π)μ(D^{t−ε(t)}(λ))`, as in Lemma 37;
  - density of `Σ` and the sublinear growth of `ρ` (Lemma 2): the discs `D^R(x_i)`, `x_i = η + t_iρ(η)`,
    `t_{i+1} = 2t_i`, are disjoint for `t₁` large, and each contains a zero.
- Here `B(λ,r)` is the `d_φ`-ball of p. 870, so no change of notation is needed (R-14).
- **Status:** M09; rv6.
- **Lean:** `exists_countRho_ge`, `theorem17_counting`.

### N-56 (T) — Theorem 18, proof, p. 882: two slips
- **Printed:**
  - (l. 1586–1587) "In particular `|h(z)| ≃ e^{εφ(z)}d_φ(z,Σ)`";
  - (l. 1610–1612) "Let `ε > 0` be such that the balls `B(σ_i, ε)` and `B(η, ε)` are pairwise disjoint".
- **Correct:**
  - For a multiplier of `εφ` the right quantity is `d_{εφ}(z,Σ)`, which is comparable to `d_φ(z,Σ)` with constants
    depending on `ε`, because `ρ_{εφ} ≃_ε ρ_φ`.
  - `ε` already denotes the factor of `εφ`; rename the radius (`ε′`).
- **Status:** B36; M09; rv6.
- **TeX:** l. 1586: `d_\phi(z,\Sigma)` → `d_{\varepsilon\phi}(z,\Sigma)\simeq d_\phi(z,\Sigma)`; l. 1610–1635:
  `B(\sigma_i,\varepsilon)`, `B(\eta,\varepsilon)` → `B(\sigma_i,\varepsilon')`, `B(\eta,\varepsilon')`.

### N-57 (G) — Theorem 18, end of the proof, p. 882
- **Printed** (l. 1647): "This and Lemma 4(b) give the result."
- **Gap:**
  - Turning `(ρ(η)/|z−η|)^M` into `(1 + d_φ^m(z,η))^{−1}` uses the *upper* bound of Lemma 4(b), with `ρ(η)` (i.e.
    the symmetry of `d_φ`).
  - So `M` must exceed `m` times the upper exponent, which is wrong as printed (N-16): `M ≥ m/δ` is needed.
  - In the form `(1 + |z−η|/ρ(η))^{−m}` no conversion is needed and `M = m` suffices.
- **Status:** M09; rv6.
- **Lean:** `theorem18` (comparator; decay `(1 + (|z−η|/ρ(η))^m)^{−1}`).

### N-58 (S) — Theorem 18: the lower bound on `D^r(η)`
- **Context:** Theorem C (p. 884) and Lemma 27(c),(d) (p. 891) use `|P_η(z)| ≳ e^{ε(φ(z)−φ(η))}` on `D^r(η)`. They get
  it from Lemma 19(b), which needs a regularised `φ` and is misstated (N-60).
- **Simpler:** it follows from the construction.
  - On `D^r(η)`, `|h(z)| ≃ e^{εφ(z)}d(z,Σ)/ρ(z)`, all `σ_i` are at distance `≃ ρ(η)`, and `η` is at distance
    `≳ ρ(η)` from `Σ`.
  - So `|P_η| ≳ e^{ε(φ(z)−φ(η))}` for `r` small.
  - Alternatively, use the oscillation estimate of N-155.
- **Status:** M09; M07; rv6.
- **Lean:** `theorem18_strong`.
- **TeX:** l. 1578–1580: add to Theorem 18 "Moreover there is $r>0$ such that
  $|P_\eta(z)|\geq C^{-1}e^{\varepsilon(\phi(z)-\phi(\eta))}$ for $z\in D^r(\eta)$."

---

## 3.1 Pointwise estimates (pp. 883–884)

### N-59 (S) — Lemma 19, p. 883: constants
- In the printed (power) form, `C` depends on `p` as well as on `r`.
- In the root form `|f(z)|e^{−φ(z)} ≤ C(r)‖fe^{−φ}‖_{L^p(σ|D^r(z))}` the constant can be chosen independent of
  `p ∈ [1, ∞]` (`a^{1/p} ≤ max(1, a)`), and `p = ∞` is included.
- **Status:** M07; rv6.
- **Lean:** `lemma19a`, `lemma19a_pow`, `lemma19c`.

### N-60 (E) — Lemma 19(b), pp. 883–884: a factor `1/ρ(z)` is missing; three steps of the proof fail
- **Printed** (l. 1672–1674): `$|\nabla(|f|e^{-\phi})(z)|\leq C\bigl(\int_{D^r(z)}|f|^p e^{-p\phi} d\sigma \bigr)^{1/p}$`.
  Proof (l. 1690–1734):
  - "`|∂φ/∂ζ − ∂h_z/∂ζ| ≲ 1` on `D^r(z)`", via `\int_{D^r(z)} \frac{2r\rho(z)}{| \zeta-\eta|}\Delta\phi(\eta) \lesssim\frac 1{\rho(\zeta)}\int_{D^s(\zeta)}\frac{d m(\eta)}{|\zeta-\eta|}\simeq 1`;
  - (10) `|\nabla(fe^{-H_z})(z)|=|f'(z)-2f(z) h_z'(z)| \simeq |\nabla(|f|e^{-\phi})(z)|e^{\phi(z)}`;
  - the Cauchy formula on `|z−ζ| = ρ(z)`;
  - and the conclusion `|\nabla(fe^{-H_z})(z)| \lesssim \frac1{\rho(z)}(\int_{D^r(z)}|f|^p e^{-p\phi}d\sigma)^{1/p} e^{\phi(z)}`.
- **Correct statement:**
  `|∇(|f|e^{−φ})(z)| ≤ (C/ρ(z))(∫_{D^r(z)}|f|^pe^{−pφ}dσ)^{1/p}`. The proof ends with exactly this bound (p. 884).
- **Why:** without the factor the statement fails by scaling as `ρ → 0`. The uses need the factor: Lemma 27(a)
  (`1 ≲ |∇(·)||μ − λ|` must give `|μ − λ| ≳ ρ`) and the uniform radius `r` in Theorem C.
- **The proof** (B5):
  - The kernel bound `2rρ(z)/|ζ−η|` is dimensionally wrong. `|∂_ζG(ζ,η)| ≲ 1/|ζ−η|` for the Green function of a disc,
    hence `|∂φ − ∂h_z| ≲ 1/ρ(z)` on `D^r(z)`.
  - So (10) holds only up to an additive term:
    `|∇(|f|e^{−φ})(z)|e^{φ(z)} ≤ |f′(z) − 2f(z)h_z′(z)| + C|f(z)|/ρ(z)`, and part (a) controls the extra term.
  - The circle `|z−ζ| = ρ(z)` lies in `D^r(z)` only if `r > 1`; use radius `(r/2)ρ(z)`.
- **Status:** confirmed — B4, B5; M07; rv6; rv7 (S-1).
- **Lean:** not formalized as stated; replaced by the oscillation estimate (N-155).
- **TeX:**
  - l. 1673: `C\bigl(` → `\frac{C}{\rho(z)}\bigl(`;
  - l. 1691–1692: `\lesssim 1` → `\lesssim 1/\rho(z)`;
  - l. 1699, 1706: `\frac{2r\rho(z)}{| \zeta-\eta|}` → `\frac{C}{|\zeta-\eta|}`;
  - l. 1708–1709: `\frac 1{\rho(\zeta)}\int_{D^s(\zeta)}\frac{d m(\eta)}{|\zeta-\eta|}\simeq 1` →
    `\frac 1{\rho^2(\zeta)}\int_{D^s(\zeta)}\frac{d m(\eta)}{|\zeta-\eta|}\simeq\frac1{\rho(z)}`;
  - l. 1714–1715: replace `\simeq |\nabla(|f|e^{-\phi})(z)|e^{\phi(z)}` by the inequality with the additive term
    `C|f(z)|/\rho(z)`, bounded by (a);
  - l. 1719–1723: `|z-\zeta|=\rho(z)` → `|z-\zeta|=r\rho(z)/2`.

### N-61 (T) — Lemma 19(c), proof, p. 884
- **Printed** (l. 1681–1682, 1736): `H_z` has "`Re H_z = h_z`, where `h_z` is the harmonic function in `D^r(z)` given in
  Lemma 13"; "(c) As (a), using the subharmonicity of `|fe^{−H_z}|^p`."
- **Correct:** (c) averages over circles of radius `< sρ(z)`, so `H_z` must be holomorphic on `D^s(z)`: Lemma 13 is
  needed with `K = s`.
- **Status:** M07; rv6.
- **TeX:** l. 1736 → "(c) As (a), with $H_z$ given by Lemma~\ref{cota-disc} on $D^s(z)$, using the subharmonicity of
  $|fe^{-H_z}|^p$."

### N-163 (S) — Lemma 19(a) is the case `r = 0` of Lemma 19(c), pp. 883–884
- **Where:** l. 1666–1736. The paper proves (a) by the sub-mean value property on the disc `D^r(z)`, and (c) "as (a)",
  on the annulus `D^s(z) ∖ D^r(z)`.
- **Simpler:** prove the mean value bound once, on annuli. Let `G` be holomorphic near the closed disc
  `D̄(c,s)`, `0 ≤ r' < s`, and `U = D(c,s) ∖ D(c,r')`. Averaging the sub-mean value property over the circles of
  radii in `(r', s)` gives `|G(c)|^p|U| ≤ ∫_U|G|^p dm`. Then (a) is the case `r' = 0` (`D^0(z) = ∅`) of (c). Take
  `G = fe^{−H_z}` (Lemma 13 on `D^s(z)`, N-61) and use `σ ≥ ((1+s)ρ(z))^{−2}dm` on `D^s(z)`. Both parts follow with
  the constant `e^{A_s}max(1, (1+s)²/(π(s²−r²)))`, independent of `p` (N-59), where `A_s` is the constant of Lemma 13
  for `K = s`.
- **Status:** confirmed by the Lean proof (M07 §7.1, `enorm_le_eLpNorm_annulus_of_le`, `lemma19c`, `lemma19a`).

### N-62 (S) — Lemma 20, p. 884
- Holomorphy of `g` on `D(λ)` suffices (likewise holomorphy on `D^r(z)`, resp. `D^s(z)`, in Lemma 19).
- Any radius `s > 0` can replace `1`, with constant `C(s)`.
- **Status:** M07; rv6.
- **Lean:** `lemma20`, `lemma20_radius`.

---

## 3.2 Hörmander type estimates: Theorem C (pp. 867, 883–886)

### N-63 (G) — Theorem C: which norms
- **Printed** (l. 355–360 and 1768–1774): "There is a solution `u` to the equation `∂̄u = f` such that
  `$\| u e^{-\phi}\|_{L^p(\C)} \lesssim \| f e^{-\phi} \rho \|_{L^p(\C)}$` for any `1 ≤ p ≤ ∞`."
  - The introduction of §3 (p. 883, l. 1653–1656) announces "the estimates with norms `‖·‖_{F^p_φ}` on the solutions
    to the `∂̄` equation (Theorem C)".
  - Proposition 28 (p. 893, l. 2393–2400) applies Theorem C with `‖·‖_{F^p_{φ_{j_n}}}` norms, i.e. in `L^p(σ)`,
    `σ = ρ^{−2}dm`.
- **Gap:**
  - The `L^p(σ)` estimate is not a formal consequence of the `L^p(dm)` one. Changing `dm` to `dσ` on both sides
    replaces `φ` by the `p`-dependent weight `φ + (2/p)log ρ`, which needs Lemma 16 and is not uniform.
  - `L^p(dm)` does not control `L^p(σ)`, since `ρ` may decay like `|z|^{−η}`.
  - The same proof gives the `σ`-version: the operator is dominated by a positive kernel `k` (N-67), and the Schur
    test in `L^p(σ)` for `k(z,ζ)ρ(ζ)²` works, with the extra column estimate
    `ρ(z)^{−2} ≲ ρ(ζ)^{−2}(1 + |z−ζ|/ρ(ζ))^{2η}` (Lemma 2).
  - Moreover §4 applies Theorem C to the translated weights `φ_{j_n}` with one constant. That the constant depends only
    on `C_Δφ` (and, in the paper's proof, on the regularity constants) is implicit.
- **Status:** M10; M13 (S-6); rv6 (F1); rv7 (F1).
- **Lean:** `theoremC_sigma_uniform` (M10), alongside `theoremC`, `theoremC_uniform` (comparator).
- **TeX:** l. 358–359 and 1772–1773: after "for any $1\le p\le\infty$" add "; the same holds with $L^p(\C)$ replaced by
  $L^p(\C,d\sigma)$, and the constants depend only on the doubling constant of $\Delta\phi$".
  - *After refereeing the corrected TeX* (2026-11-05): the clause is kept (it is `theoremC_uniform`,
    `theoremC_sigma_uniform`), and it is justified where Proposition 28(a) uses it: "since
    $C_{\Delta\phi_{j_n}}=C_{\Delta\phi}$ and all the constants in the proofs of Sections 2 and 3 depend only on the
    doubling constant and on the auxiliary parameters of the statements; alternatively, by Lemma 22 and (11), if
    $\db u=f$ then $\tilde u=(u\circ\tau_x)e^{-H_x}$ solves $\db\tilde u=\rho(x)(f\circ\tau_x)e^{-H_x}$ for the
    weight $\phi_x$ with the same $L^p(\C,d\sigma)$ estimate as $u$ for $\phi$". The second argument (the
    `L^p(σ)` estimate is invariant under the scaled translations) is all that Proposition 28 needs.

### N-64 (G) — Theorem C, proof, p. 884: the lower bound for `P_η`
- **Printed** (l. 1777–1779): "By Lemma 19(b), there exists `r > 0` such that `|P_η(z)| ≳ e^{φ(z)−φ(η)}` on
  `D^r(η)`".
- **Gap:**
  - Lemma 19(b) needs the standing assumption of Remark 5 (`φ ∈ C^∞`, `Δφ ≃ ρ^{−2}`), and its statement lacks
    `1/ρ(z)` (N-60).
  - Theorem C is stated for every doubling `φ`.
  - Either regularise first (Theorem 14 changes `φ` by a bounded amount and `ρ` by a bounded factor, so the estimate
    changes by a constant), which the paper does not say, or use the lower bound of N-58.
- **Status:** M10; M07; rv6 (within the paper the use is legitimate under the standing assumption; the issue is the
  generality of the statement).
- **Lean:** `theoremC` takes the lower bound from `theorem18_strong`.
- **TeX:** l. 1778: `By Lemma~\ref{estimacio-puntual}(b)` → `By Theorem~\ref{weight}` (with the lower bound of N-58).

### N-65 (T) — Theorem C, proof, pp. 884–885: `m_λ` and the sign of the Cauchy kernel
- **Printed:**
  - (l. 1791) "an entire function `$m_\lambda(z)=P_\lambda(z) e^{-\phi(\lambda)}$` such that
    `|m_λ(z)| ≲ e^{φ(z)}/(d_φ^M(z,λ) + 1)`";
  - (l. 1797–1802) `u_\lambda(z)= m_\lambda(z) \frac 1\pi \int_{D^r(\lambda)}\frac{f_\lambda(\zeta)/m_\lambda(\zeta)}{\zeta -z}\, dm(\zeta)`,
    "Clearly `∂̄u_λ = f_λ`".
- **Correct:**
  - `m_λ = P_λe^{+φ(λ)}`. Both stated properties need it: `|m_λ| ≲ e^φ/(1 + d^M)`, and `|m_λ| ≳ e^φ` on `D^r(λ)`.
    Compare `f_z = c₀e^{φ(z)}P_z` in Lemma 21.
  - The kernel must be `1/(z−ζ)`: `∂̄_z(1/(π(z−ζ))) = δ_ζ`, so the printed formula gives `∂̄u_λ = −f_λ`. Harmless.
- **Status:** B6; M10; rv6 (both).
- **TeX:** l. 1791: `e^{-\phi(\lambda)}` → `e^{\phi(\lambda)}`; l. 1800: `{\zeta -z}` → `{z-\zeta}`.

### N-66 (G) — Theorem C, proof, p. 885: the case split
- **Printed** (l. 1810–1838): "Assume that `z ∈ D^r(λ)` … Then
  `|u_\lambda(z) e^{-\phi(z)}| \lesssim \int_{D^r(z)}\frac{|f(\zeta)|e^{-\phi(\zeta)}\rho(\zeta)}{\rho(z)|\zeta-z|}dm(\zeta)`
  … On the other hand, if `z ∉ D^r(λ)`
  `|u_\lambda(z) e^{-\phi(z)}| \lesssim d_\phi^{-M}(z,\lambda)\int_{D^{r}(\lambda)}\frac{|f(\zeta)| e^{-\phi(\zeta)}}{|\zeta-z|}dm(\zeta)\lesssim\frac{d_\phi^{-M}(z,\lambda)}{\rho^2(\lambda)}\int_{D^{r}(\lambda)}…`".
- **Gaps:**
  - The second step uses `|ζ − z| ≳ ρ(λ)` for `ζ ∈ D^r(λ)`, which is false for `z` just outside `D^r(λ)`.
  - The local case must be `z ∈ D^{2r}(λ)` (with `f_λ` supported in `D^r(λ)`), and there the integral is over
    `D^r(λ) = supp f_λ`, not `D^r(z)`.
  - The `L^∞` bound sums `|u_λ(z)|` over `λ`. In the local case this needs `#{λ : z ∈ D^{2r}(λ)}` to be bounded,
    which follows from the disjointness of the `D^{r/5}(λ)` and doubling; implicit.
- **Status:** B19; M10; rv6.
- **TeX:** l. 1810 and 1821: `D^r(\lambda)`, `D^{r}(\lambda)` → `D^{2r}(\lambda)`; l. 1812: `\int_{D^r(z)}` →
  `\int_{D^r(\lambda)}`; l. 1834–1835: the sum over `\lambda:z\notin D^{2r}(\lambda)`, plus "and the number of
  $\lambda$ with $z\in D^{2r}(\lambda)$ is bounded". After refereeing the corrected TeX: `K` is taken with
  `D^r(\lambda)\subset D^K(z)` as well, and in the `L^∞` display (l. 1834) `\int_{D^r(z)}` → `\int_{D^K(z)}`, which
  bounds the local integral over `D^r(λ)`.

### N-67 (S) — Theorem C, proof, p. 884: the Schur test instead of Marcinkiewicz
- **Printed** (l. 1804–1808): "As we have used a linear operator to construct `u` from the datum `f`, we only need to
  check … `L^∞` … and … `L¹` … The estimates for `1 < p < ∞` follow then by Marcinkiewicz interpolation theorem."
- **Remark:**
  - Valid as printed: the operator is linear and defined on `L¹ + L^∞`, and with strong-type endpoints Marcinkiewicz
    (or Riesz–Thorin) gives strong type `(p,p)`.
  - Simpler: the operator `f ↦ ue^{−φ}` is dominated by the positive operator `F ↦ ∫k(z,ζ)F(ζ)dm(ζ)`, with
    `F = |f|e^{−φ}ρ` and `k(z,ζ) = (1 + |z−ζ|/ρ(ζ))^{−M}/(|z−ζ|ρ(ζ))`.
  - Its row and column integrals are bounded (the column integral is exactly radial, `2π/(M−1)`).
  - The Schur test then gives every `p ∈ [1, ∞]` at once, with one solution `u`, and the `L^p(σ)` version of N-63.
  - A measurable partition (indicators of a disjoint cover) suffices instead of a smooth partition of unity, since `f`
    is only `L^p`.
- **Status:** M10; rv6. The first draft's criticism of Marcinkiewicz was refuted (R-04).
- **Lean:** `dbar_kernel_operator`, `lintegral_rhoKernel_le`, `lintegral_rhoKernel_sigma_le`.

---

## 3.3 Bergman kernel estimates (p. 886)

### N-68 (T) — Lemma 21, proof, p. 886
- **Printed** (l. 1909–1911): `|f_z(\zeta)|^2 e^{-2\phi(\zeta)} \rho^{-2}(\zeta)\leq\frac{c_0\; C}{1+d_\phi^{2m}(z,\zeta)}\Delta\phi(\zeta)`.
- **Correct:** `c_0^2C^2`, since `|f_z|² = c₀²e^{2φ(z)}|P_z|²`. Harmless, since `c₀` is small.
- **Status:** B37; M09; rv6.

### N-69 (S) — Lemma 21 and Remark 6 hold for every doubling weight
- The bound in Lemma 21 uses `ρ^{−2} ≃ Δφ`, the standing assumption of Remark 5. Integrating against `σ` directly (the
  `σ`-form of Lemma 5(b)) avoids it, so Lemma 21 and Remark 6 hold for every doubling weight.
- The constant of Remark 6 can be chosen independent of `p ∈ [1, ∞]`.
- For `p = ∞` the upper bound is immediate (Lemma 19(a) is stated for `p < ∞`).
- **Status:** M09; rv6.
- **Lean:** `remark6` (comparator), `remark6_uniform`.

---

## 3.4 Scaled translations and invariance (pp. 886–888)

### N-70 (T) — p. 886: the growth of the class `W_φ`
- **Printed** (l. 1938–1941): "there exists `η` such that `$\Delta\psi(z) \lesssim |z|^{2\eta}$` for all `ψ ∈ W_φ` of
  class `C²`".
- **Correct:** `(1 + |z|)^{2η}`, since the density is positive near `0`. The constant depends on the doubling
  constant, the constant in `Δψ ≃ ρ_ψ^{−2}` and the normalisation (ii); `η` depends only on the doubling constant.
- **Status:** M11; rv4.
- **Lean:** `exists_density_growth`.
- **TeX:** l. 1939: `|z|^{2\eta}` → `(1+|z|)^{2\eta}`.

### N-71 (T) — p. 886: the kernel `κ`
- **Printed** (l. 1945–1948): `\kappa (z,\zeta):=\frac 1{2\pi}[\log|1-\frac{z}{\zeta}| - \Re(P_q(\frac{z}{\zeta}))\chi_{\C\setminus D(0,1)}(\zeta)]`,
  "where `P_q` is the Taylor polynomial of degree `q` of `log(1+x)` around `x = 0`".
- **Correct:** the Taylor polynomial of `log(1−x)`, `P_q(x) = −Σ_{j=1}^q x^j/j`.
- **Why:** with `log(1+x)`, `log|1−w| − Re P_q(w) = −2Re w + O(|w|²)`. There is no cancellation, no decay
  `|κ| ≲ (R/|ζ|)^{q+1}`, and `K[f]` diverges.
- **Status:** B7; M11; M12 (W-2); rv1 (F8: the same sign error had crept into a blueprint description of the vendored
  kernel); rv4; rv7.
- **Lean:** `kappa` (with `logTaylor (q+1) (−x)`).
- **TeX:** l. 1948: `$\log(1+x)$` → `$\log(1-x)$`.

### N-72 (G) — pp. 886–887: `ΔK[f] = f` and the harmonicity of `h_x`
- **Printed** (l. 1953, 1964–1965): "This operator solves the Poisson equation, that is `ΔK[f] = f`"; "It is clear that
  `h_x` is harmonic."
- **Needed:**
  - `ΔK[f] = f` needs the growth bound of N-70 and `q > 2η + 1`: Fubini and `∫log|z−ζ|Δχ(z)dm(z) = 2πχ(ζ)`, the
    Taylor terms being harmonic in `z`.
  - Then `φ∘τ_x` and `φ_x` are continuous with the same distributional Laplacian, and their difference is harmonic by
    Weyl's lemma.
  - `H_x` exists because `ℂ` is simply connected.
- **Status:** M11; rv4.
- **Lean:** `integral_potK_mul_laplacian`, `isSubharmonicWeight_potK`, `exists_differentiable_re_eq`.
- **TeX (final audit):** "(it exists since $\C$ is simply connected)" after the definition of $H_x$.

### N-73 (S) — Lemmas 22(b) and 23 hold at every scale
- Only (11) is used, and the pull-back identity `ρ_{μ_{x,s}}(z) = ρ_μ(x + sz)/s` holds for every `s > 0` and every
  measure.
- The isometry holds for any weight `ψ` and any entire `H` with `Re H = φ∘τ − ψ`.
- **Status:** M11; rv4.
- **Lean:** `lemma22b`, `lemma23a_with`, `lemma23b_sampling_with`, `lemma23b_interpolating_with`.

---

## 3.5 Weak limits (pp. 888–891)

### N-74 (T) — Definition 6, p. 888
- **Printed** (l. 2077–2079): "`[Q, R]` denotes the Fréchet distance between `Q` and `R`".
- **Correct:** the Hausdorff distance (the Fréchet distance is a distance between curves).
- With the Hausdorff distance, compactwise convergence is equivalent to the pointwise form used later: points of
  `Q* ∩ K` are limits of points of `Q_j`, and limit points of the `Q_j` lie in `Q*`.
- **Status:** M12 (W-1); rv7.
- **Lean:** `definition6_iff`.
- **TeX:** l. 2079: `Fr\'echet` → `Hausdorff`.

### N-75 (T) — Lemma 24, proof, p. 889: the exponent
- **Printed** (l. 2136, 2142): `|\kappa (z,\zeta)| \lesssim (\frac{R}{|\zeta|})^q` and
  `I_1 \lesssim \int_{|\zeta|>t} (\frac{R}{|\zeta|})^q |\zeta|^{2\eta} dm(\zeta)`.
- **Correct:** exponent `q + 1`. The Taylor remainder of order `q` is `O(|z/ζ|^{q+1})`.
- **Why:** with the exponent `q`, `I₁ < ∞` needs `q > 2η + 2`, while only `q > 2η + 1` is assumed (p. 886). With `q + 1`
  the assumption is exactly right.
- **Status:** B8; M11; M12 (W-3); rv4; rv7.
- **Lean:** `abs_kappa_le`, `integrable_kappa_mul`.
- **TeX:** l. 2136, 2142: `^q` → `^{q+1}`.

### N-76 (T) — Lemma 24, proof, p. 889: the integral `I₂`
- **Printed** (l. 2159–2161): "Take `C(t)` such that `$ \int_{D(0,t)}|\log| z-\zeta / \zeta\|dm(\zeta) \leq C(t)$`".
- **Correct:** `\int_{D(0,1)}\bigl|\log\bigl|\frac{z-\zeta}{\zeta}\bigr|\bigr|\,dm(\zeta)\le C(R)` for `z ∈ D(0,R)`.
  The term `log|1 − z/ζ|` on `1 ≤ |ζ| ≤ t` is missing from the bound of `I₂`. It is `≤ |log|z−ζ|| + log t`,
  integrable uniformly in `z ∈ D(0,R)`; harmless.
- **Status:** B38; M12 (W-4); rv7.

### N-77 (G) — Lemma 24, end of the proof, pp. 889–890
- **Printed** (l. 2164–2171): "We know that the sequence of distance functions `d_{φ_{x_n}}` has a subsequence
  converging to `d_{φ*}` … Moreover, by Lemma 4, they are equicontinuous on compact sets."
- **Remark:**
  - The paragraph is not needed. The locally uniform convergence `ρ_{x_n} → ρ*` follows from the convergence of the
    densities, as the proof says two paragraphs earlier, with no extraction.
  - The equicontinuity of the `ρ_{x_n}` is the Lipschitz bound (6), not Lemma 4.
- **Status:** M12 (W-5); rv7.
- **Lean:** `tendstoLocallyUniformly_massRadius`.
- **TeX:** delete l. 2164–2171, or replace "by Lemma~\ref{distance}" with "by \eqref{lipschitz}".

### N-78 (T) — Corollary 25, p. 890
- **Printed** (l. 2175): "`Λ` a `ρ`-separated subsequence". **Correct:** "sequence".
- **Status:** M12 (W-7); rv7.

### N-79 (S) — Lemma 26, p. 890
- The proof gives `D⁺_{Δφ*}(Λ*) ≤ D⁺_{Δφ}(Λ)` and `D⁻_{Δφ*}(Λ*) ≥ D⁻_{Δφ}(Λ)`, from which (a) and (b) follow at once.
- `ε(r) = 1` suffices in Lemma 11.
- **Status:** M12 (W-9); rv7.
- **Lean:** `lemma26_upperDensity_le`, `lemma26_lowerDensity_le`, `lemma26a`, `lemma26b`.

---

## 4. Lemma 27 (pp. 891–892)

### N-80 (G) — Lemma 27(a), p. 891
- **Printed** (l. 2265–2276): "`1 = ||f(λ)|e^{−φ(λ)} − |f(μ)|e^{−φ(μ)}| ≲ |∇(|f|e^{−φ})(ζ)||μ − λ|`. The result follows
  then from Lemma 19(b)."
- **Gap:**
  - The step uses Lemma 19(b), which needs a regularised `φ` and whose statement lacks `1/ρ`. With the factor of N-60
    the argument works: `1 ≲ |μ−λ|/ρ`.
  - A gradient-free alternative: Lemma 19(c) or Lemma 20 applied to `f/(z−μ)`, or the oscillation estimate.
- **Status:** M13 (S-1); rv7.
- **Lean:** `lemma27a`, `lemma27a_uniform`.

### N-81 (G) — Lemma 27(b), p. 891
- **Printed** (l. 2278–2283): "As in the proof of [Beu, Theorem 2, p. 344], using here Lemma 19(b) instead of
  Bernstein's theorem, we get `|1/L(Λ) − 1/L(Λ′)| ≤ C[Λ, Λ′]`."
- **Gap:** for `p < ∞` the argument needs the bounded overlap of the discs `D(λ)`, `λ ∈ Λ`, which comes from (c). So
  (b) must be proved after (c).
- *After refereeing the corrected TeX* (2026-11-05): with the factor `1/ρ` of N-60 the argument bounds the
  oscillation of `|f|e^{−φ}` between `λ` and `λ′` by `|λ − λ′|/ρ(λ)`. So `[Λ, Λ′]` must be the Hausdorff distance
  with respect to `d_φ`, not the Euclidean one of Definition 6 (as in M13 §4.7). **TeX:** after the display add "Here
  $[\Lambda,\Lambda']$ denotes the Hausdorff distance with respect to $d_\phi$ (not the Euclidean one of
  Section~\ref{weak-limits}): by Lemma~\ref{distance}(a) and Lemma~\ref{estimacio-puntual}(b), the oscillation of
  $|f|e^{-\phi}$ between $\lambda$ and a nearby $\lambda'$ is controlled by $|\lambda-\lambda'|/\rho(\lambda)$."
- **Status:** M13 (S-2); rv7.
- **Lean:** `lemma27b` (M13 §4.7).

### N-82 (T) — Lemma 27(c), p. 891
- **Printed** (l. 2286–2295): `$\#(D^\eta(z)\cap \Lambda)\leq M$`; `$f_z(\zeta)=e^\phi(z) P_z(\zeta)$`;
  `$|f_z(\zeta)| \gtrsim e^\phi(\zeta)$`; `\#(D^r(z)\cap \Lambda) \leq \|f_z|\Lambda\|_{\ellpa(\Lambda)} \leq CL_{\phi}^{p}(\Lambda)`.
- **Correct:** `D^r(z)` (`η` is undefined); `e^{\phi(z)}P_z(\zeta)`; `e^{\phi(\zeta)}`;
  `\#(D^r(z)\cap\Lambda)\lesssim\|f_z|\Lambda\|^p_{\ellpa(\Lambda)}\le(CL^p_\phi(\Lambda))^p`.
- **Status:** B39; M13 (S-3); rv7.

### N-83 (G) — Lemma 27(c), p. 891
- **Gaps:**
  - "It is enough to show that there exist `r > 0` and `M` such that `#(D^r(z) ∩ Λ) ≤ M`": the reduction (bounded
    counts in `ρ`-discs ⇒ finite union of `ρ`-separated sequences) is a colouring argument, omitted. Use a greedy
    colouring along an enumeration; `Λ` is countable since it is locally finite.
  - "for `r` small enough `|f_z(ζ)| ≳ e^{φ(ζ)}` in `D^r(z)`" needs the lower bound of the peak functions (N-58) or the
    oscillation estimate.
- **Status:** M13 (S-4); rv7. The formal proof replaces the colouring by a simpler argument (N-164).
- **Lean:** `lemma27c_count`, `lemma27c`.

### N-164 (S) — Lemma 27(c), p. 891: iterated maximal separated subsets instead of a colouring
- **Where:** the reduction in (c) (l. 2286–2288, see N-83): "`#(D^r(z) ∩ Λ) ≤ M` for all `z`" implies that `Λ` is a
  finite union of `ρ`-separated sequences. The paper omits it; N-83 proposes a greedy colouring along an enumeration
  of `Λ`, which needs `Λ` countable.
- **Simpler:** let `δ' = r/(1+r)`, `R₀ = Λ`, and `R_{k+1} = R_k ∖ M(R_k)`, with `M(T)` a maximal `δ'`-separated subset
  of `T` (Zorn's lemma).
  - If `a ∈ R_N`, then by maximality each `M(R_k)`, `k < N`, contains a point `b_k` with
    `|a − b_k| < δ' max(ρ(a), ρ(b_k))`, hence `b_k ∈ D^r(a)` (Lipschitz bound (6)).
  - The `b_k` are distinct, since the `M(R_k)` are disjoint, and none of them is `a`. So `#(Λ ∩ D^r(a)) ≥ N + 1`.
  - With `N` the bound on `#(Λ ∩ D^r(a))`, this is impossible, so `R_N = ∅` and `Λ = M(R_0) ∪ … ∪ M(R_{N−1})`, a
    union of `N` separated sequences. No enumeration and no countability argument are needed.
- **Status:** confirmed by the Lean proof (M13 §8.1, `lemma27c`).

### N-84 (S) — Lemma 27(d), pp. 891–892
- Corollary 7 gives the tail estimate directly, without Lemma 9 and Remark 2.
- With Lemma 5(b) in `σ`-form no regularity is needed.
- **Status:** M13 (S-5); rv7.
- **Lean:** `lemma27d`.

---

## 4.1 Weak limits and interpolating and sampling sequences (pp. 892–894)

### N-85 (G) — Proposition 28(a), pp. 892–893: three gaps
1. "From `‖u_n|Λ̃‖ ≤ ‖u_n‖ ≤ ε_n` (by Lemma 19 for the case `p < ∞`, since `u` is holomorphic in `D_n ∪ (ℂ ∖ D̃_n)`)"
   (l. 2421–2425). The discs around points of `Λ̃` near `∂D_n` or `∂D̃_n` leave the region of holomorphy. The regions
   must be shrunk, and the annulus where `G_n` is estimated enlarged.
2. Only the upper sampling inequality for `Λ*` is proved. The lower one follows from the Bessel inequality, since
   `Λ*` is `ρ*`-separated (Corollary 25).
3. For `p = ∞` the argument (`‖f_n|D_n‖ ≥ 1 − ε_n`, l. 2356–2358; smallness of `f_n` on the annulus `D̃_n ∖ D_n`)
   fails. For `p = ∞` no smallness on the annulus is needed: uniform continuity on the compact `D̃_n` and compactwise
   convergence control `f_n` on `Λ_j`.
- **Status:** M13 (S-7, S-8, S-9); rv7.
- **Lean:** `exists_approx_of_tendstoWeak`, `isSampling_of_tendstoWeak`, `proposition28a`.

### N-86 (T) — Proposition 28(b), pp. 893–894
- **Printed:** (l. 2447–2449) "let `$v \in \ellpa(\Lambda^*)$` with `$\|v\|_{\ellpa(\Lambda^*)} \leq 1$`"; (l. 2494)
  "The entire function `$G_n=f_n\bar\partial(\mathcal X_n)-u_n$`".
- **Correct:**
  - `\ell^p_{\phi^*}(\Lambda^*)`: (b) proves `Λ* ∈ Int F^p_{φ*}`, so the data live in the space of the limit weight.
  - `G_n=f_n\mathcal X_n-u_n`: `∂̄u_n = f_n∂̄X_n`, and the next line uses `X_n = 1` on `D_n`.
- **Status:** B12, B13; M13 (S-10, S-11); rv7.

### N-87 (S) — Proposition 28(b) without cut-off and without Theorem C
- The interpolants `f_n ∈ F^p_{φ_{j_n}}` (`‖f_n‖ ≤ 2M`) converge, by normal families for converging weights, to
  `G ∈ F^p_{φ*}` with `‖G‖ ≤ liminf‖f_n‖` (Fatou), and `G` interpolates `v`. Neither the cut-off, nor Theorem C, nor
  (14) is needed.
- This also shows `M(Λ*) ≤ M(Λ)`.
- The hypothesis "`Λ` `ρ`-separated" is automatic in (b), by Lemma 27(a).
- **Status:** M13 (S-12, S-13); rv7.
- **Lean:** `isInterpolatingWith_of_tendstoWeak`, `proposition28b`.

### N-88 (G) — Lemma 29, p. 894: the translations of `(1+ε_n)φ`
- **Printed** (l. 2528–2531): "Denote `ψ_n = (1+ε_n)φ`. Let `$\Lambda_n=(\tau_{z_n}^{\psi_n})^{-1}(\Lambda)$` and
  `$g_n=T_{z_n}^{\psi_n} f_n$`. Then, denoting `$\psi_{n,z_n} =(1+\varepsilon_n)\phi_{z_n}$`, we have …"
- **Gap:**
  - `τ^{ψ_n}_{z_n}` uses the scale `ρ_{ψ_n}(z_n) = ρ_{(1+ε_n)μ}(z_n) ≠ ρ_φ(z_n)`.
  - So the translate of `ψ_n` is not `(1+ε_n)φ_{z_n}`, and the limit is not obviously in `W(Λ, φ)`, which is defined
    with the `τ^φ` translations.
- **Fix:** translate with `τ^φ_{z_n}` (scale `ρ_φ(z_n)`) and use the harmonic part `(1+ε_n)H_{z_n}`:
  `g_n = (f_n∘τ^φ_{z_n})e^{−(1+ε_n)H_{z_n}}`.
  - By linearity of `K`, the translated weight is exactly `(1+ε_n)φ_{z_n}`.
  - Lemma 22(b) at this scale gives the isometry `F^∞_{ψ_n} → F^∞_{(1+ε_n)φ_{z_n}}`.
  - The printed route can also be rescued, since `ρ_{(1+ε)μ}/ρ_μ → 1` uniformly as `ε → 0`.
- The same issue, in a worse form, occurs in Theorem 36(b) (N-108).
- **Status:** M13 (S-15); M11; rv4 (classification G confirmed); rv7.
- **Lean:** `lemma29`, `translatedWeight_const_mul`, `pullback_smul`.
- **TeX:** l. 2529–2531: `$\Lambda_n=(\tau_{z_n}^{\psi_n})^{-1}(\Lambda)$ and $g_n=T_{z_n}^{\psi_n} f_n$` →
  `$\Lambda_n=(\tau_{z_n}^{\phi})^{-1}(\Lambda)$ and $g_n=(f_n\circ\tau^\phi_{z_n})e^{-(1+\varepsilon_n)H_{z_n}}$`,
  adding "which is an isometry from $\calf^\infty_{\psi_n}$ onto $\calf^\infty_{\psi_{n,z_n}}$".

### N-89 (G) — Corollary 30, p. 894: no proof
- **Printed** (l. 2545–2552): the statement only; no proof follows.
- **Correct:**
  - (⇒) is Proposition 28(a): a sampling sequence is a uniqueness set.
  - (⇐) does not follow from Lemma 29, which gives `Samp F^∞_{(1+ε)φ}`, not `Samp F^∞_φ`. One needs step (c) of
    Theorem 36 or, more simply, the proof of Lemma 29 with the weights `(1+ε_n)φ` replaced by `φ`. (Setting
    `ε_n = 0` literally would also kill the smallness `‖f_n|Λ‖ ≤ ε_n`.)
- **Status:** M13 (S-16); rv7. The absence of a proof was noted while compiling.
- **Lean:** `corollary30`, `exists_isWeakLimit_not_isUniquenessSet`.
- **TeX:** after l. 2552 add "\begin{proof} (⇒) is Proposition~\ref{weak_stability}(a). (⇐) is the proof of Lemma 29
  with the weights $(1+\varepsilon_n)\phi$ replaced by $\phi$. \end{proof}" (wording corrected after refereeing the
  corrected TeX; it said "with $\varepsilon_n=0$").

---

## 4.2 Non-existence of simultaneously sampling and interpolating sequences (pp. 894–897)

### N-90 (G) — Theorem 31, proof, pp. 894–895: the function `F` need not exist
- **Printed** (l. 2573–2578): "Consider the function
  `F(z)=\sum_{\lambda\in\Lambda\setminus\lambda^*}\rho(\lambda)\frac{g(z)(z-\lambda^*)}{(z-\lambda)\overline{(\lambda^*-\lambda)}}`.
  The sampling inequality shows that `F ∈ F^p_φ`."
- **Gap:**
  - The series is not shown to converge, and the sampling inequality applies only to functions already known to be
    in `F^p_φ`.
  - Its convergence is the point at issue: `F′(λ*) = Σρ(λ)/|λ−λ*|²` is the quantity (15) to be bounded.
  - For example, for `φ = |z|²` and a separated `Λ` of positive density, the terms are `≈ ρ²/|λ|²` and the series
    diverges logarithmically.
  - For growing `ρ` the series may converge for each `λ*`, but its convergence and the termwise derivative are never
    justified.
- **Fix:** use the finite partial sums `F_E`, `E ⊂ Λ ∖ {λ*}` finite. Every estimate is uniform in `E`, and
  `F_E′(λ*) = Σ_{λ∈E}ρ(λ)/|λ−λ*|²` gives (15) in the limit.
- **Status:** M13 (S-17, classified E/G there); rv7 ("confirmed, with nuance").
- **Lean:** `sum_massRadius_mul_div_sq_le`.
- **TeX:** l. 2573–2578: sum over a finite $E\subset\Lambda\setminus\{\lambda^*\}$; "The sampling inequality shows
  that $F\in\Fpa$" → "Clearly $F\in\Fpa$"; at the end of the argument (l. 2605) add "with constants independent of $E$;
  letting $E$ increase gives (15)".

### N-91 (T) — Theorem 31, proof, pp. 894–895
- **Printed:** (l. 2571–2572) `$\|g\|_{\Fpa}\lesssim e^{-p\phi(\lambda^*)}$`; (l. 2595–2598)
  `\int_{D(\lambda)} |F|^p e^{-p\phi} d\sigma \lesssim e^{-p\phi(\lambda^*)}(\lambda^*)`.
- **Correct:**
  - `e^{-\phi(\lambda^*)}`: interpolating `δ_{λ*}`; two lines later the `p`-th power form is used.
  - `\int_{D(\lambda^*)} |F|^p e^{-p\phi}d\sigma \lesssim e^{-p\phi(\lambda^*)}`: Lemma 20 is applied at `λ*`.
- **Status:** B40, B41; M13 (S-18, S-19); rv7.

### N-92 (G) — Theorem 31, end of the proof, p. 895
- **Printed** (l. 2618–2634): "We may now finish by taking a big disk `D(0,M)` and `λ*_M ∈ D(0,M)` in such a way that
  `ρ(λ*_M) ≥ ρ(λ)` for all `λ ∈ Λ ∩ D(0,M)`. In this case
  `\int_{D(0,M)\setminus D^{r_0}(\lambda_M^*)}\frac{dm(z)}{1+|z-\lambda_M^*|^2}\lesssim\sum_{\lambda\notin D^{r_0}(\lambda^*)}\int_{D^r(\lambda)}…`
  … This is a contradiction, since `lim ρ(λ*_M)/M = 0` and the left hand side … tends to `∞`."
- **Gap:**
  - The sum must run over all `λ` whose discs `D^r(λ)` meet `D(0,M)`, some of them outside `D(0,M)`.
  - So the maximal `ρ` must be taken over `A_M = {λ : D^r(λ) ∩ D(0,M) ≠ ∅}` (a finite set).
  - Then `ρ(λ*_M) = O(M^β)`, `β < 1` (Corollary 3 and (5)), and `λ*_M` lies within `rρ(λ*_M) = o(M)` of `D(0,M)`.
    This makes the left side `≳ log(M/ρ(λ*_M)) → ∞`.
  - The summation index is `λ ∉ D^{r₀}(λ*_M)` (B42).
  - The denominator `1 + |z−λ*|²` can be replaced by the scale-invariant `|z−λ*|²`.
- **Status:** B42; M13 (S-20); rv7 (fix verified).
- **Lean:** `exists_sum_massRadius_mul_div_sq_gt`.
- **TeX:** l. 2618–2621: "$\lambda_M^*\in D(0,M)$ in such a way that $\rho(\lambda_M^*)\ge\rho(\lambda)$ for all
  $\lambda\in\Lambda\cap D(0,M)$" → "$\lambda_M^*\in A_M:=\{\lambda\in\Lambda : D^r(\lambda)\cap D(0,M)\neq\emptyset\}$
  with $\rho(\lambda_M^*)\ge\rho(\lambda)$ for all $\lambda\in A_M$"; l. 2628: `\lambda\notin D^{r_0}(\lambda^*)` →
  `\lambda\notin D^{r_0}(\lambda_M^*)`. After refereeing the corrected TeX: both `\lesssim` of that display get
  `1+`, since the discs `D^r(λ)` with `λ ∈ D^{r₀}(λ*_M)` also cover `D(0,M) ∖ D^{r₀}(λ*_M)`; they are boundedly many
  and each contributes `O(1)` (harmless, the left side tends to `∞`).
- **TeX (gap 1, final audit):** the middle sum of the last display runs over $\lambda\in A_M$ (was $\lambda\in\Lambda$).

### N-93 (S) — Theorem 31 for `p = ∞`
- **Printed** (l. 2605–2606): "The obvious modifications give (15) in the case `p = ∞`."
- **Remark:**
  - With the finite sums `F_E` of N-90 the proof is literally the same for `p = ∞` (sup norms, Lemma 20 for `p = ∞`).
  - A reduction to `p = 2` through Theorems 35 and 36 would be circular: Theorem 36 uses Corollary 32, which uses
    Theorem 31.
- **Status:** M13 (S-21); rv7.
- **Lean:** `theorem31` (comparator).

### N-165 (S) — Theorem 31, end of the proof, p. 895: dyadic area counting instead of the integral
- **Where:** l. 2610–2636. The paper bounds `∫_{D^r(λ)∖D^{r₀}(λ*)} dm(z)/(1+|z−λ*|²)` by `ρ²(λ)/|λ−λ*|²`, covers
  `D(0,M)` by the discs `D^r(λ)`, and compares `Σ_λ ρ(λ)ρ(λ*_M)/|λ−λ*_M|²` with
  `∫_{D(0,M)∖D^{r₀}(λ*_M)} dm(z)/(1+|z−λ*_M|²) ≳ log(M/ρ(λ*_M))` (with the corrections of N-92).
- **Simpler, without integrals:** let `ρ* = ρ(λ*_M)`, and `w ∈ D(0,M)` with `|w − λ*_M| < rρ*` (`λ*_M ∈ A_M`,
  N-92). For each scale `t` with `16rρ* ≤ t ≤ M`:
  - The disc `D(c, t/2)`, `c = (1 − t/2M)w`, lies in `D(0,M) ∩ D(w, t)`. Its part outside `D(w, t/4)` has area
    `≥ 3πt²/16`.
  - That part is covered by the discs `D^r(λ)`, `λ ∈ A_M`. Those that meet it have `rρ(λ) ≤ rρ* ≤ t/16` and
    `t/8 ≤ |λ − λ*_M| < 2t`. Comparing areas gives `Σ_{t/8≤|λ−λ*_M|<2t} ρ(λ)ρ*/|λ−λ*_M|² ≥ 3/(64r²)`.
  - The scales `t_k = 16^k·16rρ*` give disjoint ranges `[t_k/8, 2t_k)`, and there are `≳ log(M/ρ*)` of them below
    `M`. So the sum (15) is `≳ r^{−2}log(M/ρ*) → ∞`, a contradiction.
- **Status:** confirmed by the Lean proof (M13 §8.2, `exists_sum_massRadius_mul_div_sq_gt`, `theorem31`).

### N-94 (T) — Corollary 32, proof, p. 896
- **Printed:** (l. 2647) `$\|f|_{\Lambda'}\|_{\ellpa}\le 1/n$`; (l. 2650–2652) "`$g_\mu(z) = f(z)(z-\lambda)/(z-\mu)^k$`
  where `k` is the multiplicity of `f` at `μ`".
- **Correct:**
  - `\|f_n|_{\Lambda'}\|_{\ellpa}\le 1/n`: the limit `f` is introduced later.
  - `k` must be the multiplicity of `f(z)(z−λ)` at `μ` (equivalently `g_λ = f`). As written, `k = 0` at `μ = λ`, so
    `g_λ(λ) = 0` and `h = Σv_λg_λ/g_λ(λ)` is undefined.
- **Status:** B15, B43; M13 (S-23); rv7; confirmed by the Lean proof (M13 §8.2, `corollary32`). With the corrected
  `k`, one formula `g_μ(z) = f(z)(z−λ)/(z−μ)^k` serves every `μ ∈ Λ`, including the deleted point `λ` (there
  `k = 1`, since `f(λ) ≠ 0`). `k ≥ 1` always, and `g_μ(μ) ≠ 0`. This is exactly the construction of the formal proof.
- **TeX:** l. 2647: `f|_{\Lambda'}` → `f_n|_{\Lambda'}`; l. 2651: "multiplicity of $f$ at $\mu$" → "multiplicity of
  $f(z)(z-\lambda)$ at $\mu$".

### N-95 (G) — Corollary 32, proof, p. 896: the series `h`
- **Printed** (l. 2655–2662): "Since `Λ` is sampling `h = Σ_Λ v_λ g_λ(z)/g_λ(λ) ∈ F^p_φ` and it interpolates the
  values `v`."
- **Gap:** the convergence of the series is not justified; for `p = ∞` the tails need not tend to `0`.
- **Fix:**
  - the finite partial sums are bounded in `F^p` by the sampling inequality;
  - normal families give a limit `h` that interpolates `v`;
  - `Λ ∖ {λ}` is contained in the zero set of `f ≢ 0`, so `Λ` is countable and can be exhausted by finite sets.
- **Status:** M13 (S-24); rv7.
- **Lean:** `corollary32`.

### N-96 (G) — p. 896: positivity of `σ`
- **Printed** (l. 2675–2677): "`Λ` is not a uniqueness sequence, otherwise `Λ` would be also sampling".
- **Gap:** interpolating plus uniqueness implies sampling, but this needs:
  - the interpolation constant: the interpolant of `f|Λ` with norm `≤ M‖f|Λ‖` is `f` itself;
  - the Bessel inequality, for the left inequality.
- **Status:** M13 (S-25); rv7.
- **Lean:** `isSampling_of_isInterpolating_of_isUniquenessSet`.

### N-97 (G) — Lemma 33, proof, p. 896: Beurling's bound for `p < ∞`
- **Printed** (l. 2692–2696): "As in the proof of [Beu, Lemma 4, p. 353], we have
  `M^{p}_{\phi}(\Lambda \cup\{z\})\leq \frac{1+2 M^{p}_{\phi}(\Lambda)}{\sigma_{\phi}^{p}(z,\Lambda)}`."
- **Gap:**
  - Beurling's argument uses `|f(z)|e^{−φ(z)} ≤ ‖f‖` (and then also `σ ≤ 1`), which holds for `p = ∞` only.
  - For `p < ∞` it gives `M(Λ ∪ {z}) ≤ M(Λ) + (1 + C₀M(Λ))/σ(z,Λ)`, with `C₀` the norm of the point evaluation
    (Lemma 19(a)). This is qualitatively the same and is all Lemma 33 needs.
  - The printed bound for `p < ∞` is not shown to be false, only unproved (R-10).
- **Status:** M13 (S-26, rephrased after rv7); rv7.
- **Lean:** `beurling_insert`.
- **TeX:** l. 2694–2695: the right side → `M^p_\phi(\Lambda)+\frac{1+C_0 M^{p}_{\phi}(\Lambda)}{\sigma_{\phi}^{p}(z,\Lambda)}`,
  adding "where $C_0$ is such that $|f(z)|e^{-\phi(z)}\leq C_0\|f\|_{\Fpa}$ for all $f\in\Fpa$ and $z\in\C$
  (Lemma~\ref{estimacio-puntual}(a)); $C_0=1$ for $p=\infty$". (After refereeing the corrected TeX: `C₀` is the norm
  of the point evaluation; Lemma 19(a) is stated for `|f|^p`, so `C₀ = C^{1/p}`, not its constant `C`.)

### N-98 (E, degenerate) — Lemma 33, statement, p. 896
- **Printed** (l. 2686–2689): "for all `ε > 0` there exists `C > 0` such that `d_φ(Λ, z) ≥ ε` implies
  `$M^{p}_{\phi}(\Lambda \cup\{z\}) \leq C M^{p}_{\phi}(\Lambda)$`."
- **Why false:** for `Λ = ∅`, which is interpolating with `M(∅) = 0`, while `M({z}) > 0`.
- **Correct:** `M(Λ ∪ {z}) ≤ C(1 + M(Λ))`. For nonempty `Λ`, `M(Λ) ≥ c > 0` (Remark 6), so the two forms are
  equivalent.
- **Status:** M13 (S-27); rv7.
- **Lean:** `lemma33`.
- **TeX:** l. 2689: `\leq C M^{p}_{\phi}(\Lambda)` → `\leq C (1+M^{p}_{\phi}(\Lambda))`.

### N-99 (T) — Lemma 33, proof, p. 896
- **Printed** (l. 2704): `(see Section~\ref{translations})`, printed "(see section 22)". `translations` labels
  Lemma 22; there is no section 22.
- **Correct:** `(see Section~\ref{invariance})`, i.e. §3.4.
- **Status:** B44; M13 (S-28); rv7.

### N-100 (G) — Lemma 33, proof, p. 897
- **Printed** (l. 2711–2713): "By Proposition 28, `Λ* ∪ {0} ∈ Int F^p_{φ*}`".
- **Gap:**
  - Proposition 28 gives `Λ* ∈ Int F^p_{φ*}`.
  - The point `0` is then added by the first part of Lemma 33 for the limit weight `φ*`, which uses Theorem 31 for
    `φ*`.
  - This needs `0 ∉ Λ*`: `|λ| ≥ ε` on `Λ_n` passes to the limit.
- **Status:** M13 (S-29); rv7.
- **Lean:** `lemma33_beurlingSigma`, `isInterpolating_insert`.
- **TeX:** l. 2712–2713 → "By Proposition~\ref{weak_stability}, $\Lambda^*\in\Int\mathcal F^p_{\phi^*}$; since
  $0\notin\Lambda^*$, the first part of the lemma for $\phi^*$ gives $\Lambda^*\cup\{0\}\in\Int\mathcal F^p_{\phi^*}$".

### N-166 (S) — Lemma 33, proof, pp. 896–897: one approximant suffices
- **Where:** l. 2714–2738. From `f ∈ F^p_{φ*}` with `f|Λ* = 0`, `|f(0)| = 1`, the paper builds approximants `f_n` with
  `‖f_n|Λ_n‖ ≤ ε_n`, `ε_n ↓ 0` "as in the proof of Proposition 28". It then corrects them by interpolants `g_n` with
  `‖g_n‖ ≤ ε_nM(Λ)` and gets the contradiction from `|g_n(0)| ≲ ε_n → 0`.
- **Simpler:** one tolerance `η > 0`, fixed in advance, suffices. Choose `η` with `C₀ηM(Λ) ≤ c/2`, `C₀` the constant
  of Lemma 19(a). Then for every large `n` one approximant with `‖f_n|Λ_n‖ ≤ η` gives `h_n = f_n − g_n` with
  `h_n|Λ_n = 0`, `‖h_n‖ ≤ C + ηM(Λ)` and `|h_n(0)| ≥ c/2`. So `σ(0,Λ_n)` is bounded below for all large `n`, against
  `σ(0,Λ_n) ≤ 1/n`. No sequence `ε_n → 0` and no further extraction are needed.
- The same argument, run with sets `Λ_n` that vary with `n` (uniformly separated and interpolating with a common
  constant), gives the uniform version of Lemma 33 that Lemma 45 needs (N-144).
- **Status:** confirmed by the Lean proof (M13 §8.2, `lemma33_beurlingSigma`, `lemma33_uniform`).

---

## 4.3 Inclusions between spaces of interpolating sequences (pp. 897–898)

### N-101 (S) — Lemma 34(b),(d) and Theorem 35 for every doubling weight
- The proofs integrate `Δφ(z)/(1 + d^m_φ(z,λ))`, i.e. they use `ρ^{−2} ≃ Δφ`, which holds for regularised weights.
  With the `σ`-form of Lemma 5(b) no regularity is needed, so Lemma 34 and Theorem 35 hold for every doubling weight.
- The "Jensen's inequality" step in (d) (l. 2836–2849) is correct: with `b_λ = (1 + d^m(z,λ))^{−1}` and
  `B = Σb_λ ≤ C` (Lemma 6), `(Σa_λb_λ)^p ≤ B^{p−1}Σa_λ^pb_λ`. It needs `Λ` separated (Lemma 27(a)).
- **Status:** M14 #1, #4; rv2.
- **Lean:** `lemma34`, `theorem35`.

### N-102 (G) — Lemma 34(c), p. 897
- **Printed** (l. 2785): "By construction we have (a) and (c)."
- **Gap:** (c) also needs `|f_λ(z)| ≲ e^{φ(z)}‖f_λ‖_{F^p_φ}` (Lemma 19(a), Remark 6), together with
  `‖f_λ‖ ≤ M(Λ)e^{−φ(λ)}`.
- **Status:** M14 #2; rv2.
- **TeX:** l. 2785: add "for (c) note that $|f_\lambda(z)|\lesssim e^{\phi(z)}\|f_\lambda\|_{\Fpa}\le
  M(\Lambda)e^{\phi(z)-\phi(\lambda)}$ by Remark~\ref{general-bergman}".

### N-103 (T) — Lemma 34(e), p. 897
- **Printed** (l. 2770–2775): (e) is stated for all `1 ≤ p ≤ ∞`.
- **Correct:** (e) is meaningless for `p = ∞`; state it for `p < ∞`. The printed exponent `d^m_φ` in the proof of (e)
  is fine (R-05).
- **Status:** M14 #3 (partly confirmed); rv2.
- **TeX:** l. 2770: `\item[(e)]` → `\item[(e)] If $p<\infty$,`.

### N-104 (T) — Theorem 35, proof, p. 898
- **Printed** (l. 2886–2887): `\textrm{(b)}\quad \Int \Finfa\subset\mathcal F_{(1+\varepsilon)\phi}^{p}`.
- **Correct:** `\Int\mathcal F_{(1+\varepsilon)\phi}^{p}`: "Int" is missing.
- **Status:** B45; M14 #5; rv2.

### N-105 (S) — Theorem 35 in one step
- The two steps (a), (b) are unnecessary; they also need `ε` split as `(1+ε₁)(1+ε₂) = 1+ε`, which the proof does not
  write.
- The `g_λ` of Lemma 34, built from `Λ ∈ Int F^p_φ`, satisfy the decay (c) whatever `p` is, and the synthesis estimate
  of Lemma 34(d) uses only (c).
- So `v ↦ Σv_λg_λ` interpolates `ℓ^{p′}_{(1+ε)φ}` boundedly for every `p′` at once.
- **Status:** M14 #6; rv2.
- **Lean:** `isInterpolating_of_dualFamily`, `theorem35` (comparator).

---

## 4.4 Inclusions between spaces of sampling sequences (pp. 899–901)

### N-106 (T) — Theorem 36(a),(b), pp. 899–900
- **Printed** (l. 2937, 2991): "by Lemma \ref{weak-limit}", "a contradiction with Lemma \ref{weak-limit}", printed
  "Lemma 30".
- **Correct:** Corollary 30: `weak-limit` labels a corollary, and l. 3155 and 3196 already say "Corollary".
- **Status:** B46; M14 #7; rv2.
- **TeX:** l. 2937, 2991: `Lemma \ref{weak-limit}` → `Corollary~\ref{weak-limit}`.

### N-107 (S) — Theorem 36(a), p. 899
- The `p`-integrability of `g = f/Π(z − λ_j*)` on `∪D(λ_j*)` is continuity on a compact set; Lemma 20 is not needed.
- Outside, the `σ`-form of Lemma 5(b) replaces "Lemma 19 + `Δφ*`".
- (G, small) To have `m` points available, `Λ*` must be infinite. If `Λ*` is finite, Corollary 32 with all its points
  deleted gives `∅ ∈ Samp F^p_{φ*}`, which is impossible.
- **Status:** M14 #8; rv2.
- **Lean:** `theorem36a`.

### N-108 (E) — Theorem 36(b), p. 900: wrong translation operator, missing normalisation
- **Printed** (l. 2971–2990): "there exist functions `f_n ∈ F^∞_{(1+ε_n)φ}` and `δ_n > 0` decreasing to `0` with
  `‖f_n|Λ‖_{ℓ^∞_{(1+ε_n)φ}(Λ)} ≤ δ_n` and `$ |f_n(z_n)|=1$`. Let `$\Lambda_n=\tau_{z_n}^{-1}(\Lambda)$`,
  `$\phi_n=(1+\varepsilon_n)\phi_{z_n}$` and `$\tilde f_n=T_{z_n}^{\phi} f_n$`. Then `$|\tilde f_n(0)|=1$`, … and
  `$\{f_n\}_n\rightarrow f^*\in \mathcal{F}^\infty_{\phi^*}$`".
- **What is wrong:**
  1. `T^φ_{z_n}` is the isometry for the weight `φ`, not `(1+ε_n)φ`:
     `|f̃_n|e^{−(1+ε_n)φ_{z_n}} = |f_n∘τ_{z_n}|e^{−(1+ε_n)φ∘τ_{z_n}}·e^{ε_n h_{z_n}}`. The harmonic `h_{z_n}` is not
     controlled even on compact sets: for `φ = |z|²`, `h_x(z) − h_x(0)` contains `2c Re(x̄z)`, unbounded when
     `ε_n|z_n| → ∞`. So neither `‖f̃_n|Λ_n‖ ≤ δ_n` nor the bound needed for Montel follows.
  2. The normalisation is missing. Montel needs `‖f_n‖_{F^∞_{(1+ε_n)φ}} ≤ 2`, and `|f̃_n(0)| = 1` needs
     `|f_n(z_n)|e^{−(1+ε_n)φ(z_n)} = 1`, as in Lemma 29.
  3. The limit is that of `f̃_n`, not `f_n`.
- **Correct:** as in the fix of Lemma 29 (N-88), `f̃_n = (f_n∘τ_{z_n})e^{−(1+ε_n)H_{z_n}}` with `τ_{z_n} = τ^φ_{z_n}`.
  - Then `|f̃_n(0)|e^{−φ_n(0)} = |f_n(z_n)|e^{−(1+ε_n)φ(z_n)} = 1`, and the rest is unchanged.
  - The alternative `T^{(1+ε_n)φ}_{z_n}` suggested in `fixed/SOURCE_DIFFERENCES.md` §3c works only up to the scale
    issue of N-88.
  - In fact (b) is Corollary 30 (⇒) followed by Lemma 29, and its proof repeats the proof of Lemma 29.
- **Status:** confirmed — B14; M11; M13 (S-15); M14 #9; rv2; rv4 ("confirmed as an error").
- **Lean:** `theorem36b`.
- **TeX:** simplest, replace l. 2971–2990 by "(b) follows from Corollary~\ref{weak-limit} and Lemma 29." Minimal
  alternative:
  - l. 2975: `$ |f_n(z_n)|=1$` → `$\|f_n\|_{\mathcal F^\infty_{(1+\varepsilon_n)\phi}}\le 2$ and
    $|f_n(z_n)|e^{-(1+\varepsilon_n)\phi(z_n)}=1$`;
  - l. 2979: `\tilde f_n=T_{z_n}^{\phi} f_n` → `\tilde f_n=(f_n\circ\tau_{z_n})e^{-(1+\varepsilon_n)H_{z_n}}`;
  - l. 2987: `\{f_n\}_n` → `\{\tilde f_n\}_n`.

### N-109 (S) — Theorem 36(c) without duality, pp. 900–901
- **Printed** (l. 2993–3063): the spaces `F^{∞,0}`, `ℓ^{∞,0}` and a representation
  `e^{−(1+ε)φ(z)}f(z) = Σ_λ e^{−(1+ε)φ(λ)}f(λ)g(z,λ)` with `Σ_λ|g(z,λ)| ≤ K`, "by a duality argument" from
  [Beu, pp. 348–358].
- **Simpler:** apply the `F^∞_{(1+ε)φ}` sampling inequality directly to `fP_z`, with `P_z` the peak function of
  Theorem 18 for `ε`, centred at `z`:
  `|f(z)|e^{−φ(z)} ≤ LC sup_λ|f(λ)|e^{−φ(λ)}/(1 + (|λ−z|/ρ(z))^m)`. Then bound the sup by the sum, raise to the power
  `p` and integrate (`σ`-form of Lemma 5(b)).
- **(G, small):**
  - The lower sampling inequality, not mentioned in (c), is the Bessel inequality; `Λ` is separated by hypothesis.
  - The assembly of (a)–(c) into the statement is not written: (c) must be applied to the weight `(1 + ε/2)φ`, which
    gives `Λ ∈ Samp F^{p′}_{(1+ε/2)φ}`. This remark was added while compiling.
- **Status:** M14 #10; rv2 (verified).
- **Lean:** `theorem36c`, `isSampling_of_forall_le_tsum`, `theorem36` (comparator).

---

## 4.5 Nets (pp. 901–902)

### N-110 (G) — Lemma 37, p. 901: Corollary 10 for dilated cells
- **Printed** (l. 3088–3096): `D^{t-\epsilon(t)}(z)\subset \bigcup_{p : CR_p\subset D^t(z)} R_p\subset D^t(z)\subset \bigcup_{p : CR_p\cap D^t(z)\neq\emptyset} R_p\subset D^{t+\epsilon(t)}(z)`,
  "By Corollary 10".
- **Gap:**
  - This is Corollary 10 for the dilated rectangles `CR_p`, while Corollary 10 is stated for the partition `{R_p}`.
    The same proof works, since `diam(CR_p) ≃ ρ`.
  - The confusion originates on p. 880, where the proof of Theorem 17 renames `CR_p` to `R_p` ("For the sake of
    clarity we write `R_p` instead of `CR_p`").
  - Also `2πmN`, `mN` → `2πmk`, `mk` (N-50).
- **Status:** M05 #7; M14 #11; rv2; rv5.
- **Lean:** `corollary10` (stated for enlarged cells `S_k ⊇ R_k` with `S_k ⊆ D̄(c_k, Tρ(c_k))`), `lemma37`.
- **TeX:** Corollary 10 (l. 1021–1022): add "The same holds if the conditions on $R_k$ in the definitions of $F$ and
  $G$ are imposed on $CR_k$, for a fixed $C\geq 1$."

### N-111 (G) — Lemma 38, interpolation, p. 902
- **Printed** (l. 3131–3148): "The growth condition of the multiplier gives `|f′(λ)| ≃ e^{φ(λ)}/ρ(λ)`. This and Lemma 4
  show that for some `γ > 0`,
  `|g_\lambda(z)| e^{-\phi(z)}\lesssim e^{-\phi(\lambda)}\frac{d_\phi(z,\Lambda)}{|z-\lambda |}\rho(\lambda)` … As seen in
  the proof of Theorem 35 the existence of such `g_λ` is enough to construct … an interpolation operator for
  `F^p_{(1+ε)φ}`."
- **Gap:**
  - `g_λ = f/((z−λ)f′(λ))` has only first-order decay `ρ(λ)/|z−λ|` away from `λ`. This is not summable over a
    separated `Λ`, since Lemma 6 needs a large exponent.
  - "As in Theorem 35", one must first multiply by the peak functions `P_λ` of Theorem 18, as in Lemma 34.
  - "for some `γ > 0`" is a stray phrase: `γ` is not used.
  - Lemma 4 is not needed: with `dist(z,Λ)/ρ(z)` in place of `d_φ(z,Λ)`, the cases `|z−λ| < ρ(λ)/2` and
    `|z−λ| ≥ ρ(λ)/2` are direct.
- **Status:** B16 (its "no decay" corrected to "only first-order decay" by rv2, R-13); M14 #13; rv2.
- **Lean:** `IsMultiplierWith.exists_dualFamily`, `IsMultiplierWith.isInterpolating`.
- **TeX:** l. 3134: delete "for some $\gamma>0$,"; l. 3146–3147: "the existence of such $g_\lambda$" → "the existence
  of the functions $g_\lambda P_\lambda$, with $P_\lambda$ given by Theorem~\ref{weight},".

### N-112 (G) — Lemma 38, sampling, p. 902
- **Gaps:**
  - "for all `ε > 0`" (l. 3114): the sampling half needs `0 < ε < 1`, so that `(1−ε)φ` is a weight. The
    interpolation half holds for all `ε > 0`.
  - "By Theorem 36 it is enough to consider the case `p = ∞`" (l. 3153): what is used is step (c) of the proof of
    Theorem 36, applied to `(1 − ε/2)φ`, not Theorem 36 itself (added while compiling).
  - "every weak limit `(Λ*, (1−ε)φ*) ∈ W(Λ, (1−ε)φ)`" (l. 3156–3157): the translations of `(1−ε)φ` have scale
    `ρ_{(1−ε)φ}(x) ≠ ρ_φ(x)`, so writing the limits as `(Λ*, (1−ε)φ*)` with `φ*` a weak limit of `φ` is imprecise
    (cf. N-88).
  - "`|f*(z)| ≃ e^{φ*(z)}d_{φ*}(z,Λ*)`" (l. 3166–3169) is true but needs an argument. The multiplier bounds pass to
    translates with the same constants. `dist(z, Λ_{z_n}) → dist(z, Λ*)` needs compactwise convergence *and* the
    uniform density of the `Λ_{z_n}`. The lower bound then shows `Z(f*) = Λ*`, with simple zeros.
  - "Since `g` vanishes in some points outside `Λ*`" (l. 3185) requires the multiplier `g` for `εφ*` to have a
    prescribed zero outside `Λ*` (Theorem 17 allows it, N-53).
- **Checked:** "By the maximum principle `F` is bounded globally" is correct. If `Λ*` is `δ`-separated, each point
  within `c₀ρ` of `Λ*`, `c₀ = δ/(2+δ)`, lies in a disc `D(λ, δρ(λ)/2)` whose boundary stays at distance `≥ c₀ρ` from
  `Λ*`.
- **Status:** M14 #12, #14; rv2.
- **Lean:** `lemma38`, `IsMultiplierWith.isSampling`.
- **TeX:** l. 3114: "for all $\varepsilon>0$" → "for all $\varepsilon>0$ (in the second case $\varepsilon<1$)"; l. 3153:
  `By Theorem \ref{inclusions-sampling}` → `By step (c) of the proof of Theorem~\ref{inclusions-sampling}`.
- **TeX (remaining points, after the audit):** the meaning of $(1-\varepsilon)\phi^*$ and why the multiplier bounds pass to $f^*$ are added in parentheses.
- **TeX (bullet 2, final audit):** the case $p=\infty$ is used for $\varepsilon/2$, since $(1-\varepsilon/2)\phi=(1+\varepsilon')(1-\varepsilon)\phi$ and step (c) needs a strictly larger weight.

### N-113 (S) — Lemma 38, sampling, without weak limits
- For `h ∈ F^∞_{(1−ε)φ}` and `z ∈ ℂ` the Lagrange-type representation `h(z) = Σ_λ h(λ)P_z(λ)g_λ(z)` holds, with `P_z`
  the peak function for `ε` and `g_λ` the dual functions of N-111. The proof is the maximum principle and Liouville
  argument, applied to `(hP_z − Σh(λ)P_z(λ)g_λ)/f`.
- It gives the sampling inequality directly, with an explicit constant, for every doubling weight. The case `p < ∞`
  follows from the pointwise domination as in N-109.
- **Status:** M14 #14; rv2 (verified).
- **Lean:** `IsMultiplierWith.norm_le_tsum`, `IsMultiplierWith.isSampling`.

---

## 5. Sufficient conditions for sampling (pp. 902–903)

### N-114 (G) — §5, opening, p. 902: the reduction
- **Printed** (l. 3192–3197): "Assume that `D⁻_{Δφ}(Λ) > 1/2π`. By Lemma 27 we can assume that `Λ` is `ρ`-separated,
  and according to Theorem 36 it will be enough to prove that `Λ ∈ Samp F^∞_φ`. By Corollary 30 this will be done as
  soon as we show that every weak limit `Λ*` is a uniqueness sequence for `F^∞_{φ*}`."
- **Gaps:**
  1. Lemma 27 is about sampling sequences. The hypothesis of Theorem A is that `Λ` *contains* a `ρ`-separated `Λ′`
     with `D⁻(Λ′) > 1/2π` and, for `p < ∞`, that `Λ` is a finite union of separated sequences.
     - One proves `Λ′ ∈ Samp F^p_φ`, and then `Λ ⊇ Λ′` is sampling.
     - The right inequality is monotone in the set.
     - The left inequality (`p < ∞`) holds because each separated piece satisfies the Bessel inequality
       `‖f|Λ_i‖ ≲ ‖f‖` (Lemma 19(a) and disjoint discs). None of this is written.
  2. Theorem 36 changes the weight to `(1+ε)φ`, so it cannot return to `F^p_φ`. What is used is steps (b) and (c) of
     its proof: `Samp F^∞_φ ⇒ Samp F^∞_{(1+ε)φ} ⇒ Samp F^p_φ`.
- **(S)** The chain collapses: all weak limits are uniqueness sets ⇒ (Lemma 29) `Samp F^∞_{(1+ε)φ}` ⇒ (Theorem 36(c))
  `Samp F^p_φ` for every `p`. Corollary 30 is not needed, and no rescaling of densities either.
- **Status:** M15 #5, #6; M19 (N19-1); rv2; rv3.
- **Lean:** `sampling_of_lowerDensity_gt`, `theoremA` (M19).
- **TeX:** l. 3192–3197 → "Assume that $\Lambda$ contains a $\rho$-separated $\Lambda'$ with
  $\mathcal D^-_{\Delta\phi}(\Lambda')>1/2\pi$. It is enough to prove that $\Lambda'\in\Samp\Fpa$: for $p<\infty$,
  $\Lambda$ is a finite union of $\rho$-separated sequences $\Lambda_i$, each with
  $\|f|\Lambda_i\|\lesssim\|f\|_{\Fpa}$ by Lemma~\ref{estimacio-puntual}(a). By Lemma 29 and step (c) of the proof of
  Theorem~\ref{inclusions-sampling} this will be done as soon as …".

### N-115 (G) — §5, p. 903: "no loss of generality in assuming `f(0) ≠ 0`"
- **Printed** (l. 3205–3206): "There is no loss of generality in assuming that `f(0) ≠ 0`."
- **Gap:** two correct ways.
  - Divide by `z^k`: `g = f/z^k ∈ F^∞_{φ*}`, and `g` vanishes on `Λ* ∖ {0}`, which has the same density.
  - Simpler: apply Jensen's formula at any point `c` with `f(c) ≠ 0`, since the density hypothesis is uniform in the
    centre.
- **Status:** M15 #4; rv2.

### N-116 (T) — §5, p. 903
- **Printed** (l. 3207): "Applying Jensen's formula to `f` on `$D_{\phi^*}(0)$`".
- **Correct:** `D^r_{φ*}(0)`: the integrals that follow run up to `rρ_{φ*}(0)`.
- **Status:** M15 #8; rv2 (F12).
- **TeX:** l. 3207: `$D_{\phi^*}(0)$` → `$D^r_{\phi^*}(0)$`.

### N-117 (T) — §5, p. 903: "By Lemma 4, Green's identity yields"
- **Printed:** "By Lemma 4, Green's identity yields" (print); "By Lemma~\ref{distance}, Then, Green's identity yields"
  (TeX l. 3219–3221; D3).
- **Correct:**
  - Lemma 4 plays no role. The step is the Riesz–Jensen formula
    `(1/2π)∫_0^{2π}φ*(Re^{iθ})dθ − φ*(0) = (1/2π)∫_{D(0,R)}log(R/|ζ|)dΔφ*(ζ)`: Green's identity for `φ*` and
    `log⁺(R/|ζ|)`, whose Laplacian is `σ_R/R − 2πδ₀`.
  - It is valid for every `R > 0`, so "for all `r` big enough" (l. 3230) is unnecessary.
- **Status:** D3 (TeX vs print); M15 #1; rv2.
- **Lean:** `circleAverage_sub_eq_integral_log`.
- **TeX:** l. 3219–3221: "By Lemma~\ref{distance}, Then, Green's identity yields" → "By Green's identity (the
  Riesz–Jensen formula)"; l. 3230: delete "for all $r$ big enough".

### N-118 (G) — §5, end of the proof, p. 903
- **Printed** (l. 3216–3233): "… `+ O(1)` … This contradicts the hypothesis, which implies in particular that for some
  `ε > 0` and all `t` big enough `n_{Λ*}(0,t) ≥ (1/2π + ε)Δφ*(D(0,t))`."
- **Gaps:**
  - With `‖f‖_{F^∞_{φ*}} = 1`, `log|f| ≤ φ*`, and the `O(1)` is `φ*(0) − log|f(0)|`. It depends on `f`, not on `r`;
    for the canonical potentials of §3.4, `φ*(0) = 0`.
  - The hypothesis on `Λ` passes to `Λ*` by Lemma 26(b), which is not cited (added while compiling).
  - The contradiction: `ε∫_{t₀}^R μ*(D(0,t))dt/t ≤ (1/2π)∫_0^{t₀}μ*(D(0,t))dt/t + O(1)`, and the left side is
    `≥ εμ*(D(0,t₀))log(R/t₀) → ∞`. Only `μ*(D(0,t₀)) > 0` and the finiteness of `∫_0^{t₀}μ*(D(0,t))dt/t`
    (Lemma 5(a)) are used.
- **Status:** M15 #2, #3; rv2.
- **Lean:** `eq_zero_of_lowerDensity_gt`.
- **TeX:** l. 3231: "This contradicts the hypothesis, which implies" → "This contradicts the hypothesis, which implies
  (by Lemma 26(b))".
- **TeX (remaining points, after the audit):** "where $O(1)=\phi^*(0)-\log|f(0)|$ does not depend on $r$", and the contradiction written out.

---

## 6. Necessary conditions for sampling (pp. 903–905)

### N-119 (G) — §6, opening, p. 903: the strict inequality needs the scaling of densities
- **Printed** (l. 3236–3239): "By Lemma 27(b) and Theorem 36 it will be enough to prove the following result.
  Theorem 39. Let `Λ` be `ρ`-separated. If `Λ ∈ Samp F²_φ` then `D⁻_{Δφ}(Λ) ≥ 1/2π`."
- **Gap:**
  - Lemma 27(b) and Theorem 36 give `Λ′ ∈ Samp F²_{(1+ε)φ}`, and Theorem 39 for `(1+ε)φ` gives
    `D⁻_{(1+ε)Δφ}(Λ′) ≥ 1/2π`.
  - The strict inequality `D⁻_{Δφ}(Λ′) ≥ (1+ε)/2π > 1/2π` uses `D⁻_{cμ} = c^{−1}D⁻_μ`.
  - That scaling is not immediate, because `ρ_{cμ} ≠ ρ_μ`: the densities must not change when `ρ` is replaced by a
    comparable radius function (N-32, point 2).
- **Status:** M19 (N19-2); rv3.
- **Lean:** `density_smul`, `theoremA`.
- **TeX:** after l. 3239 add "Indeed, if $\Lambda'\in\Samp\mathcal F^2_{(1+\varepsilon)\phi}$, Theorem~\ref{11} for
  $(1+\varepsilon)\phi$ gives
  $\mathcal D^-_{\Delta\phi}(\Lambda')=(1+\varepsilon)\mathcal D^-_{(1+\varepsilon)\Delta\phi}(\Lambda')\ge(1+\varepsilon)/2\pi$
  (densities do not change if $\rho$ is replaced by a comparable function)."

### N-120 (G, minor) — Lemma 40, statement, p. 903
- **Printed** (l. 3252–3261): "Let `ε > 0`. Assume `I ∈ Int F²_{(1−ε)φ}` … `(1−ϵ)n_I(z, tρ(z)) ≤ n_S(z, (t+ϵ(t))ρ(z))`".
- **Gaps:**
  - `0 < ε < 1` is needed, so that `(1−ε)φ` is a weight.
  - The same letter serves the weight `(1−ε)φ` (`\varepsilon`) and the loss `(1−ϵ)` (`\epsilon`); the proof ends with
    "`≤ ε`" (p. 904) and "`≲ ϵ`" (p. 905).
- **Status:** M16 #4; rv2.
- **TeX:** l. 3252: "Let $\varepsilon>0$" → "Let $0<\varepsilon<1$"; rename the loss `\epsilon` → `\theta` in the
  statement and in the last lines of the proof.

### N-121 (G, resolved by the formalization) — Lemma 40, proof, p. 904: "Lemma 9 with `r^k = t^τ`"
- **Printed** (l. 3339–3352): "Applying Lemma 9 with `r^k = t^τ` and `τ` so that `0 < (ε−τ)γ < 1`, we see that there
  exist `δ ∈ (0,1)`, `c > 0` and a function `ϵ(t) = ct^{1−δ}` such that
  `∪_{s∉D^{t+cϵ(t)}(z)}D^η(s) ⊂ ℂ ∖ D^{εϵ(t)}(i)`. Finally, for `t` big enough Lemma 34(e) yields
  `‖P_S(κ(·,i)) − κ(·,i)‖² ≲ ∫_{ℂ∖D^{εϵ(t)}(i)}|κ(ξ,i)|²e^{−2φ(ξ)}dσ(ξ) ≲ ϵ`." Here `i ∈ I ∩ D^t(z)`, and the
  enlargement `r` of `W_S = ⟨k̃(·,s) : s ∈ S ∩ D^{t+r}(z)⟩` is "a suitable `r ≃ ϵ(t)`".
- **What is wrong or unclear:**
  - The notation `r^k` does not occur in Lemma 9, and the condition on `τ` is unclear.
  - The printed inclusion is false in general (noticed while preparing `fixed/`, CHANGES.md; checked here). The
    excluded disc `D^{εϵ(t)}(i)` has radius `εϵ(t)ρ(i)`, while `D^t(z)` and the points `s ∉ D^{t+cϵ(t)}(z)` are only
    `cϵ(t)ρ(z)` apart.
    - `ρ(i)` can be of order `t^κρ(z)`, `κ > 0`. For example, take `φ = |z|^β`, `β < 2`, `z = 0`, `|i| ≈ t`; then
      `κ = 1 − β/2`.
    - So the radius exceeds the gap by a factor `≈ (ε/c)t^κ → ∞`, and the inclusion fails for `i` near `∂D^t(z)`.
  - A plausible reading is the corrected Lemma 9 (N-23) with `r = t^τ`, `0 < τ < γ²`, excluding `D^{t^τ}(i)`, i.e. a
    radius that grows more slowly. This gives `ϵ(t) = ct^{1−(γ²−τ)}`, but it needs the constant of Lemma 9 uniform in
    `r` (N-23, (S)) and one more application of Lemma 2 for the discs `D^η(s)`.
- **What is actually needed:** a radius `R(t)ρ(i)` around `i` with `R(t) → ∞`, so that Lemma 34(e) applies uniformly
  in `z` and `i`. `R(t)` cannot be a constant: the statement fixes `ϵ(t)` before the tolerance `ϵ` (`θ` in the
  corrected text, N-120), so only `t₀` may depend on it. For this, Lemma 2 and the Lipschitz bound (6) suffice:
  - Lemma 2 (for `i` and `z` when `z ∉ D(i)`) and Corollary 3 (otherwise) give `A ≥ 1`, `δ ∈ (0,1)` with
    `ρ(i) ≤ A(1+t)^{1−δ}ρ(z)` for `i ∈ D^t(z)`.
  - Put `ϵ(t) = A(1+t)^{1−δ/2}`, which is positive, nondecreasing (N-125, item 1) and `o(t)`, and take `r = ϵ(t)`,
    `η ≤ 1/2`.
  - For `i ∈ D^t(z)`, `s ∉ D^{t+ϵ(t)}(z)`, `ζ ∈ D^η(s)`: `|s−i| > ϵ(t)ρ(z) ≥ (1+t)^{δ/2}ρ(i)`, and
    `ρ(s) ≤ ρ(i) + |s−i|` by (6). Hence
    `|ζ−i| ≥ |s−i| − ηρ(s) ≥ (1−η)|s−i| − ηρ(i) ≥ R(t)ρ(i)`, with `R(t) = ((1+t)^{δ/2} − 1)/2 → ∞`.
  - So `∪_{s∉D^{t+ϵ(t)}(z)}D^η(s) ⊂ ℂ ∖ D^{R(t)}(i)`, and Lemma 34(e) for the weight `(1−ε)φ` gives
    `‖P_S(κ(·,i)) − κ(·,i)‖² ≲ θ²` for `t ≥ t₀(θ)`. The functions `ρ` and the measures `σ` of `φ` and `(1−ε)φ` are
    comparable, so the discs of either weight can be used.
- **The formal proof** does not use the trace argument (N-122). M16's `lemma40_general` proves
  `n_I(z,t) ≤ n_S(z, t + A(1+t)^{1−δ})` for all `z` and all `t ≥ 0`, with no `(1−θ)` loss and for the discs of either
  weight, by the dimension argument. Its only geometric input is the bound `ρ(i) ≤ A(1+t)^{1−δ}ρ(z)` above (Lemma 2 via
  `massRadius_comparison`). There a fixed radius suffices, because the dimension count has no tolerance, so the
  enlargement is `(1+t)^{1−δ}` itself rather than `(1+t)^{1−δ/2}`.
- **Status:** resolved by the formalization (M16 §6.1, `lemma40_general`, `lemma40`); `fixed/SOURCE_DIFFERENCES.md`
  §3c; M16 #5; rv2 ("confirmed; not needed in the new proof"). The replacement text below was checked by hand while
  compiling this notebook (not refereed). It is applied in `fixed/ph46_fixed.tex`.
- **TeX:** l. 3339–3352 → "By Lemma~\ref{christ} (applied to $i$ and $z$; Corollary~\ref{rho} if $z\in D(i)$) there
  are $A\geq1$ and $\delta\in(0,1)$ such that $\rho(i)\leq A(1+t)^{1-\delta}\rho(z)$ for all $i\in D^t(z)$. Let
  $\epsilon(t)=A(1+t)^{1-\delta/2}$, take $r=\epsilon(t)$, and assume $\eta\leq1/2$. If $i\in D^t(z)$,
  $s\notin D^{t+\epsilon(t)}(z)$ and $\zeta\in D^\eta(s)$, then $|s-i|>\epsilon(t)\rho(z)\geq(1+t)^{\delta/2}\rho(i)$
  and $\rho(s)\leq\rho(i)+|s-i|$ by \eqref{lipschitz}, so that
  $|\zeta-i|\geq(1-\eta)|s-i|-\eta\rho(i)\geq R(t)\rho(i)$, where $R(t)=((1+t)^{\delta/2}-1)/2\to\infty$. Hence
  $\bigcup_{s\notin D^{t+\epsilon(t)}(z)}D^\eta(s)\subset\C\setminus D^{R(t)}(i)$. Finally, for $t$ big enough Lemma
  \ref{peak-functions}(e) (for the weight $(1-\varepsilon)\phi$, whose $\rho$ and $\sigma$ are comparable to those of
  $\phi$) yields [the last display, with $D^{R(t)}(i)$ in place of $D^{\varepsilon\epsilon(t)}(i)$]."

### N-122 (S) — Lemma 40 by a dimension argument, pp. 903–905
- **Simplification:** the trace argument (frames, dual frame, Riesz basis, orthogonal projections, `tr(P_IP_S)`) can be
  replaced by a dimension count. It gives `n_I(z, tρ(z)) ≤ n_S(z, (t + A(1+t)^{1−δ})ρ(z))` for all `z` and all
  `t ≥ 0`, with no `(1−ϵ)` loss.
  - The linear map `(a_i)_{i∈I∩D̄^t(z)} ↦ (Σ_i a_iκ_i(s))_{s∈S∩D̄^{t+r}(z)}` is injective once `r ≳ (1+t)^{1−δ}`
    (sampling inequality, Schur test on the tail, Bessel at the points of `I`).
  - The proof uses only:
    - Lemma 34(a) and (c) for the `g_i`, and `g_i ∈ F²_φ`;
    - the Bessel inequality at the points of `I`;
    - the sampling upper bound `‖F‖ ≤ L‖F|S‖`.
  - Not needed: Lemma 34(b), (d), (e), the Riesz basis property and the lower sampling inequality.
  - The only geometric input is Lemma 2, `ρ(i) ≲ (1+t)^{1−δ}ρ(z)` for `i ∈ D^t(z)`; Lemma 9 is not used (N-121).
  - It gives the counting inequality for the discs of both weights, which settles the "which `ρ`" question of
    N-125 and N-140.
- **Status:** M16 #6, #7; rv2 (verified); confirmed by the Lean proof (M16 §6.1, `lemma40_general`). Its core is an
  abstract lemma, `card_le_card_of_tail`: unit values on `I`, a Bessel constant `B`, a sampling constant `L`, and row
  and column sums `≤ R` of the tail kernel with `BLR < 1` give `#I₀ ≤ #S₀`.
- **Lean:** `lemma40_general`, `lemma40`, `density_le_of_countRho_le`.

### N-123 (T) — Theorem 39, proof, p. 905
- **Printed** (l. 3356–3359): "By Lemma \ref{xarxa} `$I\in\Int\mathcal F_{(1-\varepsilon)\phi}^{2}$`, and by Lemma
  \ref{nets} `$\mathcal D_{\Delta\phi}^+(I)=\mathcal D_{\Delta\phi}^+(I)=(1 -2\varepsilon)/2\pi$`."
- **Correct:**
  - The references are swapped: Lemma 38 (`nets`) gives `Int`, and Lemma 37 (`xarxa`) gives the densities.
    Pp. 908 and 910 use them correctly.
  - `D⁺ = D⁺` → `D⁻ = D⁺`: the lower density is what is needed.
- **Status:** B9; M16 #1; M14 #15; rv2; rv3.
- **TeX:** l. 3357–3358: swap `\ref{xarxa}` and `\ref{nets}`; the first `\mathcal D_{\Delta\phi}^+(I)` →
  `\mathcal D_{\Delta\phi}^-(I)`.

### N-124 (T) — Theorem 39, proof, last display, p. 905
- **Printed** (l. 3362–3367):
  `n_\Lambda(z,t\rho(z))\geq (1-\varepsilon)\; n_I(z,(t-\epsilon(t) )\rho(z)) \geq\frac{(1-\varepsilon)^3}{2\pi}\;  \mu(D^{t-\delta(t)}(z))`,
  "where `$\delta(t)=t-\epsilon(t)-\epsilon(t-\epsilon(t))$`".
- **Correct:**
  - As printed, `D^{t−δ(t)}` has radius `ϵ(t) + ϵ(t−ϵ(t)) = o(t)`, which is useless for Lemma 11. The intended disc
    is `D^{δ(t)}`.
  - The constant: the net has density `(1−2ε)/2π` and Lemma 40 loses `(1−ε)`, so the bound is
    `(1−ε)(1−2ε) − o(1)`, e.g. `(1−ε)(1−3ε)` for `t` large. The printed `(1−ε)³ > (1−ε)(1−2ε)` is too large;
    harmless.
- **Status:** B10; M16 #2; rv2.
- **TeX:** l. 3364: `\frac{(1-\varepsilon)^3}{2\pi}\;  \mu(D^{t-\delta(t)}(z))` →
  `\frac{(1-\varepsilon)(1-3\varepsilon)}{2\pi}\;\mu(D^{\delta(t)}(z))`.

### N-125 (G) — Theorem 39, proof, p. 905: bookkeeping
1. Lemma 40 at `t′ = t − ϵ(t)` gives `n_S(z, t′ + ϵ(t′))`, and `t′ + ϵ(t′) ≤ t` needs `ϵ(t − ϵ(t)) ≤ ϵ(t)`. This
   holds for nondecreasing `ϵ`, e.g. `ct^{1−δ}` or the `A(1+t)^{1−δ/2}` of the corrected proof (N-121).
2. The net `I` is for `(1−2ε)φ`, so its counting bound is in terms of `ρ_{(1−2ε)φ}` and `Δ((1−2ε)φ)`. Passing to
   `ρ_φ` and `Δφ` needs the scaling of densities (N-119).
3. Lemma 40 is applied with the weights `(1−ε)φ` and `φ`; whose discs are those of its conclusion is not said
   (`fixed/SOURCE_DIFFERENCES.md` §3c). The proof of Lemma 40 gives the counting inequality for either (N-122), so
   this is harmless but implicit.
4. "Given `ε > 0`": `ε < 1/2` is needed.
- **Status:** M16 #3, #7; rv2.
- **TeX:** item 1, after the audit of the corrected TeX: Lemma 40, "There exists a positive function `ϵ(t)`" → "a positive nondecreasing function". Items 2 and 4: `fixed/CHANGES.md`.

---

## 7. Sufficient conditions for interpolation (pp. 905–908)

### N-126 (G) — §7, opening, p. 905
- **Printed** (l. 3373–3375): "Taking into account Lemma 38, in order to prove the sufficiency part of Theorem B it is
  enough to prove the following."
- **Gap:** Lemma 38 gives `Λ ∪ Σ ∈ Int F^p_{(1+ε′)(1−ε)φ}`. Take `ε′ = ε/(1−ε)`, so that `(1+ε′)(1−ε) = 1`, and use
  that a subset of an interpolating sequence is interpolating (extend the data by `0`). Neither step is written.
- **Status:** M17 (N17-12); M19 (N19-4); rv3.
- **Lean:** `interpolation_sufficiency`, `IsInterpolating.mono`.

### N-127 (T) — Lemma 42, proof, p. 905
- **Printed** (l. 3410): `1-\frac 1r\int_{|w|\le 1/r} \frac{r^2}{\pi}(1-\frac 1r)\, dm(w) \le I_r(\zeta)`.
- **Correct:** `1-\frac 1r=\int_{|w|\le 1/r}\frac{r^2}{\pi}(1-\frac 1r)\,dm(w)\le I_r(\zeta)`: an "=" is missing.
- **Status:** B47; M17 (N17-1(a)); rv3.

### N-128 (G) — Lemma 42, p. 905: the bound and the change of variables
- **Printed** (l. 3389–3416): "Then `$\sup_{\zeta}|I_r(\zeta) -1|<1/r$`"; the proof uses the change of variable
  `w = (z−ζ)/ρ_{φ_r}(z)`, "whose Jacobian is `ρ^{−2}_{φ_r}(z)|1 − ⟨∇ρ_{φ_r}(z), z−ζ⟩/ρ_{φ_r}(z)|`".
- **Gaps:**
  1. Granting the change of variables, `dm(z) = dm(w)/|J|`, so
     `I_r = ∫_{|w|<1/r}(r²/π)|1 − ⟨∇ρ, z−ζ⟩/ρ|^{−1}dm(w) ∈ [1/(1+1/r), 1/(1−1/r)]`. The argument proves
     `|I_r − 1| ≤ 1/(r−1)`, not `< 1/r`.
  2. The change of variables needs `ρ_{φ_r}` differentiable and `z ↦ w` injective onto `{|w| < 1/r}`. But `ρ` is only
     1-Lipschitz: a.e. differentiable, which would need the area formula.
- **Whether `< 1/r` holds** is not established.
- **Alternative:** a sandwich argument avoids both issues. For an `η`-Lipschitz `τ > 0`,
  `D(ζ, τ(ζ)/(1+η)) ⊆ Ω(ζ) ⊆ D(ζ, τ(ζ)/(1−η))` and `τ(z) ∈ [τ(ζ)/(1+η), τ(ζ)/(1−η)]` on `Ω(ζ)`. This gives
  `|I_r − 1| ≤ 16/r` for `r ≥ 2`. Only `I_r → 1` uniformly is used (Theorem 43).
- **Status:** M17 (N17-1(b),(c)); rv3 ("falsity of `< 1/r` not established").
- **Lean:** `lemma42` (bound `16/r`), `lemma42_lipschitz`.
- **TeX:** l. 3395: `|I_r(\zeta) -1|<1/r` → `|I_r(\zeta)-1|\le 16/r` ($r\geq2$), with the sandwich proof of M17 §4.
  Alternatively keep the proof and write `\le 1/(r-1)`, with a remark on the change of variables.

### N-129 (G) — (16), p. 905
- **Printed** (l. 3417–3422): "Using (9) with `t = e^r` we have `lim_{r→∞} ρ_{φ_r}(z)/(rρ_φ(z)) = ∞` uniformly in
  `z ∈ ℂ`."
- **Gap:**
  - (9) is stated inside the proof of Lemma 16 with `ρ_r := ρ_{φ/r}`, which clashes with `φ_r = e^{−r}φ` here.
  - "(9) with `t = e^r`" means `ρ_{φ/e^r} = ρ_{φ_r}`, and (9) has no variable `t`.
  - Directly from (4): `ρ_{e^{−r}μ}(z) ≥ (e^r/(2A))^γρ_μ(z)`.
- **Status:** M17 (N17-2); rv3; confirmed by the Lean proof (M17 §6.1, `eq16`). The formal proof takes (16)
  from the growth `ρ_{μ/t} ≥ ct^γρ_μ`, `t ≥ 1`, of the scale of the quasi-squares of mass `t` in Remark 3. That
  growth is (4) read at the radius of `μ`-mass `t` (M05 `massRadius_inv_smul_ge`, with the partition lemmas). The
  formal proof uses neither (9) nor Lemma 16.
- **Lean:** `eq16`.
- **TeX:** l. 3417: "Using \eqref{gros_rho} with $t=e^r$" → "Using \eqref{gros_rho} for the weight $\phi/e^r=\phi_r$
  (i.e. with $r$ replaced by $e^r$)".

### N-130 (T) — Theorem 43, proof, p. 906
- **Printed** (l. 3454, 3457, 3482): `R_s^\alpha(w)` (twice); "uniformly in `z`".
- **Correct:** `R^s_\alpha(w)`; "uniformly in `w`".
- **Status:** B48; M17 (N17-3); rv3.

### N-131 (G) — Theorem 43, proof, p. 906
- **Gaps:**
  - Reversing the order of integration in `∫_{z∈R}ν(D(z,τ(z)))dm(z)/(πτ(z)²)`, with `τ = ρ_{φ_r}/r` (l. 3462–3467),
    gives `∫(∫_{R∩Ω(ζ)}dm/(πτ²))dν(ζ)`. This is controlled by `μ({ζ : Ω(ζ) ∩ R ≠ ∅})`, not by `μ(G_r(w,s))` with
    `G_r = ∪_{ζ∈R}Ω_r(ζ)` as printed: `ζ ∈ D(z,τ(z))` iff `z ∈ Ω(ζ)`, and the printed `G_r` puts the variable that
    carries `τ` on the wrong side. Both sets lie in `R^{s+ε(s)}_α`, so the argument survives.
  - "if `s` is much bigger than `r`" (l. 3452) is not needed.
  - The `ε(s)` "similar to Lemma 9" is `ε(s) = C_r s^{1−δ}` (cf. N-23).
  - The printed conclusion is for `R^{s−ε(s)}`, so one needs that `s − ε(s)` takes all large values (or one enlarges
    the rectangle instead).
  - `ν` must be locally finite for Fubini; this follows from (17).
- **Status:** M17 (N17-4); rv3.
- **Lean:** `theorem43`.
- **TeX:** after the audit of the corrected TeX: "if $s$ is much bigger than $r$ we get" → "integrating over $R^s_\alpha(w)$ we get"; "Reversing the order of integration (which is legitimate, since $\nu$ is locally finite by \eqref{densitat-disc})". The other items: `fixed/CHANGES.md`.

### N-132 (T) — Theorem 41, proof, p. 907
- **Printed** (l. 3526–3530): "By hypothesis there exists `ε > 0` such that
  `$\mathcal D_{\Delta\phi}(\Lambda)<1/2\pi -4\varepsilon$`. Therefore, there exists `r₀ > 0` such that
  `μ̃(D^r(z)) ≥ 3εμ(D^r(z))`".
- **Correct:** `\mathcal D^+_{\Delta\phi}(\Lambda)`.
- **Notation:** `μ` is redefined as `(1−ε)Δφ/2π`; `ε` serves both as the density gap and as the factor of `(1−ε)φ`;
  the disc `D^r(z)` (for `ρ_φ` or `ρ_{(1−ε)φ}`) is not specified.
- The claim `μ̃(D^r) ≥ 3εμ(D^r)` is nevertheless correct: eventually `#(Λ∩D^r) ≤ (1/2π − 3.5ε)Δφ(D^r)`, so
  `μ̃(D^r) ≥ (3.5ε − ε/2π)Δφ(D^r) ≥ 3ε(1−ε)Δφ(D^r)/2π = 3εμ(D^r)`.
- **Status:** B49; M17 (N17-5); rv3.

### N-133 (T) — Theorem 41, proof, p. 907: the constant `2ε`
- **Printed** (l. 3534–3538): "Theorem 43 implies that for `M ≥ m/(2ε)` and `n` big enough:
  `Mn ≥ μ̃(R_k) ≥ 2εμ(R_k) = 2εMn ≥ mn`."
- **Correct:**
  - Theorem 43 with (17) at level `1 − 3ε` gives `#(Λ∩R_k) ≤ (1 − 3ε/2)μ(R_k)`, i.e. `μ̃(R_k) ≥ (3ε/2)μ(R_k)`.
    Harmless: take `M ≥ 2m/(3ε)`.
  - Theorem 43 applies to `R_k = R^{s_k}_{α_k}(a_k)` only when `s_k ≥ s₀`, i.e. for cells of large mass. This is the
    content of "`n` big enough", left unproved.
- **Status:** M17 (N17-6); rv3.
- **TeX:** l. 3535: `M\geq m/(2\varepsilon)` → `M\geq 2m/(3\varepsilon)`; l. 3537–3538:
  `\geq 2\varepsilon\mu(R_k) = 2{\varepsilon} Mn` → `\geq \frac32\varepsilon\mu(R_k)=\frac32\varepsilon Mn`.
- **TeX (final audit):** why $n$ large makes the cells large: $Mn\leq\Delta\phi(D^{(1+e)s_k}(a_k))\lesssim(1+s_k)^{1/\gamma}$ by \eqref{cota-inferior}.

### N-134 (G) — Theorem 41, proof, p. 907: `m_k ∈ ℕ` does not follow
- **Printed** (l. 3540–3541): "Let `μ̃(R_k) = m_k n`, with `m ≤ m_k ≤ M`. Notice that `m_k ∈ ℕ`, since `μ(R_k) ∈ ℕ`."
- **Why:** `m_k = M − #(Λ∩R_k)/n` is an integer only if `n` divides `#(Λ∩R_k)`.
- **Fix:** solve the moment problem with the integer number of points `N_k = Mn − #(Λ∩R_k)` directly. No divisibility
  is needed once Lemma 15 is proved for any number of points `N₀(m) ≤ N ≤ N₁`.
- **Status:** B17; M17 (N17-7); M06 #5; rv3; rv5.
- **Lean:** `lemma15` (any `N_k ∈ [N₀, N₁]`).
- **TeX:** l. 3540–3541 → "Note that $N_k:=\tilde\mu(R_k)=Mn-\#(\Lambda\cap R_k)$ is an integer with
  $mn\le N_k\le Mn$." Then apply Lemma~\ref{sigma} with $N_k$ points ("here $|\tilde\mu_k|(\C)\leq 2Mn\leq
  (2M/m)N_k$ and $m^2\leq N_k\leq Mn$ if $n\geq m$"), stating after Lemma~\ref{sigma} that any number
  $m^2\leq N_p\leq N_1$ of points can be used.
  - *After refereeing the corrected TeX* (2026-11-05): the general form must bound `N_p` above, since a uniformly
    `ρ`-separated set has boundedly many points in each `CR_p` (M06 §2.4). It must also put the location bound at the
    scale of the cell: `|w_i − a_p| ≤ C(m,K) diam(R_p)`, which is `≫ ρ_φ(a_p)` for the cells of mass `Mn` of
    Theorem 41. The separation constant depends also on `N_1` and on `sup_p diam(R_p)/ρ(a_p)`. This is the form of
    `lemma15`: `Bρ_ν(c_k)` with `ν` the unit-mass reference measure, `c₀` depending on `N₁`.

### N-135 (G) — Theorem 41, proof, p. 907: Lemma 15 for signed measures, and avoidance
- **Printed** (l. 3542–3546): "Applying Lemma 15 we obtain a sequence `Σ` … Furthermore, it is clear that we can choose
  the `τ^k_j` in the proof of Lemma 15 so that `Λ ∪ Σ` is `ρ`-separated."
- **Gaps:**
  - Lemma 15 is stated for positive measures; `μ̃_k` is signed. Its moment bounds
    `|∫(z−c_k)^jdμ̃_k| ≤ |μ̃_k|(ℂ)r_k^j ≤ 2Mn r_k^j`, against `≥ (3ε/2)Mn` points, inflate the dilation constant by
    `O(1/ε)`. This is fine, since `ε` is fixed.
  - The avoidance is not "clear": the circles must avoid `Λ`, which has `≤ Mn` points per cell.
- **Status:** M17 (N17-8); M06; rv3.
- **Lean:** `lemma15` (prescribed atoms `Λ′_k = Λ ∩ R_k`, avoided set `Γ = Λ`).

### N-136 (G) — Theorem 41, proof, p. 908: near and far cells
- **Printed** (l. 3563–3590): "Given `z ∈ ℂ`, let `k₀` be such that `z ∈ R_{k₀}` … `w(z) = ∫log|z−ζ|dν_{k₀} +
  Σ_{k≠k₀}∫log|z−ζ|dν_k` … The other integral is estimated using the moment condition for each `ν_k`, as in the
  estimate of `I₁` in Theorem 14."
- **Gaps:**
  - The nodes `σ^k_j` lie in the dilated `CR_k`, so nodes of neighbouring cells can be arbitrarily close to `z`, where
    the Taylor expansion around the cell does not converge.
  - "Near" must be `{k : CR_k ∩ D^{K₀}(z) ≠ ∅}`, boundedly many cells.
  - In the own-cell estimate, the bound `K|log τ|` needs the nearest atom at distance `≥ τρ(z)` and all atoms of the
    near cells at distance `≲ ρ(z)`.
- **Status:** M17 (N17-9); M06; rv3; rv5.
- **Lean:** `balancedCells_nearField`, `balancedCells_farField`.
- **TeX (bullet 3, final audit):** the atoms of the near cells lie at distance at least $\tau\rho(z)$ from $z$ and in $D^{K_1}(z)$, since $diam(CR_k)\lesssim\rho(z)$ for these $k$.

### N-137 (G) — Theorem 41, proof, p. 907: from (iii) to a multiplier
- **Printed** (l. 3505–3507): "the separateness of `Λ ∪ Σ` and (iii) imply that `f` is a multiplier for `(1−ε)φ`."
- **Gap:**
  - (iii) controls `log|f| − (1−ε)φ` only off `D^τ(Λ∪Σ)`.
  - `|f| ≃ e^{(1−ε)φ}d(z,Z)/ρ(z)` everywhere needs an extra argument near the zeros: estimate
    `log|f| − (1−ε)φ − log(d(z,Z)/ρ(z))` directly, as in Theorem 17.
- **Status:** M17 (N17-10); rv3.
- **Lean:** `multiplier_of_balancedCells`.

### N-138 (S) — Theorem 41: the auxiliary `g` is unnecessary
- `f = gh` satisfies `log|f| = (1−ε)φ − (1/2π)∫log|z−ζ|d(μ′ − 2πΣ_{Λ∪Σ}δ)`, with `μ′ = (1−ε)Δφ`.
- This is the multiplier of Theorem 17 for `(1−ε)φ` with node set `Λ ∪ Σ`, built directly from cells whose atoms in
  cell `k` are `(Λ ∩ R_k) ∪ Σ_k`.
- It avoids the Weierstrass product `g` and the weight `(1−ε)φ − log|g|`, which is not continuous.
- **Status:** M17 (N17-11); M06 #11; rv3; rv5.
- **Lean:** `theorem41`, `exists_multiplier_of_balancedCells`.

---

## 8. Necessary conditions for interpolation (pp. 908–910)

### N-139 (G) — p. 908: "By Theorem 35, it is enough to consider the case `p = 2`"
- **Printed** (l. 3594–3595), and similarly "By this Lemma and the results above we have `D⁺_{Δφ}(Z) ≤ 1/2π`"
  (p. 910, l. 3739), with `Z ∈ Int F^∞_φ`.
- **Gap:**
  - Theorem 35 gives `Int F^p_φ ⊂ Int F²_{(1+η)φ}`, not `Int F²_φ`.
  - Theorem 44 for `(1+η)φ` gives `D⁺_{(1+η)Δφ}(Λ) ≤ 1/2π`, i.e. `D⁺_{Δφ}(Λ) ≤ (1+η)/2π` by the scaling of densities
    (N-119), and then `η → 0`.
- **Status:** M18 (N18-5); M19 (N19-4); rv3.
- **Lean:** `upperDensity_le_of_isInterpolating`.

### N-140 (G) — Theorem 44, proof, p. 908: which `ρ`
- **Printed** (l. 3603–3616): "take a net `S` associated to `(1+2ε)φ` … Lemma 38 implies that
  `S ∈ Samp F²_{(1+ε)φ}`, and by Lemma 40 … `n_Λ(z,tρ(z)) ≤ (1+ε)n_S(z,(t+ε(t))ρ(z))` … Since `S` is a net of density
  `(1+2ε)/2π` …".
- **Gap:**
  - Lemma 40 is applied to `(1+ε)φ`, so its `n(z, tρ(z))` and `D^t(z)` refer to `ρ_{(1+ε)φ}`.
  - "`S` is a net of density `(1+2ε)/2π`" refers to `Δφ` and `ρ_φ`.
  - The comparison needs `D^±_{cμ} = c^{−1}D^±_μ` and the invariance of densities under comparable radius functions.
  - `ε` has two roles: the weight factor and the loss in Lemma 40.
  - With the loss-free Lemma 40 of N-122, applied to `ψ₁ = φ`, `ψ₂ = (1+ε)φ`, only the density of the net needs
    scaling.
- **Status:** M18 (N18-6); rv3.
- **Lean:** `theorem44`.

### N-141 (T) — Theorem 44, last line, p. 908
- **Printed** (l. 3617): "This and Corollary 10 give the result."
- **Correct:** Lemma 11. One needs `μ(D^{t+ε(t)}(z))/μ(D^t(z)) → 1` uniformly; Corollary 10 concerns unions of
  quasi-squares. The parallel proof of Theorem 39 cites Lemma 11.
- **Status:** B11; M18 (N18-7); rv3.
- **TeX:** l. 3617: `Corollary \ref{flors-quadrats}` → `Lemma~\ref{corona-zero}`.

### N-142 (G) — p. 908: the set `Z = Λ ∪ Σ`
- **Printed** (l. 3624–3628): "consider, given `ε > 0`, a net `Σ` associated to `2εφ` such that `Z := Λ ∪ Σ` is
  `ρ`-separated."
- **Gap:**
  - Theorem 17 provides no avoidance of a given sequence (N-54).
  - Lemma 46 needs the separation constant of `Z` (in Lemma 33 and in Corollary 7) to be independent of `ε`. A net for
    `2εφ` avoiding `Λ` at the scale `ρ_φ` would have to guarantee this.
  - Not proved in the paper, and not needed (N-149).
- **Status:** M18 (N18-2); rv3.

### N-143 (E) — Lemmas 45–46, pp. 909–910: a false bound, and the proof of Lemma 46 fails
- **Printed** (l. 3658–3660): "By construction of the nets there exists `C` independent of `z` and `ε` such that
  `$\# \Sigma\cap D^{1/\varepsilon}(z)\leq C$` for any `Σ` net of density `ε/π`."
  - The constant `C` of Lemma 45 is then used in Lemma 46 (l. 3720–3732):
    "`‖RE(v) − v‖ ≤ CM(Λ)‖v‖Σ_{k: z_j∉D^{1/ε}(z_k)} 1/d^m_φ(z_j,z_k)`. By Lemma 4 and Corollary 7, if `m` is big and
    `ε` is small enough we have `‖RE(v) − v‖ ≤ ½‖v‖`".
- **Why false:** take `φ = |z|²` (`μ = 4dm`, `ρ ≡ 1/(2√π)`, `μ(D^r(z)) = r²`). A net `Σ` for `2εφ` has density `ε/π`
  with respect to `Δφ`, so `#(Σ ∩ D^{1/ε}(z)) ≈ (ε/π)ε^{−2} = 1/(πε) → ∞` as `ε → 0`.
- **Consequence:**
  - Lemma 45 adds `≈ 1/(πε)` points to `Λ` by Lemma 33, each costing a constant factor (Beurling's bound). So the
    constant `C` of Lemma 45(c) depends on `ε`, growing like `C₀^{1/ε}`.
  - The tail sum in Lemma 46 decays only polynomially in `ε`. The choice "`m` big and `ε` small" is not justified.
  - The statement of Theorem B is not affected.
- **Fix (formalized):** decouple the two roles of `ε`.
  - Let `f_k` vanish only on `D̄^R(z_k)`, for a radius `R` independent of the added sequence.
  - Choose the added sequence `Σ` so sparse that each `D̄^R(z)` contains at most one of its points.
  - Lemma 45 then uses Lemma 33 only for the bounded cluster `{z_k} ∪ {c_j}`, within `ρ(z_k)/2` of `z_k` (N-144).
  - The at most one point `σ ∈ Σ ∩ D̄^R(z_k)` is killed by an explicit factor `(z−σ)/(z_k−σ)`. Its modulus is
    `≤ δ^{−1}(1 + |z−z_k|/ρ(z_k))`, absorbed by one extra order of decay.
  - The constant of Lemma 45 then depends neither on `R` nor on `Σ` (quantifiers `∀Λ ∃C ∀Σ, R`), and Lemma 46 chooses
    `R` from Corollary 7 *after* `C`. `Σ` need not be a net (N-149).
- **Status:** confirmed — M18 (N18-1); rv3 (with the computation; its finding 1 adjusted the repair so that only the
  cluster version of Lemma 33 is used); confirmed by the Lean proof (M18, `lemma45`, `lemma46`,
  `interpolation_necessity`), with the quantifiers above.
- **The formal proof differs from the repair above in two details.** Neither changes the statements.
  - *The auxiliary sequence.* It is not the sparse sequence of the blueprint (a maximal separated set moved by
    pigeonhole). It is a maximal `R₁`-separated subset `Γ` of the points far from `Λ`,
    `Ω = {x : |x−λ| ≥ hρ(x) for all λ ∈ Λ}`, `h = min(δ,1)/32` (`exists_sparse_avoiding`). No point is moved and
    no counting bound for `Λ` is used. The construction is N-149.
  - *The points `c_j` of Lemma 45.* They lie on a segment, `c_j = z_k + sρ(z_k)(1 + j/(q+1))`, not on a circle. So
    no roots of unity are needed, and `f_k = G·Π_σ(z−σ)/(z_k−σ)` with `G Π_j(z−c_j) = g_k Π_j(z_k−c_j)`. The
    `q = m + N` points give `N` extra orders of decay, which absorb the factors of the at most `N` points of
    `Σ ∩ D̄^R(z_k)`.
- **The corrected TeX** (`fixed/ph46_fixed.tex`, §8) keeps the blueprint's sparse sequence (a maximal
  `3r′`-separated sequence moved by `≤ ρ/2`), the circle points `c_j` with the normalisation of N-145, and at most
  one point of `Σ` in each `D̄^r(z)`.
  It was re-checked after the implementation and is correct:
  - the separation constant `δ₀` of `Z = Λ ∪ Σ` depends only on `Λ`;
  - the constant `C` of Lemma 45 does not depend on `r` or `Σ`. The cluster `{z_k, c_1, …, c_M}` is added by the
    uniform Lemma 33 (N-144), and the factor `(z−σ)/(z_k−σ)` costs one order of decay;
  - in Lemma 46, `m` is chosen first, then `C`, then `r`. The condition `z_j ∉ D̄^r(z_k)` gives
    `d_φ(z_j,z_k) ≳ r^δ` (Lemma 4(b), lower bound, and symmetry), and Corollary 7 is uniform over sequences with
    separation constant `δ₀`;
  - the end of §8 is the superadditivity `D⁺(Λ) + D⁻(Σ) ≤ D⁺(Z) ≤ 1/2π`, since `Λ ∩ Σ = ∅`.
  No change is needed there.
- **Lean:** `lemma45`, `lemma46`, `exists_sparse_avoiding`, `interpolation_necessity`.
- **TeX:** statement level.
  - Lemma 45 (l. 3631–3644): "(b) $f_k(z_j)=0$ for all $z_j\in D^{1/\varepsilon}(z_k)$" → "(b) $f_k(z_j)=0$ for all
    $z_j\in\overline{D^R(z_k)}$, $j\neq k$", with $C$ independent of $R$ and of $\Sigma$.
  - l. 3624–3628 and 3658–3660: replace the net $\Sigma$ by a sparse sequence as above.
  - Corrected proofs: `blueprint/M18_InterpolationNecessity.md` §4.6–4.8 and `reviews/rv3_M17-M19.md`, finding 1.

### N-144 (G) — Lemma 45, p. 909: Lemma 33 is used for varying sets
- **Printed** (l. 3650–3656): "Since `Λ` plus a finite number of points is still in `Int F^p_φ` (Lemma 33), we can take
  `g_k` so that moreover `g_k(σ_j) = 0` if `|λ_k − σ_j| ≤ ε^{−1}ρ(λ_k)` and `g_k(c_j) = 0`".
- **Gap:**
  - The added points depend on `k`, and the constant must not.
  - Lemma 33 has `Λ` fixed and adds one point, so iterating it gives constants that depend on the intermediate sets.
  - What is needed, and suffices with the fix of N-143, is a cluster version with `Λ` fixed: adding at most `N` points
    within `ρ(z₀)/ε` of some `z₀`, `ε`-separated from each other and from `Λ`, multiplies the interpolation constant by
    at most `C(N, ε, Λ)`. It follows from the weak-limit proof of Lemma 33.
- *After refereeing the corrected TeX* (2026-11-05): the TeX now says how (M13 §4.26): the proof of Lemma 33 is
  applied inductively, one point at a time, to the sets `Λ ∪ F` (`F` the points already added), which are uniformly
  separated and, by induction, interpolating with a uniform constant; this uses Proposition 28(b) for sets with
  uniformly bounded interpolation constants, which its proof gives. Also "a cluster of `M+1` points" → "at most
  `M+1`" (for `z_k ∈ Λ` only `c_1, …, c_M` are added).
- **Status:** M18 (N18-4); M13 (S-30); rv3 (finding 1); rv7 (F2).
- **Lean:** `lemma33_uniform`.

### N-145 (T) — Lemma 45, p. 909: typos and the normalisation of `f_k`
- **Printed** (l. 3637, 3648, 3655, 3664–3665, 3681, 3684–3685), with corrections:
  - (b) should exclude `j = k`.
  - `g(\lambda_j)=0` → `g_k(\lambda_j)=0`.
  - `e^{\phi(z)-\phi(z_n)}` → `e^{\phi(z)-\phi(z_k)}`.
  - "use again that `Λ` plus one point is `F²_φ`-interpolating and start with `g_k ∈ F²_φ ⊂ F^∞_φ`" → `F^p_φ`: the
    hypothesis is `Λ ∈ Int F^p_φ`.
  - `M` denotes both the number of points `c_j` and the interpolation constant `M(Λ)`.
  - `\{B(\lambda,10\delta)\}_\lambda` are `d_φ`-balls (p. 870). The Euclidean `D^{10δ}(λ)` matches the later use of
    `D^δ(c_j)`, with `c_j = λ_k + 2δρ(λ_k)e^{2πij/M}`; with `d_φ`-balls the constants need adjusting.
- **Normalisation:**
  - With `c_j` as printed, `Π_{j=1}^M(z_k − c_j) = (−2δρ_k)^MΠ_jω^j = −(2δρ_k)^M`, since
    `Π_{j=1}^Mω^j = ω^{M(M+1)/2} = (−1)^{M+1}`, `ω = e^{2πi/M}`.
  - So the printed `f_k = (2δ)^{−M}g_kρ^M(z_k)/Π(z − c_j)` has `f_k(z_k) = −(2δ)^{−2M} ≠ 1`, contradicting (a).
  - Intended: `f_k = g_kΠ_j(z_k − c_j)/(z − c_j)`, which has the same modulus.
- **Status:** B50; M18 (N18-8); rv3 (finding 9, the normalisation).
- **TeX:**
  - l. 3637: add "$j\neq k$";
  - l. 3648: `g(\lambda_j)=0` → `g_k(\lambda_j)=0`;
  - l. 3655: `B(\lambda,10\delta)` → `D^{10\delta}(\lambda)`;
  - l. 3664–3665: `f_k(z)=(2\delta)^{-M}\frac{g_k(z)}{(z-c_1)\cdots (z-c_M)} \rho^M(z_k)` →
    `f_k(z)=g_k(z)\prod_{j=1}^M\frac{z_k-c_j}{z-c_j}`;
  - l. 3681: `\phi(z_n)` → `\phi(z_k)`;
  - l. 3684–3685: `\Fdosa` → `\Fpa` (twice).
- **TeX (final audit):** at the first use, "(here $M\in\N$, chosen below, is the number of points $c_j$, not the interpolation constant $M(\Lambda)$)".

### N-146 (G) — Lemma 45, p. 909: the estimate near `c_j`
- **Printed** (l. 3677–3682): "For `z ∈ D^δ(c_j)` we have `|f_k(z)| ≤ C|g_k(z)/(z − c_j)|ρ(z_k)`. Estimating like in
  (iii) in the proof of Theorem 18 we get `|f_k(z)| ≤ CM(Λ)e^{φ(z)−φ(z_n)}`".
- **Gap:**
  - In Theorem 18 the function is a multiplier with known modulus; here `g_k` is a general function.
  - One needs a weighted local maximum principle: `|f(z)|e^{−φ(z)} ≤ C sup_{|w−z₀|=rρ(z₀)}|f(w)|e^{−φ(w)}` for
    `|z−z₀| ≤ rρ(z₀)`, `r ≤ 1`.
  - It follows from Lemma 13 on `D²(z₀)` and the maximum principle for `fe^{−H}`.
- **Status:** M18 (N18-9); rv3.
- **Lean:** `norm_mul_exp_le_of_sphere`.

### N-147 (T) — Lemma 46, p. 910
- **Printed** (l. 3705, 3711): `\frac{1}{1+d_\phi^M(z,z_k)}`; "In order to see that `Z` is in
  `$\Int \mathcal F_{(1+\varepsilon)\phi}^{\infty}$`".
- **Correct:** `d_\phi^m`; `\Int\Finfa`. This matches Lemma 45(c) and the statement of Lemma 46.
- **(S)** The Neumann series can be replaced by the iteration `v_{n+1} = v_n − RE(v_n)`.
- **Status:** B51; M18 (N18-10); rv3.

### N-148 (G) — end of §8, p. 910
- **Printed** (l. 3746): "By Lemma 37, `D⁻_{Δφ}(Σ) = ε/π`".
- **Gap:** Lemma 37 gives `D⁻_{2εΔφ}(Σ) = 1/2π`. The conversion to `Δφ` is the scaling of densities of N-119.
- **Status:** M18 (N18-11); rv3.

### N-149 (S) — §8: the net is not needed
- Lemmas 45–46 use only that `Λ ∪ Σ` is separated with a fixed constant, that `Σ` is sparse at scale `R`, and that
  `D⁻_{Δφ}(Σ) > 0`.
- For `Σ` one can take a maximal `3R′`-separated set, each point moved by `≤ ρ/2` to avoid `Λ` (pigeonhole). Its lower
  density is positive by a covering argument.
- **Simpler still (the formal proof):** no moving of points and no counting bound. Let `Λ` be `δ`-separated,
  `c = min(δ,1)/4` and `h = c/8`.
  - *Points far from `Λ` are everywhere.* For every `z`, one of `z` and `z + (c/2)ρ(z)` is at distance
    `≥ (c/4)ρ(z)` from `Λ`. Otherwise two points of `Λ` would lie within `cρ(z)` of each other, while their
    separation is `≥ δρ(λ₁) ≥ 3cρ(z)`. That point lies in `Ω = {x : |x−λ| ≥ hρ(x) for all λ ∈ Λ}`.
  - *The sequence.* Take for `Σ` a maximal `R₁`-separated subset of `Ω` (Zorn's lemma). Then `Λ ∩ Σ = ∅`, `Σ` is
    `R`-separated, and `Λ ∪ Σ` is `min(δ, h/(1+h))`-separated, independently of `R`. By maximality and the first
    point, every `w` has a point of `Σ` within `T(R)ρ(w)`.
  - *Positive lower density* follows from this covering property and doubling alone. If `2^k > 2T + 1` and `t ≥ 1`,
    then `D^t(z) ⊂ ⋃_{σ ∈ Σ ∩ D̄^{2^kt}(z)} D^{T′}(σ)`, using only `ρ(w) ≤ (1+t)ρ(z)`. Then
    `μ(D^{2^kt}(z)) ≤ C_μ^kμ(D^t(z))` gives `D⁻_{Δφ}(Σ) ≥ (C_μ^kK)^{−1} > 0`, where `μ(D^{T′}(σ)) ≤ K` by (4).
- The conclusion is then `D⁺(Λ) ≤ 1/2π − D⁻(Σ) < 1/2π` by superadditivity, with no `(1 ± ε)` bookkeeping and no
  avoidance property of multipliers.
- **Status:** M18 (N18-3); rv3 (verified); confirmed by the Lean proof (M18 §6, `exists_sparse_avoiding`,
  `upperDensity_add_lowerDensity_le`), with the simpler construction above.
- **Lean:** `exists_sparse_avoiding`, `upperDensity_add_lowerDensity_le`.

---

## Appendix (pp. 911–914)

### N-150 (T) — Lemma 47, proof, the `L^∞` step, p. 912
- **Printed** (l. 3861–3921), with corrections:
  - "For any `z ∈ supp(∂̄F)` define `U`" → "for any `z ∈ ℂ`" (medium confidence);
  - `V(\zeta)= u(\rho(z)\zeta+z)` → `U(\rho(z)\zeta+z)`;
  - `\sup_{w\in D(\eta)}|\db U(w)|^2 e^{-2\phi(w)} \rho(z)` → `\sup_{w\in D(z)}…\rho^2(z)`;
  - `|V(0)|^2 e^{-\phi_z(0)}` → `e^{-2\phi_z(0)}`;
  - `\Delta\psi=\Delta\phi_\eta` → `\Delta\phi_z`;
  - `\psi(z)=v(\rho(z)\zeta+z)` → `\psi(\zeta)=…`;
  - in the bound `\int_{D(z)}|U|^2e^{-2\phi}\le…\|u\|^2` a factor `K²` is missing.
- These are typos in the rescaling argument; the argument is unaffected.
- **Status:** B52 (source check); M22; rv9. The formal proof (M22) does not follow the rescaling argument (it uses
  Lemma 19(a), N-170), so these typos are only checked by hand.


### N-167 (E) — Appendix, the opening reduction, p. 910
- **Printed** (l. 3772–3774): "since then we can apply this to `$\varepsilon\delta /m\; \phi(z)$`, take the `$m$`-th
  power and use Lemma~\ref{distance} to conclude."
- **Correct:** apply it to `(ε/N)φ` and take the `N`-th power, with `Nδ ≥ m/δ′`, `δ′` the exponent of Lemma 4(b)
  (`δ` is that of Lemma 2, the same for all positive multiples of `φ`, which share the doubling constant). The decay of
  `P` for `(ε/N)φ` is measured with `ρ_{(ε/N)φ} ≃ ρ_φ`.
- **Why:** the printed choice gives the factor `e^{εδ(φ(z)−φ(η))}`, not `e^{ε(φ(z)−φ(η))}`, and the decay
  `(ρ(η)/|z−η|)^{mδ}`, which is too small already for `φ = |z|²` (where `d_φ ≃ |z−η|/ρ(η)`, so `1/(1+d_φ^m)` needs
  decay of order `m`), and more so with the printed Lemma 4(b).
- **Status:** referee of the corrected TeX (`fixed/REFEREE_REPORT.md`, F12); M22; rv9 (F5); confirmed by the Lean proof
  (M22, `appendix_reduction`).
- **Lean:** `appendix_reduction` (the decay is `(1+|z−η|/ρ(η))^{−m}`, as in `theorem18`, so `Nδ ≥ m`).
- **TeX:** l. 3772–3774 → "since then we can apply this to $(\varepsilon/k)\phi$ and take the $k$-th power, with
  $k\in\N$, $k\delta\geq m/\delta'$, $\delta'$ the exponent of Lemma~\ref{distance}(b) (the proof below gives
  $\delta=1$, for every positive multiple of $\phi$), and use Lemma~\ref{distance} to conclude (the lower bound
  survives …)" (wording after the second refereeing, `fixed/REFEREE_REPORT_2.md`; first version: referee F12).

### N-168 (E) — Appendix, the bound of `P_η`, p. 911
- **Printed** (l. 3775–3792): the claim `$|f_\eta(z)|\lesssim e^{\phi(z)-\phi(\eta)}\rho^2(\eta)/\rho(z)$`, then
  "we take `$P_\eta(z)=f_\eta(z)/(z-\eta)$` and use Lemma \ref{christ} to deduce that
  `$|P_\eta(z)|\lesssim e^{\phi(z)-\phi(\eta)}\frac{\rho(\eta)}{|z-\eta|}\bigl(\frac{|z-\eta|}{\rho(\eta)}\bigr)^{1-\delta}
  = e^{\phi(z)-\phi(\eta)}\bigl(\frac{\rho(\eta)}{|z-\eta|}\bigr)^{\delta}$`, `$z\notin D(\eta)$`."
- **The step used:** `ρ(η)/ρ(z) ≲ (|z−η|/ρ(η))^{1−δ}`. Lemma 2 gives `ρ(η)/ρ(z) ≲ (|z−η|/ρ(z))^{1−δ}`, with the radius
  at the far point in the denominator. The printed inequality is false: for `φ = |z|^{12}` and `η = 0`,
  `ρ(z) ≃ (1+|z|)^{−5}`, so `ρ(0)/ρ(z) ≃ |z|^5`. From the claim alone one gets only
  `|P_η(z)| ≲ e^{φ(z)−φ(η)}ρ²(η)/(ρ(z)|z−η|)`, which grows like `|z|⁴` there. It is the same misuse of Lemma 2 as in
  Lemma 4(b) (N-16). (The printed chain *is* the correct Lemma 2, with the roles `(z, η)`, if the claim read
  `|f_η| ≲ e^{φ−φ(η)}ρ(z)`; but Lemma 47 only gives `ρ²(η)/ρ(z)`, so the gap is real under either reading.)
- **Correct:** the conclusion holds. The printed claim (and Lemma 47) are true for each weight with constants that
  depend only on the doubling constant and the constants in `Δφ ≃ ρ^{−2}`; apply the claim, for fixed `η`, to the
  weight `φ̃ = φ − (N/2)log(1 + t²/R²)`, `t = |z−η|/ρ(η)`. Its Laplacian loses `2N/(R²ρ²(η)(1+t²/R²)²)`, which is
  `≤ ¼Δφ ≃ ρ^{−2}` for `R^{2δ₀} ≥ 16NC²/c₀` (`δ₀` the exponent of Lemma 2, `ρ(z) ≤ Cρ(η)(1+t)^{1−δ₀}`,
  `Δφ ≥ c₀ρ^{−2}`), so `φ̃` satisfies the assumptions uniformly in `η`, `ρ ≤ ρ_{φ̃} ≲ ρ` and `φ̃(η) = φ(η)`. The
  resulting `f_η` satisfies `|f_η(z)| ≲ e^{φ(z)−φ(η)}(ρ²(η)/ρ(z))(1+t)^{−N}`, and with `ρ(η)/ρ(z) ≲ (1+t)^γ`
  (Corollary 3, in the form of N-15) and `N ≥ γ`, `|P_η(z)| ≲ e^{φ(z)−φ(η)}ρ(η)/|z−η|` for `z ∉ D(η)`.
- **Also missing in print:** the bound on `D(η)`, where the claim only gives `|P_η| ≲ e^{φ−φ(η)}ρ(η)/|z−η|`
  (unbounded at `η`): it follows from the maximum principle applied to `P_η e^{−H_η}` on `D(η)` (Lemma 13).
- **Status:** M22 (found while writing the blueprint); rv9 (confirmed, with the counterexample); confirmed by the Lean
  proof (M22: the repaired argument; M23: the counterexample); the TeX repair re-audited (`fixed/AUDIT_D.md`).
- **Lean:** `appendix_lemma`, `appendix_claim` (with the factor `(1+|z−η|/ρ(η))^{−M}`), `appendix_peak`; the
  counterexample is `appendix_lemma2_step_false` (M23). The Lean proof puts the decay term into Hörmander's weight
  `ψ` (it proves the strengthened claim directly); the TeX puts it into the weight to which the printed claim is
  applied. The two are the same estimate.
- **TeX:** the claim stays as printed, followed by "The constant depends only on the doubling constant of
  $\Delta\phi$ and on the constants in $\Delta\phi\simeq\rho^{-2}$."; the paragraph "Once this is proved we take
  $P_\eta$ … use Lemma \ref{christ}" is replaced by "Once this is proved, fix $\eta$ … apply the claim to
  $\tilde\phi=\phi-\frac N2\log(1+t^2/R^2)$ …" with the Laplacian estimate, the display through Corollary~\ref{rho}
  and the maximum principle on $D(\eta)$. Lemma 47 and its proof are unchanged (except N-150, N-169). This is the
  smaller of two repairs (`fixed/AUDIT_D.md` §2.2); the first version carried the factor through Lemma 47 and its
  proof. Refereed (`fixed/REFEREE_REPORT_2.md`) in the first version; the GAP found there (the Appendix did not prove
  the lower bound `|P_η| ≳ e^{φ−φ(η)}` on `D^{r₀}(η)` that Theorem 18 now includes, N-58) is closed by a
  Schwarz-lemma paragraph, kept in the present version.

### N-169 (G, minor) — Appendix, `u(η) = ∂u(η) = 0`, p. 912
- **Printed** (l. 3853–3858): "`$e^{-2\psi(z)}\simeq |z-\eta|^{-4}$` for `$|z-\eta|\leq \epsilon\rho(\eta)$`, thus
  necessarily `$u(\eta)=\partial u(\eta)=0$`." (The print has `|z−η| ≤ ρ(η)`.)
- **Missing:** `∂̄u = ∂̄F = 0` on `D(η)`, so the Hörmander solution `u ∈ L²_loc` has a holomorphic representative near
  `η`, at which `u(η)` makes sense; `∫_{D(η)}|u|²|z−η|^{−4} < ∞` then forces a zero of order 2.
- **Status:** M22; rv9 (F3); confirmed by the Lean proof (M22, `appendix_entire_step`).
- **Lean:** `appendix_lemma` (`OC.removable_of_lintegral_div_normSq` applied to `(F − f)/(z − η)`).
- **TeX:** l. 3858: "thus necessarily" → "since $\db u=\db F=0$ on $D(\eta)$, $u$ is holomorphic there, and thus
  necessarily".

### N-170 (S) — Appendix: neither [Be, Lemma 3.1] nor the logarithmic potential is needed, pp. 911–912
- **Remark:**
  - The `L^∞` step only needs the paper's own Lemma 19(a), applied to the entire `f_η = F − u`: its local `L²` norm on
    `D(z)` is bounded by those of `F` (explicit) and `u` (the Hörmander estimate), and `|u| ≤ |F| + |f_η|`.
  - The log-potential `v` of `Δφ|_{D^s(η)}` can be replaced by the explicit `log|z−η| − ½log(|z−η|² + R²ρ²(η))`
    (harmonic off `η` up to an explicit term), which makes "`v` bounded above, `−v ≤ C` on `supp ∂̄F`" immediate.
- **Status:** M22; rv9 (F6); confirmed by the Lean proof (M22, `appendix_pointwise`).
- **Lean:** `appendix_lemma` (via `lemma19a_pow`), `appendixWeight`.

---

## Formalization divergences

### N-02 (D) — weights are pairs `(φ, μ)`, and `φ` is continuous
- **What we do:** a weight is a pair `(φ, μ)` (`IsDoublingWeight φ μ`):
  - `φ` is continuous;
  - `Δφ = μ` in the sense of distributions;
  - `μ` is a nonzero doubling measure.
- **Why it is no loss:**
  - A subharmonic function with doubling Laplacian is continuous ([C, Lemma 2.8], quoted on p. 876). Locally it is a
    harmonic function plus the potential of a doubling measure (N-31).
  - Conversely, every `IsDoublingWeight` is subharmonic.
  - The paper's "nonharmonic" (p. 862) is `μ ≠ 0`.
- `Δ` is the standard Laplacian (N-10).
- **Status:** M00 §1.1; rv1; rv3 §2.

### N-172 (D) — the weights `|z|k(arg z)`: the hypothesis is stated on `k`
- **What we do:** "`G` bounded smooth convex, the curvature of `∂G` bounded above and below" (p. 863) is stated as:
  `k` is `C²`, `2π`-periodic and `0 < a ≤ k + k″ ≤ b`.
- **Why it is no loss:** for the support function `k` of a convex `G`, `k + k″` is the radius of curvature of `∂G` at
  the point with outer normal `e^{iθ}`. The paper itself uses this form on pp. 862 and 866 ("`h` trigonometrically
  strictly convex"). For `C²` periodic `k`, `0 < a ≤ k + k″ ≤ b` is equivalent to `k + k″ > 0`; `k` may be negative
  (`0 ∉ G`).
- **Lean:** `example_homogeneous`, `example_homogeneous_sqrt`, `example_FG`.

### N-03 (D) — no path metric `d_φ`
- **What we do:** `d_φ(z,ζ)` is replaced by `|z−ζ|/ρ(z)` (`qdist`), or `|z−ζ|/ρ(ζ)`.
- **Why it is equivalent:**
  - By Lemma 4 (corrected, N-16) the two are comparable at bounded scale and polynomially comparable at large scale.
  - Every statement where `d_φ` appears has the form "for all (large) `m`, … `1/(1 + d_φ^m)` …", so the two forms are
    equivalent.
  - The main theorems do not involve `d_φ`.
- **Details:**
  - Since `qdist` is not symmetric, decay estimates are stated in both orientations, with the comparison
    `(1 + q(z,ζ))^δ ≲ 1 + q(ζ,z)` from Lemma 2.
  - The `d_φ`-balls `B(z,r)` of p. 870 become `ρ`-discs `D^r(z)`.
  - `d_φ` itself is defined only in the optional module M21, via polygonal paths, to prove the corrected Lemma 4. The
    equality with the paper's infimum over piecewise `C¹` curves is not proved; only the easy inequality is noted.
- **Status:** README §2.5; M03; M21; rv1.

### N-151 (D) — sets, not sequences
- `Λ : Set ℂ`, and "subsequence `Λ′`" is `Λ′ ⊆ Λ`.
- Repetitions cannot be expressed. This is harmless: the paper itself writes `Λ ⊂ ℂ` (Lemma 27), and repetitions of
  bounded multiplicity change neither side of Theorems A and B.
- **Status:** README §2.3; rv3 §2.

### N-152 (D) — values in `[0, ∞]`; densities for every `Λ`
- Measures, the norms `fockNorm` and `seqNorm`, counts (`encard`), sums over `Λ` and the densities are `ℝ≥0∞`-valued.
- The densities are defined for every `Λ`; the paper defines them only for `ρ`-separated `Λ`, and Theorems A and B
  apply them only to separated sets. The numerator uses the closed disc and the denominator the open disc, as printed.
- The interpolation constant is a lemma, not part of the definition of `Int`.
- `Samp` for `p = ∞` requires only the right inequality, as printed.
- **Status:** M00 §1.3; rv3 §2.

### N-153 (D) — uniform constants
- **Why:** §4 applies the toolbox (Lemma 19, Theorems 17, 18, C, …) to the translated weights `φ_{x_n}` and to
  `(1+ε_n)φ_{x_n}`, and needs one constant for the whole family. The paper leaves this implicit.
- **What we do:** every toolbox statement has constants depending only on the doubling constant (and the regularity
  constants), in the form `∀ Cd, ∃ C, ∀ φ μ, … → …`.
- **Status:** README §2.6.
- **Lean:** `theoremC_uniform`, `theorem17_uniform`, `remark6_uniform`, `lemma27a_uniform`.

### N-154 (D) — the regular class replaces the standing assumption of Remark 5
- **The paper:** after Remark 5 it assumes `φ ∈ C^∞`, `Δφ ≃ ρ^{−2}` and `|∇Δφ| ≲ ρ^{−3}`. What is used: `Δφ ≃ ρ^{−2}`
  (`σ ≃ μ`), and `|∇Δφ| ≲ ρ^{−3}` only in Lemma 24, through Arzelà–Ascoli.
- **What we do:** the class `IsRegularWeight φ w Cd K`:
  - `Δφ = w dm`, with `w` continuous;
  - `K^{−1}ρ^{−2} ≤ w ≤ Kρ^{−2}`;
  - `|w(z) − w(ζ)| ≤ K|z−ζ|ρ(z)^{−3}` for `|z−ζ| ≤ ρ(z)`.

  It is invariant under scaled translations (same `Cd`, `K`) and closed under locally uniform limits of densities;
  `C^∞` is not.
- **Where it is used:** §§3.4–3.5, and the strict inequality in Theorem B (⇒), through Lemma 33. These are proved for
  regular weights and transferred with Theorem 14 (M08 shows that `Int`, `Samp`, `ρ`-separation, finite unions and
  both densities are invariant).
- **Everything else** is proved for every doubling weight: §§2–3.3, Lemma 34, Theorems 35, 36, 39, Theorem A, and
  Theorem B (⇐) (N-69, N-101).
- Theorem 14 itself is stated with `ψ ∈ C^∞`, as printed (an earlier design omitted it; R-15).
- **Status:** README §2.7–2.8; M00 §3.2; M08; rv3 (F7); rv4 (m1).

### N-155 (D) — gradients are avoided
- **What we do:** Lemma 19(b) (gradient of `|f|e^{−φ}`, which needs a `C¹` weight) is replaced by an oscillation
  estimate valid for every doubling weight:
  `||f(w)|e^{−φ(w)} − |f(z)|e^{−φ(z)}| ≤ C(|w−z|/ρ(z))^κ(∫_{D^r(z)}|f|^pe^{−pφ}dσ)^{1/p}`, `κ = γ/2`.
- This is a Hölder modulus instead of the Lipschitz modulus of 19(b); every use needs only a modulus tending to `0`.
- Theorem 18 includes the lower bound on `D^r(η)` (N-58).
- **Status:** README §2.9; M07; rv6.
- **Lean:** `oscillation`, `oscillation_small`, `theorem18_strong`.

### N-156 (D) — Theorem C
- One solution `u` for all `p ∈ [1, ∞]`: the operator is linear and independent of `p`.
- The implicit hypotheses are explicit: `f` measurable, and `‖fe^{−φ}ρ‖_{L^p} < ∞` for some `p ≥ 1` (admissibility).
- A uniform form (constant depending only on `C_Δφ`) and a `σ`-form (N-63) are added.
- The solution is one kernel `H(z,ζ)/(π(z−ζ))`, `H(z,ζ) = P_{n(ζ)}(z)/P_{n(ζ)}(ζ)`, with a measurable partition, instead
  of `Σ_λ u_λ`.
- **Status:** M10; rv6.
- **Lean:** `theoremC`, `theoremC_uniform` (comparator), `theoremC_sigma_uniform`.

### N-157 (D) — Theorems 17 and 18, and Lemma 15
- **Theorem 17:** `d_φ(z, Z)` is replaced by `dist(z,Z)/ρ(z)` (equivalent by Lemma 4(a), given density), and
  `g(z₀) = 0` is included. Strong uniform forms add:
  - avoidance of a separated set `Λ₀`;
  - the counting bound `n_Z(z, tρ(z)) = (1/2π)μ(D^{t±o(t)}(z))`;
  - constants depending only on `C_μ`.
- **Theorem 18:** decay `(1 + (|z−η|/ρ(η))^m)^{−1}` instead of `(1 + d_φ^m)^{−1}` (equivalent as a family over `m`),
  plus the lower bound on `D^r(η)`.
- **Lemma 15** is strengthened: signed cell measures, prescribed atoms, avoidance of a separated set, any number of
  points `N_k ∈ [N₀, N₁]`, nodes in `D̄(c_p, Bρ(c_p))`.
- **Status:** M06; M09; rv5; rv6.
- **Lean:** `theorem17`, `theorem17_strong`, `theorem18`, `theorem18_strong`, `lemma15`.

### N-158 (D) — translations and weak limits
- The scaled translation `τ_{x,s}(z) = x + sz` is allowed at every scale `s > 0` (N-73).
- The class `W_φ` is replaced by regular weights with `ρ(0) ∈ [C₀^{−1}, C₀]`.
- For `|ζ| < 1` the kernel `κ` uses `(2π)^{−1}log|z−ζ|` instead of `(2π)^{−1}log|1 − z/ζ|`. The difference depends
  only on `ζ` and cancels in `φ_x`.
- Weak limits are taken along any translates `φ∘τ_x − Re H` (`H` entire), not only the canonical `φ_x`. This is
  equivalent, because the theorems are invariant under `φ* ↦ φ* + Re G`.
- Lemma 24 is stated for the densities of regular weights. The limit is regular with the same constants, which is
  stronger than `C_{Δφ*} ≤ C_{Δφ}`.
- **Status:** M11; M12 (W-6, W-8); rv4; rv7 §2.
- **Lean:** `tau`, `pullback`, `lemma22b`, `lemma24`, `IsWeakLimit`.

### N-159 (D) — Lemma 12: `ν_z` as a measure on `ℝ`
- The paper's `ν_z` lives on `ℝ⁺`, with `I^r(x) = (x−r, x+r) ∩ ℝ⁺`.
- As a measure on `ℝ` (carried by `[0, ∞)`) it is doubling only at centres `x ≥ 0`. For `x = −3r/2`, `I^r(x)` misses
  `[0, ∞)` but `ν_z(I^{2r}(x)) > 0`. So `lemma12` is stated for `x ≥ 0`.
- This is not a gap of the paper (R-08).
- **Status:** M04; rv5.

### N-160 (D) — not formalized
- in the introduction: Lyubarskiĭ's Paley–Wiener theorem `E²(G) ≅ 𝓕_G` (a cited result of [Lyu88], not a claim of the
  paper) and the Lutsenko–Yulmukhametov remark ("it seems plausible", "it seems likely": not a claim);
- the converse inclusion for `α = −2` for a general doubling `Δφ` (N-06; open);
- "the support of `μ` has positive Hausdorff dimension" (p. 868);
- `d_φ`, outside M21.
- Formalized since the first version of this entry: the Appendix (M22) and the claims about the examples of the
  introduction, including both provable directions of `α = −2` (M23).
- **Status:** blueprint README §4.

---

## Refuted or withdrawn claims

Claims made by one agent and refuted by another (or by the compiler of this notebook) are kept here, because they are
useful to the author: they mark places that look wrong but are not.

### R-01 — Lemma 19(a), p. 883: "the printed `≃` holds only as `≲`"
Refuted (rv6 F7). The chain `(C/ρ²(z))∫_{D^r(z)}|f|^pe^{−p(h_z+φ(z))} ≃ ∫_{D^r(z)}|f|^pe^{−pφ}dσ` is two-sided:
- Lemma 13 gives `|h_z + φ(z) − φ| ≤ A` in both directions;
- Corollary 3 gives `ρ(ζ) ≃_r ρ(z)` on `D^r(z)`.

### R-02 — Theorem 17, p. 881: "a factor `1/2π` is missing in the bound of `S₂`"
Refuted (rv6). The integrand `log(2γρ(z)/|z−ζ|) ≥ log 2 > 0` on `D^γ(z)` and `1/2π < 1`, so the printed quantity is a
valid, if lossy, upper bound.

### R-03 — Theorem 17, p. 881: "the printed definition of the near cells does not guarantee that they contain the nearest point"
Overstated (rv6 F6). The printed definition works; only a two-line argument is missing (N-52).

### R-04 — Theorem C, p. 884: "Marcinkiewicz would need the operator on `L¹ + L^∞` and gives only weak type"
Refuted (rv6 F10). The operator is linear and defined on `L¹ + L^∞`, and with strong-type endpoints Marcinkiewicz gives
strong type `(p,p)`. The Schur test is a simplification, not a repair (N-67).

### R-05 — Lemma 34(e), p. 898: "the exponent should be `d^{pm}_φ`"
Refuted (rv2 §3). The printed `d^m_φ` is a valid, weaker bound, since `d_φ(z,λ) ≥ 1` off `D^r(λ)` for `r` large, so
`d_φ^{−pm} ≤ d_φ^{−m}`.

### R-06 — Lemma 16, estimate (9), p. 879: "erratum in the exponents"
Not an erratum (rv4). `r^ε ρ_φ ≲ ρ_r ≲ r^m ρ_φ` is correct for `r ≥ 1`, with `ε = γ` and `m = 1/γ`. Only the letter
`ε` clashes with the `ε` of Lemma 16; (16) on p. 905 inherits a further notational clash (N-129).

### R-07 — Theorem 14, p. 879: "`ν̃(G(a,s)) ≃ μ(G(a,s))` is not literally true"
Partly refuted (rv4). With `≃` meaning "up to multiplicative constants" it is true, and the printed chain proves
doubling. Only the explicit constant `2C_Δφ` ignores the `≃` constants (N-44). The exact sandwich is needed only for
Remark 5 (N-32).

### R-08 — Lemma 12, p. 874: "`ν_z` is doubling only at centres `x ≥ 0`" as a gap
Not a gap of the paper (rv5). The paper works on `ℝ⁺`; the restriction is a formalization artefact (N-159).

### R-09 — Theorem 31, p. 895: "`Σ_λ∫_{D(λ)}|g|^pe^{−pφ}dσ ≲ ‖g‖^p` needs disjoint discs"
The paper is fine (rv7). Bounded overlap of the `D(λ)` for a `ρ`-separated `Λ` is standard.

### R-10 — Lemma 33, p. 896: "Beurling's bound `(1 + 2M)/σ` is false for `p < ∞`"
Rephrased (rv7). It is unproved for `p < ∞`, not shown false (N-97).

### R-11 — Lemma 2, p. 869: "the orientation may be wrong" (`fixed/SOURCE_DIFFERENCES.md` §3c)
Resolved (M02, rv1). The printed form is true (N-13).

### R-12 — Lemma 13, p. 875: "the Riesz decomposition (7) is not justified"
Not a gap of the paper (rv6). The paper's `φ` is subharmonic and (7) is the standard Riesz decomposition. For a weight
given only by its distributional Laplacian the formalization needs another route (log potential and Weyl's lemma).

### R-13 — Lemma 38, p. 902: "the dual functions `g_λ` have no decay"
Overstated (rv2). They have first-order decay `ρ(λ)/|z−λ|`, which is not enough for Lemma 6 (N-111).

### R-14 — Theorem 18, p. 882: "`B(λ, r)`, `B(σ_i, ε)`, `B(η, K)` must be `ρ`-discs, not Euclidean discs"
Refuted (added while compiling; the blueprint M09 and rv6 had accepted it). `B(z,r)` is the `d_φ`-ball, defined on
p. 870 (TeX l. 548–551: "we denote `B(z,r) = {ζ ∈ ℂ : d_φ(z,ζ) < r}`"). It is comparable to `D^r(z)` at bounded scale
(Lemma 4(a)), so the proof of Theorem 18 needs no change of notation. The same remark applies to `B(λ, 10δ)` in
Lemma 45 (N-145, where the change is suggested only for convenience of constants).

### R-15 — Theorem 14: "`ψ ∈ C^∞` is not obtained"
Withdrawn (M08, rv4 m1). `Δψ` has a smooth density, so `ψ` is smooth by Weyl's lemma (standard elliptic regularity).
The comparator statement `theorem14` includes `ψ ∈ C^∞`.

---

## Differences between the TeX preprint and the printed version

Source: `fixed/SOURCE_DIFFERENCES.md` §1–2, which compared all 53 printed pages, every formula, with `ph46.tex`. The
print is the TeX after copy-editing. The mathematically relevant differences are D1 and D2, both repaired in print.
For the corrected version, which starts from the TeX, the following changes should be adopted.

- **D1** (p. 893, l. 2393–2394): "by Theorem \ref{estimacions-dbar}" compiles to "Theorem 1", because the label sits
  inside the unnumbered `TheoremC` environment (l. 355). The print has "Theorem C". **TeX:** write `Theorem~C`. This
  is the only `\ref{estimacions-dbar}`.
- **D2** (p. 868, l. 409–410): "the interpolation and sampling problems for `$\Fpa$` and `$\mathcal F_{\psi,\alpha}^p$`
  are equivalent". `F^p_{ψ,α}` is never defined; the print has `F^p_φ` and `F^p_ψ`. **TeX:** adopt the print.
- **D3** (p. 903, l. 3219–3221): "By Lemma~\ref{distance}, Then, Green's identity yields" (a broken sentence); print
  "By Lemma 4, Green's identity yields". **TeX:** see N-117: Lemma 4 plays no role.
- **D4** (p. 909, l. 3642): `$\|f_k\|_{\phi,\infty}$` (notation used nowhere else); print `‖f_k‖_{F^∞_φ}`.
  **TeX:** `\|f_k\|_{\Finfa}`.
- **D5** (p. 911, l. 3761–3762): the heading "Appendix. Alternative construction of peak functions. (Theorem~\ref{weight})"
  loses "(Theorem 18)" in print. Optional.
- **D6, D7** (bibliography, l. 3958–3961 and 4002–4005): the print adds series and volume: "NATO Sci. Ser. II Math.
  Phys. Chem. 37" (Drasin) and "Cambridge Studies in Advanced Mathematics 44" (Mattila). **TeX:** adopt.
- **D8:** journal-style labels (`[Be]`, `[Beu]`, `[C]`, …) instead of amsalpha keys; the same 25 entries, with the same
  targets and locators; MR numbers dropped. No change needed. The cite-key map is in `fixed/SOURCE_DIFFERENCES.md` §1a.
- **D9** (front matter): the TeX `\date{May 22, 2002}` is stale. The file already contains the acknowledgement to the
  referee (l. 399–401), so it is the post-referee manuscript. The print has "Submitted: July 2002; Revision: December
  2002; Revision: February 2003", no table of contents, keywords or MSC line, and a reworded footnote. **TeX:** update
  the date line.
- **New** (added while compiling; checked on the render of p. 862): l. 110 `$\mu(D(z,\rho(z))=1$` lacks a parenthesis;
  the print has `μ(D(z,ρ(z))) = 1`.
- **Copy-editing** (`fixed/SOURCE_DIFFERENCES.md` §1b): "This the case" → "This is the case", "polinomially" →
  "polynomially", "which was was" → "which was", "similiarly to" → "similar to", "an stopping-time" → "a
  stopping-time", "such that that" → "such that", "devoted to prove" → "devoted to proving", "bellow" → "below", "big
  enough" → "large enough", and similar. Adopt the printed wording.
- **Labels** (`fixed/SOURCE_DIFFERENCES.md` §2): `estimacions-dbar` (`TheoremC`), `dibuix` (figure without caption),
  `G_n`, `G_n_lambda` (`equation*`) and `ineq_weak`, `ineq_weak_2` (`multline*`) sit in unnumbered environments and
  would print wrong numbers if referenced. Only the first is referenced (D1).
  - Lemma 16 (l. 1409), Lemma 26 (l. 2189), Lemma 29 (l. 2509), Lemma 46 (l. 3690) and Lemma 47 (l. 3811) have no
    label. The TeX changes above cite them literally; add labels if new references are introduced (N-89, N-108,
    N-114, N-118).

---

## Log of issues found during the Lean implementation

Issues found while proving the statements are logged here as I-entries, as in the companion projects. They concern
the formalization, not the paper, unless stated otherwise.

### Paper-level findings of the implementation phase

Every frozen statement is now proved. No module found a new erratum (E), typo (T) or gap (G) of the paper: each
implementation record says that the formal proofs confirm the entries of its blueprint. The proofs did find simpler
routes. They are recorded in the paper sections, as six new entries and as updates of existing ones.

| Entry | Place | What |
|---|---|---|
| N-161 (S, new) | Lemma 12, p. 874 | `ν_z` is doubling by Vitali's covering lemma: no sectors, no maximal separated set, no case `x < 2r`. |
| N-162 (S, new) | Theorem 14, p. 879 | The doubling of the regularised measure needs neither Lemma 11 nor `ε(s)/s → 0` (three regimes, doubling of `μ`); `ρ_ν ≃ ρ_μ` follows from the definition of `ρ`. |
| N-163 (S, new) | Lemma 19, pp. 883–884 | (a) is the case of inner radius `0` of (c): one mean value bound on annuli. |
| N-164 (S, new) | Lemma 27(c), p. 891 | Bounded counts give a finite union of separated sequences by iterated maximal separated subsets: no colouring, no countability. |
| N-165 (S, new) | Theorem 31, p. 895 | The closing integral is replaced by area counting on dyadic scales. |
| N-166 (S, new) | Lemma 33, pp. 896–897 | One approximant (one tolerance) suffices; with varying sets the same argument gives the uniform Lemma 33 of N-144. |
| N-121 (G, resolved) | Lemma 40, p. 904 | The step "Lemma 9 with `r^k = t^τ`" is replaced by a correct inclusion: `ϵ(t) = A(1+t)^{1−δ/2}` and the excluded disc `D^{R(t)}(i)`, `R(t) → ∞` (Lemma 2 and (6)). The printed disc `D^{εϵ(t)}(i)` is too large. The formal proof avoids the step (N-122). |
| N-13 (S, updated) | Lemma 2, p. 869 | A two-line proof: reverse doubling and doubling on discs of mass `1`. |
| N-37 (S, updated) | Theorem 14 | Smoothing `μ`: confirmed. |
| N-94 (T, updated) | Corollary 32, p. 896 | With the corrected multiplicity, one formula `g_μ` serves every `μ ∈ Λ`, including the deleted point: confirmed. |
| N-122 (S, updated) | Lemma 40 | The dimension argument uses only Lemma 34(a), (c), the Bessel inequality and the sampling upper bound. |
| N-125 (G, updated) | Theorem 39 | Item 1 holds for the corrected `ϵ(t)` of N-121. |
| N-129 (G, updated) | (16), p. 905 | (16) follows from the growth `ρ_{μ/t} ≳ t^γρ_μ` (from (4)), without (9): confirmed. |
| N-143 (E, updated) | Lemmas 45–46 | The formal route (auxiliary sequence, points `c_j` on a segment) is recorded; the corrected §8 of `fixed/` was re-checked and is correct. |
| N-149 (S, updated) | §8 | The auxiliary sequence is a maximal separated subset of the points far from `Λ`: no net, no moving of points, no counting bound. |
| N-24, N-83 (updated) | Lemma 12, Lemma 27(c) | Pointers to N-161 and N-164. |

The corrected TeX in `fixed/` applies N-121. The S entries need no TeX change (`fixed/CHANGES.md`).

### I-01 (D) — Transfer between comparable weights needs measurable weights
Found while implementing M08 (`Transfer.lean`). Seven frozen statements (`IsComparableWeight.{fockNorm_le,
exists_fockNorm_le, memFock_iff, isSampling_iff, isInterpolating_iff}`, `isSampling_iff_of_comparable`,
`isInterpolating_iff_of_comparable`) were false as frozen: `|φ − ψ| ≤ C` does not make `ψ` measurable, and in Mathlib
`eLpNorm` of a non-`AEStronglyMeasurable` function is `∞`. Counterexample: `φ = |z|²`, `ψ = φ + 1_V` with `V` not
Lebesgue measurable, `μ = ν = volume`, `C = 1`; then `F^p_ψ = {0}` for `p < ∞`. Approved change: the seven lemmas
assume `Measurable φ`, `Measurable ψ` (`scripts/check_statements.py`, APPROVED). Every weight of the paper is
continuous (`IsDoublingWeight` includes continuity), so nothing downstream is affected. No change to the paper.

### I-02 (D) — Translation operators need a measurable harmonic part
Found while implementing M11 (`Translations.lean`). `lemma22b` (and its M12 wrapper `fockNorm_transl`) were false as
frozen for `p < ∞`: the operator `T f = (f ∘ τ) e^{-H}` with `Re H = φ ∘ τ − ψ` was allowed an arbitrary `H`, and for a
non-measurable `H` (e.g. `H = iπ 1_N`, `N` non-measurable) `(T f) e^{-ψ}` is not measurable, so its `eLpNorm` is `∞`.
Approved change: both statements assume `Measurable H` (in the paper `H` is entire). No change to the paper.

### I-03 (D) — Unused hypotheses removed from `fockNorm_add_le`
Found while implementing M07 (`Local.lean`). The triangle inequality `fockNorm_add_le` was frozen with the hypotheses
`Continuous φ`, `Continuous f`, `Continuous g`, which its proof does not need (in Mathlib `eLpNorm_add_le` holds without
measurability, because a non-measurable function has `eLpNorm = ∞`). They were removed (approved change) to fix the
unused-variables linter warnings. No change to the paper.

### I-04 (D) — Unused hypothesis removed from `beurling_insert`
Found while implementing M13 (`NoSampInt.lean`). After I-03, the hypothesis `Continuous φ` of the frozen
`beurling_insert` (Beurling's inequality `M(Λ ∪ {z}) ≤ M + (1 + C₀M)/σ`) became unused; it was removed (approved
change). No change to the paper.

### I-05 (D) — Port to Lean v4.37.0-rc2 (25 December 2026)
The project was moved from Lean / Mathlib v4.36.0 to Lean v4.37.0-rc2 and Mathlib `a7bad5a`. No statement of a main theorem
and no definition changed: `MMOChallenge.lean` is the same file. The statements use `eLpNorm`, whose definition is the same in
the two versions of Mathlib (`MemLp`, which changed for `p = 0`, does not appear in them). No change to the paper.

### Blueprint corrections

Errors in the blueprint text, not in the paper, found during the implementation. The original blueprint sections are
kept as written. The correction is in the implementation notes of the module (section given), and the formal proof
follows the correction.

- **M08 §4.1, §6.1** (`Transfer.lean`): seven transfer lemmas were stated and proved without measurability of the
  weights. That is false with Mathlib's convention that `eLpNorm` of a non-measurable function is `∞`. The statements
  were corrected (I-01, M08 §7.1).
- **M11 §4.5** (`lemma22b`), **M12 §4.15** (`fockNorm_transl`): no measurability of the harmonic part `H`; false for
  `p < ∞`. Corrected (I-02, M11 §7.1).
- **M07 §4.1** (`fockNorm_add_le`), **M13 §4.21** (`beurling_insert`): the statements had hypotheses that the proofs
  do not use. They were removed (I-03, I-04).
- **M13 §4.9** (`exists_cutoff`): the cut-off `smoothTransition((R₂ − |z|)/(R₂ − R₁))` is not smooth at `0` as a
  composition, since `|z|` is not differentiable there. It is constant near `0`, but that needs a gluing step. Replaced
  by `smoothTransition((R₂² − |z|²)/(R₂² − R₁²))`, which is globally smooth with `|∂̄X| ≤ 2M/(R₂ − R₁)` (M13 §8.1). In
  §4.10 the choice `R₂ = R₁²` is unnecessary: `R₂ = 2R₁` works, by the sublinear growth `ρ(z) ≲ R^β`, `β < 1`, on
  `D̄(0,R)`.
- **M20 §3.4, step 1** (`weightedSpace_fockNorm`): the claim that `eLpNorm g p = (∫‖g‖^p)^{1/p}` holds "for every `g`,
  measurable or not" is false in this Mathlib. The formula needs `AEStronglyMeasurable`; otherwise `eLpNorm = ∞`. The
  proof splits on the measurability of `f e^{−φ}`, which holds exactly when that of `f e^{−ψ}` does (M20 §6.1).
- **M18 §4.3, §4.7**: not errors, but the planned constructions were replaced by simpler ones. The auxiliary sequence
  is now a maximal separated subset of the points far from `Λ` (N-149), and the points `c_j` of Lemma 45 lie on a
  segment (N-143). The docstring of `exists_sparse_avoiding` was updated (M18 §6).

The other deviations recorded in the implementation notes are simplifications or changes of constants, not
corrections. Those that concern the paper are N-161–N-166 and the updates listed above.
