# Formalization notebook

**Source:** N. Marco, X. Massaneda and J. Ortega-Cerdà, *Interpolating and sampling sequences for entire functions*,
Geom. Funct. Anal. 13 (2003), 862–914. Page numbers are the journal's.

This notebook records what we noticed in the source while formalizing it: mistakes, gaps, clarifications,
simplifications and deliberate divergences.

**Verification.** Every claim about what the paper prints is checked against renders of the publisher's PDF.
OCR text is not trusted for formulas.

**Entry types:**
- **E**: erratum (false as printed);
- **G**: gap or implicit step;
- **T**: typo;
- **S**: simplification;
- **D**: formalization divergence.

The status of each entry records whether an independent referee agent confirmed it.

---

## Seed entries (found while writing the blueprint; to be confirmed)

### N-01 (T) — Theorem 8(c), p. 872
"There exists `C < 0` such that `C⁻¹ρ(a_k) ≤ diam(R_k) ≤ Cρ(a_k)`" should read `C > 0`.

### N-02 (D) — weights are continuous
A weight is a continuous `φ` with distributional Laplacian `μ` (`IsSubharmonicWeight`). A subharmonic function with
doubling Laplacian is continuous ([Chr91, Lemma 2.8], quoted on p. 876), so this is no loss of generality.

### N-03 (S) — the metric `d_φ` is not needed
All uses of `d_φ` can be phrased with `|z − ζ|/ρ(z)`: Lemma 4 makes them comparable at bounded scales and polynomially
comparable at large scales, and every statement where `d_φ` appears is quantified over all (large) exponents `m`.
The main theorems do not involve `d_φ`.
