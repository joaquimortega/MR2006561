# Vendored files

These files are an unmodified copy of a subset of the library `OrtegaCerdaMultipliers` of the
companion project

> J. Ortega-Cerdà, *Multipliers and weighted ∂̄-estimates*, Rev. Mat. Iberoamericana 18 (2002),
> 355–377 — formalization at `github.com/joaquimortega/MR1949832`, commit `0b811f4`
> (same author, Apache-2.0).

They are kept in their original namespace `OC` and are not modified, so that they can be updated
by copying.  The bridge between the statement-level definitions of this project (`MMO.*`, in
`MarcoMassanedaOrtega/Defs.lean`) and those of the vendored library (`OC.*`) is
`MarcoMassanedaOrtega/Bridge.lean`; the definitions coincide textually, so the bridge lemmas are
`rfl` or one-line unfoldings.

Files (the import closure of what this project uses):

| File | Content used here |
|---|---|
| `Defs.lean` | `OC.dbar`, `OC.IsWeakDbarSol`, `OC.IsSubharmonicWeight`, `OC.massRadius`, … |
| `Foundations/*` | Wirtinger calculus, polar coordinates, Pompeiu formula and Cauchy transform, Weyl's lemma for `∂̄`, mean-value estimates |
| `Doubling/{Abstract,Plane,Line,HypDisc,Export}` | local doubling theory (null spheres, porosity); needed by `Partition/Rectangles` |
| `Potential/*` | `∫ log|z−ζ| Δχ = 2πχ(ζ)`, Weyl's lemma for `Δ`, local potentials, the modified log kernels |
| `LogModulus*.lean` | a function harmonic off a discrete set with logarithmic singularities is `log|h|` |
| `Partition/Rectangles.lean` | rectangle combinatorics: `exists_rect_partition` (bisection and slicing into mass-one quasi-squares) |
| `Quadrature.lean` | Newton identities, `exists_multiset_psum` (points with prescribed power sums) |
| `ModelKernels.lean` | the Schur test (`schur_test`, `schur_test_le_max`) |
