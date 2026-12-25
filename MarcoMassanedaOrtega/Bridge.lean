/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import MarcoMassanedaOrtega.Basic
import OrtegaCerdaMultipliers

/-!
# Bridge to the vendored library `OrtegaCerdaMultipliers` (namespace `OC`)

The statement-level definitions of `Defs.lean` are textual copies of those of the companion
project MR1949832, so they agree definitionally with the vendored `OC.*` versions.
-/

open MeasureTheory Metric Set

namespace MMO

theorem dbar_eq_oc : dbar = OC.dbar := rfl

theorem isWeakDbarSol_eq_oc : IsWeakDbarSol = OC.IsWeakDbarSol := rfl

theorem massRadius_eq_oc : massRadius = OC.massRadius := rfl

theorem isSubharmonicWeight_iff_oc {Ω : Set ℂ} {φ : ℂ → ℝ} {μ : Measure ℂ} :
    IsSubharmonicWeight Ω φ μ ↔ OC.IsSubharmonicWeight Ω φ μ :=
  ⟨fun h ↦ ⟨h.continuousOn, h.finite_of_compact, h.carried, h.laplacian_eq⟩,
    fun h ↦ ⟨h.continuousOn, h.finite_of_compact, h.carried, h.laplacian_eq⟩⟩

theorem isDoubling_iff_oc {μ : Measure ℂ} : IsDoubling μ ↔ OC.IsDoubling μ := Iff.rfl

end MMO
