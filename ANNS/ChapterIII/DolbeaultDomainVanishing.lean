module

public import ANNS.ChapterIII.DolbeaultDomainCartan
public import ANNS.ChapterIII.DolbeaultUnderlying
public import ANNS.ChapterIII.AtlasDimension

/-! # ANNS III.2.117. All positive degrees and arbitrary vector bundles on Stein domains -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Domains
open Coherence
set_option backward.defeqAttrib.useBackward true

open HolBundle HolBundle.Presentation HolBundle.Presentation.Dolbeault
open ANNS.NonnegativeCohomology
variable {Ω : Opens (H n)} (h : Cartan.DomainConvex Ω) {r p q : ℕ}

include h in
theorem domain_vanishing (E : Object (Atlas.domain Ω) r) (p q : ℕ) :
    Subsingleton (Dol E.data p (q+1)) := by
  let := Ω.isOpen.isLocallyClosed.locallyCompactSpace
  exact vanishing (Atlas.domain_pure Ω) (Tangent.omegaEncoding (Atlas.domain_pure Ω) p E)
    (on_domain h (Tangent.valued (Atlas.domain_pure Ω) p E).coherent) q

include h in
theorem domain_currents (E : Object (Atlas.domain Ω) r) (p q : ℕ) :
    Subsingleton (DolK E.data p (q+1)) := by
  let := Ω.isOpen.isLocallyClosed.locallyCompactSpace
  let := domain_vanishing h E p q
  exact (toCurrents E.data (Atlas.domain_pure Ω) p (q+1)).surjective.subsingleton

include h in
theorem solve (E : Object (Atlas.domain Ω) r)
    (v : E.data.Form ⊤ p (q+1)) (hv : E.data.dbar ⊤ p (q+1) v = 0) :
    ∃ u, E.data.dbar ⊤ p q u = v := by
  let := domain_vanishing h E p q
  exact primitive_of_subsingleton (E.data.dbar ⊤ p) (fun _ s ↦ E.data.dbar_square s) q v hv

include h in
theorem solve_currents (E : Object (Atlas.domain Ω) r)
    (v : E.data.CurrentForm ⊤ p (q+1)) (hv : E.data.currentDbar ⊤ p (q+1) v = 0) :
    ∃ u, E.data.currentDbar ⊤ p q u = v := by
  let := domain_currents h E p q
  exact primitive_of_subsingleton (E.data.currentDbar ⊤ p)
    (fun _ s ↦ E.data.currentDbar_square s) q v hv

end Domains

end ANNS.ChapterIII.ComplexGeometry
