module

public import ANNS.ChapterIII.SteinSpaceNumbers
public import ANNS.ChapterIII.ComplexModels
public import ANNS.ChapterIII.DolbeaultUnderlying
public import ANNS.ChapterIII.AtlasDimension

/-! # ANNS III.2.155. The Dolbeault consequences of Cartan B on a Stein manifold -/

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

namespace SteinDolbeault
open AnalyticGeometry
open Coherence
set_option backward.defeqAttrib.useBackward true

open HolBundle HolBundle.Presentation HolBundle.Presentation.Dolbeault
open ANNS.NonnegativeCohomology
variable {A : Atlas X} [T2Space X] [SecondCountableTopology X]
    (b : A.Pure n) (h : SteinSpace A.object) {r p q : ℕ}

include b h in
theorem forms (E : Object A r) (p q : ℕ) :
    Subsingleton (Dol E.data p (q+1)) := by
  let := A.locallyCompact
  exact vanishing b (Tangent.omegaEncoding b p E)
    (theorem_2_165 (example_2_31_i A.manifold) h (Tangent.valued b p E).coherent).2 q

include b h in
theorem currents (E : Object A r) (p q : ℕ) :
    Subsingleton (DolK E.data p (q+1)) := by
  let := A.locallyCompact
  let := forms b h E p q
  exact (toCurrents E.data b p (q+1)).surjective.subsingleton

include b h in
theorem solve (E : Object A r)
    (v : E.data.Form ⊤ p (q+1)) (hv : E.data.dbar ⊤ p (q+1) v = 0) :
    ∃ u, E.data.dbar ⊤ p q u = v := by
  let := forms b h E p q
  exact primitive_of_subsingleton (E.data.dbar ⊤ p) (fun _ s ↦ E.data.dbar_square s) q v hv

include b h in
theorem solve_currents (E : Object A r)
    (v : E.data.CurrentForm ⊤ p (q+1)) (hv : E.data.currentDbar ⊤ p (q+1) v = 0) :
    ∃ u, E.data.currentDbar ⊤ p q u = v := by
  let := currents b h E p q
  exact primitive_of_subsingleton (E.data.currentDbar ⊤ p)
    (fun _ s ↦ E.data.currentDbar_square s) q v hv

end SteinDolbeault

end ANNS.ChapterIII.ComplexGeometry
