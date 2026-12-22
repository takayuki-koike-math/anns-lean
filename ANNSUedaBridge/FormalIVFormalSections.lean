module

public import ANNSUedaBridge.FormalSpaceDefinition

/-! # ANNS IV.2.14. Sections on an open set of an intrinsic formal space -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace Compact
variable {R : LocRingSpC} {K L M : Set R.space} {U V : Opens R.space} {x : R.space}
open Intrinsic

/-- The canonical isomorphism with the completion is an isomorphism on
all open sets, with the actual analytic restriction as its forward map. -/
theorem open_bijective (h : IsFormal R) (U : Opens R.space) :
    Bijective (Model.restrictAnalytic (ideal R) (ideal R).support U) := by
  have : IsIso (FormalSpace.inclusionMap (ideal R)) := h.complete
  have : IsIso (FormalSpace.map (ideal R)) :=
    LocRingSpC.forget.map_isIso (FormalSpace.inclusionMap (ideal R))
  let f : (FormalSpace.space (ideal R)).toPresheafedSpace ⟶ R.space.toPresheafedSpace :=
    (FormalSpace.map (ideal R)).toHom
  have : IsIso f := by
    exact (LocallyRingedSpace.forgetToSheafedSpace ⋙
      SheafedSpace.forgetToPresheafedSpace).map_isIso (FormalSpace.map (ideal R))
  have : IsIso f.c := PresheafedSpace.c_isIso_of_iso f
  exact (ConcreteCategory.isIso_iff_bijective (f.c.app (op U))).mp inferInstance

def openEquiv (h : IsFormal R) (U : Opens R.space) :
    Ringed.Sections R.space U ≃+*
      Model.Sec (ideal R) (Model.onCenter (ideal R).support U) :=
  RingEquiv.ofBijective _ (open_bijective h U)

theorem openEquiv_res (h : IsFormal R) (i : V ≤ U) (s : Ringed.Sections R.space U) :
    openEquiv h V (R.space.presheaf.map (homOfLE i).op s) =
      Model.restrict (ideal R) (Model.onCenterMap (ideal R).support (homOfLE i))
        (openEquiv h U s) :=
  Model.restrictAnalytic_map _ _ _ _

end Compact

end ANNS.ChapterIV.SteinLimit
