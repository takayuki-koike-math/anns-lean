module

public import ANNSUedaBridge.AdicPlaneSheaf

/-! # ANNS IV.2.20. Transport of germs from power series on one common open through the support homeomorphism -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace Cylinder.Plane
open FormalPrinciple.Change

open Oka (HolGerm)
variable {U V : Opens E} {p : E}

open Tower
open Oka.Preparation
variable {z : ℂ} {f : E → ℂ}

variable {A B : Opens ℂ}

open CommonDomain

open TopCat

open TopCat.Presheaf

def stalkIso (z : ℂ) : CommonDomain.formal.stalk z ≅ underlying.stalk (axis z) := by
  haveI h : IsIso (underlying.stalkPushforward CommRingCat projection (axis z)) :=
    stalkPushforward.stalkPushforward_iso_of_isInducing CommRingCat
      (f:=projection) identify.symm.isInducing underlying (axis z)
  exact (stalkFunctor (X:=TopCat.of ℂ) CommRingCat z).mapIso presheafIso ≪≫
    asIso (underlying.stalkPushforward CommRingCat projection (axis z))

theorem transport_germ (h : z ∈ A) (t : Series A) :
    (stalkIso z).hom (CommonDomain.formal.germ A z h t) =
      underlying.germ (traceOpen A) (axis z) h (modelEquiv A t) := by
  let f := underlying.stalkPushforward CommRingCat projection (axis z)
  change f ((stalkFunctor (X:=TopCat.of ℂ) CommRingCat z).map presheafIso.hom
    (CommonDomain.formal.germ A z h t)) = _
  rw [stalkFunctor_map_germ_apply]
  change f (pushed.germ A z h (modelEquiv A t)) = _
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (stalkPushforward_germ CommRingCat projection underlying A (axis z) h)) (modelEquiv A t)

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
