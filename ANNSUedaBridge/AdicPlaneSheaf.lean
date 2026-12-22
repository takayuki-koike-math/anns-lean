module

public import ANNSUedaBridge.AdicPlaneSections
public import Mathlib.Topology.Sheaves.Functors

/-! # ANNS IV.2.20. The actual formal completion of the plane along the axis as a sheaf of rings -/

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

def projection : TopCat.of Y ⟶ TopCat.of ℂ :=
  TopCat.ofHom ⟨identify.symm,identify.symm.continuous⟩

abbrev underlying := Model.presheaf J J.support

abbrev pushed := (TopCat.Presheaf.pushforward CommRingCat projection).obj underlying

abbrev directImage :=
  (TopCat.Sheaf.pushforward CommRingCat projection).obj (Model.completed J J.support)

def presheafIso : CommonDomain.formal ≅ pushed :=
  NatIso.ofComponents (fun A => (modelEquiv A.unop).toCommRingCatIso) (by
    intro X Z i
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    exact (natural i.unop.le t).symm)

def sheafIso : CommonDomain.sheaf ≅ directImage :=
  (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology (TopCat.of ℂ))
    CommRingCat).preimageIso presheafIso

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
