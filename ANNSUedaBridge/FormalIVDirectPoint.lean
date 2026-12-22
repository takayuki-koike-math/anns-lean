module

public import ANNSUedaBridge.FormalModuleStalk
public import ANNS.ChapterIII.ClosedObject

/-! # ANNS IV.2.16. Stalks of the direct image under a closed immersion -/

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

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
namespace FormalModules
variable {R : LocRingSpC} {M N P : Sh R} {x : R.space} {U V W : Opens R.space}
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

open TopCat.Presheaf

abbrev push (D : DefiningIdeal R) (N : Sh D.object) : Sh R :=
  (Modules.direct D.ambient).obj N

variable (D : DefiningIdeal R) (E : Sh D.object) (p : D.base)

def toLocal : At (push D E) p.val →+ At (R := D.object) E p :=
  (stalkPushforward AddCommGrpCat D.j E.val.presheaf p).hom

theorem toLocal_bijective : Bijective (toLocal D E p) :=
  (ConcreteCategory.isIso_iff_bijective _).mp
    (stalkPushforward.stalkPushforward_iso_of_isInducing _
      Topology.IsInducing.subtypeVal E.val.presheaf p)

theorem toLocal_germ (u : p.val ∈ U) (s : Coherence.Sec E (D.pre U)) :
    toLocal D E p (atGerm (R := R) (push D E) (x := p.val) (B := U) u s) =
      atGerm (R := D.object) E (x := p) (B := D.pre U) u s :=
  ConcreteCategory.congr_hom (stalkPushforward_germ AddCommGrpCat D.j E.val.presheaf U p u) s

theorem toLocal_zero (z : At (push D E) p.val) :
    toLocal D E p z = 0 ↔ z = 0 := by
  rw [← map_zero (toLocal D E p)]
  exact (toLocal_bijective D E p).1.eq_iff

end FormalModules

end ANNS.ChapterIV.SteinLimit
