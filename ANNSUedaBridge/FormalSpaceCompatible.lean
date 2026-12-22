module

public import ANNSUedaBridge.FormalSpaceFiniteOver

/-! # ANNS IV.2.18. Finite inclusions into the formal completion commute with all closed transition maps -/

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
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace FormalSpace
open JetStage


variable {A B : Opens J.base} {p : J.base}

variable (J)

set_option maxHeartbeats 103000

theorem same_projection (h : m ≤ n) (p : J.base) (a : Stalk J p) :
    pullAt (JetStage.inclusion J h) (centerPoint_map J h p)
      ((projectMap J n).val.stalkMap (centerPoint J n p) a) =
      (projectMap J m).val.stalkMap (centerPoint J m p) a := by
  refine (congrArg (pullAt (JetStage.inclusion J h) (centerPoint_map J h p))
    (projectMap_stalk J n (centerPoint J n p) a)).trans ?_
  refine (induced_truncation J h p (reduction J p n a)).trans ?_
  refine (congrArg (analyticStalk J m p) (lower_reduction J p h a)).trans ?_
  exact (projectMap_stalk J m (centerPoint J m p) a).symm

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
