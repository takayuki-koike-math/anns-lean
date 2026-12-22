module

public import ANNSUedaBridge.FormalSpaceEquality
public import ANNSUedaBridge.FormalSpaceClosedJets

/-! # ANNS IV.2.18. The compatible closed embeddings of all thickenings are over the given ambient space -/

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

set_option maxHeartbeats 360000 in
theorem projectMap_over (n : ℕ) :
    projectMap J n ≫ inclusionMap J = (thick J n).inclusionMap := by
  refine maps_equal (f:=projectMap J n ≫ inclusionMap J) (g:=(thick J n).inclusionMap) (fun _ => rfl) ?_
  intro q
  apply RingHom.ext
  intro t
  have a := pullAt_comp (projectMap J n) (inclusionMap J)
    (projectMap J n ≫ inclusionMap J) rfl (x:=q) (y:=center J n q) rfl (z:=q.val) rfl rfl
  refine (DFunLike.congr_fun a t).symm.trans ?_
  refine (congrArg ((projectMap J n).val.stalkMap q)
    (inclusion_stalk J (center J n q) t)).trans ?_
  refine (projectMap_stalk J n q _).trans ?_
  exact congrArg (analyticStalk J n (center J n q)) (reduction_entry (J:=J) (p:=center J n q) t n)

theorem lower_reduction (p : J.base) (h : m ≤ n) (a : Stalk J p) :
    lower _ h (reduction J p n a) = reduction J p m a := by
  rw [reduction_formula,reduction_formula,compat]

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
