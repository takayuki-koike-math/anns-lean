module

public import ANNSUedaBridge.FormalSpaceFiniteGerm
public import ANNSUedaBridge.FormalSpaceProjection

/-! # ANNS IV.2.18. Maps from actual finite jets to their formal limit, with equality on every stalk -/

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

variable (n : ℕ)


theorem project_germ (q : (thick J n).base) {A : Opens J.base}
    (h : center J n q ∈ A) (t : Model.Sec J A) :
    (thick J n).presheaf.germ (centerPre J n A) q h (project J n A t) =
      analyticStalk J n (center J n q) (level _ n (t.val ⟨center J n q,h⟩)) :=
  finite_germ J n q h (cut J n A t)

theorem project_stalk (q : (thick J n).base) (a : Stalk J (center J n q)) :
    (reduceMap J n).hom.stalkMap q a =
      analyticStalk J n (center J n q) (reduction J (center J n q) n a) := by
  obtain ⟨A,u,s,rfl⟩ := (Model.presheaf J J.support).exists_germ_eq a
  rw [reduction_formula,Model.value_germ]
  exact (PresheafedSpace.stalkMap_germ_apply (reduceMap J n).hom A q u s).trans
    (project_germ J n q u s)

theorem project_local (q : (thick J n).base) :
    IsLocalHom ((reduceMap J n).hom.stalkMap q).hom := by
  constructor
  intro a u
  let p := center J n q
  change IsUnit ((reduceMap J n).hom.stalkMap q a) at u
  rw [project_stalk] at u
  have v := u.map (analyticStalk J n (center J n q)).symm
  exact (local_reduction J p n).map_nonunit a
    ((analyticStalk J n p).symm_apply_apply (reduction J p n a) ▸ v)

def projectLRS : (thick J n).space ⟶ space J :=
  localMorph (reduceMap J n) (project_local J n)

def projectMap : (thick J n).object ⟶ object J :=
  ⟨projectLRS J n,fun _ => rfl⟩

theorem projectMap_stalk (q : (thick J n).base) (a : Stalk J (center J n q)) :
    (projectMap J n).val.stalkMap q a =
      analyticStalk J n (center J n q) (reduction J (center J n q) n a) :=
  project_stalk J n q a

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
