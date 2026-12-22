module

public import ANNSUedaBridge.FormalSpaceInverse

/-! # ANNS IV.2.18. Units in sections of the completed sheaf and lifting through one reduction -/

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

theorem isUnit_iff (s : Model.Sec J A) :
    IsUnit s ↔ IsUnit (truncate J 0 A s) := by
  refine ⟨fun e => e.map _,fun h => ?_⟩
  obtain ⟨a,u,c⟩ := inverse_truncations s h
  let t : Model.Sec J A :=
    ⟨fun q => ⟨fun n => (a n).val q,fun n m h =>
       congrArg (fun v : JetStage.Sec J m A => v.val q) (c n m h)⟩,
      fun q n => (a n).property q⟩
  refine IsUnit.of_mul_eq_one t (jointly_injective (J:=J) (U:=A) _ _ ?_)
  intro n
  rw [map_mul,map_one]
  exact u n

theorem atStalk_unit (s : Model.Sec J A) (h : p ∈ A)
    (e : IsUnit (atStalk J 0 p ((Model.presheaf J J.support).germ A p h s))) :
    IsUnit ((Model.presheaf J J.support).germ A p h s) := by
  rw [atStalk_germ] at e
  let Z := definition_3_89 J.base (JetStage.sheaf J 0 J.support)
  obtain ⟨B,i,b,u⟩ := RingedSpace.isUnit_res_of_isUnit_germ
    (X:=Z) A (truncate J 0 A s) p h e
  have v : IsUnit (Model.restrict J i s) := (isUnit_iff _).mpr u
  have w := v.map ((Model.presheaf J J.support).germ B p b).hom
  exact ((Model.presheaf J J.support).germ_res_apply i p b s) ▸ w

theorem local_atStalk (J : DefiningIdeal R) (p : J.base) :
    IsLocalHom (atStalk J 0 p) := by
  constructor
  intro a e
  obtain ⟨A,h,s,rfl⟩ := (Model.presheaf J J.support).exists_germ_eq a
  exact atStalk_unit s h e

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
