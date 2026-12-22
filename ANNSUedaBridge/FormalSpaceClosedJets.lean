module

public import ANNSUedaBridge.FormalSpaceFiniteMap

/-! # ANNS IV.2.18. The analytic finite neighborhoods are closed subspaces of the locally ringed limit -/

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

theorem projectMap_onto (q : (thick J n).base) :
    Surjective ((projectMap J n).val.stalkMap q) := by
  intro x
  let p := center J n q
  obtain ⟨a,h⟩ := (analyticStalk J n p).surjective x
  obtain ⟨z,v⟩ := reduction_onto J p n a
  exact ⟨z,(projectMap_stalk J n q z).trans ((congrArg (analyticStalk J n p) v).trans h)⟩

theorem projectMap_closed : ClosedEmbedding.Presentation (projectMap J n) :=
  ClosedCriterion.presentation _
    (Homeomorph.setCongr (thick_support J n)).isClosedEmbedding (projectMap_onto J n)

theorem projectMap_ker (q : (thick J n).base) :
    RingHom.ker ((projectMap J n).val.stalkMap q).hom =
      RingHom.ker (reduction J (center J n q) n) := by
  apply Ideal.ext
  intro a
  rw [RingHom.mem_ker,RingHom.mem_ker]
  change (projectMap J n).val.stalkMap q a = 0 ↔ _
  rw [projectMap_stalk]
  exact map_eq_zero_iff _ (analyticStalk J n (center J n q)).injective

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
