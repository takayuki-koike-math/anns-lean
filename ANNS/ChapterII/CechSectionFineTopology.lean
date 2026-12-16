module

public import ANNS.ChapterII.CechSectionData

/-! # ANNS II.3.118. A choice-free topology for finite-dimensional stages, including empty intersections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.FineTopology

open Topology
open scoped Classical
universe u v
variable (E : Type u) [AddCommGroup E] [Module ℂ E]


def family : SeminormFamily ℂ E (Seminorm ℂ E) := fun p ↦ p

@[instance_reducible]
def top := (SeminormFamily.moduleFilterBasis (family E)).topology

theorem defines :
    letI := top E
    WithSeminorms (family E) := by
  let := top E
  exact ⟨rfl⟩

@[instance_reducible]
def structureOn : UniformSpace E :=
  letI := top E
  letI := (defines E).isTopologicalAddGroup
  IsTopologicalAddGroup.rightUniformSpace E

theorem group :
    letI := structureOn E
    IsUniformAddGroup E := by
  let := top E
  have := (defines E).isTopologicalAddGroup
  exact isUniformAddGroup_of_addCommGroup

theorem continuous {B : Type v} [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    [PolynormableSpace ℂ B] (f : E →ₗ[ℂ] B) :
    @Continuous _ _ (structureOn E).toTopologicalSpace _ f := by
  let := structureOn E
  apply (PolynormableSpace.withSeminorms ℂ B).continuous_of_continuous_comp
  intro p
  exact (defines E).continuous_seminorm (p.val.comp f)

theorem frechet [FiniteDimensional ℂ E] :
    letI := structureOn E
    Frechet E := by
  let := structureOn E
  have := group E
  have : PolynormableSpace ℂ E := (defines E).toPolynormableSpace
  let e := (Module.finBasis ℂ E).equivFun
  have ht : T2Space E := T2Space.of_injective_continuous e.injective
    (continuous E e.toLinearMap)
  exact ⟨group E,ht,FiniteDimensional.completeSpace ℂ E,
    (Module.finBasis ℂ E).equivFunL.toHomeomorph.isInducing.firstCountableTopology,
    inferInstance⟩

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.FineTopology
