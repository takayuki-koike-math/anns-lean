module

public import ANNS.ChapterIII.UedaClassCover
public import ANNS.ChapterIII.UedaLinearEstimate

/-! # ANNS III.2.204. Finite-dimensionality of real sheaf cohomology in degree one -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate.Cech

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I J G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {U : I → Opens X} {V : J → Opens X}
attribute [local instance] realModule
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Represents.surjective {hv : iSup V = ⊤} (rep : Represents hv) :
    Surjective (evaluateClass hv) := by
  intro x
  obtain ⟨z,hz,e⟩ := rep ℝ x
  exact ⟨⟨z,hz⟩,e⟩

theorem finite_dimension [CompactSpace X] [T2Space X] (A : ComplexGeometry.Atlas X) :
    FiniteDimensional ℝ (Class X ℝ) := by
  obtain ⟨J,_,V,hv,_,rep⟩ := class_cover A
  exact FiniteDimensional.of_surjective _ rep.surjective

theorem has_coordinates [CompactSpace X] [T2Space X] (A : ComplexGeometry.Atlas X) :
    ∃ n : ℕ, Nonempty (Class X ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  let := finite_dimension A
  exact ⟨_,⟨(Module.finBasis ℝ (Class X ℝ)).equivFun.trans
    (WithLp.linearEquiv 2 ℝ _).symm⟩⟩

end ANNS.ChapterIII.UedaEstimate.Cech
