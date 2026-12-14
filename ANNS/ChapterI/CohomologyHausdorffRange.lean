module

public import ANNS.ChapterI.CohomologyOpenMapping
public import ANNS.ChapterI.FiniteCodimensionClosed

/-! # The Hausdorff and finite-dimensional steps in ANNS I.8.50

Hausdorffness of the next cohomology implies closedness of the actual
outgoing range. For Frechet complexes the finite-dimensional case follows
from I.6.55; no closed-range or Hausdorff assumption is silently added.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.TopologicalCohomology

section ClosedRange
variable {A B C : Type*} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [AddCommGroup C] [Module ℂ C] [TopologicalSpace C] [T2Space C]
    (f : A →L[ℂ] B) (g : B →L[ℂ] C) (hfg : g.comp f=0)

omit [IsTopologicalAddGroup B] in
theorem range_closed_of_hausdorff [T2Space (Cohomology f g hfg)] :
    IsClosed (f.range : Set B) := by
  have hb : IsClosed ((boundary f g hfg).range : Set g.ker) := by
    have he : ((boundary f g hfg).range : Set g.ker)=
        ((boundary f g hfg).range.mkQL) ⁻¹' {0} := by
      ext x
      exact (Submodule.Quotient.mk_eq_zero _).symm
    rw [he]
    exact isClosed_singleton.preimage ((boundary f g hfg).range.mkQL).continuous
  have he : (f.range : Set B)=Subtype.val '' ((boundary f g hfg).range : Set g.ker) := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨boundary f g hfg a,⟨a,rfl⟩,rfl⟩
    · rintro ⟨y,⟨a,rfl⟩,rfl⟩
      exact ⟨a,rfl⟩
  rw [he]
  exact g.isClosed_ker.isClosedEmbedding_subtypeVal.isClosedMap _ hb

end ClosedRange

section Finite
variable {A B C : Type*}
    [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
    [PolynormableSpace ℂ A] [CompleteSpace A] [FirstCountableTopology A]
    [Module ℝ A] [IsScalarTower ℝ ℂ A] [ContinuousSMul ℝ A]
    [AddCommGroup B] [Module ℂ B] [UniformSpace B] [IsUniformAddGroup B]
    [PolynormableSpace ℂ B] [ContinuousSMul ℂ B] [T2Space B]
    [CompleteSpace B] [FirstCountableTopology B] [Module ℝ B] [IsScalarTower ℝ ℂ B]
    [AddCommGroup C] [Module ℂ C] [TopologicalSpace C] [T2Space C]
    (f : A →L[ℂ] B) (g : B →L[ℂ] C) (hfg : g.comp f=0)

theorem finite_cohomology_t2 [FiniteDimensional ℂ (Cohomology f g hfg)] :
    T2Space (Cohomology f g hfg) := by
  let : CompleteSpace g.ker := g.isClosed_ker.completeSpace_coe
  let : IsUniformAddGroup g.ker := g.ker.toAddSubgroup.isUniformAddGroup
  let : FirstCountableTopology g.ker :=
    Topology.IsInducing.firstCountableTopology (f := g.ker.subtype) .subtypeVal
  exact FiniteCodimension.cokernel_t2_frechet (boundary f g hfg)

theorem range_closed_of_finite_cohomology [FiniteDimensional ℂ (Cohomology f g hfg)] :
    IsClosed (f.range : Set B) := by
  let : T2Space (Cohomology f g hfg) := finite_cohomology_t2 f g hfg
  exact range_closed_of_hausdorff f g hfg

end Finite
end ANNS.TopologicalCohomology
