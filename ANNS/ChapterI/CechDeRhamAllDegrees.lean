module

public import ANNS.ChapterI.CechDeRhamConstantEdge

/-! # I.8.54: the actual de Rham/Cech comparison in all degrees

For an arbitrary good cover of a Euclidean open union, ordinary smooth
de Rham cohomology is isomorphic to the literal constant Cech quotient.
The construction is the composite of the two actual inclusions into the
total complex, as in Appendix A.1. No finite-cover hypothesis is needed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.CechDeRham

variable {E ι F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] (U : ι → Opens E)
    (hU : ∀ m (t : Fin (m+1) → ι),(intersection U t : Set E).Nonempty → ContractibleSpace (intersection U t))

def constantGeneralTotalEquiv (m : ℕ) : ConstantCohomology (F := F) U m ≃ₗ[ℂ]
    (signedDiagram (F := F) U).total.Cohomology (signedDiagram U).d_square m :=
  (constantGradedCohomologyEquiv U (fun m ↦ intersection_preconnected_of_contractible U (hU m)) m).trans
    ((signedDiagram U).edgeComparisonEquiv (signedDiagram_columns U hU) m)

def deRhamCechEquiv (m : ℕ) : OpenDeRham.Cohomology (F := F) (ambient U) m ≃ₗ[ℂ]
    ConstantCohomology (F := F) U m :=
  (globalGeneralTotalEquiv U m).trans (constantGeneralTotalEquiv U hU m).symm

theorem deRhamCechEquiv_via_total (m : ℕ) (x : OpenDeRham.Cohomology (F := F) (ambient U) m) :
    constantGeneralTotalEquiv U hU m (deRhamCechEquiv U hU m x)=globalGeneralTotalEquiv U m x :=
  (constantGeneralTotalEquiv U hU m).apply_symm_apply _

end ANNS.CechDeRham
