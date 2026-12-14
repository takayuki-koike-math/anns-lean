module

public import ANNS.ChapterI.CechDeRhamFirstComparison
public import ANNS.ChapterI.DoubleComplexDegreeOneTotal

/-! # The actual first Cech-de Rham comparison factors through total cohomology

The total differential is (b,c) ↦ (delta b,-d b+delta c,d c), as in
Appendix A.1. Both edge maps are the actual inclusions into this total
complex. Their composite equals the previously constructed comparison.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.CechDeRham

variable {E ι F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [FiniteDimensional ℝ E] [CompleteSpace F]
    (U : ι → Opens E)

def globalFirstTotalEquiv : OpenDeRham.Cohomology (F := F) (ambient U) 1 ≃ₗ[ℂ]
    (degreeOneDiagram (F := F) U).TotalH1 :=
  (globalDegreeOneEdgeEquiv U).trans ((degreeOneDiagram U).topTotalEquiv (row_exact U 0 0))

def constantFirstTotalEquiv
    (hU : ∀ t : Fin 2 → ι,IsPreconnected (intersection U t : Set E))
    (hC : ∀ t : Fin 1 → ι,(intersection U t : Set E).Nonempty → ContractibleSpace (intersection U t))
    (hU₀ : ∀ t : Fin 1 → ι,IsPreconnected (intersection U t : Set E)) :
    ConstantH1 (F := F) U ≃ₗ[ℂ] (degreeOneDiagram (F := F) U).TotalH1 :=
  (constantDegreeOneEdgeEquiv U hU hU₀).trans
    ((degreeOneDiagram U).bottomTotalEquiv (column_exact U 0 hC 0))

theorem firstComparison_via_total
    (hU : ∀ t : Fin 2 → ι,IsPreconnected (intersection U t : Set E))
    (hC : ∀ t : Fin 1 → ι,(intersection U t : Set E).Nonempty → ContractibleSpace (intersection U t))
    (hU₀ : ∀ t : Fin 1 → ι,IsPreconnected (intersection U t : Set E)) :
    firstCohomologyComparison (F := F) U hU hC hU₀=
      (globalFirstTotalEquiv U).trans (constantFirstTotalEquiv U hU hC hU₀).symm := by
  apply LinearEquiv.ext
  intro q
  apply (constantFirstTotalEquiv U hU hC hU₀).injective
  rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  simp only [constantFirstTotalEquiv,firstCohomologyComparison,globalDegreeOneComparison,
    globalFirstTotalEquiv,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  have h := (degreeOneDiagram (F := F) U).comparison_total (row_exact U 0 0)
    ((degreeOneEdgeEquiv U hC).symm (globalDegreeOneEdgeEquiv U q))
  change (degreeOneDiagram (F := F) U).topToTotal
    (degreeOneEdgeEquiv U hC ((degreeOneEdgeEquiv U hC).symm (globalDegreeOneEdgeEquiv U q)))=_ at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

end ANNS.CechDeRham
