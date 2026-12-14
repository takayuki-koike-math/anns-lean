module

public import ANNS.ChapterI.SmallSingularCechComparison
public import ANNS.ChapterI.CechDeRhamAllDegrees

/-! # Actual de Rham and small singular cohomology on Euclidean good covers

The two previously proved Cech comparisons use exactly the same literal
constant cochain complex. Their composite is therefore an actual
all-degree equivalence. The passage from small to all singular chains
remains a separate topological theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace

namespace ANNS.SmallSingular

variable {E κ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] (U : κ → Opens E)
    (hU : ∀ q (t : Fin (q+1) → κ),(CechDeRham.intersection U t : Set E).Nonempty →
      ContractibleSpace (CechDeRham.intersection U t))

def euclideanConstantCohomologyEquiv (n : ℕ) : CechDeRham.ConstantCohomology (F := F) U n ≃ₗ[ℂ]
    CechComplexCoefficients.Cohomology (fun i ↦ (U i : Set E)) F n := LinearEquiv.refl ℂ _

include hU in
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem euclideanGoodCover (q : ℕ) (t : Fin (q+1) → κ) :
    (⋂ i,(U (t i) : Set E)).Nonempty → ContractibleSpace (⋂ i,(U (t i) : Set E)) := by
  have h : (⋂ i,(U (t i) : Set E))=(CechDeRham.intersection U t : Set E) := by
    ext x
    simp [CechDeRham.intersection]
  rw [h]
  exact hU q t

def deRhamSmallSingularEquiv (n : ℕ) :
    OpenDeRham.Cohomology (F := F) (CechDeRham.ambient U) n ≃ₗ[ℂ]
      SimplicialCochains.Cohomology (cover E (fun i ↦ (U i : Set E)) : SSet) F n :=
  ((CechDeRham.deRhamCechEquiv U hU n).trans (euclideanConstantCohomologyEquiv (F := F) U n)).trans
    (goodCoverCechEquiv E (fun i ↦ (U i : Set E)) F (euclideanGoodCover U hU) n).symm

theorem deRhamSmallSingularEquiv_via_cech (n : ℕ)
    (a : OpenDeRham.Cohomology (F := F) (CechDeRham.ambient U) n) :
    goodCoverCechEquiv E (fun i ↦ (U i : Set E)) F (euclideanGoodCover U hU) n
      (deRhamSmallSingularEquiv U hU n a)=
        euclideanConstantCohomologyEquiv (F := F) U n (CechDeRham.deRhamCechEquiv U hU n a) :=
  (goodCoverCechEquiv E (fun i ↦ (U i : Set E)) F (euclideanGoodCover U hU) n).apply_symm_apply _

end ANNS.SmallSingular
