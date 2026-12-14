import ANNS.ChapterI.CechDeRhamAllDegrees
import ANNS.ChapterI.CechDeRhamGeneralRefinement
import ANNS.ChapterI.CechDeRhamFirstCompatibility
import ANNS.ChapterI.CechDeRhamBalls

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set TopologicalSpace

variable {E ι F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] (U : ι → Opens E)
    (hU : ∀ m (t : Fin (m+1) → ι),(ANNS.CechDeRham.intersection U t : Set E).Nonempty →
      ContractibleSpace (ANNS.CechDeRham.intersection U t))

-- All degrees, including degree two and all higher degrees, with the
-- actual exterior derivative and literal Cech coboundary on nonempty tuples.
example (m : ℕ) : ANNS.OpenDeRham.Cohomology (F := F) (ANNS.CechDeRham.ambient U) m ≃ₗ[ℂ]
    ANNS.CechDeRham.ConstantCohomology (F := F) U m :=
  ANNS.CechDeRham.deRhamCechEquiv U hU m

example : ANNS.OpenDeRham.Cohomology (F := F) (ANNS.CechDeRham.ambient U) 1 ≃ₗ[ℂ]
    ANNS.CechDeRham.ConstantH1 (F := F) U :=
  (ANNS.CechDeRham.deRhamCechEquiv U hU 1).trans (ANNS.CechDeRham.constantFirstCohomologyEquiv U)

-- The global-form edge needs no contractibility or finiteness of the cover.
example (m : ℕ) : ANNS.OpenDeRham.Cohomology (F := F) (ANNS.CechDeRham.ambient U) m ≃ₗ[ℂ]
    (ANNS.CechDeRham.signedDiagram (F := F) U).total.Cohomology
      (ANNS.CechDeRham.signedDiagram U).d_square m :=
  ANNS.CechDeRham.globalGeneralTotalEquiv U m

-- The general construction agrees with the previously public degree-one API.
example (x : ANNS.OpenDeRham.Cohomology (F := F) (ANNS.CechDeRham.ambient U) 1) :
    ANNS.CechDeRham.constantFirstCohomologyEquiv (F := F) U (ANNS.CechDeRham.deRhamCechEquiv U hU 1 x)=
      ANNS.CechDeRham.firstCohomologyGoodCoverEquiv (F := F) U
        (ANNS.CechDeRham.intersection_preconnected_of_contractible U (hU 1)) (hU 0) x :=
  ANNS.CechDeRham.deRhamCech_degreeOne_eq U hU x

-- Actual restriction and refinement commute with the comparison in every degree.
example {κ : Type*} (V : κ → Opens E) (R : ANNS.CechDeRham.Refinement U V)
    (hV : ∀ m (t : Fin (m+1) → κ),(ANNS.CechDeRham.intersection V t : Set E).Nonempty →
      ContractibleSpace (ANNS.CechDeRham.intersection V t))
    (m : ℕ) (x : ANNS.OpenDeRham.Cohomology (F := F) (ANNS.CechDeRham.ambient U) m) :
    R.constantCohomology m (ANNS.CechDeRham.deRhamCechEquiv U hU m x)=
      ANNS.CechDeRham.deRhamCechEquiv V hV m (R.globalCohomology m x) :=
  R.deRhamCech_natural hU hV m x

-- Every open domain has an automatically constructed ball good cover;
-- no good-cover, contraction or triangulation assumption is supplied here.
example (W : Opens E) (m : ℕ) : ANNS.OpenDeRham.Cohomology (F := F) W m ≃ₗ[ℂ]
    ANNS.CechDeRham.ConstantCohomology (F := F) (ANNS.CechDeRham.ballCover W) m :=
  ANNS.CechDeRham.openBallComparison W m
