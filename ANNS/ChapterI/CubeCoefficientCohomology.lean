module

public import ANNS.ChapterI.CubeCoefficientNormalForm
public import ANNS.ChapterI.CurrentDiffeomorphism

/-! # The top LF-current class with complete normed coefficients

The actual quotient is the continuous dual of F. The finite-rank case and
the usual finite-coordinate cube follow without additional assumptions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
open Function

namespace ANNS.CompactCube.Coefficients

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]

local instance instCubeCoefficientCohomologyAdd (n p : ℕ) : AddCommGroup (currentCycles F n p) :=
  (currentCycles F n p).addCommGroup
local instance instCubeCoefficientCohomologyModule (n p : ℕ) : Module ℂ (currentCycles F n p) :=
  (currentCycles F n p).module

def topEvaluation (n : ℕ) : currentCycles F n n →ₗ[ℂ] StrongDual ℂ F :=
  (coefficient F n).toLinearMap.comp (currentCycles F n n).subtype

def topCohomologyEvaluation (n : ℕ) : CurrentCohomology F n n →ₗ[ℂ] StrongDual ℂ F :=
  (boundaryToCycles F n n).range.liftQ (topEvaluation F n) (by
    rintro T ⟨S,rfl⟩
    exact coefficient_boundary F n S)

theorem topCohomologyEvaluation_bijective (n : ℕ) : Bijective (topCohomologyEvaluation F n) := by
  constructor
  · intro a b h
    obtain ⟨T,rfl⟩ := (boundaryToCycles F n n).range.mkQ_surjective a
    obtain ⟨S,rfl⟩ := (boundaryToCycles F n n).range.mkQ_surjective b
    apply (Submodule.Quotient.eq _).mpr
    have hclosed := (mem_currentCycles F n n (T-S).val).mp (T-S).property
    change coefficient F n T.val=coefficient F n S.val at h
    obtain ⟨R,hR⟩ := (top_current_exact_iff F n (T-S).val hclosed).mpr (by
      change coefficient F n (T.val-S.val)=0
      rw [map_sub,h,sub_self])
    exact ⟨R,Subtype.ext hR⟩
  · intro ℓ
    refine ⟨currentClass F n n ⟨constantCurrent F n ℓ,
      (mem_currentCycles F n n _).mpr (constantCurrent_closed F n ℓ)⟩,?_⟩
    exact coefficient_constant F n ℓ

def topCohomologyEquiv (n : ℕ) : CurrentCohomology F n n ≃ₗ[ℂ] StrongDual ℂ F :=
  LinearEquiv.ofBijective (topCohomologyEvaluation F n) (topCohomologyEvaluation_bijective F n)

def standardCubeTopEquiv (n : ℕ) :
    EuclideanCurrents.Cohomology (F := F) (standardDomain n) n ≃ₗ[ℂ] StrongDual ℂ F :=
  (EuclideanCurrents.standardCubeEquiv (F := F) n n).symm.trans
    ((EuclideanCurrents.cubeEquiv n n).trans (topCohomologyEquiv F n))

end ANNS.CompactCube.Coefficients
