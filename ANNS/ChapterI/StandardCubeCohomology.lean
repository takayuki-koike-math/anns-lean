module

public import ANNS.ChapterI.CompactDiffeomorphismCohomology
public import ANNS.ChapterI.CompactCubeGenerator
public import ANNS.ChapterI.CubeStandardCoordinates

/-! # I.8.47 in the standard Fin n coordinate model

The actual compact-support form quotient is transported by the derivative
of the canonical continuous linear coordinate equivalence. Thus the result
is also available directly on {x : R^n | all 0 < x_i < 1}.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.CompactCube
open CompactDeRham

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]

def standardEquiv (n p : ℕ) : Cohomology (F := F) (standardDomain n) p ≃ₗ[ℂ]
    Cohomology (F := F) (domain n) p :=
  CompactFormPullback.cohomologyEquiv (domain n) (standardDomain n)
    (coordinateEquiv n).toHomeomorph (coordinateEquiv n).contDiff
    (fun x ↦ (coordinates_mem n x).symm) (coordinateEquiv n).symm.contDiff p

def standardTopEquiv (n : ℕ) : Cohomology (F := F) (standardDomain n) n ≃ₗ[ℂ] F :=
  (standardEquiv F n n).trans (topEquiv F n)

theorem standard_off_top (n p : ℕ) (h : p ≠ n) :
    Subsingleton (Cohomology (F := F) (standardDomain n) p) := by
  let : Subsingleton (Cohomology (F := F) (domain n) p) := off_top_subsingleton F n p h
  exact ⟨fun a b ↦ (standardEquiv F n p).injective (Subsingleton.elim _ _)⟩

theorem standard_top_nontrivial [Nontrivial F] (n : ℕ) :
    Nontrivial (Cohomology (F := F) (standardDomain n) n) :=
  (standardTopEquiv F n).surjective.nontrivial

end ANNS.CompactCube
