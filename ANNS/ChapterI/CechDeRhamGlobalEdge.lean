module

public import ANNS.ChapterI.CechDeRhamGeneralTotal
public import ANNS.ChapterI.FirstQuadrantAxis
public import ANNS.ChapterI.NonnegativeCohomologyAdapter
public import ANNS.ChapterI.CechDeRhamAugmentation
public import ANNS.ChapterI.OpenDeRhamCohomology

/-! # Global de Rham cohomology is the actual horizontal-edge quotient

The map on cochains is restriction to the cover, placed in bidegree
(0,m). Gluing, compatibility with d, and the zero-degree boundary are
proved; the resulting identification holds in every degree.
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
    (U : ι → Opens E)

def globalGradedEquiv (m : ℕ) : OpenDeRham.Space (F := F) (ambient U) m ≃ₗ[ℂ]
    (signedDiagram (F := F) U).transpose.edge.space m :=
  (augmentationEquiv U m).trans ((signedDiagram U).transpose.edgeSpaceEquiv m).symm

theorem globalGradedEquiv_apply (m : ℕ) (a : OpenDeRham.Space (F := F) (ambient U) m) :
    (globalGradedEquiv U m a).val=
      FirstQuadrant.single (fun p q ↦ Cochain (F := F) U p q) m 0 (augmentation U m a) := rfl

theorem globalGradedEquiv_d (m : ℕ) (a : OpenDeRham.Space (F := F) (ambient U) m) :
    (signedDiagram U).transpose.d (globalGradedEquiv U m a).val=
      (globalGradedEquiv U (m+1) (OpenDeRham.d (ambient U) m a)).val := by
  change (signedDiagram U).transpose.d
    (((signedDiagram U).transpose.edgeSpaceEquiv m).symm (augmentationEquiv U m a)).val=_
  rw [(signedDiagram U).transpose.d_edgeSingle]
  change FirstQuadrant.single (fun p q ↦ Cochain (F := F) U p q) (m+1) 0
    ((-1 : ℂ)^0 • differential U m 0 (augmentation U m a))=
      FirstQuadrant.single (fun p q ↦ Cochain (F := F) U p q) (m+1) 0
        (augmentation U (m+1) (OpenDeRham.d (ambient U) m a))
  rw [pow_zero,one_smul,augmentation_d]
  rfl

def globalGradedCohomologyEquiv (m : ℕ) : OpenDeRham.Cohomology (F := F) (ambient U) m ≃ₗ[ℂ]
    (signedDiagram (F := F) U).transpose.edge.Cohomology (signedDiagram U).transpose.d_square m :=
  NonnegativeCohomology.gradedCohomologyEquiv (OpenDeRham.d (F := F) (ambient U))
    (fun _ ↦ OpenEuclideanForms.d_square (ambient U)) (signedDiagram U).transpose.edge
    (signedDiagram U).transpose.d_square (globalGradedEquiv U) (globalGradedEquiv_d U)
    ((signedDiagram U).transpose.edge_negative (-1) (by norm_num)) m

variable [FiniteDimensional ℝ E]

def globalGeneralTotalEquiv (m : ℕ) : OpenDeRham.Cohomology (F := F) (ambient U) m ≃ₗ[ℂ]
    (signedDiagram (F := F) U).total.Cohomology (signedDiagram U).d_square m :=
  (globalGradedCohomologyEquiv U m).trans ((signedDiagram U).oppositeEdgeComparisonEquiv (signedDiagram_rows U) m)

end ANNS.CechDeRham
