module

public import ANNS.ChapterI.NativeCechFlatTotal
public import ANNS.ChapterI.FirstQuadrantAxis
public import ANNS.ChapterI.NonnegativeCohomologyAdapter

/-! # I.8.54: the general-manifold native de Rham-to-total comparison

Restriction of actual global bundle forms identifies their cohomology with
the actual Cech-de Rham total cohomology in every degree. This needs no good
cover or local Poincare-lemma input: rows are exact by the constructed smooth
partition of unity. It does not yet identify ordinary singular cohomology.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeCechFlat
open BundleConnection.Primal NativeCechForms

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {κ : Type*} (U : κ → Opens M)

def globalGradedEquiv (m : ℕ) : Open.Space A (ambient U) m ≃ₗ[ℂ]
    (signedDiagram c hc A U).transpose.edge.space m :=
  (augmentationEquiv A U m).trans ((signedDiagram c hc A U).transpose.edgeSpaceEquiv m).symm

theorem globalGradedEquiv_apply (m : ℕ) (a : Open.Space A (ambient U) m) :
    (globalGradedEquiv c hc A U m a).val=
      FirstQuadrant.single (fun p q ↦ Cochain A U p q) m 0 (augmentation A U m a) := rfl

theorem globalGradedEquiv_d (m : ℕ) (a : Open.Space A (ambient U) m) :
    (signedDiagram c hc A U).transpose.d (globalGradedEquiv c hc A U m a).val=
      (globalGradedEquiv c hc A U (m+1) (NativeOpenFlat.d c hc A (ambient U) m a)).val := by
  change (signedDiagram c hc A U).transpose.d
    (((signedDiagram c hc A U).transpose.edgeSpaceEquiv m).symm (augmentationEquiv A U m a)).val=_
  rw [(signedDiagram c hc A U).transpose.d_edgeSingle]
  change FirstQuadrant.single (fun p q ↦ Cochain A U p q) (m+1) 0
    ((-1 : ℂ)^0 • differential A (c.nativePrimalConnection hc A) U m 0 (augmentation A U m a))=
      FirstQuadrant.single (fun p q ↦ Cochain A U p q) (m+1) 0
        (augmentation A U (m+1) (Open.d A (c.nativePrimalConnection hc A) (ambient U) m a))
  rw [pow_zero,one_smul,augmentation_d]

def globalGradedCohomologyEquiv (m : ℕ) :
    NonnegativeCohomology.Cohomology (NativeOpenFlat.d c hc A (ambient U))
      (NativeOpenFlat.d_square c hc A (ambient U)) m ≃ₗ[ℂ]
        (signedDiagram c hc A U).transpose.edge.Cohomology
          (signedDiagram c hc A U).transpose.d_square m :=
  NonnegativeCohomology.gradedCohomologyEquiv (NativeOpenFlat.d c hc A (ambient U))
    (NativeOpenFlat.d_square c hc A (ambient U)) (signedDiagram c hc A U).transpose.edge
    (signedDiagram c hc A U).transpose.d_square (globalGradedEquiv c hc A U)
    (globalGradedEquiv_d c hc A U)
    ((signedDiagram c hc A U).transpose.edge_negative (-1) (by norm_num)) m

variable [T2Space M] [SigmaCompactSpace M]

def globalGeneralTotalEquiv (m : ℕ) :
    NonnegativeCohomology.Cohomology (NativeOpenFlat.d c hc A (ambient U))
      (NativeOpenFlat.d_square c hc A (ambient U)) m ≃ₗ[ℂ]
        (signedDiagram c hc A U).total.Cohomology (signedDiagram c hc A U).d_square m :=
  (globalGradedCohomologyEquiv c hc A U m).trans
    ((signedDiagram c hc A U).oppositeEdgeComparisonEquiv (signedDiagram_rows c hc A U) m)

end ANNS.NativeCechFlat
