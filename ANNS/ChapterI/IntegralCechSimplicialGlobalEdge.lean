module

public import ANNS.ChapterI.IntegralCechSimplicialTotal
public import ANNS.ChapterI.IntegralFirstQuadrantAxis
public import ANNS.ChapterI.IntegralNonnegativeCohomologyAdapter

/-! # Cochains of the actual union are the horizontal edge

This all-degree equivalence uses the proved Cech row contraction.
For an open cover it concerns small singular cochains; no claim about
the inclusion into all singular cochains is folded into this result.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory

namespace ANNS.Integral.CechSimplicial

universe u v w
variable {X : SSet.{u}} {κ : Type v} (U : κ → X.Subcomplex)
    (F : Type w) [AddCommGroup F]

def unionGradedEquiv (m : ℕ) : SimplicialCochains.Cochain (union U : SSet) F m ≃ₗ[ℤ]
    (signedDiagram U F).transpose.edge.space m :=
  (augmentationEquiv U F m).trans ((signedDiagram U F).transpose.edgeSpaceEquiv m).symm

theorem unionGradedEquiv_apply (m : ℕ) (c : SimplicialCochains.Cochain (union U : SSet) F m) :
    (unionGradedEquiv U F m c).val=
      FirstQuadrant.single (fun p q ↦ Cochain U F p q) m 0 (augmentation U F m c) := rfl

theorem unionGradedEquiv_d (m : ℕ) (c : SimplicialCochains.Cochain (union U : SSet) F m) :
    (signedDiagram U F).transpose.d (unionGradedEquiv U F m c).val=
      (unionGradedEquiv U F (m+1) (SimplicialCochains.differential (union U : SSet) F m c)).val := by
  change (signedDiagram U F).transpose.d
    (((signedDiagram U F).transpose.edgeSpaceEquiv m).symm (augmentationEquiv U F m c)).val=_
  rw [(signedDiagram U F).transpose.d_edgeSingle]
  change FirstQuadrant.single (fun p q ↦ Cochain U F p q) (m+1) 0
    ((-1 : ℤ)^0 • differential U F m 0 (augmentation U F m c))=
      FirstQuadrant.single (fun p q ↦ Cochain U F p q) (m+1) 0
        (augmentation U F (m+1) (SimplicialCochains.differential (union U : SSet) F m c))
  rw [pow_zero,one_smul,augmentation_differential]

def unionGradedCohomologyEquiv (m : ℕ) : SimplicialCochains.Cohomology (union U : SSet) F m ≃ₗ[ℤ]
    (signedDiagram U F).transpose.edge.Cohomology (signedDiagram U F).transpose.d_square m :=
  NonnegativeCohomology.gradedCohomologyEquiv (SimplicialCochains.differential (union U : SSet) F)
    (SimplicialCochains.differential_square (union U : SSet) F) (signedDiagram U F).transpose.edge
    (signedDiagram U F).transpose.d_square (unionGradedEquiv U F) (unionGradedEquiv_d U F)
    ((signedDiagram U F).transpose.edge_negative (-1) (by norm_num)) m

def unionTotalEquiv (m : ℕ) : SimplicialCochains.Cohomology (union U : SSet) F m ≃ₗ[ℤ]
    (signedDiagram U F).total.Cohomology (signedDiagram U F).d_square m :=
  (unionGradedCohomologyEquiv U F m).trans
    ((signedDiagram U F).oppositeEdgeComparisonEquiv (signedDiagram_rows U F) m)

end ANNS.Integral.CechSimplicial
