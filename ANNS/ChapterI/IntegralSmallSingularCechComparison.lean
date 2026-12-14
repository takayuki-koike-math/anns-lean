module

public import ANNS.ChapterI.IntegralSmallSingularConstants
public import ANNS.ChapterI.IntegralSmallSingularTotal

/-! # I.7.24 and I.8.54: literal Cech cohomology versus small singular cohomology

The actual constant map identifies the vertical edge. Combining the
proved row and column comparisons yields all degrees of the good-cover
comparison with the actual small singular subcomplex. The remaining
passage to all singular chains is explicitly separate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory

namespace ANNS.Integral.SmallSingular
open ANNS.SmallSingular

universe u v w
variable (X : Type u) [TopologicalSpace X] {κ : Type v} (U : κ → Set X)
    (F : Type w) [AddCommGroup F]

def signedZeroKernelEquiv (q : ℕ) :
    (CechSimplicial.differential (inSubset X ∘ U) F 0 q).ker ≃ₗ[ℤ]
      ((CechSimplicial.signedDiagram (inSubset X ∘ U) F).vertical q 0).ker where
  toFun a := ⟨a.val,by
    change (-1 : ℤ)^q • CechSimplicial.differential (inSubset X ∘ U) F 0 q a.val=0
    rw [a.property,smul_zero]⟩
  invFun a := ⟨a.val,by
    have h : (-1 : ℤ)^q • CechSimplicial.differential (inSubset X ∘ U) F 0 q a.val=0 := a.property
    have hh := congrArg (fun b ↦ (-1 : ℤ)^q • b) h
    change CechSimplicial.differential (inSubset X ∘ U) F 0 q a.val=0
    simpa only [smul_smul,← mul_pow,neg_one_mul,neg_neg,one_pow,one_smul,smul_zero] using hh⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (hconn : ∀ q (t : Fin (q+1) → κ),(⋂ i,U (t i)).Nonempty → PathConnectedSpace (⋂ i,U (t i)))

def constantGradedEquiv (q : ℕ) : CechCochains.Cochain U F q ≃ₗ[ℤ]
    (CechSimplicial.signedDiagram (inSubset X ∘ U) F).edge.space q :=
  ((columnZeroEquiv X U F q (hconn q)).trans (signedZeroKernelEquiv X U F q)).trans
    ((CechSimplicial.signedDiagram (inSubset X ∘ U) F).edgeSpaceEquiv q).symm

theorem constantGradedEquiv_apply (q : ℕ) (a : CechCochains.Cochain U F q) :
    (constantGradedEquiv X U F hconn q a).val=
      FirstQuadrant.single (fun p q ↦ CechSimplicial.Cochain (inSubset X ∘ U) F q p) q 0
        (constantCochain X U F q a) := rfl

theorem constantGradedEquiv_d (q : ℕ) (a : CechCochains.Cochain U F q) :
    (CechSimplicial.signedDiagram (inSubset X ∘ U) F).d (constantGradedEquiv X U F hconn q a).val=
      (constantGradedEquiv X U F hconn (q+1) (CechComplexCoefficients.differential U F q a)).val := by
  change (CechSimplicial.signedDiagram (inSubset X ∘ U) F).d
    (((CechSimplicial.signedDiagram (inSubset X ∘ U) F).edgeSpaceEquiv q).symm
      (signedZeroKernelEquiv X U F q (columnZeroEquiv X U F q (hconn q) a))).val=_
  rw [(CechSimplicial.signedDiagram (inSubset X ∘ U) F).d_edgeSingle]
  change FirstQuadrant.single (fun p q ↦ CechSimplicial.Cochain (inSubset X ∘ U) F q p) (q+1) 0
    (CechSimplicial.coboundary (inSubset X ∘ U) F 0 q (constantCochain X U F q a))=
      FirstQuadrant.single (fun p q ↦ CechSimplicial.Cochain (inSubset X ∘ U) F q p) (q+1) 0
        (constantCochain X U F (q+1) (CechComplexCoefficients.differential U F q a))
  rw [constantCochain_coboundary]

def constantGradedCohomologyEquiv (q : ℕ) : CechComplexCoefficients.Cohomology U F q ≃ₗ[ℤ]
    (CechSimplicial.signedDiagram (inSubset X ∘ U) F).edge.Cohomology
      (CechSimplicial.signedDiagram (inSubset X ∘ U) F).d_square q :=
  NonnegativeCohomology.gradedCohomologyEquiv (CechComplexCoefficients.differential U F)
    (CechComplexCoefficients.differential_square U F) (CechSimplicial.signedDiagram (inSubset X ∘ U) F).edge
    (CechSimplicial.signedDiagram (inSubset X ∘ U) F).d_square (constantGradedEquiv X U F hconn)
    (constantGradedEquiv_d X U F hconn)
    ((CechSimplicial.signedDiagram (inSubset X ∘ U) F).edge_negative (-1) (by norm_num)) q

variable (hU : ∀ q (t : Fin (q+1) → κ),(⋂ i,U (t i)).Nonempty → ContractibleSpace (⋂ i,U (t i)))

def goodCoverConstantTotalEquiv (q : ℕ) : CechComplexCoefficients.Cohomology U F q ≃ₗ[ℤ]
    (CechSimplicial.signedDiagram (inSubset X ∘ U) F).total.Cohomology
      (CechSimplicial.signedDiagram (inSubset X ∘ U) F).d_square q :=
  (constantGradedCohomologyEquiv X U F (fun q t h ↦ by let := hU q t h; infer_instance) q).trans
    ((CechSimplicial.signedDiagram (inSubset X ∘ U) F).edgeComparisonEquiv
      (signedDiagram_columns X U F hU) q)

def goodCoverCechEquiv (q : ℕ) : SimplicialCochains.Cohomology (cover X U : SSet) F q ≃ₗ[ℤ]
    CechComplexCoefficients.Cohomology U F q :=
  (CechSimplicial.unionTotalEquiv (inSubset X ∘ U) F q).trans
    (goodCoverConstantTotalEquiv X U F hU q).symm

theorem goodCoverCechEquiv_via_total (q : ℕ)
    (z : SimplicialCochains.Cohomology (cover X U : SSet) F q) :
    goodCoverConstantTotalEquiv X U F hU q (goodCoverCechEquiv X U F hU q z)=
      CechSimplicial.unionTotalEquiv (inSubset X ∘ U) F q z :=
  (goodCoverConstantTotalEquiv X U F hU q).apply_symm_apply _

end ANNS.Integral.SmallSingular
