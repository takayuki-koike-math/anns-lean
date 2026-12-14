module

public import ANNS.ChapterI.CechDeRhamGlobalEdge
public import ANNS.ChapterI.CechDeRhamFirstComparison

/-! # Constant Cech cohomology is the actual vertical-edge quotient

The edge coefficient is the actual constant form on each nonempty tuple.
The signed vertical kernel equals the usual degree-zero de Rham kernel.
No choice of local primitives appears in this cochain identification.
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

def signedColumnKernelEquiv (m : ℕ) : (differential (F := F) U 0 m).ker ≃ₗ[ℂ]
    ((signedDiagram (F := F) U).vertical m 0).ker where
  toFun x := ⟨x.val,by change (-1 : ℂ)^m • differential U 0 m x.val=0; rw [x.property,smul_zero]⟩
  invFun x := ⟨x.val,by
    have H : (-1 : ℂ)^m • differential U 0 m x.val=0 := x.property
    exact (smul_eq_zero.mp H).resolve_left (by simp)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (hconn : ∀ m (t : Fin (m+1) → ι),IsPreconnected (intersection U t : Set E))

def constantGradedEquiv (m : ℕ) : ConstantCochain (F := F) U m ≃ₗ[ℂ]
    (signedDiagram (F := F) U).edge.space m :=
  (((columnZeroEquiv U m (hconn m)).symm.trans (signedColumnKernelEquiv U m)).trans
    ((signedDiagram U).edgeSpaceEquiv m).symm)

theorem constantGradedEquiv_apply (m : ℕ) (a : ConstantCochain (F := F) U m) :
    (constantGradedEquiv U hconn m a).val=
      FirstQuadrant.single (fun p q ↦ Cochain (F := F) U q p) m 0 (constantCochain U m a) := rfl

theorem constantGradedEquiv_d (m : ℕ) (a : ConstantCochain (F := F) U m) :
    (signedDiagram U).d (constantGradedEquiv U hconn m a).val=
      (constantGradedEquiv U hconn (m+1) (constantCoboundary U m a)).val := by
  change (signedDiagram U).d (((signedDiagram U).edgeSpaceEquiv m).symm
    ((signedColumnKernelEquiv U m) ((columnZeroEquiv U m (hconn m)).symm a))).val=_
  rw [(signedDiagram U).d_edgeSingle]
  change FirstQuadrant.single (fun p q ↦ Cochain (F := F) U q p) (m+1) 0
    (coboundary U 0 m (constantCochain U m a))=
      FirstQuadrant.single (fun p q ↦ Cochain (F := F) U q p) (m+1) 0
        (constantCochain U (m+1) (constantCoboundary U m a))
  rw [constantCochain_coboundary]

def ConstantCohomology (m : ℕ) := NonnegativeCohomology.Cohomology
  (constantCoboundary (F := F) U) (fun q ↦ LinearMap.congr_fun (constantCoboundary_square U q)) m

instance (m : ℕ) : AddCommGroup (ConstantCohomology (F := F) U m) := Submodule.Quotient.addCommGroup _
instance (m : ℕ) : Module ℂ (ConstantCohomology (F := F) U m) := Submodule.Quotient.module _

def constantGradedCohomologyEquiv (m : ℕ) : ConstantCohomology (F := F) U m ≃ₗ[ℂ]
    (signedDiagram (F := F) U).edge.Cohomology (signedDiagram U).d_square m :=
  NonnegativeCohomology.gradedCohomologyEquiv (constantCoboundary (F := F) U)
    (fun q ↦ LinearMap.congr_fun (constantCoboundary_square U q)) (signedDiagram U).edge
    (signedDiagram U).d_square (constantGradedEquiv U hconn) (constantGradedEquiv_d U hconn)
    ((signedDiagram U).edge_negative (-1) (by norm_num)) m

def constantFirstCohomologyEquiv : ConstantCohomology (F := F) U 1 ≃ₗ[ℂ] ConstantH1 (F := F) U :=
  LinearEquiv.refl ℂ _

end ANNS.CechDeRham
