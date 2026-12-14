module

public import ANNS.ChapterI.CechDeRhamTotalRepresentatives

/-! # Appendix A.1.5: the actual degree-one and degree-two signs

These are formulas for the previously constructed all-degree comparison,
not a separate normalization. Degree one sends local primitives to minus
their Cech coboundary. Degree two realizes the source's d(b+f)=n-F formula,
used later for the Chern-class constructions in Chapters II and III.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.CechDeRham
open FirstQuadrant

variable {E ι F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] (U : ι → Opens E)
    (hU : ∀ m (t : Fin (m+1) → ι),(intersection U t : Set E).Nonempty → ContractibleSpace (intersection U t))

theorem deRhamCech_degreeOne_primitives (a : OpenDeRham.cycles (F := F) (ambient U) 1)
    (u : Cochain (F := F) U 0 0) (hu : differential U 0 0 u=augmentation U 1 a.val)
    (z : NonnegativeCohomology.cycles (constantCoboundary (F := F) U) 1)
    (hz : constantCochain U 1 z.val= -coboundary U 0 0 u) :
    deRhamCechEquiv U hU 1 (OpenDeRham.classOf (ambient U) 1 a)=constantClassOf U 1 z := by
  apply (deRhamCech_eq_iff_boundary U hU 1 a z).mpr
  let C := fun p q ↦ Cochain (F := F) U q p
  refine ⟨⟨-single C 0 0 u,?_⟩,?_⟩
  · exact (FirstQuadrant.diagonal C 0).neg_mem (single_diagonal C 0 0 u)
  · change (signedDiagram U).d (-single C 0 0 u)=
      single C 1 0 (constantCochain U 1 z.val)-single C 0 1 (augmentation U 1 a.val)
    rw [map_neg,(signedDiagram U).d_single]
    change -(single C 1 0 (coboundary U 0 0 u)+single C 0 1 ((-1 : ℂ)^0 • differential U 0 0 u))=
      single C 1 0 (constantCochain U 1 z.val)-single C 0 1 (augmentation U 1 a.val)
    rw [pow_zero,one_smul,hu,hz,single_neg]
    abel

theorem deRhamCech_degreeTwo_zigzag (a : OpenDeRham.cycles (F := F) (ambient U) 2)
    (f : Cochain (F := F) U 0 1) (b : Cochain (F := F) U 1 0)
    (z : NonnegativeCohomology.cycles (constantCoboundary (F := F) U) 2)
    (hf : coboundary U 0 1 f=constantCochain U 2 z.val)
    (hb : coboundary U 1 0 b=differential U 0 1 f)
    (hdb : differential U 1 0 b= -augmentation U 2 a.val) :
    deRhamCechEquiv U hU 2 (OpenDeRham.classOf (ambient U) 2 a)=constantClassOf U 2 z := by
  apply (deRhamCech_eq_iff_boundary U hU 2 a z).mpr
  let C := fun p q ↦ Cochain (F := F) U q p
  refine ⟨⟨single C 0 1 b+single C 1 0 f,?_⟩,?_⟩
  · exact (FirstQuadrant.diagonal C 1).add_mem (single_diagonal C 0 1 b) (single_diagonal C 1 0 f)
  · change (signedDiagram U).d (single C 0 1 b+single C 1 0 f)=
      single C 2 0 (constantCochain U 2 z.val)-single C 0 2 (augmentation U 2 a.val)
    rw [map_add,(signedDiagram U).d_single,(signedDiagram U).d_single]
    change (single C 1 1 (coboundary U 1 0 b)+single C 0 2 ((-1 : ℂ)^0 • differential U 1 0 b))+
      (single C 2 0 (coboundary U 0 1 f)+single C 1 1 ((-1 : ℂ)^1 • differential U 0 1 f))=
        single C 2 0 (constantCochain U 2 z.val)-single C 0 2 (augmentation U 2 a.val)
    rw [pow_zero,one_smul,pow_one]
    have hn : (-1 : ℂ) • differential U 0 1 f= -differential U 0 1 f := by
      exact neg_one_smul (R := ℂ) (differential U 0 1 f)
    rw [hn,hf,hb,hdb,single_neg,single_neg]
    abel

end ANNS.CechDeRham
