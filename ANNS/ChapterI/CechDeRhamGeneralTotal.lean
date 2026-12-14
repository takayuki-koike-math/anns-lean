module

public import ANNS.ChapterI.FirstQuadrantTranspose
public import ANNS.ChapterI.CechDeRhamColumns
public import ANNS.ChapterI.CechDeRhamRows

/-! # I.8.54: the actual Cech-de Rham total complex in every degree

The horizontal direction is the actual Cech coboundary and the vertical
direction is (-1)^p times the actual exterior derivative. The general
Appendix A.1 comparison is applied to proved row exactness and, on good
covers, proved column exactness. No primitive or exactness is an input.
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

def signedDiagram : FirstQuadrant.Diagram (fun p q ↦ Cochain (F := F) U q p) where
  horizontal p q := coboundary U q p
  vertical p q := (-1 : ℂ)^p • differential U q p
  horizontal_square p q x := LinearMap.congr_fun (coboundary_square U q p) x
  vertical_square p q x := by
    change (-1 : ℂ)^p • differential U (q+1) p ((-1 : ℂ)^p • differential U q p x)=0
    have H : differential U (q+1) p (differential U q p x)=0 :=
      LinearMap.congr_fun (differential_square U q p) x
    rw [map_smul,H,smul_zero,smul_zero]
  anticommute p q x := by
    change coboundary U (q+1) p ((-1 : ℂ)^p • differential U q p x)+
      (-1 : ℂ)^(p+1) • differential U q (p+1) (coboundary U q p x)=0
    rw [map_smul,differential_coboundary,pow_succ,mul_neg_one,← add_smul,add_neg_cancel,zero_smul]

variable [FiniteDimensional ℝ E]

theorem signedDiagram_rows : (signedDiagram (F := F) U).transpose.ColumnsExact := by
  intro p q x hx
  exact (show x ∈ (coboundary (F := F) U p q).range from (row_exact (F := F) U p q).symm ▸ hx)

variable [CompleteSpace F]
    (hU : ∀ p (t : Fin (p+1) → ι),(intersection U t : Set E).Nonempty → ContractibleSpace (intersection U t))

include hU in
theorem signedDiagram_columns : (signedDiagram (F := F) U).ColumnsExact := by
  intro p q x hx
  change (-1 : ℂ)^p • differential U (q+1) p x=0 at hx
  have hclosed : differential U (q+1) p x=0 := (smul_eq_zero.mp hx).resolve_left (by simp)
  obtain ⟨u,hu⟩ := column_primitive U p (hU p) q x hclosed
  refine ⟨(-1 : ℂ)^p • u,?_⟩
  change (-1 : ℂ)^p • differential U q p ((-1 : ℂ)^p • u)=x
  rw [map_smul,hu,smul_smul,← mul_pow]
  simp

def generalEdgeComparison (m : ℕ) :
    (signedDiagram (F := F) U).edge.Cohomology (signedDiagram U).d_square m ≃ₗ[ℂ]
      (signedDiagram (F := F) U).transpose.edge.Cohomology (signedDiagram U).transpose.d_square m :=
  (signedDiagram (F := F) U).edgeEquiv (signedDiagram_columns U hU) (signedDiagram_rows U) m

theorem generalEdgeComparison_via_total (m : ℕ)
    (x : (signedDiagram (F := F) U).edge.Cohomology (signedDiagram U).d_square m) :
    (signedDiagram U).oppositeEdgeComparison m (generalEdgeComparison U hU m x)=
      (signedDiagram U).edgeComparison m x :=
  (signedDiagram U).edgeEquiv_via_total (signedDiagram_columns U hU) (signedDiagram_rows U) m x

end ANNS.CechDeRham
