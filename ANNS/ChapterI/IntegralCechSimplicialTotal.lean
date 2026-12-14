module

public import ANNS.ChapterI.IntegralCechSimplicialAugmentation
public import ANNS.ChapterI.IntegralFirstQuadrantTranspose

/-! # The actual signed Cech–simplicial total complex -/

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

def signedDiagram : FirstQuadrant.Diagram (fun p q ↦ Cochain U F q p) where
  horizontal p q := coboundary U F q p
  vertical p q := (-1 : ℤ)^p • differential U F q p
  horizontal_square p q x := coboundary_square U F q p x
  vertical_square p q x := by
    change (-1 : ℤ)^p • differential U F (q+1) p ((-1 : ℤ)^p • differential U F q p x)=0
    rw [map_smul,differential_square,smul_zero,smul_zero]
  anticommute p q x := by
    change coboundary U F (q+1) p ((-1 : ℤ)^p • differential U F q p x)+
      (-1 : ℤ)^(p+1) • differential U F q (p+1) (coboundary U F q p x)=0
    rw [map_smul,differential_coboundary,pow_succ,mul_neg_one,← add_smul,add_neg_cancel,zero_smul]

theorem signedDiagram_rows : (signedDiagram U F).transpose.ColumnsExact := by
  intro p q x hx
  exact (show x ∈ (coboundary U F p q).range from (row_exact U F p q).symm ▸ hx)

end ANNS.Integral.CechSimplicial
