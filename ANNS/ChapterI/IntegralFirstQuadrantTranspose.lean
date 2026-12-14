module

public import ANNS.ChapterI.IntegralFirstQuadrantEdge
public import ANNS.ChapterI.IntegralGradedSubcomplexEquiv

/-! # Both edges of an anticommuting first-quadrant total complex

The already signed directions are exchanged exactly once. The transpose
therefore has the same total differential after swapping the entries;
there is no second insertion of a total-complex sign (Appendix A.1.4).
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function

namespace ANNS.Integral.FirstQuadrant

variable (C : ℕ → ℕ → Type*) [∀ p q,AddCommGroup (C p q)]

def flip : Ambient C ≃ₗ[ℤ] Ambient (fun p q ↦ C q p) where
  toFun x p q := x q p
  invFun x p q := x q p
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Diagram
variable {C} (K : Diagram C)

def transpose : Diagram (fun p q ↦ C q p) where
  horizontal p q := K.vertical q p
  vertical p q := K.horizontal q p
  horizontal_square p q := K.vertical_square q p
  vertical_square p q := K.horizontal_square q p
  anticommute p q x := (add_comm (K.vertical (q+1) p (K.horizontal q p x))
    (K.horizontal q (p+1) (K.vertical q p x))).trans (K.anticommute q p x)

theorem transpose_d (x : Ambient C) : K.transpose.d (flip C x)=flip C (K.d x) := by
  funext p q
  cases p with
  | zero =>
    cases q with
    | zero => rfl
    | succ q => exact zero_add _ |>.trans (add_zero _).symm
  | succ p =>
    cases q with
    | zero => exact add_zero _ |>.trans (zero_add _).symm
    | succ q => exact add_comm _ _

theorem flip_diagonal (m : ℤ) (x : Ambient C) :
    x ∈ diagonal C m ↔ flip C x ∈ diagonal (fun p q ↦ C q p) m := by
  constructor <;> intro hx p q hpq <;> exact hx q p (by omega)

def transposeTotalEquiv (m : ℤ) : K.total.Cohomology K.d_square m ≃ₗ[ℤ]
    K.transpose.total.Cohomology K.transpose.d_square m :=
  K.total.cohomologyEquiv K.transpose.total (flip C) K.transpose_d flip_diagonal
    K.d_square K.transpose.d_square m

def oppositeEdgeComparison (m : ℤ) : K.transpose.edge.Cohomology K.transpose.d_square m →ₗ[ℤ]
    K.total.Cohomology K.d_square m :=
  (K.transposeTotalEquiv m).symm.toLinearMap.comp (K.transpose.edgeComparison m)

def oppositeEdgeComparisonEquiv (hH : K.transpose.ColumnsExact) (m : ℕ) :
    K.transpose.edge.Cohomology K.transpose.d_square m ≃ₗ[ℤ] K.total.Cohomology K.d_square m :=
  (K.transpose.edgeComparisonEquiv hH m).trans (K.transposeTotalEquiv m).symm

def edgeEquiv (hV : K.ColumnsExact) (hH : K.transpose.ColumnsExact) (m : ℕ) :
    K.edge.Cohomology K.d_square m ≃ₗ[ℤ] K.transpose.edge.Cohomology K.transpose.d_square m :=
  (K.edgeComparisonEquiv hV m).trans (K.oppositeEdgeComparisonEquiv hH m).symm

theorem edgeEquiv_via_total (hV : K.ColumnsExact) (hH : K.transpose.ColumnsExact) (m : ℕ)
    (x : K.edge.Cohomology K.d_square m) :
    K.oppositeEdgeComparison m (K.edgeEquiv hV hH m x)=K.edgeComparison m x :=
  (K.oppositeEdgeComparisonEquiv hH m).apply_symm_apply _

end Diagram
end ANNS.Integral.FirstQuadrant
