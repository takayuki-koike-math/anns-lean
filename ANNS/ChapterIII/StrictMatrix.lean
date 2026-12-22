module

public import ANNS.ChapterIII.PshAnalyticPull
public import ANNS.ChapterIII.PshSmoothSigns
public import ANNS.ChapterIII.SquareDerivatives
public import ANNS.ChapterIII.EuclideanPair
public import ANNS.ChapterIII.PositiveFundamental
public import ANNS.ChapterI.MatrixContinuity

/-! # ANNS III.2.85. Real linearity of the Hessian and the exact Euclidean lower barrier. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Strict

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic
open scoped ComplexOrder ComplexConjugate Matrix

variable {m n : ℕ} {U V : Set (H n)} {W : Set (H m)} {x y v : H n}
  {f g : H n → ℝ} {u w : H n → WithBot ℝ} {s t r ε : ℝ}

abbrev matrix (f : H n → ℝ) : H n → Mat n := hessian (Hypersurface.lift f)

theorem matrix_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    matrix (f + g) x = matrix f x + matrix g x := by
  have he : Hypersurface.lift (f+g) = Hypersurface.lift f + Hypersurface.lift g := by
    ext y
    simp [Hypersurface.lift]
  unfold matrix
  rw [he]
  ext i j : 1
  exact add_levi (smooth_lift hf) (smooth_lift hg) _ _

theorem matrix_smul (hf : ContDiffAt ℝ 2 f x) (t : ℝ) :
    matrix (t • f) x = t • matrix f x := by
  have he : Hypersurface.lift (t • f) = (t:ℂ) • Hypersurface.lift f := by
    funext y
    simp [Hypersurface.lift]
  unfold matrix
  rw [he,← Complex.coe_smul]
  ext i j : 1
  exact scale_levi _ (smooth_lift hf) _ _

theorem matrix_sub (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    matrix (f-g) x = matrix f x - matrix g x := by
  rw [sub_eq_add_neg,matrix_add (g := -g) hf hg.neg,← neg_one_smul ℝ g,
    matrix_smul hg,neg_one_smul,sub_eq_add_neg]

abbrev square : H n → ℝ := FubiniStudy.sq

theorem smooth_square : ContDiff ℝ ∞ (square (n := n)) := FubiniStudy.smooth_sq

theorem matrix_square (x : H n) : matrix square x = 1 := by
  ext i j : 1
  rw [matrix,hessian_apply]
  have he : (fun z ↦ Db (Hypersurface.lift square) z (e j)) = (fun z : H n ↦ z j) :=
    funext fun z ↦ FubiniStudy.Db_sq_e z j
  rw [he,D_holomorphic (FubiniStudy.coord_deriv j x).differentiableAt,
    (FubiniStudy.coord_deriv j x).fderiv]
  simp [e,Pi.single_apply,Matrix.one_apply,eq_comm]

theorem square_positive (x : H n) : (matrix square x).PosDef := by
  rw [matrix_square]
  exact Matrix.PosDef.one

theorem positive_directions (hf : ContDiffAt ℝ 2 f x) :
    (matrix f x).PosDef ↔ ∀ v : H n,v ≠ 0 → 0 < h (matrix f x) v v := by
  refine ⟨fun h ↦ h_positive h,fun hp ↦ Matrix.PosDef.of_dotProduct_mulVec_pos (hermitian hf) ?_⟩
  intro v hv
  have he := hp (star v) (by simpa using hv)
  rwa [h_matrix,star_star] at he

end ANNS.ChapterIII.Plurisubharmonic.Strict
