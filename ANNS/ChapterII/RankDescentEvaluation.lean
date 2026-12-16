module

public import ANNS.ChapterII.InternalHomEvaluation
public import ANNS.ChapterII.RankDescentDual
public import ANNS.ChapterII.RingedDual

/-! # ANNS II.3.103. Evaluation is an isomorphism on every invertible module. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.RankDescent

open Modules Descent Descent.Frame
open Matrix
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P : Modules.Mod X} {r s t : ℕ}

open InternalHom
open scoped TensorProduct
open MonoidalCategory

def singleton (T : Opens X) : (Fin 1 → R X T) ≃ₗ[R X T] R X T where
  toFun x := x 0
  invFun a := fun _ ↦ a
  left_inv x := funext (fun i ↦ congrArg x (Subsingleton.elim _ i))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lineEval (e : Triv M U 1) (h : T ≤ U) :
    sec M T ⊗[R X T] sec (dual M) T ≃ₗ[R X T] R X T :=
  (TensorProduct.congr ((e.coord h).trans (singleton T))
    ((e.dual.coord h).trans (singleton T))).trans (TensorProduct.lid (R X T) (R X T))

theorem lineEval_eq (e : Triv M U 1) (h : T ≤ U) :
    tensorEval M T = (lineEval e h).toLinearMap := by
  apply TensorProduct.ext'
  intro a f
  rw [tensorEval_pure,e.evaluation h,dotProduct,Fin.sum_univ_one]
  unfold lineEval
  rw [LinearEquiv.coe_coe,LinearEquiv.trans_apply,TensorProduct.congr_tmul,TensorProduct.lid_tmul,
    smul_eq_mul,mul_comm]
  rfl

theorem evaluation_isIso (h : Modules.Invertible M) : IsIso (evaluation M) := by
  let b := Frames.ofRank h
  have : IsIso ((sheafify X).map (preEvaluation M)) := by
    apply local_iso (preEvaluation M) b.cover
    intro i T k
    change Function.Bijective (tensorEval M T)
    rw [lineEval_eq (b.e i) k]
    exact (lineEval (b.e i) k).bijective
  unfold InternalHom.evaluation
  infer_instance

def evaluationIso (h : Modules.Invertible M) :
    (Modules.tensor (dual M)).obj M ≅ scalars X :=
  letI := evaluation_isIso h
  asIso (evaluation M)

theorem dual_class (h : Modules.Invertible M) :
    lineClass (dual M) (dual_rank h) = -lineClass M h := by
  have he := (class_eq_iff (Framing.invertible_tensor h (dual_rank h)) (unit_invertible X)).mpr
    ⟨evaluationIso h⟩
  rw [Framing.remark_3_104_tensor h (dual_rank h),unit_class] at he
  exact eq_neg_of_add_eq_zero_right he

theorem dual_iso_inverse (h : Modules.Invertible M) : Nonempty (dual M ≅ inverseLine h) :=
  (class_eq_iff (dual_rank h) (inverse_invertible h)).mp
    ((dual_class h).trans (inverse_class h).symm)

end ANNS.ChapterII.Ringed.RankDescent
