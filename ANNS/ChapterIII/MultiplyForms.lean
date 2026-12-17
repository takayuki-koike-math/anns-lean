module

public import ANNS.ChapterIII.PullDolbeault
public import ANNS.ChapterIII.DbarKernel

/-! # ANNS III.2.17. The scalar product rule on arbitrary exterior degrees. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

abbrev Local (U : Opens (H n)) := Field (Scalar U) n

def times (a : Scalar U) : Module.End ℂ (Local U) :=
  TensorProduct.map (byScalar a) LinearMap.id

theorem times_pure (a b : Scalar U) (v : Alg n) :
    times a (b ⊗ₜ[ℂ] v) = byScalar a b ⊗ₜ[ℂ] v := rfl

theorem eval_times (a : Scalar U) (v : Local U) (x : H n) :
    evaluate U x (times a v) = a.val x • evaluate U x v := by
  induction v using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,smul_add]
  | tmul b v => rw [times_pure,evaluate_basic,byScalar_apply,evaluate_basic,mul_smul]

theorem zero_times (v : Local U) : times (0 : Scalar U) v = 0 :=
  evaluate_ext fun x _ ↦ by rw [eval_times,map_zero]; exact zero_smul ℂ _

def differentialWedge (t : Side) (a : Scalar U) : Module.End ℂ (Local U) :=
  ∑ i : Fin n, (prepend t i).comp (times (partialOp (direction U) t i a))

theorem wedge_apply (t : Side) (a : Scalar U) (v : Local U) :
    differentialWedge t a v =
      ∑ i, prepend t i (times (partialOp (direction U) t i a) v) := by
  simp only [differentialWedge,LinearMap.sum_apply,LinearMap.comp_apply]

theorem leibniz (t : Side) (a : Scalar U) (v : Local U) :
    onForms U t (times a v) = differentialWedge t a v + times a (onForms U t v) := by
  induction v using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add,hu,hv]; abel
  | tmul b v =>
    simp only [times_pure,onForms,derivative,derive_simple,wedge_apply,map_sum,
      prepend_pure,partial_byScalar,add_tmul,Finset.sum_add_distrib]

theorem annihilates_iff (a : Scalar U) :
    (∀ i, partialOp (direction U) .anti i a = 0) ↔ AnalyticOnNhd ℂ a.val U := by
  constructor
  · intro h
    apply (Hartogs.separate_iff_analytic U.isOpen).mp
    intro z hz i
    apply Holomorphic.separate_of_Db (scalar_diff a hz)
    rw [← partial_anti i a hz,h]
    rfl
  · intro h i
    apply scalar_ext
    intro z hz
    rw [partial_anti _ _ hz,Db_holomorphic (h z hz).differentiableAt]
    rfl

theorem anti_times (a : Scalar U) (ha : AnalyticOnNhd ℂ a.val U) (v : Local U) :
    onForms U .anti (times a v) = times a (onForms U .anti v) := by
  rw [leibniz,wedge_apply]
  simp only [(annihilates_iff a).mpr ha,zero_times,map_zero,Finset.sum_const_zero,zero_add]

end ANNS.ChapterIII.Bidegree.WithFrame
