module

public import ANNS.ChapterIII.LocalWedgeRing

/-! # ANNS III.2.21. Chain rule for a scalar exponential in the exterior algebra -/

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

namespace Connection

open Matrix

variable {k l : ℕ}

theorem direction_exp {f g : Scalar U} (he : ∀ z ∈ U, f.val z = exp (g.val z)) (u : H n) :
    direction U u f = f * direction U u g := by
  apply scalar_ext
  intro z hz
  have hd : HasFDerivAt f.val (f.val z • fderiv ℝ g.val z) z := by
    rw [he z hz]
    exact (scalar_diff g hz).hasFDerivAt.cexp.congr_of_eventuallyEq
      (U.isOpen.eventually_mem hz |>.mono fun y hy ↦ he y hy)
  change (direction U u f).val z = f.val z * (direction U u g).val z
  rw [(direction_eq f u hz).eq_of_nhds,(direction_eq g u hz).eq_of_nhds,hd.fderiv]
  rfl

theorem partial_exp {f g : Scalar U} (he : ∀ z ∈ U, f.val z = exp (g.val z))
    (t : Side) (i : Fin n) :
    partialOp (direction U) t i f = f * partialOp (direction U) t i g := by
  rw [partialOp_apply,partialOp_apply,direction_exp he,direction_exp he,
    mul_smul_comm,mul_add,mul_smul_comm]

theorem form_exp {f g : Scalar U} (he : ∀ z ∈ U, f.val z = exp (g.val z)) (t : Side) :
    onForms U t (scalar U f) = scalar U f * onForms U t (scalar U g) := by
  simp only [onForms,derivative,scalar_eq,derive_simple,Finset.mul_sum,wedge_simple,
    one_mul,partial_exp he]

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
