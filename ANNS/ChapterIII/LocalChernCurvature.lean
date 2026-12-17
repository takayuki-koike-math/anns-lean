module

public import ANNS.ChapterIII.LocalChernMatrix

/-! # ANNS III.2.20. Flatness in holomorphic degree and equation (148). -/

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

variable {M : Functions U r r} (h : IsUnit M)

include h in
theorem holOp_square (v : Column U r) : holOp (chern M) (holOp (chern M) v) = 0 := by
  rw [formula_147 h,formula_147 h,Matrix.mulVec_mulVec,include_right h,one_mulVec,
    component_twice,Matrix.mulVec_zero]

include h in
theorem chern_flat_hol :
    opMatrix .hol (chern M) + chern M * chern M = 0 := by
  have e := op_square .hol (includeM U r M)
  rw [chern_equation h,(includeM_degree M).op_mul,chern_equation h,
    Matrix.mul_assoc,add_comm,← Matrix.mul_add] at e
  have he := congrArg (includeM U r M⁻¹ * ·) e
  rwa [← Matrix.mul_assoc,include_left h,one_mul,mul_zero] at he

include h in
theorem formula_148 :
    curvature (chern M) = opMatrix .anti (chern M) := by
  rw [curvature,diff_eq,add_right_comm,chern_flat_hol h,zero_add]

include h in
theorem chern_curvature_type : Typed 1 1 (curvature (chern M)) := by
  rw [formula_148 h]
  exact (chern_type M).op_anti

include h in
theorem formula_148_apply (v : Column U r) :
    operate (chern M) (operate (chern M) v) = opMatrix .anti (chern M) *ᵥ v := by
  rw [formula_146 (chern_type M).one,formula_148 h]

include h in
theorem mixed_chern (v : Column U r) :
    operate (chern M) (operate (chern M) v) =
      holOp (chern M) (component U r .anti v) + component U r .anti (holOp (chern M) v) := by
  rw [operate_decomp,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,
    holOp_square h,component_twice,zero_add,add_zero]

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
