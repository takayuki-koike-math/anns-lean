module

public import ANNS.ChapterIII.HermitianMatrixRule

/-! # ANNS III.2.20. The local Chern matrix including rank zero. -/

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

/-- Equation (147) with M equal to the conjugate of the metric matrix. -/
def chern (M : Functions U r r) : Square U r :=
  includeM U r M⁻¹ * opMatrix .hol (includeM U r M)

theorem chern_type (M : Functions U r r) : Typed 1 0 (chern M) :=
  (includeM_degree M⁻¹).mul (includeM_degree M).op_hol

theorem chern_equation {M : Functions U r r} (h : IsUnit M) :
    opMatrix .hol (includeM U r M) = includeM U r M * chern M := by
  rw [chern,← Matrix.mul_assoc,include_right h,one_mul]

theorem chern_compatible {M : Functions U r r} (h : IsUnit M)
    (e : adj (includeM U r M) = includeM U r M) :
    MetricRule (includeM U r M) (chern M) :=
  (metricRule_iff (includeM_degree M) e (chern_type M)).mpr (chern_equation h)

theorem chern_unique {M : Functions U r r} (h : IsUnit M)
    (e : adj (includeM U r M) = includeM U r M) {Γ : Square U r} (t : Typed 1 0 Γ)
    (g : MetricRule (includeM U r M) Γ) : Γ = chern M :=
  metric_unique (include_left h) (includeM_degree M) e t (chern_type M) g (chern_compatible h e)

def holOp (Γ : Square U r) : Module.End ℂ (Column U r) :=
  component U r .hol + action Γ

theorem holOp_apply (Γ : Square U r) (v : Column U r) :
    holOp Γ v = component U r .hol v + Γ *ᵥ v := rfl

theorem operate_decomp (Γ : Square U r) :
    operate Γ = holOp Γ + component U r .anti := by
  unfold operate holOp exterior
  abel

theorem formula_147 {M : Functions U r r} (h : IsUnit M) (v : Column U r) :
    holOp (chern M) v = includeM U r M⁻¹ *ᵥ component U r .hol (includeM U r M *ᵥ v) := by
  rw [holOp_apply,(includeM_degree M).op_apply,Matrix.mulVec_add,Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec,include_left h,one_mulVec,add_comm]
  rfl

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
