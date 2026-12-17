module

public import ANNS.ChapterIII.MetricTransform
public import ANNS.ChapterIII.LocalChernCurvature

/-! # ANNS III.2.20. Descent of (147) with the inhomogeneous term dg. -/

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

theorem chern_gauge (h : Substitution F U V) {M G : Functions U r r} {N : Functions V r r}
    (hM : IsUnit M) (hN : IsUnit N) (hG : IsUnit G)
    (hg : ∀ i j, AnalyticOnNhd ℂ (G i j).val U)
    (e : pullM h r (includeM V r N) = adj (includeM U r G) * includeM U r M * includeM U r G) :
    Gauge h (includeM U r G) (chern M) (chern N) := by
  have E := pull_op h .hol (includeM V r N)
  rw [chern_equation hN,map_mul,e,op_transform (includeM_degree G) (includeM_degree M)
    (anti_entries hg) (chern_equation hM),Matrix.mul_assoc _ (includeM U r G)] at E
  exact ((adj_isUnit hG).mul (hM.map (includeM U r))).mul_left_cancel E

theorem holOp_change {G : Functions U r r}
    (hg : ∀ i j, AnalyticOnNhd ℂ (G i j).val U) (h : Substitution F U V)
    {Γ : Square U r} {Λ : Square V r} (he : Gauge h (includeM U r G) Γ Λ) (v : Column V r) :
    holOp Γ (includeM U r G *ᵥ pullC h r v) = includeM U r G *ᵥ pullC h r (holOp Λ v) := by
  have e := he.operate (includeM_degree _) v
  have e' : component U r .anti (includeM U r G *ᵥ pullC h r v) =
      includeM U r G *ᵥ pullC h r (component V r .anti v) := by
    rw [(includeM_degree _).op_apply,anti_entries hg,Matrix.zero_mulVec,zero_add]
    exact congrArg (Matrix.mulVec _) (funext fun i ↦ (h.formula_125 .anti (v i)).symm)
  rw [operate_decomp,operate_decomp,LinearMap.add_apply,LinearMap.add_apply,
    e',map_add,Matrix.mulVec_add] at e
  exact add_right_cancel e

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
