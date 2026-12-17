module

public import ANNS.ChapterIII.MatrixBidegreeSplit
public import ANNS.ChapterIII.MatrixAdjointSigns

/-! # ANNS III.2.20. Hermitian compatibility with the inner product linear in its first variable. -/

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

/-- Here M is the complex conjugate of the matrix H of ANNS p.412.
Thus the local fiber pairing is (v*) M u. -/
def MetricRule (M Γ : Square U r) : Prop := diff M = adj Γ * M + M * Γ

theorem metricRule_iff {M Γ : Square U r} (hM : Typed 0 0 M) (hH : adj M = M)
    (hΓ : Typed 1 0 Γ) : MetricRule M Γ ↔ opMatrix .hol M = M * Γ := by
  constructor
  · intro e
    rw [MetricRule,diff_eq,add_comm (adj Γ * M)] at e
    exact matrix_parts hM.op_hol hM.op_anti (hM.mul hΓ) (hΓ.adjoint.mul hM) e
  · intro e
    have g := congrArg adj e
    rw [adj_op,adj_mul_left hM,hH] at g
    rw [MetricRule,diff_eq,e,add_comm,← g]
    rfl

theorem metric_curvature {M Γ : Square U r} (h : MetricRule M Γ)
    (hM : Typed 0 0 M) (hΓ : IsOne Γ) :
    adj (curvature Γ) * M + M * curvature Γ = 0 := by
  have e := congrArg diff (show diff M = _ from h)
  rw [diff_square,diff_add,hΓ.adjoint.diff_mul,hM.diff_mul,h] at e
  rw [curvature,adj_add,adj_diff,adj_mul_one hΓ hΓ,Matrix.add_mul,Matrix.neg_mul,
    Matrix.mul_add]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc] at e ⊢
  exact (by rw [e]; abel)

theorem metric_unique {M Γ Λ N : Square U r} (hinv : N * M = 1) (hM : Typed 0 0 M)
    (hH : adj M = M) (hΓ : Typed 1 0 Γ) (hΛ : Typed 1 0 Λ)
    (eΓ : MetricRule M Γ) (eΛ : MetricRule M Λ) : Γ = Λ := by
  have he := ((metricRule_iff hM hH hΓ).mp eΓ).symm.trans ((metricRule_iff hM hH hΛ).mp eΛ)
  have h := congrArg (N * ·) he
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,hinv,one_mul,one_mul] at h

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
