module

public import ANNS.ChapterIII.HermitianMatrixRule

/-! # ANNS III.2.20. Holomorphic transitions and their conjugate transposes. -/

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

theorem anti_scalar {a : Scalar U} (ha : AnalyticOnNhd ℂ a.val U) :
    onForms U .anti (scalar U a) = 0 := by
  change derivative (direction U) .anti (a ⊗ₜ[ℂ] (1 : Alg n)) = _
  simp only [derivative,derive_simple,(annihilates_iff a).mpr ha,zero_tmul,Finset.sum_const_zero]

theorem anti_entries {G : Functions U r r} (hg : ∀ i j, AnalyticOnNhd ℂ (G i j).val U) :
    opMatrix .anti (includeM U r G) = 0 :=
  Matrix.ext fun i j ↦ anti_scalar (hg i j)

theorem anti_adjoint {g : Square U r} (hg : opMatrix .anti g = 0) :
    opMatrix .hol (adj g) = 0 := by
  have e := congrArg adj hg
  rwa [adj_op,swapSide,adj_zero] at e

theorem adj_isUnit {g : Functions U r r} (h : IsUnit g) : IsUnit (adj (includeM U r g)) := by
  let b := adj (includeM U r g⁻¹)
  have l : b * adj (includeM U r g) = 1 := by
    rw [← adj_one,← include_right h,adj_mul_left (includeM_degree g)]
  have r : adj (includeM U r g) * b = 1 := by
    rw [← adj_one,← include_left h,adj_mul_left (includeM_degree g⁻¹)]
  exact ⟨⟨_,b,r,l⟩,rfl⟩

theorem op_transform {g M Γ : Square U r} (hg : Typed 0 0 g) (hM : Typed 0 0 M)
    (h : opMatrix .anti g = 0) (e : opMatrix .hol M = M*Γ) :
    opMatrix .hol (adj g * M * g) = adj g * M * (diff g + Γ * g) := by
  rw [(hg.adjoint.mul hM).op_mul,hg.adjoint.op_mul,anti_adjoint h,zero_mul,zero_add,
    e,diff_eq,h,add_zero,Matrix.mul_add,add_comm]
  simp only [Matrix.mul_assoc]

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
