module

public import ANNS.ChapterIII.EvaluateEndomorphism

/-! # ANNS III.2.20. The imaginary multiple of the curvature is Hermitian. -/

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

variable (z : U) (u v : H n)

theorem skew_evaluation {T : Square U r} (h : Typed 1 1 T) {M : Functions U r r}
    (e : adj T * includeM U r M + includeM U r M * T = 0) :
    (evalMatrix z u v T)ᴴ * evalM z r M + evalM z r M * evalMatrix z u v T = 0 := by
  have hm := congrArg (evalMatrix z u v) e
  have add (L N : Square U r) :
      evalMatrix z u v (L+N) = evalMatrix z u v L + evalMatrix z u v N :=
    Matrix.ext fun i j ↦ map_add (evalTwo z u v) (L i j) (N i j)
  rw [add,evalMatrix_left,evalMatrix_right,evalMatrix_adj _ _ _ h] at hm
  exact hm.trans (Matrix.ext fun _ _ ↦ map_zero (evalTwo z u v))

theorem times_I_hermitian {M N : Matrix (Fin r) (Fin r) ℂ} (e : Nᴴ * M + M * N = 0) :
    (I • N)ᴴ * M = M * (I • N) := by
  rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_I,Matrix.smul_mul,Matrix.mul_smul,
    eq_neg_of_add_eq_zero_left e,neg_smul,smul_neg,neg_neg]

theorem hermitian_vectors {M N : Matrix (Fin r) (Fin r) ℂ} (e : Nᴴ * M = M * N)
    (x y : H r) :
    star y ⬝ᵥ M *ᵥ (N *ᵥ x) = star (N *ᵥ y) ⬝ᵥ M *ᵥ x := by
  rw [star_mulVec,← dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,e]

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
