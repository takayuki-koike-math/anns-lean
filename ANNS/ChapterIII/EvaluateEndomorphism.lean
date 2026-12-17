module

public import ANNS.ChapterIII.RealizeBidegree
public import ANNS.ChapterIII.InvertibleField

/-! # ANNS III.2.20. Evaluation of matrix-valued two-forms on real tangent vectors. -/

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

def evalTwo (z : U) (u v : H n) : Local U →ₗ[ℂ] ℂ where
  toFun w := realize11 (evaluate U z w) ![u,v]
  map_add' a b := by
    rw [map_add]
    have he (a b : Alg n) : realize11 (a+b) = realize11 a + realize11 b := by
      simp only [realize11,map_add,Finsupp.add_apply,add_smul,Finset.sum_add_distrib]
    rw [he]; rfl
  map_smul' c w := by
    rw [map_smul,realize11_scale]; rfl

def evalMatrix (z : U) (u v : H n) (L : Square U r) : Matrix (Fin r) (Fin r) ℂ :=
  L.map (evalTwo z u v)

variable (z : U) (u v : H n)

theorem evalMatrix_apply (L : Square U r) (i j : Fin r) :
    evalMatrix z u v L i j = evalTwo z u v (L i j) := rfl

theorem evalTwo_bar {w : Local U} (hw : w ∈ degree U 1 1) :
    evalTwo z u v (cbar U w) = conj (evalTwo z u v w) := by
  change realize11 (evaluate U z (barField _ _)) _ = _
  rw [evaluate_bar]
  exact realize11_bar (evaluate_type hw z.property) _ _

theorem evalTwo_scalar (a : Scalar U) (w : Local U) :
    evalTwo z u v (scalar U a * w) = a.val z * evalTwo z u v w := by
  rw [wedge_scalar]
  change realize11 (evaluate U z _) _ = _
  rw [eval_times,realize11_scale]
  rfl

theorem evalMatrix_adj {L : Square U r} (hL : Typed 1 1 L) :
    evalMatrix z u v (adj L) = (evalMatrix z u v L)ᴴ :=
  Matrix.ext fun i j ↦ evalTwo_bar _ _ _ (hL j i)

theorem evalMatrix_left (M : Functions U r r) (L : Square U r) :
    evalMatrix z u v (includeM U r M * L) = evalM z r M * evalMatrix z u v L := by
  apply Matrix.ext
  intro i j
  simp only [evalMatrix_apply,Matrix.mul_apply,includeM_apply,map_sum,evalTwo_scalar,evalM_apply]

theorem evalMatrix_right (M : Functions U r r) (L : Square U r) :
    evalMatrix z u v (L * includeM U r M) = evalMatrix z u v L * evalM z r M := by
  apply Matrix.ext
  intro i j
  simp only [evalMatrix_apply,Matrix.mul_apply,includeM_apply,map_sum,evalM_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← scalar_comm,evalTwo_scalar,mul_comm]

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
