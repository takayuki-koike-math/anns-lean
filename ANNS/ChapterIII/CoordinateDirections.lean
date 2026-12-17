module

public import ANNS.ChapterIII.RadialInsertion

/-! # ANNS III.2.22. Indexing the two groups of Wirtinger derivatives together -/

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

namespace Radial
open ExteriorAlgebra

theorem covector_hol (i : Fin n) : covector (i.castAdd n) = basisGen .hol i := by
  apply congrArg (ι ℂ)
  change OneOne.e _ = Fin.append (OneOne.e i) 0
  funext j
  refine Fin.addCases (m := n) (n := n) ?_ ?_ j <;> intro a
  · simp [OneOne.e,Pi.single_apply]
  · simp only [OneOne.e,Pi.single_apply,Fin.append_right,Pi.zero_apply,ite_eq_right (separated i a).symm]

theorem covector_anti (i : Fin n) : covector (Fin.natAdd n i) = basisGen .anti i := by
  apply congrArg (ι ℂ)
  change OneOne.e _ = Fin.append 0 (OneOne.e i)
  funext j
  refine Fin.addCases (m := n) (n := n) ?_ ?_ j <;> intro a
  · simp only [OneOne.e,Pi.single_apply,Fin.append_left,Pi.zero_apply,ite_eq_right (separated a i)]
  · rw [Fin.append_right]; simp [OneOne.e,Pi.single_apply]

def diff (U : Opens (H n)) : Fin (n+n) → Module.End ℂ (Scalar U) :=
  Fin.append (partialOp (direction U) .hol) (partialOp (direction U) .anti)

theorem diff_mul (i : Fin (n+n)) (a b : Scalar U) :
    diff U i (a*b) = diff U i a * b + a * diff U i b := by
  refine Fin.addCases (m := n) (n := n) ?_ ?_ i <;> intro j <;>
    simp only [diff,Fin.append_left,Fin.append_right,partial_mul]

theorem exterior (a : Scalar U) (v : Alg n) :
    d (direction U) (a ⊗ₜ[ℂ] v) = ∑ i, diff U i a ⊗ₜ[ℂ] (covector i * v) := by
  rw [Fin.sum_univ_add]
  simp only [d,LinearMap.add_apply,derivative,derive_simple,diff,Fin.append_left,
    Fin.append_right,covector_hol,covector_anti]

end Radial

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
