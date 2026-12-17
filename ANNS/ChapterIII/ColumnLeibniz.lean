module

public import ANNS.ChapterIII.FormMatrixDerivative
public import ANNS.ChapterIII.WedgeAction

/-! # ANNS III.2.19. Column derivatives and the exterior sign of a connection matrix. -/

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

variable {L : Table U r s}

theorem Typed.op_apply (t : Side) (h : Typed 0 0 L) (v : Column U s) :
    component U r t (L *ᵥ v) = opMatrix t L *ᵥ v + L *ᵥ component U s t v := by
  funext i
  simp only [component_apply,opMatrix,Matrix.map_apply,Pi.add_apply,mulVec,dotProduct,map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partial_wedge t (h i j),Nat.zero_add,pow_zero,one_smul]

theorem IsOne.op_apply (t : Side) (h : IsOne L) (v : Column U s) :
    component U r t (L *ᵥ v) = opMatrix t L *ᵥ v - L *ᵥ component U s t v := by
  funext i
  simp only [component_apply,opMatrix,Matrix.map_apply,Pi.sub_apply,mulVec,dotProduct,map_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ one_leibniz t (h i j) _

theorem Typed.diff_apply (h : Typed 0 0 L) (v : Column U s) :
    exterior U r (L *ᵥ v) = diff L *ᵥ v + L *ᵥ exterior U s v := by
  simp only [exterior,LinearMap.add_apply,diff_eq,h.op_apply,add_mulVec,mulVec_add]
  abel

theorem IsOne.diff_apply (h : IsOne L) (v : Column U s) :
    exterior U r (L *ᵥ v) = diff L *ᵥ v - L *ᵥ exterior U s v := by
  simp only [exterior,LinearMap.add_apply,diff_eq,h.op_apply,add_mulVec,mulVec_add]
  abel

theorem exterior_twice (v : Column U r) : exterior U r (exterior U r v) = 0 :=
  funext fun i ↦ exterior_square (v i)

theorem component_twice (t : Side) (v : Column U r) :
    component U r t (component U r t v) = 0 :=
  funext fun i ↦ (mini_exercise_1_10 U t).1 (v i)

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
