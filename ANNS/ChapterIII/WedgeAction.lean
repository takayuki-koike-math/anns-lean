module

public import ANNS.ChapterIII.FormMatrices

/-! # ANNS III.2.19. Matrix action on columns, scalar coefficients and faithfulness. -/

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

def action (M : Table U r s) : Column U s →ₗ[ℂ] Column U r where
  toFun v := M *ᵥ v
  map_add' _ _ := mulVec_add _ _ _
  map_smul' c v := by
    funext i
    change (∑ j, M i j * (c • v j)) = c • ∑ j, M i j * v j
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_smul_comm _ _ _

theorem action_apply (M : Table U r s) (v : Column U s) : action M v = M *ᵥ v := rfl

theorem action_comp (L : Table U r s) (M : Table U s k) :
    (action L).comp (action M) = action (L*M) :=
  LinearMap.ext fun v ↦ Matrix.mulVec_mulVec v L M

theorem action_injective : Function.Injective (action (U := U) (r := r) (s := s)) := by
  intro M N e
  apply Matrix.ext_of_mulVec_single
  intro j
  exact DFunLike.congr_fun e _

def scalarColumn (u : Fin r → Scalar U) : Column U r := fun i ↦ scalar U (u i)

theorem scalarColumn_unit (i : Fin r) :
    scalarColumn (U := U) (Pi.single i 1) = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst j; simp [scalarColumn]
  simp [scalarColumn,Pi.single_eq_of_ne h]

theorem action_scalar (L : Functions U r s) (v : Fin s → Scalar U) :
    (L.map (scalar U)) *ᵥ scalarColumn v = scalarColumn (L *ᵥ v) := by
  funext i
  simp only [scalarColumn,mulVec,dotProduct,Matrix.map_apply,map_sum,map_mul]

theorem act_eq (h : Substitution F U V) (g : Entries U r s) (v : Column V s) :
    act h g v = (Matrix.of fun i j ↦ scalar U (g i j)) *ᵥ (pull h ∘ v) := by
  funext i
  rw [act_apply]
  exact Finset.sum_congr rfl fun j _ ↦ (wedge_scalar (g i j) (h.pullForm (v j))).symm

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
