module

public import ANNS.ChapterIII.MatrixAdjointSigns

/-! # ANNS III.2.20. Pairing of arbitrary columns, linear in the first argument. -/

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

/-- Scalar wedge pairing in orthonormal coordinates. -/
def contracted (v w : Column U r) : Local U := ∑ i, v i * cbar U (w i)

def pairing (M : Square U r) (v w : Column U r) : Local U :=
  contracted (M *ᵥ v) w

theorem pair_expansion (M : Square U r) (v w : Column U r) :
    pairing M v w = ∑ j, ∑ i, M i j * v j * cbar U (w i) := by
  simp only [pairing,contracted,Matrix.mulVec,dotProduct,Finset.sum_mul]
  exact Finset.sum_comm

theorem contracted_left (u v w : Column U r) :
    contracted (u+v) w = contracted u w + contracted v w := by
  simp only [contracted,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem contracted_right (u v w : Column U r) :
    contracted u (v+w) = contracted u v + contracted u w := by
  simp only [contracted,Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib]

theorem contracted_basis (u : Column U r) (j : Fin r) :
    contracted u (Pi.single j 1) = u j := by
  simp [contracted,Pi.single_apply]

theorem contracted_mul (M : Square U r) (u : Column U r) (j : Fin r) :
    pairing M (Pi.single j 1) u = ∑ i, M i j * cbar U (u i) := by
  rw [pairing,Matrix.mulVec_single_one]
  rfl

theorem pairing_entry (M : Square U r) (i j : Fin r) :
    pairing M (Pi.single j 1) (Pi.single i 1) = M i j := by
  rw [pairing,contracted_basis,Matrix.mulVec_single_one]
  rfl

theorem contracted_pull (h : Substitution F U V) (v w : Column V r) :
    pull h (contracted v w) = contracted (pullC h r v) (pullC h r w) := by
  simp only [contracted,map_sum,map_mul,pull_bar,pullC_apply]

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
