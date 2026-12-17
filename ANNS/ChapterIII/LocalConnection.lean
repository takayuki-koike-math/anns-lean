module

public import ANNS.ChapterIII.ColumnLeibniz

/-! # ANNS III.2.19. The connection matrix, its action on all exterior degrees, and formula (146). -/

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

def operate (Γ : Square U r) : Module.End ℂ (Column U r) := exterior U r + action Γ

theorem operate_apply (Γ : Square U r) (v : Column U r) :
    operate Γ v = exterior U r v + Γ *ᵥ v := rfl

def curvature (Γ : Square U r) : Square U r := diff Γ + Γ * Γ

theorem formula_146 {Γ : Square U r} (hΓ : IsOne Γ) (u : Column U r) :
    operate Γ (operate Γ u) = curvature Γ *ᵥ u := by
  rw [operate_apply,operate_apply,map_add,exterior_twice,hΓ.diff_apply,
    Matrix.mulVec_add,Matrix.mulVec_mulVec,curvature,Matrix.add_mulVec]
  abel

theorem curvature_apply (Γ : Square U r) (i j : Fin r) :
    curvature Γ i j =
      d (direction U) (Γ i j) + ∑ k, Γ i k * Γ k j := rfl

def front (a : Local U) (v : Column U r) : Column U r := fun i ↦ a * v i

theorem curvature_linear (Γ : Square U r) (a : Scalar U) (v : Column U r) :
    curvature Γ *ᵥ front (scalar U a) v = front (scalar U a) (curvature Γ *ᵥ v) := by
  funext i
  simp only [front,mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc,← scalar_comm,mul_assoc]

theorem graded {Γ : Square U r} (hΓ : IsOne Γ) {a : Local U} (ha : a ∈ degree U p q)
    (u : Column U r) :
    operate Γ (front a u) = front (d (direction U) a) u +
      ((-1:ℂ)^(p+q)) • front a (operate Γ u) := by
  funext i
  simp only [operate_apply,front,Pi.add_apply,Pi.smul_apply,exterior_apply,exterior_wedge ha,
    mul_add,smul_add,add_assoc]
  congr 1
  congr 1
  simp only [mulVec,dotProduct,front,Finset.mul_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc,one_move (hΓ i j) ha,smul_mul_assoc,mul_assoc]

theorem connection_leibniz {Γ : Square U r} (hΓ : IsOne Γ) (a : Scalar U) (u : Column U r) :
    operate Γ (front (scalar U a) u) =
      front (d (direction U) (scalar U a)) u + front (scalar U a) (operate Γ u) := by
  rw [graded hΓ (scalar_degree a),Nat.zero_add,pow_zero,one_smul]

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
