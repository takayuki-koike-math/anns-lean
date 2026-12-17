module

public import ANNS.ChapterIII.InsertionDegree
public import ANNS.ChapterIII.CoordinateDirections

/-! # ANNS III.2.22. Cartan identity for an affine radial field -/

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

def fieldDerivative (f : Fin (n+n) → Scalar U) : Module.End ℂ (Scalar U) :=
  ∑ i, (LinearMap.mulLeft ℂ (f i)).comp (diff U i)

theorem fieldDerivative_apply (f : Fin (n+n) → Scalar U) (a : Scalar U) :
    fieldDerivative f a = ∑ i, f i * diff U i a := by
  simp only [fieldDerivative,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply]

def RadialField (f : Fin (n+n) → Scalar U) : Prop :=
  ∀ i j, diff U j (f i) = OneOne.e j i • (1 : Scalar U)

theorem cartan_pure {f : Fin (n+n) → Scalar U} (hf : RadialField f)
    (a : Scalar U) (v : Alg n) :
    d (direction U) (insert f (a ⊗ₜ[ℂ] v)) + insert f (d (direction U) (a ⊗ₜ[ℂ] v)) =
      fieldDerivative f a ⊗ₜ[ℂ] v + a ⊗ₜ[ℂ] (∑ i, covector i * insertAt i v) := by
  rw [insert_pure,map_sum,exterior,map_sum]
  simp only [exterior]
  rw [Finset.sum_comm,fieldDerivative_apply,
    sum_tmul,tmul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [insert_pure]
  rw [← Finset.sum_add_distrib,Finset.sum_eq_single j]
  · rw [diff_mul,hf,show OneOne.e j j = 1 by simp [OneOne.e],one_smul,one_mul,add_tmul]
    change _ + _ ⊗ₜ[ℂ] insertAt j (ι ℂ (OneOne.e j) * v) = _
    rw [insert_mul,show OneOne.e j j = 1 by simp [OneOne.e],one_smul,tmul_sub]
    unfold covector
    abel
  · intro i _ hi
    rw [diff_mul,hf,show OneOne.e j i = 0 by simp [OneOne.e,hi],zero_smul,zero_mul,zero_add]
    change _ + _ ⊗ₜ[ℂ] insertAt i (ι ℂ (OneOne.e j) * v) = _
    rw [insert_mul,show OneOne.e j i = 0 by simp [OneOne.e,hi],zero_smul,zero_sub,tmul_neg]
    exact add_neg_cancel _
  · simp

theorem cartan {f : Fin (n+n) → Scalar U} (hf : RadialField f)
    {v : Local U} (hv : v ∈ totalDegree U k) :
    d (direction U) (insert f v) + insert f (d (direction U) v) =
      TensorProduct.map (fieldDerivative f) LinearMap.id v + (k : ℂ) • v := by
  rw [total_eq] at hv
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,u,rfl⟩ := h
    rw [cartan_pure hf,euler_word,TensorProduct.map_tmul,LinearMap.id_apply,tmul_smul]
  | zero => simp
  | add _ _ _ _ h₁ h₂ =>
    rw [map_add,map_add,map_add,map_add,add_add_add_comm,h₁,h₂,map_add,smul_add,add_add_add_comm]
  | smul c w _ h =>
    rw [map_smul,map_smul,map_smul,map_smul,← smul_add,h,map_smul,smul_add,smul_comm c (k : ℂ)]

end Radial

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
