module

public import ANNS.ChapterIII.RadialInsertion

/-! # ANNS III.2.22. The degree shift of interior multiplication -/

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

theorem total_letter (u : Letters n) :
    (1 : Scalar U) ⊗ₜ[ℂ] ι ℂ u ∈ totalDegree U 1 := by
  rw [total_eq]
  apply Submodule.subset_span
  refine ⟨1,fun _ ↦ u,?_⟩
  rw [ιMulti_succ_apply,ιMulti_zero_apply,mul_one]

theorem insert_word (i : Fin (n+n)) (a : Scalar U) (v : Fin (k+1) → Letters n) :
    a ⊗ₜ[ℂ] insertAt i (ιMulti ℂ (k+1) v) ∈ totalDegree U k := by
  induction k with
  | zero =>
    rw [ιMulti_succ_apply,ιMulti_zero_apply,insert_mul,insert_one,mul_zero,sub_zero,
      ← smul_tmul]
    exact total_mem (scalar_degree _) rfl
  | succ k ih =>
    rw [ιMulti_succ_apply,insert_mul,tmul_sub]
    apply Submodule.sub_mem
    · rw [← smul_tmul,total_eq]
      exact Submodule.subset_span ⟨_,_,rfl⟩
    · have h := total_wedge (total_letter (U := U) (v 0)) (ih (Fin.tail v))
      rw [wedge_simple,one_mul,Nat.add_comm 1 k] at h
      exact h

def insert (f : Fin (n+n) → Scalar U) : Module.End ℂ (Local U) :=
  ∑ i, TensorProduct.map (LinearMap.mulLeft ℂ (f i)) (insertAt i)

theorem insert_pure (f : Fin (n+n) → Scalar U) (a : Scalar U) (v : Alg n) :
    insert f (a ⊗ₜ[ℂ] v) = ∑ i, (f i * a) ⊗ₜ[ℂ] insertAt i v := by
  simp only [insert,LinearMap.sum_apply,TensorProduct.map_tmul,LinearMap.mulLeft_apply]

theorem insert_total (f : Fin (n+n) → Scalar U) {w : Local U}
    (h : w ∈ totalDegree U (k+1)) : insert f w ∈ totalDegree U k := by
  rw [total_eq] at h
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,v,rfl⟩ := h
    rw [insert_pure]
    exact Submodule.sum_mem _ (fun i _ ↦ insert_word i _ v)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

end Radial

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
