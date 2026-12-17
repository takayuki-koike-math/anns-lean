module

public import ANNS.ChapterIII.RealForms

/-! # ANNS III.2.22. Detecting the real de Rham degree on overlaps -/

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

open Positivity

theorem total_eq : totalDegree U k = totalForms (Scalar U) n k := by
  rw [total_decomposition]
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun he ↦ fun _ h ↦ total_mem h he)
  rintro _ ⟨p,q,hp,h⟩
  exact Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem q
    (Submodule.mem_iSup_of_mem hp h))

def PureDegree (k : ℕ) (v : Alg n) : Prop :=
  ∀ p q, p+q ≠ k → ∀ (J : Index p n) (K : Index q n),
    (exteriorBasis n).coord (code J K) v = 0

theorem pure_of_total {v : Local U} (hv : v ∈ totalDegree U k) (hx : x ∈ U) :
    PureDegree k (evaluate U x v) := by
  intro p q he J K
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r,s,hr,hw⟩ := hw
    have ht : (p,q) ≠ (r,s) := by
      rintro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact he hr
    have h := LinearMap.mem_ker.mp (outside_degree ht J K (evaluate_type hw hx))
    rw [readCoeff_apply,smul_eq_mul,mul_one] at h
    exact h
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂,zero_add]
  | smul _ _ _ h => rw [map_smul,map_smul,h,smul_zero]

theorem total_of_pure {v : Local U} (h : ∀ x ∈ U, PureDegree k (evaluate U x v)) :
    v ∈ totalDegree U k := by
  rw [← component_expansion v]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨p,q,J,K,rfl⟩ := exterior_decode i
  by_cases ht : p+q = k
  · rw [← monomial_basis]
    exact total_mem (pure_mem _ _ _) ht
  have e : Bidegree.component ((exteriorBasis n).coord (code J K)) v = 0 := by
    apply (scalarTable U).sep
    intro z
    rw [sample_component,map_zero]
    exact h z.val z.property p q ht J K
  rw [e,zero_tmul]
  exact Submodule.zero_mem _

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
