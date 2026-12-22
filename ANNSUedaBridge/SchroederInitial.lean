module

public import ANNSUedaBridge.SchroederFormalInverse

/-! # ANNS III.3.10. The second and third coefficients before (252) -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Schroeder
open SiegelMajorant
variable {f h : ℂ → ℂ} {a b c : ℕ → ℂ} {μ z : ℂ} {k n : ℕ}


variable {p q : Series}


theorem two (b : ℕ → ℂ) (hb : b 1 = 1) (a : ℕ → ℂ) :
    nonlinear a b 2 = a 2 := by
  have u : coefficientPartitions 2 = {[1,1]} := by
    ext xs
    rw [coefficient_mem_partitions,Finset.mem_singleton]
    refine ⟨fun h => ?_,?_⟩
    · have k := delta_length_le_sum xs h.2.2
      obtain ⟨v,e,p⟩ := h
      rw [e] at k
      rcases xs with _|⟨x,_|⟨y,_|⟨z,t⟩⟩⟩
      all_goals simp_all
      omega
    rintro rfl
    simp [coefficientAdmissible]
  simp [nonlinear,u,complexVertexProduct,hb]

theorem three (b : ℕ → ℂ) (hb : b 1 = 1) (a : ℕ → ℂ) :
    nonlinear a b 3 = 2 * a 2 * b 2 + a 3 := by
  have u : coefficientPartitions 3 = {[1,2],[2,1],[1,1,1]} := by
    ext xs
    rw [coefficient_mem_partitions,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
    refine ⟨fun h => ?_,?_⟩
    · have k := delta_length_le_sum xs h.2.2
      obtain ⟨v,e,p⟩ := h
      rw [e] at k
      rcases xs with _|⟨x,_|⟨y,_|⟨z,_|⟨w,t⟩⟩⟩⟩
      all_goals simp_all
      all_goals omega
    rintro (rfl|rfl|rfl) <;> simp [coefficientAdmissible]
  simp [nonlinear,u,complexVertexProduct,hb]
  ring

theorem Recursion.initial (t : Recursion a μ b) (h : Nonresonant μ) :
    b 2 = a 2 / (μ^2 - μ) ∧ b 3 = (2 * a 2 * b 2 + a 3) / (μ^3 - μ) := by
  constructor
  · rw [eq_div_iff (h.sub_ne le_rfl),mul_comm,t.step 2 le_rfl,two b t.one]
  rw [eq_div_iff (h.sub_ne (by decide : 2 ≤ 3)),mul_comm,t.step 3 (by decide),three b t.one]

end Schroeder

end
end ANNS.ChapterIII.Dynamics
