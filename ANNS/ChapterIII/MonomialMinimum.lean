module

public import ANNS.ChapterIII.MonomialScale

/-! # ANNS III.2.57. Selecting a small coordinate from the support of the exponents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Gradient

open ComplexTangent Filter Set
open scoped Topology NNReal Classical

variable {n m k : ℕ}

namespace Monomial

variable (p : Fin n → ℕ) (z : H n) (j : Fin n)

def degree (p : Fin n → ℕ) := ∑ i, p i

theorem support_nonempty (h : value p 0 = 0) : ∃ i, 0 < p i := by
  by_contra! hz
  have he (i) : p i = 0 := Nat.eq_zero_of_le_zero (hz i)
  simp [value,he] at h

theorem min_coord (h : value p 0 = 0) :
    ∃ i, 0 < p i ∧ ‖z i‖ ^ degree p ≤ ‖value p z‖ := by
  obtain ⟨j,hj⟩ := support_nonempty p h
  let s := Finset.univ.filter fun i ↦ 0 < p i
  obtain ⟨i,hi,hm⟩ := s.exists_min_image (fun a ↦ ‖z a‖)
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩⟩
  refine ⟨i,(Finset.mem_filter.mp hi).2,?_⟩
  rw [degree,← Finset.prod_pow_eq_pow_sum,value,norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun a ha ↦ ?_
  rw [norm_pow]
  rcases Nat.eq_zero_or_pos (p a) with hz|hz
  · simp [hz]
  exact pow_le_pow_left₀ (norm_nonneg _) (hm a (Finset.mem_filter.mpr ⟨ha,hz⟩)) _

theorem degree_pos (h : value p 0 = 0) : 0 < degree p := by
  obtain ⟨i,hi⟩ := support_nonempty p h
  exact hi.trans_le (Finset.single_le_sum (f := p) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

end Monomial

end ANNS.ChapterIII.Gradient
