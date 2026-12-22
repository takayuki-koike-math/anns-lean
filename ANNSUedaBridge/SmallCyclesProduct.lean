module

public import ANNSUedaBridge.SmallCyclesIterate

/-! # ANNS III.3.14–15, IV.7.4. A small nonzero root of a monic polynomial. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIII.SmallCycles
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterIV.Suspension Polynomial
open Metric
variable {P Q : ℂ[X]} {n m d : ℕ} {μ w : ℂ} {A : ℝ}


/-- A product estimate with multiplicities and no ordering of the roots. -/
theorem product_lt (s : Multiset ℂ) (hr : 0 < A)
    (h : ∀ w ∈ s, A < ‖w‖) (he : s ≠ 0) :
    A ^ s.card < ‖(s.map (fun w => (0:ℂ)-w)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => exact (he rfl).elim
  | @cons z t ih =>
    have hz := h z (Multiset.mem_cons_self _ _)
    rw [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,zero_sub,norm_mul,norm_neg,
      pow_succ']
    have ht : A ^ t.card ≤ ‖(t.map (fun w => (0:ℂ)-w)).prod‖ := by
      by_cases he' : t = 0
      · simp [he']
      exact (ih (fun w hw => h w (Multiset.mem_cons_of_mem hw)) he').le
    exact (mul_lt_mul_of_pos_right hz (pow_pos hr _)).trans_le
      (mul_le_mul_of_nonneg_left ht (norm_nonneg z))

def radius (P : ℂ[X]) : ℝ := ‖P.eval 0‖ ^ ((P.natDegree : ℝ)⁻¹)

theorem small_root (h : Q.Monic) (hQ : 0 < Q.natDegree) (h₀ : Q.eval 0 ≠ 0) :
    ∃ w : ℂ, Q.eval w = 0 ∧ w ≠ 0 ∧ ‖w‖ ≤ radius Q := by
  have ht : Q.roots.card = Q.natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits Q)
  have hs : Q.roots ≠ 0 := by
    intro he
    rw [he,Multiset.card_zero] at ht
    exact hQ.ne ht
  have hr : 0 < radius Q := Real.rpow_pos_of_pos (norm_pos_iff.mpr h₀) _
  by_contra! hf
  have hb := product_lt Q.roots hr (fun w hw => by
    have hz : Q.eval w = 0 := (mem_roots h.ne_zero).mp hw
    exact hf w hz (fun e => h₀ (e ▸ hz))) hs
  have he := (IsAlgClosed.splits Q).eval_eq_prod_roots 0
  rw [h.leadingCoeff,one_mul] at he
  rw [← he,ht,radius,Real.rpow_inv_natCast_pow (norm_nonneg _) hQ.ne'] at hb
  exact (lt_irrefl _ hb)

end
end ANNS.ChapterIII.SmallCycles
