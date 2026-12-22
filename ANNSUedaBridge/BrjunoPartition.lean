module

public import ANNSUedaBridge.BrjunoSplitting

/-! # ANNS III.3.12. One scale on all ordered partitions of a given degree -/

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

namespace Brjuno
open SiegelMajorant
variable {e : ℕ → ℝ} {q r : ℝ} {k n m i j N : ℕ}


theorem Scale.add (h : Scale e q) (i j : ℕ) :
    budget e q i + budget e q j ≤ budget e q (i+j) := by
  rcases i.eq_zero_or_pos with a|a
  · simp [a,budget]
  rcases j.eq_zero_or_pos with t|t
  · simp [t,budget]
  linarith [h.split a t,charge_nonneg h.pos e (i+j)]

theorem Scale.sum (h : Scale e q) (xs : List ℕ) :
    (xs.map (budget e q)).sum ≤ budget e q xs.sum := by
  induction xs with
  | nil => simp [budget]
  | cons x xs ih =>
    rw [List.sum_cons,List.map_cons,List.sum_cons]
    exact (add_le_add le_rfl ih).trans (h.add _ _)

theorem Scale.partition (h : Scale e q) {xs : List ℕ} (w : deltaAdmissible n xs) :
    charge e q n + (xs.map (budget e q)).sum ≤ budget e q n := by
  obtain ⟨len,v,pos,_⟩ := w
  rw [← v]
  rcases xs with _|⟨x,xs⟩
  · simp at len
  have hx := pos x (by simp)
  have ht : 0 < xs.sum := lt_of_lt_of_le
    (show 0 < xs.length from Nat.le_of_succ_le_succ len)
    (delta_length_le_sum xs (fun j hj => pos j (List.mem_cons_of_mem x hj)))
  rw [List.sum_cons,List.map_cons,List.sum_cons]
  linarith [h.sum xs,h.split hx ht]

end Brjuno

end
end ANNS.ChapterIII.Dynamics
