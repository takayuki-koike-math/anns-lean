module

public import ANNSUedaBridge.HermanVisitCompare

/-! # ANNS III.3.11. The infinite set of low steps in Yoccoz's arithmetic criterion, for a fixed initial value. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Brjuno Renormalization
variable {θ x y z D C A B R r s t u v w L : ℝ} {m n k i j N : ℕ}
theorem no_visits_of_herman (h : IsHerman θ) (p : 0 ≤ x) (m : ℕ) :
    ¬ Visits (alpha θ m) x := by
  obtain ⟨i,a⟩ := h.2.2 m
  rw [← shift h.1 m i,← scan_zero] at a
  have b := scan_gap (irrational h.1 m) le_rfl p i
  exact caught_no_visits (irrational h.1 m) (brjuno_shift h.1 h.2.1 _) (m:=i) (by linarith)

theorem not_herman_visits (h : Irrational θ) (o : ¬ IsHerman θ)
    (p : 0 ≤ x) (M : ℕ) : ∃ m ≥ M, Visits (alpha θ m) x := by
  by_contra! a
  obtain ⟨n,b⟩ := no_visits (irrational h M) (a M le_rfl)
  refine o ⟨h,of_tail h (of_tail (irrational h M) (b.brjuno (irrational (irrational h M) n))),?_⟩
  intro m
  obtain ⟨k,l⟩ := exists_nat_gt (x+4)
  apply catch_after (k:=k+M) h p
  · exact l.le.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  exact a _ (by omega)

theorem visits_iff (h : Irrational θ) (p : 0 ≤ x) :
    ¬ IsHerman θ ↔ ∃ m, Visits (alpha θ m) x := by
  constructor
  · intro a
    obtain ⟨m,_,v⟩ := not_herman_visits h a p 0
    exact ⟨m,v⟩
  rintro ⟨m,v⟩ a
  exact no_visits_of_herman a p m v
end Herman
end
end ANNS.ChapterIII.Dynamics
