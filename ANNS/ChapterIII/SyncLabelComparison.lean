module

public import ANNS.ChapterIII.SyncLabelInsertion

/-! # ANNS III.2.71–72. Comparison of ordered sublists -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open scoped Classical
set_option maxRecDepth 7400
variable {α β γ : Type*}

namespace Labels

variable {x : List (ℚ × α)} {y : List (ℚ × β)} {r : α → β → Prop}

theorem keep_keep {p q : α → Bool} (h : ∀ a, p a = true → q a = true) (x : List (ℚ × α)) :
    keep p (keep q x) = keep p x := by
  rw [keep,keep,List.filter_filter,keep]
  congr 1
  funext a
  simp only [Function.comp_apply]
  by_cases e : p a.2 = true
  · rw [e,h _ e]; rfl
  · simp [e]

theorem times (m : List.Forall₂ (Aligned r) x y) :
    x.map Prod.fst = y.map Prod.fst := by
  induction m with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons,List.map_cons,h.1,ih]

theorem align (t : x.map Prod.fst = y.map Prod.fst)
    (m : List.Forall₂ r (x.map Prod.snd) (y.map Prod.snd)) :
    List.Forall₂ (Aligned r) x y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact .nil
    | cons => cases t
  | cons a x ih =>
    cases y with
    | nil => cases t
    | cons b y =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at t
      rw [List.map_cons,List.map_cons,List.forall₂_cons] at m
      exact .cons ⟨t.1,m.1⟩ (ih t.2 m.2)

theorem restrict (m : List.Forall₂ (Aligned r) x y) {p : α → Bool} {q : β → Bool}
    (h : ∀ a b, r a b → p a = q b) :
    List.Forall₂ (Aligned r) (keep p x) (keep q y) := by
  induction m with
  | nil => exact .nil
  | @cons a b _ _ g _ ih =>
    unfold keep at *
    rw [List.filter_cons,List.filter_cons,Function.comp_apply,Function.comp_apply,h _ _ g.2]
    split
    · exact .cons g ih
    · exact ih

theorem occurrence (m : List.Forall₂ (Aligned r) x y) {t : ℚ} {a : α}
    (ha : (t,a) ∈ x) : ∃ b, (t,b) ∈ y ∧ r a b := by
  induction m with
  | nil => cases ha
  | @cons c d _ _ h _ ih =>
    rcases List.mem_cons.mp ha with e|e
    · subst c
      exact ⟨d.2,List.mem_cons.mpr (.inl (Prod.ext h.1 rfl)),h.2⟩
    · obtain ⟨b,v,l⟩ := ih e
      exact ⟨b,List.mem_cons_of_mem _ v,l⟩

theorem Ordered.unique (m : Ordered x) {t : ℚ} {a b : α}
    (ha : (t,a) ∈ x) (hb : (t,b) ∈ x) : a = b := by
  induction x with
  | nil => cases ha
  | cons c x ih =>
    obtain ⟨d,f⟩ := List.pairwise_cons.mp m
    rcases List.mem_cons.mp ha with h|h <;> rcases List.mem_cons.mp hb with g|g
    · exact congrArg Prod.snd (h.trans g.symm)
    · subst c; exact (lt_irrefl t (d _ g)).elim
    · subst c; exact (lt_irrefl t (d _ h)).elim
    · exact ih f h g

end Labels

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
