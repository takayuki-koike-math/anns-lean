module

public import ANNS.ChapterIII.SyncResolutionAtlas

/-! # ANNS III.2.71–72. Order-preserving rational labels with prescribed sublist -/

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

/-- Strict order forbids assigning one label to two occurrences in one history. -/
def Ordered (x : List (ℚ × α)) : Prop :=
  x.Pairwise fun a b => a.1 < b.1

def Aligned (r : α → β → Prop) (a : ℚ × α) (b : ℚ × β) : Prop :=
  a.1 = b.1 ∧ r a.2 b.2

def keep (p : α → Bool) (x : List (ℚ × α)) := x.filter (p ∘ Prod.snd)

variable {x : List (ℚ × α)} {r : α → β → Prop} {y : List β} {p : β → Bool}

theorem map_keep (p : α → Bool) (x : List (ℚ × α)) :
    (keep p x).map Prod.snd = (x.map Prod.snd).filter p :=
  List.filter_map.symm

theorem Ordered.keep (a : Ordered x) (p : α → Bool) : Ordered (Labels.keep p x) :=
  List.Pairwise.filter _ a

theorem gap (a : Ordered x) {q : ℚ} (b : ∀ t ∈ x, q < t.1) :
    ∃ u : ℚ, q < u ∧ ∀ t ∈ x, u < t.1 := by
  cases x with
  | nil =>
    obtain ⟨u,h⟩ := exists_gt q
    exact ⟨u,h,by simp⟩
  | cons t x =>
    obtain ⟨u,h,g⟩ := exists_between (b t (by simp))
    refine ⟨u,h,fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl|hv
    · exact g
    · exact g.trans ((List.pairwise_cons.mp a).1 v hv)

theorem below (a : Ordered x) : ∃ q : ℚ, ∀ t ∈ x, q < t.1 := by
  cases x with
  | nil => exact ⟨0,by simp⟩
  | cons t x =>
    obtain ⟨q,h⟩ := exists_lt t.1
    refine ⟨q,fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl|hv
    · exact h
    · exact h.trans ((List.pairwise_cons.mp a).1 v hv)

/-- Insert all new occurrences, leaving the rational labels on the
prescribed subsequence unchanged. No density in the index of the cover
or uniform bound on the number of insertions is needed. -/
theorem extend_after (a : Ordered x) {q : ℚ} (b : ∀ t ∈ x, q < t.1)
    (h : List.Forall₂ r (x.map Prod.snd) (y.filter p)) :
    ∃ z : List (ℚ × β), z.map Prod.snd = y ∧ Ordered z ∧ (∀ t ∈ z, q < t.1) ∧
      List.Forall₂ (Aligned r) x (keep p z) := by
  induction y generalizing x q with
  | nil =>
    cases x with
    | nil => exact ⟨[],rfl,.nil,by simp,.nil⟩
    | cons => cases h
  | cons v y ih =>
    by_cases e : p v = true
    · rw [List.filter_cons_of_pos e] at h
      cases x with
      | nil => cases h
      | cons t x =>
        rw [List.map_cons,List.forall₂_cons] at h
        obtain ⟨d,f⟩ := List.pairwise_cons.mp a
        obtain ⟨z,hz,l,o,m⟩ := ih f d h.2
        refine ⟨(t.1,v)::z,by rw [List.map_cons,hz],List.pairwise_cons.mpr ⟨o,l⟩,?_,?_⟩
        · have w := b t (by simp)
          intro s hs
          rcases List.mem_cons.mp hs with rfl|hs
          · exact w
          · exact w.trans (o s hs)
        · rw [keep,List.filter_cons_of_pos (show (p ∘ Prod.snd) (t.1,v) = true from e)]
          exact .cons ⟨rfl,h.1⟩ m
    · rw [List.filter_cons_of_neg e] at h
      obtain ⟨u,g,d⟩ := gap a b
      obtain ⟨z,hz,l,o,m⟩ := ih a d h
      refine ⟨(u,v)::z,by rw [List.map_cons,hz],List.pairwise_cons.mpr ⟨o,l⟩,?_,?_⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl|hs
        · exact g
        · exact g.trans (o s hs)
      · rw [keep,List.filter_cons_of_neg (show ¬(p ∘ Prod.snd) (u,v) = true from e)]
        exact m

theorem extend (a : Ordered x) (h : List.Forall₂ r (x.map Prod.snd) (y.filter p)) :
    ∃ z : List (ℚ × β), z.map Prod.snd = y ∧ Ordered z ∧ List.Forall₂ (Aligned r) x (keep p z) := by
  obtain ⟨q,b⟩ := below a
  obtain ⟨z,u,v,_,w⟩ := extend_after a b h
  exact ⟨z,u,v,w⟩

theorem start (y : List β) : ∃ z : List (ℚ × β), z.map Prod.snd = y ∧ Ordered z := by
  have h : List.Forall₂ (fun _ _ : β => False) (([] : List (ℚ × β)).map Prod.snd)
      (y.filter fun _ => false) := by
    rw [show y.filter (fun _ => false) = [] by simp]
    exact .nil
  obtain ⟨z,a,b,_⟩ := extend .nil h
  exact ⟨z,a,b⟩

end Labels

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
