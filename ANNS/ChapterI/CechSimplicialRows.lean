module

public import ANNS.ChapterI.CechSimplicialEvaluation

/-! # Exact positive Cech rows for small simplicial cochains

Choose a covering subcomplex for the whole simplex, and prepend its
index. This constructs the primitive, including all signs. No exactness
or partition of unity is supplied as an input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial BigOperators Classical

namespace ANNS.CechSimplicial

universe u v w
variable {X : SSet.{u}} {κ : Type v} (U : κ → X.Subcomplex)
    (F : Type w) [AddCommGroup F] [Module ℂ F]

def coveringIndex {p : ℕ} (s : X _⦋p⦌) (h : ∃ i,s ∈ (U i).obj _) : κ := h.choose

theorem coveringIndex_mem {p : ℕ} (s : X _⦋p⦌) (h : ∃ i,s ∈ (U i).obj _) :
    s ∈ (U (coveringIndex U s h)).obj _ := h.choose_spec

def rowPrimitive (p q : ℕ) (c : Cochain U F p (q+1)) : Cochain U F p q :=
  fun t s ↦ value U F c
    (Matrix.vecCons (coveringIndex U s.val
      ⟨t 0,(mem_intersection_iff U t s.val).mp s.property 0⟩) t) s.val

omit [Module ℂ F] in
theorem rowPrimitive_value (p q : ℕ) (c : Cochain U F p (q+1)) (t : Fin (q+1) → κ)
    (s : X _⦋p⦌) (ht : s ∈ (intersection U t).obj _) (h : ∃ i,s ∈ (U i).obj _) :
    value U F (rowPrimitive U F p q c) t s=
      value U F c (Matrix.vecCons (coveringIndex U s h) t) s := by
  rw [value_of_mem U F _ _ _ ht]
  rfl

theorem coboundary_rowPrimitive (p q : ℕ) (c : Cochain U F p (q+1))
    (hc : coboundary U F p (q+1) c=0) :
    coboundary U F p q (rowPrimitive U F p q c)=c := by
  funext t s
  let h : ∃ i,s.val ∈ (U i).obj _ :=
    ⟨t 0,(mem_intersection_iff U t s.val).mp s.property 0⟩
  change (coboundary U F p q (rowPrimitive U F p q c)) t ⟨s.val,s.property⟩=c t s
  calc
    _ = value U F (coboundary U F p q (rowPrimitive U F p q c)) t s.val :=
      (value_of_mem U F _ t s.val s.property).symm
    _ = _ := coboundary_value U F p q _ t s.val s.property
    _ = c t s := ?_
  calc
    _ = ∑ j : Fin (q+2),(-1 : ℤ)^j.val •
        value U F c (Matrix.vecCons (coveringIndex U s.val h) (t ∘ j.succAbove)) s.val := by
      apply Finset.sum_congr rfl
      intro j _
      rw [rowPrimitive_value U F p q c _ s.val (intersection_le U j.succAbove t _ s.property) h]
    _ = value U F c t s.val :=
      closed_cons_identity U F p q c hc t s.val s.property
        (coveringIndex U s.val h) (coveringIndex_mem U s.val h)
    _ = c t s := value_of_mem U F c t s.val s.property

theorem row_exact (p q : ℕ) :
    (coboundary U F p q).range=(coboundary U F p (q+1)).ker := by
  ext c
  constructor
  · rintro ⟨b,rfl⟩
    exact coboundary_square U F p q b
  · intro hc
    exact ⟨rowPrimitive U F p q c,coboundary_rowPrimitive U F p q c hc⟩

end ANNS.CechSimplicial
