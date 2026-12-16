module

public import ANNS.ChapterII.ProjectiveCechLimit

/-! # ANNS II.3.119, Representatives and the countable difference equations -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace Towers

variable (U : ι → Opens X) (D : ℕᵒᵖ ⥤ AbSheaf X) (q : ℕ)

abbrev SeqC := ∀ i : ℕ, A (D.obj (op i)) U q
abbrev SeqH := ∀ i : ℕ, Hc (D.obj (op i)) U q

abbrev difference (x : SeqC U D q) (i : ℕ) :=
  x i - cm U (D.map (down i)) q (x (i+1))

theorem solve_cochains (h : ML (D ⋙ cochains U q)) (y : SeqC U D q) :
    ∃ x : SeqC U D q, ∀ i, difference U D q x i = y i := by
  obtain ⟨x,hx⟩ := delta_surjective (D ⋙ cochains U q) h y
  exact ⟨x,congrFun hx⟩

theorem solve_classes (h : ML (D ⋙ classes U q)) (y : SeqH U D q) :
    ∃ x : SeqH U D q, ∀ i, x i - hm U (D.map (down i)) q (x (i+1)) = y i := by
  obtain ⟨x,hx⟩ := delta_surjective (D ⋙ classes U q) h y
  exact ⟨x,congrFun hx⟩

theorem realize_cochains (x : SeqC U D q) (h : ∀ i, difference U D q x i = 0) :
    ∃ z : A (limit D) U q, ∀ i : ℕ, cm U (limit.π D (op i)) q z = x i := by
  obtain ⟨z,hz⟩ := realize (A := D ⋙ cochains U q) x (funext h)
  refine ⟨(termIso U D q).inv z,fun i ↦ ?_⟩
  rw [← term_apply]
  have e := ConcreteCategory.congr_hom (termIso U D q).inv_hom_id z
  rw [ConcreteCategory.comp_apply] at e
  rw [e]
  exact congrFun hz i

theorem cochain_ext {a b : A (limit D) U q}
    (e : ∀ i : ℕ, cm U (limit.π D (op i)) q a = cm U (limit.π D (op i)) q b) :
    a = b := by
  apply ((ConcreteCategory.isIso_iff_bijective (termIso U D q).hom).mp inferInstance).1
  apply Concrete.limit_ext (D ⋙ cochains U q)
  intro j
  rw [term_apply,term_apply]
  exact e j.unop

theorem projected_difference (a : A (limit D) U q) (i : ℕ) :
    difference U D q (fun j ↦ cm U (limit.π D (op j)) q a) i = 0 := by
  unfold difference
  rw [cm_comp,limit.w,sub_self]

theorem difference_d (x : SeqC U D q) (i : ℕ) :
    d (D.obj (op i)) U q (difference U D q x i) =
      difference U D (q+1) (fun j ↦ d (D.obj (op j)) U q (x j)) i := by
  unfold difference
  rw [map_sub,d_cm]

theorem difference_sub (x y : SeqC U D q) (i : ℕ) :
    difference U D q (x-y) i = difference U D q x i - difference U D q y i := by
  unfold difference
  rw [Pi.sub_apply,Pi.sub_apply,map_sub]
  abel

theorem difference_closed (x : SeqC U D q) (h : ∀ i, d (D.obj (op i)) U q (x i) = 0)
    (i : ℕ) : d (D.obj (op i)) U q (difference U D q x i) = 0 := by
  unfold difference
  rw [map_sub,d_cm,h,h,map_zero,sub_zero]

theorem difference_cl (x : SeqC U D q) (h : ∀ i, d (D.obj (op i)) U q (x i) = 0)
    (i : ℕ) :
    cl (difference U D q x i) (difference_closed U D q x h i) =
      cl (x i) (h i) - hm U (D.map (down i)) q (cl (x (i+1)) (h (i+1))) := by
  rw [cl_cm]
  exact cl_sub _ _ _ _

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
