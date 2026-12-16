module

public import ANNS.ChapterII.ProjectiveCechSurjection

/-! # ANNS II.3.119, Solving the difference equation on cycles under (A) and (B) -/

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

/-- It suffices to solve on cochains one step lower. In degree zero
there are no nonzero boundaries. -/
theorem solve_boundaries (hu : iSup U = ⊤)
    (hA : ∀ p, p+1 = q → ML (D ⋙ cochains U p))
    (y : SeqC U D q) (hy : ∀ i, d (D.obj (op i)) U q (y i) = 0)
    (hz : ∀ i, cl (y i) (hy i) = 0) :
    ∃ x : SeqC U D q, (∀ i, d (D.obj (op i)) U q (x i) = 0) ∧
      ∀ i, difference U D q x i = y i := by
  cases q with
  | zero =>
    refine ⟨0,fun i ↦ map_zero _,fun i ↦ ?_⟩
    rw [cl_zero_degree hu _ _ (hz i)]
    unfold difference
    rw [Pi.zero_apply,Pi.zero_apply,map_zero,sub_zero]
  | succ p =>
    choose b hb using fun i ↦ (cl_zero_iff _ (hy i)).mp (hz i)
    obtain ⟨t,ht⟩ := solve_cochains U D p (hA p rfl) b
    refine ⟨fun i ↦ d (D.obj (op i)) U p (t i),fun i ↦ coboundary_sq _ _ _ _,fun i ↦ ?_⟩
    rw [← difference_d,ht,hb]

theorem solve_cycles (hu : iSup U = ⊤)
    (hA : ∀ p, p+1 = q → ML (D ⋙ cochains U p)) (hB : ML (D ⋙ classes U q))
    (y : SeqC U D q) (hy : ∀ i, d (D.obj (op i)) U q (y i) = 0) :
    ∃ x : SeqC U D q, (∀ i, d (D.obj (op i)) U q (x i) = 0) ∧
      ∀ i, difference U D q x i = y i := by
  obtain ⟨b,hb⟩ := solve_classes U D q hB (fun i ↦ cl (y i) (hy i))
  choose z hz he using fun i ↦ cl_surj (b i)
  let r : SeqC U D q := fun i ↦ difference U D q z i - y i
  have hr (i : ℕ) : d (D.obj (op i)) U q (r i) = 0 := by
    unfold r
    rw [map_sub,difference_closed U D q z hz,hy,sub_zero]
  have hr' (i : ℕ) : cl (r i) (hr i) = 0 := by
    have e := cl_sub _ _ (difference_closed U D q z hz i) (hy i)
    rw [difference_cl U D q z hz,he,he,hb,sub_self] at e
    exact e
  obtain ⟨w,hw,hw'⟩ := solve_boundaries U D q hu hA r hr hr'
  refine ⟨z-w,fun i ↦ ?_,fun i ↦ ?_⟩
  · rw [Pi.sub_apply,map_sub,hz,hw,sub_zero]
  · rw [difference_sub,hw',show r i = difference U D q z i - y i from rfl,sub_sub_cancel]

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
