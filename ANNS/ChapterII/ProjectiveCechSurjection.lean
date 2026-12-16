module

public import ANNS.ChapterII.ProjectiveCechRepresentatives

/-! # ANNS II.3.119, Surjectivity via a difference equation for primitives -/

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

theorem compatible_family (z : ↥(limit (D ⋙ classes U q))) (i : ℕ) :
    (show Hc (D.obj (op i)) U q from evaluate z i) - hm U (D.map (down i)) q (evaluate z (i+1)) = 0 :=
  congrFun (evaluate_zero z) i

/-- Surjectivity needs only the degree immediately preceding the given one. -/
theorem compare_surjective (h : ML (D ⋙ cochains U q)) :
    Function.Surjective (compare U D (q+1)) := by
  intro z
  choose a ha he using fun i ↦ cl_surj (F := D.obj (op i)) (U := U)
    (n := q+1) (evaluate z i)
  have h₀ (i : ℕ) : ∃ b : A (D.obj (op i)) U q,
      d (D.obj (op i)) U q b = difference U D (q+1) a i := by
    apply (cl_zero_iff _ (difference_closed U D (q+1) a ha i)).mp
    rw [difference_cl U D (q+1) a ha,he,he]
    exact compatible_family U D (q+1) z i
  choose b hb using h₀
  obtain ⟨x,hx⟩ := solve_cochains U D q h b
  let y : SeqC U D (q+1) := fun i ↦ d (D.obj (op i)) U q (x i)
  have hy (i : ℕ) : difference U D (q+1) (a-y) i = 0 := by
    rw [difference_sub,sub_eq_zero]
    exact (hb i).symm.trans ((congrArg (d (D.obj (op i)) U q) (hx i).symm).trans
      (difference_d U D q x i))
  obtain ⟨w,hw⟩ := realize_cochains U D (q+1) (a-y) hy
  have hw' : d (limit D) U (q+1) w = 0 := by
    apply cochain_ext U D
    intro i
    rw [map_zero,← d_cm,hw,Pi.sub_apply,map_sub,ha]
    have dy : d (D.obj (op i)) U (q+1) (y i) = 0 := coboundary_sq _ _ _ _
    rw [dy,sub_zero]
  refine ⟨cl w hw',Concrete.limit_ext (D ⋙ classes U (q+1)) _ _ ?_⟩
  rintro ⟨i⟩
  rw [compare_apply,cl_cm]
  refine Eq.trans ?_ (he i)
  symm
  apply (cl_change _ _).mpr
  exact ⟨x i,by rw [hw,Pi.sub_apply,sub_sub_cancel]⟩

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
