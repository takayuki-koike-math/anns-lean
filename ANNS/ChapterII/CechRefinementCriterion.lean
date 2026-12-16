module

public import ANNS.ChapterII.CechLerayRefinement
public import ANNS.ChapterII.CechGlobalComparison

/-! # ANNS Exercise II.3(ii,iv). Detecting individual classes and injectivity by all refinements. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison

universe u
attribute [local instance] has_ext
variable {X : TopCat.{u}} {ι κ τ : Type u} {F : AbSheaf X}
    {U : ι → Opens X} {V : κ → Opens X} {W : τ → Opens X} {q : ℕ}

/-- Use the actual comparison maps of II.3.79, so the commuting square is automatic. -/
theorem exercise_II_3_iv_canonical (hu : iSup U = ⊤) (hv : iSup V = ⊤)
    (r : Refinement U V) (h : Function.Injective (kappa F q hu)) :
    Function.Injective (pullH F.obj q r) :=
  exercise_II_3_iv F q r _ _ (comparison_refine F q hu hv r) h

/-- On any space two classes agree in the direct limit precisely when they agree on
one (small) refinement. No paracompactness or comparison hypothesis is needed. -/
theorem leg_equal_iff (hu : iSup U = ⊤) (x y : Hc F U q) :
    leg F.obj q hu x = leg F.obj q hu y ↔
    ∃ (D : Cover X) (r : Refinement U D.family), pullH F.obj q r x = pullH F.obj q r y := by
  constructor
  · intro h
    obtain ⟨D,r,hr⟩ := global_zero_refine F q hu (x-y) (by rw [map_sub,h,sub_self])
    rw [map_sub,sub_eq_zero] at hr
    exact ⟨D,r,hr⟩
  · rintro ⟨D,r,e⟩
    rw [← leg_refine F.obj q hu D.total r,ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply,e]

def AllRefinements (F : AbSheaf X) (q : ℕ) (U : ι → Opens X) : Prop :=
  ∀ {τ : Type u} {W : τ → Opens X}, iSup W = ⊤ → ∀ r : Refinement U W,
    Function.Injective (pullH F.obj q r)

theorem leg_injective_iff (F : AbSheaf X) (q : ℕ) (hu : iSup U = ⊤) :
    Function.Injective (leg F.obj q hu) ↔ AllRefinements F q U := by
  constructor
  · intro h τ W hw r x y e
    apply h
    rw [← leg_refine F.obj q hu hw r,ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply,e]
  · intro h x y e
    obtain ⟨D,r,hr⟩ := (leg_equal_iff (F := F) (q := q) hu x y).mp e
    exact h D.total r hr

theorem kappa_injective_iff_of_global (hu : iSup U = ⊤)
    (hg : Function.Injective (globalMap F q)) :
    Function.Injective (kappa F q hu) ↔ AllRefinements F q U := by
  rw [← leg_injective_iff F q hu]
  constructor
  · intro h x y e
    apply h
    rw [← global_apply,← global_apply,e]
  · intro h x y e
    apply h
    apply hg
    rw [global_apply,global_apply]
    exact e

/-- The converse to Exercise II.3(iv) for the class of spaces in II.3.79(iii). -/
theorem kappa_injective_iff [T2Space X] [ParacompactSpace X]
    (F : AbSheaf X) (q : ℕ) (hu : iSup U = ⊤) :
    Function.Injective (kappa F q hu) ↔ AllRefinements F q U :=
  kappa_injective_iff_of_global hu (global_bijective F q).1

theorem all_refinements_one (F : AbSheaf X) (hu : iSup U = ⊤) :
    AllRefinements F 1 U :=
  (leg_injective_iff F 1 hu).mp (exercise_II_3_ii F hu)

end ANNS.ChapterII.OrderedCech.Comparison
