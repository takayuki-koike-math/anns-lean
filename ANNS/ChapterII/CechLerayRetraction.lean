module

public import ANNS.ChapterII.CechRefinementCriterion

/-! # ANNS Exercise II.3(v). A canonical retraction from an arbitrary finer cover. -/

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

/-- The coarse cover is Leray. The second cover is arbitrary, and the map
does not depend on a choice of refinement. -/
def back (hl : Leray F U) (hv : iSup V = ⊤) (q : ℕ) :
    group F.obj q V ⟶ group F.obj q U :=
  comparison F q hv ≫ (lerayIso hl q).inv

theorem back_refine (hl : Leray F U) (hv : iSup V = ⊤)
    (hw : iSup W = ⊤) (r : Refinement V W) (q : ℕ) :
    pullH F.obj q r ≫ back hl hw q = back hl hv q := by
  rw [back,back,← Category.assoc,comparison_refine]

theorem back_self (hl : Leray F U) (q : ℕ) : back hl hl.1 q = 𝟙 _ :=
  (lerayIso hl q).hom_inv_id

theorem back_comp (hl : Leray F U) (hv : iSup V = ⊤) (q : ℕ) :
    back hl hv q ≫ comparison F q hl.1 = comparison F q hv := by
  change (comparison F q hv ≫ (lerayIso hl q).inv) ≫ (lerayIso hl q).hom = _
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem exercise_II_3_v_split (r : Refinement U V) (hl : Leray F U) (hv : iSup V = ⊤)
    (q : ℕ) : pullH F.obj q r ≫ back hl hv q = 𝟙 _ :=
  (back_refine hl hl.1 hv r q).trans (back_self hl q)

theorem back_apply (r : Refinement U V) (hl : Leray F U) (hv : iSup V = ⊤)
    (x : Hc F U q) : back hl hv q (onH F.obj r q x) = x :=
  ConcreteCategory.congr_hom (exercise_II_3_v_split r hl hv q) x

theorem back_zero_iff (hl : Leray F U) (hv : iSup V = ⊤)
    (y : Hc F V q) :
    back hl hv q y = 0 ↔ kappa F q hv y = 0 := by
  change _ ↔ comparison F q hv y = 0
  constructor
  · intro h
    rw [← back_comp hl hv,ConcreteCategory.comp_apply,h,map_zero]
  · intro h
    rw [back,ConcreteCategory.comp_apply,h,map_zero]

/-- Every Leray leg splits, without identifying global Čech cohomology
with derived cohomology. -/
def backGlobal (hl : Leray F U) (q : ℕ) :
    Global F q ⟶ group F.obj q U :=
  globalMap F q ≫ (lerayIso hl q).inv

theorem leg_backGlobal (hl : Leray F U) (hv : iSup V = ⊤) (q : ℕ) :
    leg F.obj q hv ≫ backGlobal hl q = back hl hv q := by
  rw [backGlobal,← Category.assoc,global_leg,back]

theorem leray_leg_split (hl : Leray F U) (q : ℕ) :
    leg F.obj q hl.1 ≫ backGlobal hl q = 𝟙 _ :=
  (leg_backGlobal hl hl.1 q).trans (back_self hl q)

end ANNS.ChapterII.OrderedCech.Comparison
