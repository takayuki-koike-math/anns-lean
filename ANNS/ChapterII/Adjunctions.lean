module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Abelian.Basic

/-! # ANNS II.3.36 and II.3.40: adjoints and exactness -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe v₁ v₂ u₁ u₂ v u
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {F : C ⥤ D} {G : D ⥤ C}

/-- ANNS Proposition II.3.36(i). Left adjoints preserve all colimits of the given size. -/
theorem proposition_3_36_i (h : F ⊣ G) : PreservesColimitsOfSize.{v,u} F :=
  h.leftAdjoint_preservesColimits

/-- ANNS Proposition II.3.36(ii). Right adjoints preserve all limits of the given size. -/
theorem proposition_3_36_ii (h : F ⊣ G) : PreservesLimitsOfSize.{v,u} G :=
  h.rightAdjoint_preservesLimits

/-- ANNS Proposition II.3.40, right exactness expressed as preservation of finite colimits.
This preservation statement in fact holds without assuming the categories abelian. -/
theorem proposition_3_40_right (h : F ⊣ G) : PreservesFiniteColimits F := by
  let :=  h.leftAdjoint_preservesColimits
  infer_instance

/-- ANNS Proposition II.3.40, left exactness expressed as preservation of finite limits. -/
theorem proposition_3_40_left (h : F ⊣ G) : PreservesFiniteLimits G := by
  let :=  h.rightAdjoint_preservesLimits
  infer_instance

/-- ANNS Proposition II.3.40, last sentence: a functor with both adjoints is exact.
Here exactness is the pair of finite-limit and finite-colimit preservation properties. -/
theorem proposition_3_40_exact {L : D ⥤ C} (hl : L ⊣ F) (hr : F ⊣ G) :
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
  ⟨proposition_3_40_left hl, proposition_3_40_right hr⟩

end ANNS.ChapterII
