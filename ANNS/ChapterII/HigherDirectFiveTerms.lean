module

public import ANNS.ChapterII.HigherDirectImage

/-! # ANNS II.3.101. The five-term sequence over every open set of a ringed space -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII

universe u

namespace Ringed.Modules

open SheafModules LerayFive
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

variable (V : Opens Y) (F : Mod X)

abbrev over (n : ℕ) := ((direct f ⋙ sections Y V).rightDerived n).obj F
abbrev baseH (n : ℕ) := ((sections Y V).rightDerived n).obj ((direct f).obj F)

abbrev iota₁ : baseH f V F 1 ⟶ over f V F 1 :=
  edge₁ (direct f) (sections Y V) (direct_acyclic f V) F

abbrev edge : over f V F 1 ⟶ (sections Y V).obj ((definition_3_100 f 1).obj F) :=
  epsilon (direct f) (sections Y V) (direct_acyclic f V) F

abbrev transgression : (sections Y V).obj ((definition_3_100 f 1).obj F) ⟶ baseH f V F 2 :=
  tau (direct f) (sections Y V) (direct_acyclic f V) F

abbrev iota₂ : baseH f V F 2 ⟶ over f V F 2 :=
  edge₂ (direct f) (sections Y V) (direct_acyclic f V) F

theorem five_over :
    FiveTerm (iota₁ f V F) (edge f V F) (transgression f V F) (iota₂ f V F) :=
  composite_five_term (direct f) (sections Y V) (direct_acyclic f V) F

theorem proposition_3_101 :
    FiveTerm (iota₁ f ⊤ F) (edge f ⊤ F) (transgression f ⊤ F) (iota₂ f ⊤ F) :=
  five_over f ⊤ F

end Ringed.Modules

end ANNS.ChapterII
