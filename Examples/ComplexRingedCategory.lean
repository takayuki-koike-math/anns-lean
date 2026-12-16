import ANNS.ChapterII.RingedCompatibleIso

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open Ringed Ringed.LocRingSpC

-- Mini-Exercise II.3.94. The category instance is the one used by composition.
example : Category LocRingSpC := mini_exercise_3_94

variable {X Y Z : LocRingSpC}

example (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.space) :
    IsLocalHom ((f ≫ g).val.stalkMap x).hom :=
  comp_local f g x

-- It suffices to check the isomorphism on the underlying locally ringed spaces.
example (f : X ⟶ Y) [IsIso (LocRingSpC.forget.map f)] :
    ∃ g : Y ⟶ X, f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y :=
  ⟨inverseOver f,comp_inverseOver f,inverseOver_comp f⟩
