module

public import Mathlib.Topology.Sheaves.Sheafify
public import ANNS.ChapterII.PresheafGluing

/-! # ANNS II.3.56. Sheafification and the actual map on stalks -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u v

variable (X : TopCat.{u}) (C : Type v) [Category.{u} C]
    [HasWeakSheafify (Opens.grothendieckTopology X) C]

abbrev sheafification : X.Presheaf C ⥤ X.Sheaf C :=
  presheafToSheaf (Opens.grothendieckTopology X) C

def proposition_3_56 : sheafification X C ⊣ TopCat.Sheaf.forget C X :=
  sheafificationAdjunction (Opens.grothendieckTopology X) C

def proposition_3_56_hom (P : X.Presheaf C) (G : X.Sheaf C) :
    ((sheafification X C).obj P ⟶ G) ≃ (P ⟶ G.obj) :=
  (proposition_3_56 X C).homEquiv P G

variable [HasColimits C] [HasTerminal C]

theorem proposition_3_56_stalk (P : X.Presheaf C) (x : X) :
    IsIso ((TopCat.Presheaf.stalkFunctor C x).map ((proposition_3_56 X C).unit.app P)) :=
  TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x C P

def proposition_3_56_stalkIso (P : X.Presheaf C) (x : X) :
    P.stalk x ≅ TopCat.Presheaf.stalk ((sheafification X C).obj P).obj x := by
  exact @asIso _ _ _ _ _ (proposition_3_56_stalk X C P x)

end ANNS.ChapterII
