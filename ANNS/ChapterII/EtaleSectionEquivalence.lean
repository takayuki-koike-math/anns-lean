module

public import ANNS.ChapterII.GermSectionIso
public import ANNS.ChapterII.EtaleSections

/-! # ANNS II.3.57. Recovery of sections with their restriction maps -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open GermSpace TopCat.Presheaf

variable {X : TopCat.{u}} (G : X.Sheaf (Type u)) (U : Opens X)

/-- A section of the projection is encoded by choosing one point in each fibre.
The map to the total space must be continuous in the topology of germs. -/
abbrev ContinuousGerms :=
  {σ : ∀ x : U, G.presheaf.stalk x // Continuous (sectionMap G.presheaf U σ)}

def remark_3_57 : G.obj.obj (op U) ≃ ContinuousGerms G U :=
  (sectionIso G U).toEquiv.trans
    { toFun := fun s ↦ ⟨s.val,section_continuous G.presheaf U _ s.property⟩
      invFun := fun s ↦ ⟨s.val,locally_represented G.presheaf U _ s.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem remark_3_57_germ (f : G.obj.obj (op U)) (x : U) :
    (remark_3_57 G U f).val x = G.presheaf.germ U x x.property f := rfl

theorem remark_3_57_restrict {V : Opens X} (i : V ⟶ U) (f : G.obj.obj (op U)) (x : V) :
    (remark_3_57 G V (G.obj.map i.op f)).val x = (remark_3_57 G U f).val (i x) :=
  G.presheaf.germ_res_apply i x x.property f

theorem remark_3_57_local :
    IsLocalHomeomorph (EtaleSpace.base (F := G.presheaf)) :=
  local_homeomorphism _

end ANNS.ChapterII
