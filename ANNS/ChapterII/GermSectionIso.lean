module

public import ANNS.ChapterII.SheafificationStalkIso

/-! # ANNS II.3.57. Every locally represented family of germs comes from a unique section -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology TopCat.Presheaf

namespace ANNS.ChapterII

universe u

namespace GermSpace

variable {X : TopCat.{u}} (F : X.Presheaf (Type u))

theorem stalk_unit_inverse (x : X) :
    (stalkFunctor (Type u) x).map F.toSheafify ≫ F.stalkToFiber x = 𝟙 (F.stalk x) := by
  ext t
  obtain ⟨U,h,s,rfl⟩ := F.exists_germ_eq t
  change F.stalkToFiber x ((stalkFunctor (Type u) x).map F.toSheafify (F.germ U x h s)) =
    F.germ U x h s
  erw [stalkFunctor_map_germ_apply]
  exact TopCat.stalkToFiber_germ _ U x h _

theorem unit_stalk_iso (x : X) : IsIso ((stalkFunctor (Type u) x).map F.toSheafify) := by
  have hi : IsIso (F.stalkToFiber x) :=
    (CategoryTheory.isIso_iff_bijective _).mpr ⟨F.stalkToFiber_injective x,F.stalkToFiber_surjective x⟩
  refine ⟨F.stalkToFiber x, stalk_unit_inverse F x, ?_⟩
  erw [← cancel_mono (F.stalkToFiber x), Category.assoc, stalk_unit_inverse, Category.comp_id]

variable (G : X.Sheaf (Type u))

def germsMap : G ⟶ G.presheaf.sheafify :=
  ObjectProperty.homMk G.presheaf.toSheafify

theorem germsIso : IsIso (germsMap G) := by
  have h : ∀ x : X, IsIso ((stalkFunctor (Type u) x).map (germsMap G).hom) :=
    fun x ↦ unit_stalk_iso G.presheaf x
  exact isIso_of_stalkFunctor_map_iso (germsMap G)

def sectionIso (U : Opens X) :
    G.obj.obj (op U) ≅ G.presheaf.sheafify.obj.obj (op U) := by
  have := germsIso G
  exact (asIso (germsMap G)).hom.hom.app (op U) |> asIso

end GermSpace

end ANNS.ChapterII
