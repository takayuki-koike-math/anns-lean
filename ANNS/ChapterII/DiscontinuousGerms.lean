module

public import ANNS.ChapterII.CechBoundarySigns
public import Mathlib.Topology.Sheaves.SheafOfFunctions
public import Mathlib.Topology.Sheaves.Stalks

/-! # ANNS II.3.79. The sheaf of all families of germs and a retraction for injectives -/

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
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable (F : AbSheaf X)

abbrev fibre (x : X) := TopCat.Presheaf.stalk F.obj x

def allPresheaf : X.Presheaf AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (∀ x : U.unop, fibre F x)
  map i := AddCommGrpCat.ofHom {
    toFun := fun s x ↦ s (i.unop x)
    map_add' := fun _ _ ↦ rfl
    map_zero' := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

def allGerms : AbSheaf X :=
  ⟨allPresheaf F,(TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget AddCommGrpCat) _).mpr
    (TopCat.Presheaf.toTypes_isSheaf X (fun x ↦ fibre F x))⟩

def germs : F ⟶ allGerms F where
  hom :=
    { app := fun U ↦ AddCommGrpCat.ofHom {
        toFun := fun s x ↦ TopCat.Presheaf.germ F.obj U.unop x.val x.property s
        map_add' := by intro x y; funext p; exact map_add _ _ _
        map_zero' := by funext p; exact map_zero _ }
      naturality := by
        intro U V i
        ext s
        funext p
        exact TopCat.Presheaf.germ_res_apply F.obj i.unop p.val p.property s }

instance germs_mono : Mono (germs F) where
  right_cancellation := by
    intro G f g h
    ext U s
    apply TopCat.Presheaf.section_ext F U.unop
    intro x hx
    exact congrFun (ConcreteCategory.congr_hom
      (congrArg (fun a : G ⟶ allGerms F ↦ a.hom.app U) h) s) ⟨x,hx⟩

def retract [Injective F] : allGerms F ⟶ F := Injective.factorThru (𝟙 F) (germs F)

theorem germs_retract [Injective F] : germs F ≫ retract F = 𝟙 F :=
  Injective.comp_factorThru _ _

end Comparison

end OrderedCech

end ANNS.ChapterII
