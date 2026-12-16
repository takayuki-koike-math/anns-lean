module

public import ANNS.ChapterII.LocalCohomologyNatural
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Topology.Sets.Compacts

/-! # ANNS II.3.72. Sections at infinity as a filtered colimit -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

namespace CompactSequence

open MayerVietoris HomologicalComplex

variable [T2Space X]

def outside (K : Compacts X) : Opens X := ⟨(K : Set X)ᶜ,K.isCompact.isClosed.isOpen_compl⟩

theorem reverse {K L : Compacts X} (i : K ⟶ L) : outside L ≤ outside K :=
  Set.compl_subset_compl.mpr i.le

def diagram (F : SheafOfModules.{u} R) : Compacts X ⥤ AddCommGrpCat.{u} where
  obj K := (sections R (outside K)).obj F
  map i := (restriction R (reverse i)).app F
  map_id _ := F.val.presheaf.map_id _
  map_comp _ _ := (restriction_comp R F _ _).symm

def familyFunctor : SheafOfModules.{u} R ⥤ Compacts X ⥤ AddCommGrpCat.{u} where
  obj := diagram R
  map f := {
    app := fun K ↦ (sections R (outside K)).map f
    naturality := fun _ _ i ↦ ((restriction R (reverse i)).naturality f).symm }
  map_id F := by ext K : 2; exact (sections R (outside K)).map_id F
  map_comp f g := by ext K : 2; exact (sections R (outside K)).map_comp f g

instance : (familyFunctor R).Additive where
  map_add {M N} f g := by ext K : 2; exact (sections R (outside K)).map_add

abbrev atInfinity := familyFunctor R ⋙ colim

def germ : sections R ⊤ ⟶ atInfinity R where
  app F := (restriction R (le_top : outside (⊥ : Compacts X) ≤ ⊤)).app F ≫ colimit.ι (diagram R F) ⊥
  naturality := by
    intro F G f
    simp only [atInfinity,Functor.comp_map,← Category.assoc,NatTrans.naturality]
    rw [Category.assoc,Category.assoc]
    exact congrArg (fun k ↦ (restriction R (le_top : outside (⊥ : Compacts X) ≤ ⊤)).app F ≫ k)
      (colimit.ι_map ((familyFunctor R).map f) ⊥).symm

theorem germ_eq (F : SheafOfModules.{u} R) (K : Compacts X) :
    (germ R).app F =
      (restriction R (le_top : outside K ≤ ⊤)).app F ≫ colimit.ι (diagram R F) K := by
  change _ ≫ colimit.ι (diagram R F) ⊥ = _
  rw [← colimit.w (diagram R F) (homOfLE (bot_le : ⊥ ≤ K)),← Category.assoc]
  exact congrArg (fun f ↦ f ≫ colimit.ι (diagram R F) K)
    (restriction_comp R F le_top (reverse (homOfLE (bot_le : ⊥ ≤ K))))

end CompactSequence

end SheafModules

end ANNS.ChapterII
