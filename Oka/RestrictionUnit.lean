module

public import Oka.RestrictionEvaluation

/-! The canonical morphism from the ambient module to the direct image of its reduced restriction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}

theorem restrict_zero (E : Set Y) : restrict D c E (0 : Sec M U) = 0 := by
  apply ext D c
  intro x
  rw [value_restrict,at_zero,map_zero]

theorem restrict_add (E : Set Y) (s t : Sec M U) :
    restrict D c E (s+t) = restrict D c E s + restrict D c E t := by
  apply ext D c
  intro x
  rw [map_add,value_restrict,value_restrict,value_restrict,at_add]

theorem restrict_smul (E : Set Y) (s : Sec M U) (a : Coeff S U) :
    restrict D c E (a • s) = scalar D E U a • restrict D c E s := by
  apply ext D c
  intro x
  rw [value_smul,value_restrict,value_restrict,at_smul D c x]

theorem restrict_res (E : Set Y) (i : V ≤ U) (s : Sec M U) :
    restrict D c E (rst M i s) = rst _ (cut_le E i) (restrict D c E s) := by
  apply ext D c
  intro x
  rw [value_res,value_restrict,value_restrict,at_res]

def additive (E : Set Y) (U : Opens Y) :
    Sec M U →+ Sec (sheaf D c M E) (cut E U) where
  toFun := restrict D c E
  map_zero' := restrict_zero D c E
  map_add' := restrict_add D c E

def unit (M : SheafOfModules.{0} S) (E : Set Y) : M ⟶ push (map D E) (sheaf D c M E) where
  val := {
    app := fun V => ModuleCat.ofHom (X := Sec M V.unop)
      (Y := Sec (push (map D E) (sheaf D c M E)) V.unop)
      { toFun := restrict D c E
        map_add' := restrict_add D c E
        map_smul' := fun a s => restrict_smul D c E s a }
    naturality := by
      intro V W j
      apply ModuleCat.hom_ext
      ext s
      exact restrict_res D c E j.unop.le s
  }
end Oka.Grauert.Restriction
