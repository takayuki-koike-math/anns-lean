module

public import Oka.HyperFocalAction
public import Oka.HyperPlacedZero

/-! For coefficients placed in degree zero the derived comparison restricts to the original square in degree zero, with the canonical identifications. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u' v₁ u₁ v₂ u₂ w w' w₁ w₂
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {S : Type u₁} [Category.{v₁} S] [Abelian S]
variable {T : Type u₂} [Category.{v₂} T] [Abelian T]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
variable [HasDerivedCategory.{w₁} S] [HasDerivedCategory.{w₂} T]
variable [EnoughInjectives C] [EnoughInjectives S] [EnoughInjectives T]
variable {J : S ⥤ T} {F : T ⥤ D} {G : S ⥤ C} {P : C ⥤ D}
variable [J.Additive] [F.Additive] [G.Additive] [P.Additive]
variable [IsIso (Hyper.comparison J F)] [IsIso (Hyper.comparison G P)]
open DerivedCategory
variable (z : J ⋙ F ≅ G ⋙ P)
variable [PreservesFiniteLimits P]
variable {X X' : T} {Y Y' : S} (u : X ⟶ J.obj Y)

abbrev placedAct (n : ℤ) :
    (onPlaced F n).obj X ⟶ P.obj ((onPlaced G n).obj Y) :=
  act z (placedMap J u 0) n

@[reassoc]
theorem placedAct_natural (v : X' ⟶ J.obj Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (h : a ≫ v = u ≫ J.map b) (n : ℤ) :
    (onPlaced F n).map a ≫ placedAct z v n =
      placedAct z u n ≫ P.map ((onPlaced G n).map b) :=
  act_natural z _ _ n ((place T 0).map a) ((place S 0).map b)
    (placedMap_natural J u 0 v a b h)

variable [PreservesFiniteLimits F] [PreservesFiniteLimits G]

@[reassoc]
theorem placedAct_zero :
    (placeZero F X).hom ≫ placedAct z u 0 =
      F.map u ≫ z.hom.app Y ≫ P.map (placeZero G Y).hom := by
  have e : (placed 0 X).inv ≫ (placedMap J u 0).hom.f 0 = u ≫ J.map (placed 0 Y).inv := by
    rw [placedMap_f,Iso.inv_hom_id_assoc]
  have a : F.map (J.map (placed 0 Y).inv) ≫ z.hom.app (((place S 0).obj Y).obj.X 0) =
      z.hom.app Y ≫ P.map (G.map (placed 0 Y).inv) :=
    z.hom.naturality (placed 0 Y).inv
  erw [placeZero_hom,assoc (F.map (placed 0 X).inv),
    termUnit_act z (placedMap J u 0) (isolated_place 0 X) (isolated_place 0 Y),
    ← F.map_comp_assoc,e,F.map_comp_assoc,← assoc _ (z.hom.app _),a,
    assoc,← P.map_comp,placeZero_hom]
end Oka.Grauert.Hyper.Exchange
