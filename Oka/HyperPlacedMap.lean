module

public import Oka.HyperPlacement

/-! A coefficient map across an additive functor defines a morphism of single cochain complexes. Naturality is checked by evaluation. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (J : C ⥤ D) [J.Additive]
open HomologicalComplex
variable {X X' : D} {Y Y' : C} (u : X ⟶ J.obj Y) (i : ℤ)

def placedMap : (place D i).obj X ⟶ J.mapCochainComplexPlus.obj ((place C i).obj Y) :=
  ObjectProperty.homMk (mkHomFromSingle
    (K := (J.mapCochainComplexPlus.obj ((place C i).obj Y)).obj)
    (u ≫ J.map (placed i Y).inv) (by
      intro k _
      change (_ ≫ _) ≫ J.map (0 : _ ⟶ _) = 0
      rw [J.map_zero,comp_zero]))

theorem placedMap_f :
    (placedMap J u i).hom.f i = (placed i X).hom ≫ u ≫ J.map (placed i Y).inv :=
  by
    apply mkHomFromSingle_f
    intro k _
    change (_ ≫ _) ≫ J.map (0 : _ ⟶ _) = 0
    rw [J.map_zero,comp_zero]

@[reassoc]
theorem placedMap_eval :
    (placedMap J u i).hom.f i ≫ J.map (placed i Y).hom = (placed i X).hom ≫ u := by
  erw [placedMap_f,assoc,assoc,← J.map_comp,Iso.inv_hom_id,J.map_id,comp_id]

@[reassoc]
theorem placedMap_natural (v : X' ⟶ J.obj Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (h : a ≫ v = u ≫ J.map b) :
    (place D i).map a ≫ placedMap J v i =
      placedMap J u i ≫ J.mapCochainComplexPlus.map ((place C i).map b) := by
  apply place_ext i
  change ((place D i).map a).hom.f i ≫ (placedMap J v i).hom.f i =
    (placedMap J u i).hom.f i ≫ J.map (((place C i).map b).hom.f i)
  erw [← cancel_mono (J.map (placed i Y').hom),assoc,placedMap_eval,assoc,
    ← J.map_comp,placed_natural,J.map_comp,← assoc _ (J.map (placed i Y).hom),
    placedMap_eval,← assoc,placed_natural,assoc,assoc,h]
end Oka.Grauert.Hyper.Exchange
