module

public import Oka.HyperPlacedDerived

/-! Canonical degree zero isomorphism for a left exact functor, defined using the derived unit. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C] [PreservesFiniteLimits F]
open DerivedCategory

def placeZero (X : C) : F.obj X ≅ (onPlaced F 0).obj X :=
  let _ := termUnit_iso F (isolated_place 0 X) (edge_place F X)
  F.mapIso (placed 0 X).symm ≪≫ asIso (termUnit F (isolated_place 0 X))

theorem placeZero_hom (X : C) :
    (placeZero F X).hom = F.map (placed 0 X).inv ≫ termUnit F (isolated_place 0 X) := rfl

@[reassoc]
theorem placeZero_natural (f : X ⟶ Y) :
    F.map f ≫ (placeZero F Y).hom = (placeZero F X).hom ≫ (onPlaced F 0).map f := by
  have a : (placed 0 X).inv ≫ ((place C 0).map f).hom.f 0 = f ≫ (placed 0 Y).inv := by
    rw [place_f,Iso.inv_hom_id_assoc]
  erw [placeZero_hom,placeZero_hom,assoc (F.map (placed 0 X).inv),
    ← termUnit_natural F (isolated_place 0 X) (isolated_place 0 Y) ((place C 0).map f),
    ← F.map_comp_assoc,← a,F.map_comp_assoc]

def placeZeroIso : F ≅ onPlaced F 0 :=
  NatIso.ofComponents (placeZero F) (fun f => placeZero_natural F f)
end Oka.Grauert.Hyper.Exchange
