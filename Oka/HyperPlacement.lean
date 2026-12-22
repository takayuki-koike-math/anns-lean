module

public import Oka.HyperFocalComplex

/-! A single term in the category of bounded below cochain complexes and its evaluation isomorphism. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
open HomologicalComplex
variable {X Y : C} (i : ℤ)

def place (C : Type u) [Category.{v} C] [Abelian C] (i : ℤ) : C ⥤ CochainComplex.Plus C :=
  (CochainComplex.plus C).lift (single C (.up ℤ) i) (fun _ => ⟨i,inferInstance⟩)

instance : (place C i).PreservesZeroMorphisms where
  map_zero X Y := by
    apply ObjectProperty.hom_ext
    exact (single C (.up ℤ) i).map_zero X Y

def placed (X : C) : ((place C i).obj X).obj.X i ≅ X :=
  singleObjXSelf (.up ℤ) i X

theorem isolated_place (X : C) : Isolated (((place C i).obj X).obj.sc i) :=
  ⟨rfl,rfl⟩

theorem place_off (X : C) (j : ℤ) (h : j ≠ i) :
    IsZero (((place C i).obj X).obj.X j) :=
  isZero_single_obj_X (.up ℤ) i X j h

theorem place_f (f : X ⟶ Y) :
    ((place C i).map f).hom.f i = (placed i X).hom ≫ f ≫ (placed i Y).inv :=
  single_map_f_self (.up ℤ) i f

@[reassoc]
theorem placed_natural (f : X ⟶ Y) :
    ((place C i).map f).hom.f i ≫ (placed i Y).hom = (placed i X).hom ≫ f := by
  rw [place_f,assoc,assoc,Iso.inv_hom_id,comp_id]

theorem place_ext {K : CochainComplex.Plus C} {u v : (place C i).obj X ⟶ K}
    (e : u.hom.f i = v.hom.f i) : u = v :=
  ObjectProperty.hom_ext _ (from_single_hom_ext e)
end Oka.Grauert.Hyper.Exchange
