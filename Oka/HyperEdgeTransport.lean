module

public import Oka.HyperModelEdge

/-! Transport of the shifted naturality square along arbitrary maps of both endpoints. -/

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
variable {U A B V : Plus C} {r : ℤ} (n m : ℤ) (e : r+n=m)

abbrev derivedLink (f : A ⟶ B⟦r⟧) (n m : ℤ) (e : r+n=m) :
    (derivedH F n).obj A ⟶ (derivedH F m).obj B :=
  link (ShiftedHom.map f F.rightDerivedFunctorPlus) n m e

omit [PreservesFiniteLimits F] in
@[reassoc]
theorem derivedLink_pre (g : U ⟶ A) (f : A ⟶ B⟦r⟧) :
    derivedLink F (g ≫ f) n m e = (derivedH F n).map g ≫ derivedLink F f n m e := by
  unfold derivedLink ShiftedHom.map
  rw [CategoryTheory.Functor.map_comp,assoc,link_pre]
  rfl

omit [PreservesFiniteLimits F] in
@[reassoc]
theorem derivedLink_post (f : A ⟶ B⟦r⟧) (g : B ⟶ V) :
    derivedLink F (f ≫ g⟦r⟧') n m e = derivedLink F f n m e ≫ (derivedH F m).map g := by
  unfold derivedLink ShiftedHom.map
  rw [CategoryTheory.Functor.map_comp,assoc,
    CategoryTheory.Functor.commShiftIso_hom_naturality,← assoc,link_post]
  rfl

def Respects (f : A ⟶ B⟦r⟧) (n m : ℤ) (e : r+n=m) : Prop :=
  derivedLink F f n m e ≫ (edge F m).app B =
    (edge F n).app A ≫ F.map (link f n m e)

variable {F n m e} {f : A ⟶ B⟦r⟧}

theorem Respects.pre (h : Respects F f n m e) (g : U ⟶ A) : Respects F (g ≫ f) n m e := by
  unfold Respects at *
  rw [derivedLink_pre_assoc,h,edge_natural_assoc,link_pre,F.map_comp]

theorem Respects.post (h : Respects F f n m e) (g : B ⟶ V) : Respects F (f ≫ g⟦r⟧') n m e := by
  unfold Respects at *
  rw [derivedLink_post,assoc,edge_natural,← assoc,h,assoc,link_post,F.map_comp]
end Oka.Grauert.Hyper.Exchange
