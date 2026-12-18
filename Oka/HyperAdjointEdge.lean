module

public import Oka.HyperEdgeBoundary

/-! Pass from a derived direct image on the target side of a comparison to the ordinary direct image of its cohomology. -/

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
variable (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C] [PreservesFiniteLimits F]
open DerivedCategory
variable {A B : Plus C} {U V : Plus D} {r : ℤ} (n m : ℤ) (e : r+n=m)

def over (u : U ⟶ F.rightDerivedFunctorPlus.obj A) (n : ℤ) :
    coh U n ⟶ F.obj (coh A n) :=
  (Plus.homologyFunctor D n).map u ≫ (edge F n).app A

variable {u : U ⟶ F.rightDerivedFunctorPlus.obj A} {v : V ⟶ F.rightDerivedFunctorPlus.obj B}

@[reassoc]
theorem over_natural (a : U ⟶ V) (b : A ⟶ B)
    (h : a ≫ v = u ≫ F.rightDerivedFunctorPlus.map b) :
    (Plus.homologyFunctor D n).map a ≫ over F v n =
      over F u n ≫ F.map ((Plus.homologyFunctor C n).map b) := by
  unfold over
  rw [← CategoryTheory.Functor.map_comp_assoc,h,CategoryTheory.Functor.map_comp,assoc,assoc]
  erw [edge_natural F n b]

@[reassoc]
theorem over_link (a : U ⟶ V⟦r⟧) (b : A ⟶ B⟦r⟧)
    (h : a ≫ v⟦r⟧' = u ≫ ShiftedHom.map b F.rightDerivedFunctorPlus) :
    link a n m e ≫ over F v m = over F u n ≫ F.map (link b n m e) := by
  unfold over
  rw [← assoc,← link_post,h,link_pre,assoc,assoc]
  exact congrArg (fun w => (Plus.homologyFunctor D n).map u ≫ w) (edge_link F n m e b)
end Oka.Grauert.Hyper.Exchange
