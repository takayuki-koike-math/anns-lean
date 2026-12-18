module

public import Oka.HyperPlacedExact
public import Oka.HyperFocalUnit
public import Oka.HyperShift

/-! The actual cohomology functors on complexes placed in degree zero, and comparison isomorphisms in all nonnegative degrees. -/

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
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
open DerivedCategory

def placeIso (X : C) (i : ℤ) :
    Plus.Q.obj ((place C i).obj X) ≅ (Plus.singleFunctor C i).obj X :=
  Plus.ι.preimageIso ((singleFunctorIsoCompQ C i).symm.app X)

omit [EnoughInjectives C] in
@[reassoc]
theorem placeIso_natural (f : X ⟶ Y) (i : ℤ) :
    Plus.Q.map ((place C i).map f) ≫ (placeIso Y i).hom =
      (placeIso X i).hom ≫ (Plus.singleFunctor C i).map f := by
  apply Plus.ι.map_injective
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
  unfold placeIso
  simp only [CategoryTheory.Functor.preimageIso,CategoryTheory.Functor.map_preimage]
  exact (singleFunctorIsoCompQ C i).inv.naturality f

abbrev onPlaced (n : ℤ) := place C 0 ⋙ Plus.Q ⋙ derivedH F n

def onPlacedIso (X : C) (q : ℕ) :
    (onPlaced F q).obj X ≅ (F.rightDerived q).obj X :=
  (derivedH F q).mapIso (placeIso X 0) ≪≫ singleIso F X q

variable [PreservesFiniteLimits F]

theorem edge_place (X : C) : IsIso ((edge F 0).app (Plus.Q.obj ((place C 0).obj X))) := by
  have := edge_single F X
  exact IsIso.of_isIso_fac_right (edge_natural F 0 (placeIso X 0).hom).symm
end Oka.Grauert.Hyper.Exchange
