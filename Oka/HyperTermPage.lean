module

public import Oka.HyperTermSequence
public import Oka.HyperIntervalSingle

/-! The term spectral sequence starts with the classical right derived functors of each term. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 152000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable (K : CochainComplex.Plus C) (l : ℤ)

open DerivedCategory

def pieceSingle {a b : EInt} {i : ℤ} (h : singletonBand a b i) :
    piece K a b ≅ (Plus.singleFunctor C i).obj (K.obj.X i) :=
  Plus.ι.preimageIso
    (Q.mapIso (oneIso K.obj h) ≪≫ (singleFunctorIsoCompQ C i).symm.app (K.obj.X i))

def pageOneSingle (p q : ℤ) :
    ((first F K l).page 1).X (p,q) ≅
      (derivedH F (p+q+l)).obj ((Plus.singleFunctor C (p+l)).obj (K.obj.X (p+l))) :=
  pageOneWindow F K l p q ≪≫
    (derivedH F (p+q+l)).mapIso (pieceSingle K (one_band p l))

def pageOne (p : ℤ) (q : ℕ) :
    ((first F K l).page 1).X (p,q) ≅
      (F.rightDerived q).obj (K.obj.X (p+l)) :=
  pageOneSingle F K l p q ≪≫ singleAt F _ (p+l) _ q (by omega)
end Oka.Grauert.Hyper.Terms
