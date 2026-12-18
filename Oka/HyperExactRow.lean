module

public import Oka.HyperExactSpectral
public import Oka.HyperTermSecond
public import Oka.HyperTermRange

/-! Postcomposition with an exact functor retains the row formula and strong convergence. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 147000
universe v u v' u' w w' v'' u''
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable (K : CochainComplex.Plus C) (l : ℤ)
variable {B : Type u''} [Category.{v''} B] [Abelian B]
variable (G : D ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
variable {L : C ⥤ B} [L.PreservesZeroMorphisms]
attribute [local instance] Horseshoe.derived_additive

abbrev postSequence : E₂CohomologicalSpectralSequence B :=
  mappedPages G (sequence F K l)

def postLimit [K.obj.IsStrictlyGE l] (n : ℤ) :
    Convergence (postSequence F K l G) 0 n
      (G.obj ((derivedH F (n+l)).obj (DerivedCategory.Plus.Q.obj K))) :=
  Convergence.mapExact G (convergence F K l n)

def postRow (q : ℕ) (e : F.rightDerived q ⋙ G ≅ L) :
    (G.mapHomologicalComplex (.up ℤ)).obj (row F K q) ≅ applied K L :=
  Hom.isoOfComponents (fun i => e.app (K.obj.X i))
    (fun i j _ => (e.hom.naturality (K.obj.d i j)).symm)

def postSecond (p : ℤ) (q : ℕ) (e : F.rightDerived q ⋙ G ≅ L) :
    ((postSequence F K l G).page 2).X (p,q) ≅ (applied K L).homology (p+l) :=
  G.mapIso (rowHomology F K l p q) ≪≫
    (((row F K q).sc (p+l)).mapHomologyIso G).symm ≪≫
    homologyMapIso (postRow F K G q e) (p+l)

theorem post_quadrant [K.obj.IsStrictlyGE l] (p q : ℤ) (h : p < 0 ∨ q < 0) :
    IsZero (((postSequence F K l G).page 2).X (p,q)) :=
  G.map_isZero (quadrant F K l p q 2 (by decide) h)
end Oka.Grauert.Hyper.Terms
