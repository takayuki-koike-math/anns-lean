module

public import Oka.HyperTermIndex

/-! The termwise spectral sequence before and after taking the homology of its initial page. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 133000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable (K : CochainComplex.Plus C) (l : ℤ)

abbrev spectral : Abelian.SpectralObject D EInt :=
  ((tower K).mapTriangulatedFunctor F.rightDerivedFunctorPlus).mapHomologicalFunctor
    (DerivedCategory.Plus.homologyFunctor D 0)

abbrev first : CohomologicalSpectralSequence D 1 :=
  (spectral F K).spectralSequence (core l)

def sequence : E₂CohomologicalSpectralSequence D where
  page r hr := (first F K l).page r
  iso r r' pq e hr := (first F K l).iso r r' pq e

def pageTwo (p q : ℤ) :
    ((first F K l).page 1).homology (p,q) ≅ ((sequence F K l).page 2).X (p,q) :=
  (first F K l).iso 1 2 (p,q)

def spectralIso {a b : EInt} (u : a ⟶ b) (n : ℤ) :
    ((spectral F K).H n).obj (mk₁ u) ≅ (derivedH F n).obj (piece K a b) :=
  Iso.refl _

def pageOneWindow (p q : ℤ) :
    ((first F K l).page 1).X (p,q) ≅
      (derivedH F (p+q+l)).obj (piece K ((-p-l : ℤ) : EInt) ((-p-l+1 : ℤ) : EInt)) :=
  (spectral F K).spectralSequenceFirstPageXIso (core l)
    (p,q) _ _ rfl rfl (p+q+l) rfl ≪≫ spectralIso F K (sliceArrow (-p-l)) _
end Oka.Grauert.Hyper.Terms
