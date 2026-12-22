module

public import Oka.HyperLeray
public import Oka.HyperLast
public import Mathlib.Algebra.Homology.SpectralObject.FirstPage
public import Mathlib.CategoryTheory.Triangulated.TStructure.SpectralObject

/-! Apply a bounded-below derived functor to the canonical truncation tower, then use the cohomological spectral sequence starting at page two. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable (M : DerivedCategory.Plus C)

abbrev tower : Triangulated.SpectralObject (DerivedCategory.Plus C) EInt :=
  DerivedCategory.Plus.TStructure.t.spectralObject M

abbrev spectral : Abelian.SpectralObject D EInt :=
  ((tower M).mapTriangulatedFunctor F.rightDerivedFunctorPlus).mapHomologicalFunctor
    (DerivedCategory.Plus.homologyFunctor D 0)

abbrev sequence : E₂CohomologicalSpectralSequence D :=
  (spectral F M).E₂SpectralSequence

abbrev band {i j : EInt} (u : i ⟶ j) :=
  (tower M).ω₁.obj (mk₁ u)

def spectralIso {i j : EInt} (u : i ⟶ j) (n : ℤ) :
    ((spectral F M).H n).obj (mk₁ u) ≅ (derivedH F n).obj (band M u) :=
  Iso.refl _

abbrev sliceArrow (q : ℤ) : (q : EInt) ⟶ ((q+1 : ℤ) : EInt) :=
  homOfLE (by simp)

def pageTwoWindow (p q : ℤ) :
    ((sequence F M).page 2).X (p,q) ≅ (derivedH F (p+q)).obj (band M (sliceArrow q)) :=
  (spectral F M).spectralSequenceFirstPageXIso
    Abelian.SpectralObject.coreE₂Cohomological
    (p,q) _ _ rfl rfl (p+q) rfl ≪≫ spectralIso F M (sliceArrow q) _
end Oka.Grauert.Hyper
