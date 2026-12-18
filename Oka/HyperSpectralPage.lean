module

public import Oka.HyperSpectralObject

/-! The E₂ term is the corresponding ordinary right derived functor of a cohomology object. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 152000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable (M : DerivedCategory.Plus C)

def sliceIso (q : ℤ) :
    band M (sliceArrow q) ≅ (cut (cut M q).obj₁ (q-1)).obj₃ :=
  (DerivedCategory.Plus.TStructure.t.truncGTIsoTruncGE (q-1) q
    (by omega)).symm.app (cut M q).obj₁

def pieceIso (q : ℤ) :
    band M (sliceArrow q) ≅ (DerivedCategory.Plus.singleFunctor C q).obj (coh M q) :=
  let _ := cut_le M q
  sliceIso M q ≪≫ (last_layer (cut M q).obj₁ q).some ≪≫
    (DerivedCategory.Plus.singleFunctor C q).mapIso (leftIso M q q le_rfl)

def spectralTerm (p q : ℤ) :
    ((sequence F M).page 2).X (p,q) ≅
      (derivedH F (p+q)).obj ((DerivedCategory.Plus.singleFunctor C q).obj (coh M q)) :=
  pageTwoWindow F M p q ≪≫ (derivedH F (p+q)).mapIso (pieceIso M q)

def pageTwo (p : ℕ) (q : ℤ) :
    ((sequence F M).page 2).X (p,q) ≅ (F.rightDerived p).obj (coh M q) :=
  spectralTerm F M p q ≪≫ singleAt F (coh M q) q (p+q) p (by omega)

theorem negative_column (p q : ℤ) (e : p < 0) :
    IsZero (((sequence F M).page 2).X (p,q)) :=
  (below F ((DerivedCategory.Plus.singleFunctor C q).obj (coh M q)) q (p+q) (by omega)).of_iso (spectralTerm F M p q)
end Oka.Grauert.Hyper
