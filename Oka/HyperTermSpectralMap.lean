module

public import Oka.HyperTermSingleMap

/-! A functorial connecting map between the derived images of two consecutive terms. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 165000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable {K L : CochainComplex.Plus C} (u : K ⟶ L)
variable {a b c : EInt} {i j : ℤ}

def spectralMap : spectral F K ⟶ spectral F L :=
  (Triangulated.SpectralObject.mapHomologicalFunctorFunctor
    (DerivedCategory.Plus.homologyFunctor D 0) EInt).map
      ((F.rightDerivedFunctorPlus.mapTriangulatedSpectralObject EInt).map (towerMap u))

abbrev slot (i n : ℤ) : C ⥤ D :=
  DerivedCategory.Plus.singleFunctor C i ⋙ derivedH F n

def readout (K : CochainComplex.Plus C) (v : a ≤ b) (h : singletonBand a b i) (n : ℤ) :
    ((spectral F K).H n).obj (mk₁ (homOfLE v)) ≅ (slot F i n).obj (K.obj.X i) :=
  spectralIso F K (homOfLE v) n ≪≫ (derivedH F n).mapIso (pieceSingle K h)

@[reassoc]
theorem readout_natural (v : a ≤ b) (h : singletonBand a b i) (n : ℤ) :
    ((spectralMap F u).hom n).app (mk₁ (homOfLE v)) ≫ (readout F L v h n).hom =
      (readout F K v h n).hom ≫ (slot F i n).map (u.hom.f i) := by
  change (derivedH F n).map (induced u a b) ≫
      (𝟙 _ ≫ (derivedH F n).map (pieceSingle L h).hom) =
    (𝟙 _ ≫ (derivedH F n).map (pieceSingle K h).hom) ≫
      (derivedH F n).map ((DerivedCategory.Plus.singleFunctor C i).map (u.hom.f i))
  rw [id_comp,id_comp,← Functor.map_comp,← Functor.map_comp,induced_piece]
end Oka.Grauert.Hyper.Terms
