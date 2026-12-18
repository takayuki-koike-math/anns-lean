module

public import Oka.HyperComplexNatural
public import Oka.HyperSingle

/-! The comparison with a resolution on the integer line is natural for all compatible maps of resolutions. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 150000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
open DerivedCategory
variable {I : InjectiveResolution X} {J : InjectiveResolution Y} {f : X ⟶ Y}
variable (u : I.Hom J f)

def resolutionMap : resolution I ⟶ resolution J :=
  ObjectProperty.homMk u.hom'

omit [HasDerivedCategory.{w} C] [EnoughInjectives C] in
def between (I : InjectiveResolution X) (J : InjectiveResolution Y) (f : X ⟶ Y) :
    I.Hom J f where
  hom := InjectiveResolution.desc f J I
  ι_f_zero_comp_hom_f_zero := by
    rw [InjectiveResolution.desc_commutes_zero,CochainComplex.single₀_map_f_zero]

omit [EnoughInjectives C] in
include u in
theorem resolution_natural :
    (Plus.singleFunctor C 0).map f ≫ (resolutionIso J).hom =
      (resolutionIso I).hom ≫ Plus.Q.map (resolutionMap u) := by
  apply Plus.ι.map_injective
  rw [Functor.map_comp,Functor.map_comp]
  simp only [resolutionIso,Functor.preimageIso,Functor.map_preimage]
  change (singleFunctor C 0).map f ≫
      ((singleFunctorIsoCompQ C 0).hom.app Y ≫ Q.map J.ι') =
    ((singleFunctorIsoCompQ C 0).hom.app X ≫ Q.map I.ι') ≫ Q.map u.hom'
  rw [assoc,← Q.map_comp,u.ι'_comp_hom',Q.map_comp,← assoc,← assoc]
  exact congrArg (fun v => v ≫ Q.map J.ι') ((singleFunctorIsoCompQ C 0).hom.naturality f)
end Oka.Grauert.Hyper
