module

public import Oka.HyperResolutionNatural
public import Oka.HyperExtendNatural

/-! Naturality of the comparison from derived cohomology of a single object to the homology of any resolution. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 164000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
open DerivedCategory
variable {I : InjectiveResolution X} {J : InjectiveResolution Y} {f : X ⟶ Y}
variable (u : I.Hom J f)

def fromResolution (I : InjectiveResolution X) (n : ℤ) :
    (derivedH F n).obj ((Plus.singleFunctor C 0).obj X) ≅
      ((F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex).homology n :=
  compute F _ (resolution I) (fun t => inferInstanceAs (Injective (I.cochainComplex.X t)))
    (resolutionIso I) n

include u in
theorem fromResolution_natural (n : ℤ) :
    (derivedH F n).map ((Plus.singleFunctor C 0).map f) ≫ (fromResolution F J n).hom =
      (fromResolution F I n).hom ≫ homologyMap ((F.mapHomologicalComplex (.up ℤ)).map u.hom') n := by
  have h (t : ℤ) : Injective ((resolution I).obj.X t) :=
    inferInstanceAs (Injective (I.cochainComplex.X t))
  have k (t : ℤ) : Injective ((resolution J).obj.X t) :=
    inferInstanceAs (Injective (J.cochainComplex.X t))
  change (derivedH F n).map _ ≫
    ((derivedH F n).map (resolutionIso J).hom ≫ (complexIso F (resolution J) k n).hom) =
      ((derivedH F n).map (resolutionIso I).hom ≫ (complexIso F (resolution I) h n).hom) ≫ _
  rw [← assoc,← Functor.map_comp,resolution_natural u,Functor.map_comp,assoc,assoc,
    complexIso_natural F (resolutionMap u) h k n]
  rfl

def fromPositive (I : InjectiveResolution X) (q : ℕ) :
    (derivedH F q).obj ((Plus.singleFunctor C 0).obj X) ≅
      ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).homology q :=
  fromResolution F I q ≪≫ homologyExtendIso F I.cocomplex q

include u in
theorem fromPositive_natural (q : ℕ) :
    (derivedH F q).map ((Plus.singleFunctor C 0).map f) ≫ (fromPositive F J q).hom =
      (fromPositive F I q).hom ≫ homologyMap ((F.mapHomologicalComplex (.up ℕ)).map u.hom) q := by
  change _ ≫ ((fromResolution F J q).hom ≫ (homologyExtendIso F J.cocomplex q).hom) =
    ((fromResolution F I q).hom ≫ (homologyExtendIso F I.cocomplex q).hom) ≫ _
  erw [← assoc,fromResolution_natural F u,assoc (fromResolution F I q).hom,
    assoc (fromResolution F I q).hom,homology_extension_map F u.hom q]
  rfl
end Oka.Grauert.Hyper
