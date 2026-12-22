module

public import Oka.HyperFibreSpecialization
public import Oka.HyperPushChoice

/-! Identification of fibre hypercohomology after an arbitrary pullback, functorial in cochain maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 90000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
open Hyper.Exchange Tensor ComplexStalk StalkModule Hyper.Terms DerivedCategory
attribute [local instance] StalkModule.structureAt
variable (f : X ⟶ Y)
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
variable {f K}
variable (t : ProperTerms f K.obj)
open scoped Topology
open RelativeFlatness
variable {y : Y}
variable {d : T ⟶ W} {z : Z}
attribute [local instance] DerivedSections.additive
open CategoryTheory.Category
variable (s : IsPullback j g f k) (z : Z)

include s in
theorem fibre_square :
    IsPullback (pullback.fst g (pointIn z) ≫ j) (pullback.snd g (pointIn z)) f
      (pointIn (X := Y) (k.base z)) := by
  rw [← show pointIn z ≫ k = pointIn (X := Y) (k.base z) from point_unique _]
  exact (FibreProduct.canonical g (pointIn z)).paste_horiz s

def fibrePushIso (f : X ⟶ Y) (y : Y) (n : ℤ) :
    fibreFunctor f y n ≅ pushFunctor (pullback.fst f (pointIn y))
      (pullback.snd f (pointIn y)) n ⋙ vectorStalk star :=
  Functor.isoWhiskerLeft _ (pointPush (pullback.snd f (pointIn y)) n)

section
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
variable {F G H : A ⥤ B} {P Q : A ⥤ C} {k : A}

def InvertibleAt (k : A) (e : F ⟶ G) : Prop := IsIso (e.app k)

theorem InvertibleAt.iso (k : A) (e : F ≅ G) : InvertibleAt k e.hom :=
  inferInstanceAs (IsIso (e.hom.app k))

theorem InvertibleAt.comp {e : F ⟶ G} {h : G ⟶ H} (a : InvertibleAt k e)
    (b : InvertibleAt k h) : InvertibleAt k (e ≫ h) := by
  unfold InvertibleAt at *
  rw [NatTrans.comp_app]
  infer_instance

theorem InvertibleAt.after {e : F ⟶ G} (a : InvertibleAt k e)
    (L : B ⥤ C) : InvertibleAt k (Functor.whiskerRight e L) := by
  unfold InvertibleAt at *
  rw [Functor.whiskerRight_app]
  infer_instance

theorem InvertibleAt.app {e : F ⟶ G} (a : InvertibleAt k e) : IsIso (e.app k) := a
end

def toIterated (n : ℤ) :
    fibreFunctor f (k.base z) n ⟶
      (pull j).mapCochainComplexPlus ⋙ fibreFunctor g z n :=
  (fibrePushIso f (k.base z) n).hom ≫
    Functor.whiskerRight
      (pushReselect (FibreProduct.canonical f (pointIn (X := Y) (k.base z))) (fibre_square s z) n)
        (vectorStalk star) ≫
    Functor.whiskerRight (pushPastingIso j (pullback.fst g (pointIn z))
      (pullback.snd g (pointIn z)) n).hom (vectorStalk star) ≫
    Functor.whiskerLeft _ (fibrePushIso g z n).inv

theorem iterated_at (p : ∀ r, ProperSupport f.base (K.obj.X r))
    (l : ∀ r, Coherent X.R (K.obj.X r)) (n : ℤ) :
    InvertibleAt K (toIterated s z n) := by
  have h : InvertibleAt K (pushReselect
      (FibreProduct.canonical f (pointIn (X := Y) (k.base z))) (fibre_square s z) n) :=
    reselect_iso _ _ p l n
  exact (InvertibleAt.iso K (fibrePushIso f (k.base z) n)).comp
    ((h.after (vectorStalk star)).comp
      (((InvertibleAt.iso K (pushPastingIso j (pullback.fst g (pointIn z))
        (pullback.snd g (pointIn z)) n)).after (vectorStalk star)).comp
          (InvertibleAt.iso K (Functor.isoWhiskerLeft (pull j).mapCochainComplexPlus
            (fibrePushIso g z n).symm))))

theorem iterated_iso (p : ∀ r, ProperSupport f.base (K.obj.X r))
    (l : ∀ r, Coherent X.R (K.obj.X r)) (n : ℤ) :
    IsIso ((toIterated s z n).app K) :=
  (iterated_at s z p l n).app
end Oka.Grauert.AnalyticSpace.Cohomology
