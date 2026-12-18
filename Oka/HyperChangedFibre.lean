module

public import Oka.HyperChangedUniversal

/-! Pointwise fibre of a second-page vector bundle after arbitrary further analytic base change. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 50000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
variable (u : Row.Adapted f K.obj k) (s : IsPullback j g f k) (o : IsPullback a b f (i ≫ k))
variable (l : ℤ)

def residueLift {E G : SheafOfModules.{0} D.R} {U : ModuleCat.{0} ℂ} (y : D)
    (v : E ≅ G) (h : (residueFunctor y).obj G ≅ U) :
    (residueFunctor y).obj E ≅ U :=
  (residueFunctor y).mapIso v ≪≫ h

def fibreEntry {ι : Type} {c : ComplexShape ι} (f : X ⟶ Y)
    (K : HomologicalComplex (SheafOfModules.{0} X.R) c) (q : ℕ) (y : Y) (r : ι) :
    ModuleCat.{0} ℂ := (Row.fibre f K q y).homology r

def pointEntryIso {ι : Type} {c : ComplexShape ι}
    {M : HomologicalComplex (SheafOfModules.{0} X.R) c} (t : Row.Adapted f M k)
    (r : ι) (q : ℕ) (y : D) :
    (residueFunctor y).obj ((Row.direct a b M q).homology r) ≅
      fibreEntry f M q (k.base (i.base y)) r :=
  t.specializeIso s o r q y

def pageSpecialize (p : ℤ) (q : ℕ) (y : D) :
    (residueFunctor y).obj (entry₂ a b K l p q) ≅
      fibreEntry f K.obj q (k.base (i.base y)) (p+l) :=
  residueLift y (present a b K l p q) (pointEntryIso s o u (p+l) q y)
end Oka.Grauert.AnalyticSpace.Cohomology
