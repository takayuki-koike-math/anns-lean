module

public import Oka.HyperChangedObject

/-! Base change, specialization and local freeness of the entire second page on an adapted base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 75000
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

include u s

theorem page_free (p : ℤ) (q : ℕ) :
    FiniteLocallyFree (Y := Z) (entry₂ j g K l p q) :=
  (u.free s (p+l) q).of_iso (present j g K l p q).symm

theorem page_rank (p : ℤ) (q : ℕ) (z : Z) :
    fibreRank (entry₂ j g K l p q) z = profile f K.obj (k.base z) (p+l) q :=
  (size_iso (Y := Z) (present j g K l p q) z).trans (u.rank s (p+l) q z)

include o

def pageChange (p : ℤ) (q : ℕ) :
    (pull i).obj (entry₂ j g K l p q) ≅ entry₂ a b K l p q :=
  (pull i).mapIso (present j g K l p q) ≪≫ u.homologyIso s o (p+l) q ≪≫
    (present a b K l p q).symm

end Oka.Grauert.AnalyticSpace.Cohomology
