module

public import Oka.HyperChangedPage

/-! On any further base, all second-page terms remain finite locally free with the original fibre profile. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 81000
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

include u s o

theorem page_universal_free (p : ℤ) (q : ℕ) :
    FiniteLocallyFree (Y := D) (entry₂ a b K l p q) :=
  ((page_free u s l p q).pullback i).of_iso (pageChange u s o l p q)

theorem page_universal_rank (p : ℤ) (q : ℕ) (y : D) :
    fibreRank (entry₂ a b K l p q) y = profile f K.obj (k.base (i.base y)) (p+l) q :=
  (size_iso (Y := D) (present a b K l p q) y).trans (u.universal_rank s o (p+l) q y)

theorem page_zero_iff (p : ℤ) (q : ℕ) :
    IsZero (entry₂ a b K l p q) ↔
      ∀ y : D, (Row.fibre f K.obj q (k.base (i.base y))).ExactAt (p+l) :=
  (entry₂_zero a b K l p q).trans (u.exact_iff s o (p+l) q)
end Oka.Grauert.AnalyticSpace.Cohomology
