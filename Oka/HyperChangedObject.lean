module

public import Oka.HyperChangedSequence

/-! A fixed second-page object and its concrete presentation. Keep the page opaque during bundle calculations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 88000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
variable (j : W ⟶ X) (g : W ⟶ Z) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
variable (l : ℤ)

def entry₂ (p : ℤ) (q : ℕ) : SheafOfModules.{0} Z.R :=
  ((afterChange j g K l).page 2).X (p,q)

def present (p : ℤ) (q : ℕ) :
    entry₂ j g K l p q ≅ (Row.direct j g K.obj q).homology (p+l) :=
  afterSecond j g K l p q

theorem entry₂_zero (p : ℤ) (q : ℕ) :
    IsZero (entry₂ j g K l p q) ↔ (Row.direct j g K.obj q).ExactAt (p+l) :=
  (present j g K l p q).isZero_iff.trans
    (HomologicalComplex.exactAt_iff_isZero_homology ..).symm
end Oka.Grauert.AnalyticSpace.Cohomology
