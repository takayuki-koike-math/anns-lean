module

public import Oka.HyperChangedUniversal
public import Oka.HyperProfileLimit
public import Oka.CohomologyRowExact

/-! A single point on a connected adapted base computes the numerical profile for all further changes of base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 119000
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
variable [PreconnectedSpace Z] (z : Z)

omit [PreconnectedSpace Z] in
theorem after_negative (j : W ⟶ X) (g : W ⟶ Z)
    (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (p q : ℤ) (h : q < 0) :
    IsZero (((afterChange j g K l).page 2).X (p,q)) :=
  Terms.vanishes (Transfer.direct g.lift.σ) (changed j K) l p q 2 (by decide) (.inl h)

include u s

theorem after_profile :
    PageProfile (Y := Z) (afterChange j g K l) l (profile f K.obj (k.base z)) where
  negative := after_negative l j g K
  free := page_free u s l
  rank p q w := (page_rank u s l p q w).trans
    (congrFun (congrFun (u.profile_constant s w z) (p+l)) q)

include o in
theorem after_universal :
    PageProfile (Y := D) (afterChange a b K l) l (profile f K.obj (k.base z)) where
  negative := after_negative l a b K
  free := page_universal_free u s o l
  rank p q y := (page_universal_rank u s o l p q y).trans
    (congrFun (congrFun (u.profile_constant s (i.base y) z) (p+l)) q)
end Oka.Grauert.AnalyticSpace.Cohomology
