module

public import Oka.HyperChangedProfile

/-! Derived direct images and filtration pieces are bundles along diagonals isolated by the data of one original fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 125000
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
open Hyper.Pages
variable [K.obj.IsStrictlyGE l] (n : ℤ) (d : IsolatedAt (visible (profile f K.obj (k.base z)) l) n)

include u s d

theorem push_bundle : FiniteLocallyFree (Y := Z) (pushGroup j g K (n+l)) :=
  (after_profile u s l z).bundle (afterLimit j g K l n) d

theorem push_rank (w : Z) :
    fibreRank (pushGroup j g K (n+l)) w = profileSum (profile f K.obj (k.base z)) l n :=
  (after_profile u s l z).sum (afterLimit j g K l n) d w

theorem push_stage (q : ℤ) :
    FiniteLocallyFree (Y := Z) ((afterLimit j g K l n).obj q) :=
  (after_profile u s l z).stage (afterLimit j g K l n) d q

theorem push_exact (i : D ⟶ Z) (q : ℤ) :
    ((ShortComplex.mk _ _ ((afterLimit j g K l n).comp q)).map (pull i)).ShortExact :=
  (after_profile u s l z).pulled (afterLimit j g K l n) d i q

include o

theorem push_universal_bundle : FiniteLocallyFree (Y := D) (pushGroup a b K (n+l)) :=
  (after_universal u s o l z).bundle (afterLimit a b K l n) d

theorem push_universal_rank (y : D) :
    fibreRank (pushGroup a b K (n+l)) y = profileSum (profile f K.obj (k.base z)) l n :=
  (after_universal u s o l z).sum (afterLimit a b K l n) d y

theorem push_universal_stage (q : ℤ) :
    FiniteLocallyFree (Y := D) ((afterLimit a b K l n).obj q) :=
  (after_universal u s o l z).stage (afterLimit a b K l n) d q

omit d in
theorem push_vanish (h : ∀ r, ¬ visible (profile f K.obj (k.base z)) l (n-r) r) :
    IsZero (pushGroup a b K (n+l)) :=
  (after_universal u s o l z).zero (afterLimit a b K l n) h
end Oka.Grauert.AnalyticSpace.Cohomology
