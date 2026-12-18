module

public import Oka.HyperFibreSurvivor
public import Oka.HyperChangedSurvivor

/-! Over an adapted connected piece, the universal bundle has the rank of the original fibre hypercohomology on each isolated diagonal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 122000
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

include u s

omit [K.obj.IsStrictlyGE l] in
theorem same_profile (y : D) :
    profile f K.obj (k.base (i.base y)) = profile f K.obj (k.base z) :=
  u.profile_constant s (i.base y) z

omit [K.obj.IsStrictlyGE l] in
include d in
theorem isolated_over (y : D) :
    IsolatedAt (visible (profile f K.obj (k.base (i.base y))) l) n := by
  rw [same_profile (i := i) u s z y]
  exact d

include d

theorem fibre_size_constant (w : Z) :
    fibreSize f K (k.base w) (n+l) = profileSum (profile f K.obj (k.base z)) l n := by
  rw [← u.profile_constant s w z]
  apply fibre_sum l _ u.terms
  rw [u.profile_constant s w z]
  exact d

theorem push_fibre_rank (w : Z) :
    fibreRank (pushGroup j g K (n+l)) w = fibreSize f K (k.base w) (n+l) :=
  (push_rank u s l z n d w).trans (fibre_size_constant u s l z n d w).symm

include o in
theorem universal_fibre_rank (y : D) :
    fibreRank (pushGroup a b K (n+l)) y = fibreSize f K (k.base (i.base y)) (n+l) :=
  (push_universal_rank u s o l z n d y).trans (fibre_size_constant u s l z n d (i.base y)).symm

variable (q : ℕ) (r : SingleAt (visible (profile f K.obj (k.base z)) l) n q)

def singleFibreIso (y : D) :
    (residueFunctor y).obj (pushGroup a b K (n+l)) ≅
      fibreGroup f K (k.base (i.base y)) (n+l) :=
  pushSpecialize u s o l z n d q r y ≪≫
    (singleFibreEntry l _ u.terms n (isolated_over (i := i) u s l z n d y) q
      (by rw [same_profile (i := i) u s z y]; exact r)).symm
end Oka.Grauert.AnalyticSpace.Cohomology
