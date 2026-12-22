module

public import Oka.HyperChangedDiagonal
public import Oka.HyperChangedFibre

/-! Base change on the graded objects and a comparison isomorphism on a diagonal with at most one possible survivor. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 129000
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
variable (q : ℕ) (r : SingleAt (visible (profile f K.obj (k.base z)) l) n q)

def gradeEntry : entry₂ j g K l (n-q) q ≅ (afterLimit j g K l n).gr q :=
  (after_profile u s l z).gradedIso (afterLimit j g K l n) d q

def universalGradeEntry : entry₂ a b K l (n-q) q ≅ (afterLimit a b K l n).gr q :=
  (after_universal u s o l z).gradedIso (afterLimit a b K l n) d q

def gradeChange : (pull i).obj ((afterLimit j g K l n).gr q) ≅
    (afterLimit a b K l n).gr q :=
  (pull i).mapIso (gradeEntry u s l z n d q).symm ≪≫ pageChange u s o l (n-q) q ≪≫
    universalGradeEntry u s o l z n d q

def pushEntry : pushGroup j g K (n+l) ≅ entry₂ j g K l (n-q) q :=
  (after_profile u s l z).oneIso (afterLimit j g K l n) d q r

def universalPushEntry : pushGroup a b K (n+l) ≅ entry₂ a b K l (n-q) q :=
  (after_universal u s o l z).oneIso (afterLimit a b K l n) d q r

def pushChange : (pull i).obj (pushGroup j g K (n+l)) ≅ pushGroup a b K (n+l) :=
  (pull i).mapIso (pushEntry u s l z n d q r) ≪≫ pageChange u s o l (n-q) q ≪≫
    (universalPushEntry u s o l z n d q r).symm

def pushSpecialize (y : D) :
    (residueFunctor y).obj (pushGroup a b K (n+l)) ≅
      fibreEntry f K.obj q (k.base (i.base y)) (n-q+l) :=
  residueLift y (universalPushEntry u s o l z n d q r)
    (pageSpecialize u s o l (n-q) q y)
end Oka.Grauert.AnalyticSpace.Cohomology
