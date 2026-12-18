module

public import Oka.HyperFibreMorse
public import Oka.HyperPageIsolate

/-! An isolated diagonal gives equality with the profile and an explicit isomorphism in the one-entry case. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 108000
open AnalyticSpace BaseChange
attribute [local instance] Projection.pull_additive DerivedSections.additive Horseshoe.derived_additive
attribute [local instance] HasDerivedCategory.standard
open Row
variable {X Y : AnalyticSpace} {f : X ⟶ Y}
variable {K : CochainComplex.Plus (SheafOfModules.{0} X.R)} (l : ℤ) (y : Y)
open Hyper.Numeric Hyper.Pages
variable [K.obj.IsStrictlyGE l] (t : ProperTerms f K.obj)
variable (n : ℤ) (d : IsolatedAt (visible (profile f K.obj y) l) n)

def fibreGrade (q : ℤ) :
    ((fibreSequence f K l y).page 2).X (n-q,q) ≅ (fibreLimit f K l y n).gr q :=
  graded q (fibreLimit f K l y n) le_rfl ((fibre_confined l y t).stops d q)

def singleFibreEntry (q : ℕ) (r : SingleAt (visible (profile f K.obj y) l) n q) :
    fibreGroup f K y (n+l) ≅ fibreEntry f K.obj q y (n-q+l) :=
  survivor (fibreLimit f K l y n) (fibre_confined l y t) q d r ≪≫
    fibreSecond f K l y (n-q) q

include t

theorem fibre_vanish (h : ∀ q, ¬ visible (profile f K.obj y) l (n-q) q) :
    IsZero (fibreGroup f K y (n+l)) :=
  confined_zero (fibreLimit f K l y n) (fibre_confined l y t) h

include d

theorem fibre_sum :
    fibreSize f K y (n+l) = profileSum (profile f K.obj y) l n := by
  rw [← profile_diagonal]
  refine (total_size (𝟭 (ModuleCat.{0} ℂ)) (fibreLimit f K l y n)
    (fibre_second_finite l y t)).trans ?_
  exact Finset.sum_congr rfl fun q _ => size_iso _ (fibreGrade l y t n d q).symm

theorem fibre_no_loss : fibreLoss l y f K (n-1) = 0 ∧ fibreLoss l y f K n = 0 :=
  (fibre_attains l y t n).mp (fibre_sum l y t n d)
end Oka.Grauert.AnalyticSpace.Cohomology
