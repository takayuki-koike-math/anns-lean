module

public import Oka.HyperChangedFibre
public import Oka.HyperClassicalSequence

/-! The actual hypercohomology of an ordinary fibre restriction is the abutment of a row spectral sequence. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 103000
open AnalyticSpace BaseChange
attribute [local instance] Projection.pull_additive DerivedSections.additive Horseshoe.derived_additive
attribute [local instance] HasDerivedCategory.standard
open Row
variable {X Y : AnalyticSpace} (f : X ⟶ Y)
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (l : ℤ) (y : Y)

abbrev fibreComplex : CochainComplex.Plus (SheafOfModules.{0} (fibreSpace f y).R) :=
  changed (pullback.fst f (pointIn y)) K

abbrev fibreSequence : E₂CohomologicalSpectralSequence (ModuleCat.{0} ℂ) :=
  analyticSequence (fibreComplex f K y) l

abbrev fibreGroup (n : ℤ) : ModuleCat.{0} ℂ := analyticGroup (fibreComplex f K y) n

def fibreLimit [K.obj.IsStrictlyGE l] (n : ℤ) :
    Convergence (fibreSequence f K l y) 0 n (fibreGroup f K y (n+l)) :=
  let _ := changed_ge (pullback.fst f (pointIn y)) K l
  analyticLimit (fibreComplex f K y) l n

theorem fibre_quadrant [K.obj.IsStrictlyGE l] (p q : ℤ) (e : p < 0 ∨ q < 0) :
    IsZero (((fibreSequence f K l y).page 2).X (p,q)) :=
  let _ := changed_ge (pullback.fst f (pointIn y)) K l
  analytic_quadrant (fibreComplex f K y) l p q e

def fibreRowIso (q : ℕ) :
    sectionRow (fibreComplex f K y) q ≅ Row.fibre f K.obj q y :=
  Iso.refl _

def toFibreEntry {ι : Type} {c : ComplexShape ι}
    {J : HomologicalComplex (SheafOfModules.{0} X.R) c}
    {q : ℕ} {A : HomologicalComplex (ModuleCat.{0} ℂ) c}
    (v : A ≅ Row.fibre f J q y) (r : ι) : A.homology r ≅ fibreEntry f J q y r :=
  HomologicalComplex.homologyMapIso v r

def fibreSecond (p : ℤ) (q : ℕ) :
    ((fibreSequence f K l y).page 2).X (p,q) ≅ fibreEntry f K.obj q y (p+l) :=
  analyticSecond (fibreComplex f K y) l p q ≪≫
    toFibreEntry f y (fibreRowIso f K y q) (p+l)
end Oka.Grauert.AnalyticSpace.Cohomology
