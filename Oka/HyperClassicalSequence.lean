module

public import Oka.HyperClassicalFunctor
public import Oka.HyperExactRow
public import Oka.HyperMiddleFinite

/-! The first hypercohomology spectral sequence as a spectral sequence of complex vector spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 134000
open AnalyticSpace BaseChange
attribute [local instance] Projection.pull_additive DerivedSections.additive Horseshoe.derived_additive
attribute [local instance] HasDerivedCategory.standard
variable {X : AnalyticSpace}
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (l : ℤ)

theorem restrict_limits {A B : Type} [Ring A] [Ring B] (d : B →+* A) :
    PreservesFiniteLimits (ModuleCat.restrictScalars.{0} d) :=
  let _ := Hyper.restrict_exact d
  Functor.preservesFiniteLimits_of_preservesHomology _

attribute [local instance] restrict_limits

instance classical_additive (X : AnalyticSpace) (q : ℕ) : (classical X q).Additive :=
  Functor.additive_of_iso (classicalIso X q)

abbrev analyticSequence : E₂CohomologicalSpectralSequence (ModuleCat.{0} ℂ) :=
  Terms.postSequence (ev X.R ⊤) K l (ModuleCat.restrictScalars X.scalars)

abbrev analyticGroup (n : ℤ) := Hyper.group (DerivedCategory.Plus.Q.obj K) X.scalars n

abbrev sectionRow (q : ℕ) := Terms.applied K (classical X q)

def analyticLimit [K.obj.IsStrictlyGE l] (n : ℤ) :
    Convergence (analyticSequence K l) 0 n (analyticGroup K (n+l)) :=
  Terms.postLimit (ev X.R ⊤) K l (ModuleCat.restrictScalars X.scalars) n

def analyticSecond (p : ℤ) (q : ℕ) :
    ((analyticSequence K l).page 2).X (p,q) ≅ (sectionRow K q).homology (p+l) :=
  Terms.postSecond (ev X.R ⊤) K l (ModuleCat.restrictScalars X.scalars)
    p q (classicalIso X q)

theorem analytic_quadrant [K.obj.IsStrictlyGE l] (p q : ℤ) (h : p < 0 ∨ q < 0) :
    IsZero (((analyticSequence K l).page 2).X (p,q)) :=
  Terms.post_quadrant (ev X.R ⊤) K l (ModuleCat.restrictScalars X.scalars) _ _ h
end Oka.Grauert.AnalyticSpace.Cohomology
