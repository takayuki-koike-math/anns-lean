module

public import Oka.HyperFibreTerms

/-! Hypercohomology of the actual total complex on an analytic fibre, and its Euler characteristic in terms of the family. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Double
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 161000
open Row
attribute [local instance] Projection.pull_additive
variable {X Y : AnalyticSpace} {f : X ⟶ Y}
variable {A : HomologicalComplex₂ (SheafOfModules.{0} X.R) (.up ℤ) (.up ℤ)}
attribute [local instance] HasDerivedCategory.standard
variable (t : ProperFamily f A.X) (y : Y)

abbrev fibreDerived :=
  totalObject (onFibre f A y) (fibre_finite y t).choose_spec

abbrev totalGroup (n : ℤ) := Hyper.group (fibreDerived t y) (fibreSpace f y).scalars n

def totalChi : ℤ := eulerChar (fibreDerived t y) (fibreSpace f y).scalars

theorem total_finiteness :
    (∀ n, FiniteDimensional ℂ ↥(totalGroup t y n)) ∧
      {n : ℤ | ¬ Subsingleton ↥(totalGroup t y n)}.Finite :=
  Hyper.total_finite (IsComplexSpace.of_space _) (onFibre f A y)
    (fibre_finite y t).choose_spec (fibre_terms y t)

theorem totalChi_terms :
    totalChi t y =
      weightSum sign (fun i => weightSum sign (fun j =>
        chi (fibreSpace f y) (restriction f ((A.X i).X j) y))) := by
  simp only [chi_eq]
  exact Hyper.total_characteristic (IsComplexSpace.of_space _) (onFibre f A y)
    (fibre_finite y t).choose_spec (fibre_terms y t)
end Oka.Grauert.AnalyticSpace.Cohomology.Double
