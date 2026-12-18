module

public import Oka.HyperFibreTotal

/-! The threefold weighted sum is the Euler characteristic of the fibre total complex. Consequences include stratification and flat local constancy. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Double
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 157000
open Row
attribute [local instance] Projection.pull_additive
variable {X Y : AnalyticSpace} {f : X ⟶ Y}
variable {A : HomologicalComplex₂ (SheafOfModules.{0} X.R) (.up ℤ) (.up ℤ)}
attribute [local instance] HasDerivedCategory.standard
variable (t : ProperFamily f A.X) (y : Y)

theorem totalChi_eq : totalChi t = characteristic f A sign sign := by
  funext w
  rw [totalChi_terms,independent t int_up int_up]
  rfl

theorem total_euler_formula :
    weightSum sign (fun n => (Module.finrank ℂ ↥(totalGroup t y n) : ℤ)) =
      total sign sign (sizes f A y) :=
  congrFun (totalChi_eq t) y

theorem totalChi_stratified : Constructible.Stratified Y (totalChi t) := by
  rw [totalChi_eq]
  exact characteristic_stratified t _ _

theorem totalChi_flat (fl : ∀ p r x, RegularSequence.FlatOver f.lift ((A.X p).X r) X.scalars x) :
    IsLocallyConstant (totalChi t) := by
  rw [totalChi_eq]
  exact flat_euler t int_up int_up fl

theorem totalChi_connected [PreconnectedSpace Y] (fl : ∀ p r x, RegularSequence.FlatOver f.lift ((A.X p).X r) X.scalars x) (z : Y) :
    totalChi t y = totalChi t z :=
  (totalChi_flat t fl).apply_eq_of_preconnectedSpace y z
end Oka.Grauert.AnalyticSpace.Cohomology.Double
