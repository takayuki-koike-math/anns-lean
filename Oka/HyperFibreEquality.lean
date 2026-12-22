module

public import Oka.HyperEqualityCriterion
public import Oka.HyperFibreRange

/-! Equality of actual fibre dimensions with the profile tests the vanishing of the differentials, even if nonzero entries can be joined. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 164000
open AnalyticSpace BaseChange
attribute [local instance] Projection.pull_additive DerivedSections.additive Horseshoe.derived_additive
attribute [local instance] HasDerivedCategory.standard
open Row
variable {X Y : AnalyticSpace} {f : X ⟶ Y}
variable {K : CochainComplex.Plus (SheafOfModules.{0} X.R)} (l : ℤ) (y : Y)
open Hyper.Numeric Hyper.Pages
variable [K.obj.IsStrictlyGE l] (t : ProperTerms f K.obj)

include t

theorem fibre_size_iff (n : ℤ) :
    fibreSize f K y (n+l) = profileSum (profile f K.obj y) l n ↔
      ∀ q, StopsAt (fibreSequence f K l y) 2 (n-q) q := by
  rw [← profile_diagonal]
  exact size_eq_iff (𝟭 (ModuleCat.{0} ℂ)) (fibre_quadrant f K l y)
    (fibre_second_finite l y t) (fibreLimit f K l y n)

theorem fibre_degenerates_iff :
    Degenerates (fibreSequence f K l y) 2 ↔
      ∀ n, fibreSize f K y (n+l) = profileSum (profile f K.obj y) l n := by
  refine ⟨fun h n => (fibre_size_iff l y t n).mpr (fun _ => h _ _),fun h p q => ?_⟩
  simpa only [add_sub_cancel_right] using (fibre_size_iff l y t (p+q)).mp (h _) q

theorem fibre_degenerates_finite :
    Degenerates (fibreSequence f K l y) 2 ↔
      ∀ n, n+l ∈ profileDegrees (profile f K.obj y) →
        fibreSize f K y (n+l) = profileSum (profile f K.obj y) l n := by
  rw [fibre_degenerates_iff l y t]
  refine ⟨fun h n _ => h n,fun h n => ?_⟩
  by_cases v : n+l ∈ profileDegrees (profile f K.obj y)
  · exact h n v
  · exact fibre_sum l y t n (fun _ a => (v (visible_degree l a)).elim)
end Oka.Grauert.AnalyticSpace.Cohomology
