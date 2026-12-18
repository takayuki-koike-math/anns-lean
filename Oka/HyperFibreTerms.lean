module

public import Oka.HyperTotalEuler
public import Oka.HyperAnalyticEuler
public import Oka.CohomologyDoubleFlat

/-! Restriction to a single analytic fibre has coherent, compactly supported terms and finite bidegree support even for locally finite families. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Double
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 150000
open Row
attribute [local instance] Projection.pull_additive
variable {X Y : AnalyticSpace} (f : X ⟶ Y)
variable (A : HomologicalComplex₂ (SheafOfModules.{0} X.R) (.up ℤ) (.up ℤ)) (y : Y)

abbrev onFibre :=
  (((BaseChange.pull (pullback.fst f (pointIn y))).mapHomologicalComplex (.up ℤ)).mapHomologicalComplex
    (.up ℤ)).obj A

theorem onFibre_X (i j : ℤ) :
    ((onFibre f A y).X i).X j = restriction f ((A.X i).X j) y := rfl

variable {f A} (t : ProperFamily f A.X)

include t in
theorem fibre_family :
    ProperFamily (pullback.snd f (pointIn y)) (onFibre f A y).X :=
  t.pullback (FibreProduct.canonical f (pointIn y))

include t

theorem fibre_terms (i j : ℤ) :
    CompactCoherent (((onFibre f A y).X i).X j) := by
  have r := (fibre_family y t).term i
  refine ⟨r.coherent j,?_⟩
  simpa only [Set.preimage_univ,Set.inter_univ] using
    (r.proper j).compact (isCompact_univ (X := pt))

theorem fibre_finite :
    ∃ F : Finset (ℤ × ℤ), ∀ x ∉ F, IsZero (((onFibre f A y).X x.1).X x.2) := by
  have e := (fibre_family y t).flatten.finite_nonempty_inter_compact (isCompact_univ (X := pt))
  refine ⟨e.toFinset,fun x hx => Leray.zero_support.mpr ?_⟩
  apply Set.eq_empty_of_forall_notMem
  intro p h
  exact hx (e.mem_toFinset.mpr ⟨_,⟨p,h,rfl⟩,Set.mem_univ _⟩)
end Oka.Grauert.AnalyticSpace.Cohomology.Double
