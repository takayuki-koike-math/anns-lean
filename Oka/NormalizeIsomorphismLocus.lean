module

public import Oka.NormalizeDescentCriterion
public import Oka.AnalyticSetsUnions
public import Oka.InfiniteSupportLocus

/-! The non-isomorphism locus of a proper holomorphic surjection is analytic. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}

theorem isoNear_open (u : Grauert.Map B A j) : IsOpen {x | IsoNear u x} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨U,hx,t,e⟩
  exact mem_of_superset (U.isOpen.mem_nhds hx) fun _ i => ⟨U,i,t,e⟩

def isoOpen (u : Grauert.Map B A j) : Opens X := ⟨_,isoNear_open u⟩

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (c : Atlas B) (u : Grauert.Map B A j)
variable (l : IsProperMap j) (t : Function.Surjective j)
include a c l t

theorem noniso_eq : {x | ¬IsoNear u x} =
    descentFailure u ∪ {x | (Fiber j x).Infinite} := by
  ext x
  change ¬IsoNear u x ↔ ¬DescendsAt u x ∨ ¬(Fiber j x).Finite
  rw [isoNear_iff a c u l t,not_and_or]

theorem noniso_analytic : AnalyticSubset A {x | ¬IsoNear u x} := by
  rw [noniso_eq a c u l t]
  exact AnalyticSets.union (failure_analytic a c l u) (SupportedFibres.analytic_infinite u c a l)

theorem iso_chart : Chart (onOpen B (pre j (isoOpen u))) (onOpen A (isoOpen u))
    (Locality.part j (isoOpen u)) :=
  chart_of_descent t l (u := u)
    (fun _ h => ((isoNear_iff a c u l t).mp h).1)
    (fun _ h => ((isoNear_iff a c u l t).mp h).2)
end Oka.Grauert.Normalize
