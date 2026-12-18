module

public import Oka.AnalyticSpaceSteinCriterion
public import Oka.AnalyticSpaceCohomologyFunctions
public import Oka.AnalyticSpaceCohomologyConstant

/-! For a proper flat family over a reduced space, commutation of Stein factorization is detected by the number of independent holomorphic functions on the analytic fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart TraceChange


namespace SteinModel
variable {X Y Z : AnalyticSpace} (f : X ⟶ Y) (h : IsProperMap f.base)
variable (l : ∀ x, BaseChange.FlatAt f x) (r : ∀ V, Function.Injective (Y.T.map V))

open BaseChange Cohomology

theorem comparison_beta (y : Y) : IsIso (comparison f (pointIn y) h) ↔
    Function.Bijective (Cohomology.beta f (functions X) 0 y) :=
  (criterion f h _).trans (beta_bijective f _ 0 y).symm

include l
theorem failure_analytic :
    AnalyticSubset Y.A {y | ¬ IsIso (comparison f (pointIn y) h)} := by
  simp only [criterion]
  exact Cohomology.failure f (functions X) 0 (properSupport_of_proper h _)
    X.coherent fun x => (flat_structure f x).mp (l x)

include r
theorem numerical (y : Y) :
    IsIso (comparison f (pointIn y) h) ↔
      ∀ᶠ z in 𝓝 y, hZero f z = hZero f y := by
  rw [hZero_eq,Cohomology.adjacent f _ 0 y (properSupport_of_proper h _) X.coherent
    (fun x => (flat_structure f x).mp (l x)) r,
    Cohomology.good f _ 0 y (properSupport_of_proper h _),
    point_test f h y (structure_along _ l y)]
  exact ⟨fun a => ⟨a,fun i e => (Nat.succ_ne_zero i e.symm).elim⟩,And.left⟩

theorem universal_numerical :
    (∀ (Z : AnalyticSpace) (k : Z ⟶ Y), IsIso (comparison f k h)) ↔
      ∀ y, ∀ᶠ z in 𝓝 y, hZero f z = hZero f y :=
  (universal_iff f h l).trans (forall_congr' fun y => numerical f h l r y)

theorem of_numerical (k : Z ⟶ Y)
    (a : ∀ z, ∀ᶠ y in 𝓝 (k.base z), hZero f y = hZero f (k.base z)) :
    IsIso (comparison f k h) :=
  of_point_tests f h k l fun z => (numerical f h l r _).mpr (a z)
end SteinModel
end Oka.Grauert.AnalyticSpace
