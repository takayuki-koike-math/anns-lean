module

public import Oka.FibreDimensionLocalFinite

/-! Finite surjections and local dimensions, without a uniform dimension assumption. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence AnalyticDimension AnalyticSets
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}
variable {E F L : Set X} {D : Set Y} {q : ℕ}

variable (h : IsProperMap f.base) (k : FiniteOver f.base) (s : Function.Surjective f.base)

theorem proper_univ (p : IsProperMap f.base) :
    IsProperMap (fun x : (univ : Set X) => f.base x.val) :=
  p.comp isClosed_univ.isClosedEmbedding_subtypeVal.isProperMap

include h k s

theorem finite_max (y : Y) :
    IsGreatest (localDim X.A univ '' Fiber f.base y) (localDim Y.A univ y) := by
  have e : f.base '' univ = univ := (Set.image_univ).trans (Set.range_eq_univ.mpr s)
  have m := local_max (analytic_univ X.A) (proper_univ h)
    (show y ∈ f.base '' univ by rw [e]; trivial) ((k.finite y).subset inter_subset_right)
  rwa [e,univ_inter] at m

theorem finite_strata (d : WithBot ℕ∞) :
    locus Y.A univ d = f.base '' locus X.A univ d := by
  have t := finite_locus (analytic_univ X.A) (proper_univ h)
    (fun y _ => (k.finite y).subset inter_subset_right) d
  rwa [Set.image_univ,Set.range_eq_univ.mpr s] at t

theorem finite_bounded (n : ℕ) :
    Bounded Y.A univ n ↔ Bounded X.A univ n := by
  have t := finite_image (analytic_univ X.A) (proper_univ h)
    (fun y _ => (k.finite y).subset inter_subset_right) n
  rwa [Set.image_univ,Set.range_eq_univ.mpr s] at t

theorem finite_equidimensional (l : PureDim X.A univ n) : PureDim Y.A univ n := by
  have t := finite_pure (analytic_univ X.A) (proper_univ h)
    (fun y _ => (k.finite y).subset inter_subset_right) l
  rwa [Set.image_univ,Set.range_eq_univ.mpr s] at t
end Oka.Grauert.AnalyticSpace.FibreDimension
