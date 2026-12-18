module

public import Oka.FibreDimensionSubset
public import Oka.RelativeCohomologicalDimension

/-! The support version of the dimension strata and the comparison of analytic and cohomological dimension zero. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}

open AnalyticDimension

theorem compact_zero {E : Set X} (a : AnalyticSubset X.A E) (h : IsCompact E) :
    Bounded X.A E 0 ↔ E.Finite := by
  refine ⟨fun b => h.finite (zero_discrete X.atlas a b),fun t x _ => ?_⟩
  rw [Nat.cast_zero]
  exact (AnalyticDimension.isolated_iff X.atlas a x).mp (finite_isolated t x)

variable {M : SheafOfModules.{0} X.R} (h : ProperSupport f.base M) (mC : Coherent X.R M)
include h mC

theorem support_analytic (d : ℕ) :
    AnalyticSubset Y.A (jumpOn f (moduleSupport M) d) :=
  jumpOn_analytic f (support_analytic_thickening X.T X.atlas mC) h d

theorem infinite_iff (y : Y) :
    (moduleSupport M ∩ Fiber f.base y).Infinite ↔ y ∈ jumpOn f (moduleSupport M) 1 := by
  have t := not_jumpOn f (support_analytic_thickening X.T X.atlas mC) y 0
  rw [compact_zero (analytic_fibre_support f.hol X.T X.atlas Y.atlas mC y)
    (h.compact isCompact_singleton)] at t
  exact (not_congr t.symm).trans not_not

theorem infinite_analytic :
    AnalyticSubset Y.A {y | (moduleSupport M ∩ Fiber f.base y).Infinite} := by
  rw [show {y | (moduleSupport M ∩ Fiber f.base y).Infinite} =
    jumpOn f (moduleSupport M) 1 from Set.ext fun y => infinite_iff h mC y]
  exact support_analytic h mC 1

theorem relative_zero (y : Y) :
    CohomologicalDimension.relative M y X.atlas h = 0 ↔
      Bounded X.A (moduleSupport M ∩ Fiber f.base y) 0 := by
  rw [compact_zero (analytic_fibre_support f.hol X.T X.atlas Y.atlas mC y)
    (h.compact isCompact_singleton)]
  exact CohomologicalDimension.relative_zero M y X.atlas Y.atlas h f.hol X.T mC
end Oka.Grauert.AnalyticSpace.FibreDimension
