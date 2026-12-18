module

public import Oka.AnalyticSpaceGrauert
public import Oka.TraceStabilityUniform
public import Oka.FormalLiftsKrull

/-! Restriction kernels of higher direct images are cofinal in powers of every locally defined ideal, uniformly in the cohomological degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule IdealFamily ProperBase


namespace BaseChange
variable {X Y : AnalyticSpace} {f : X ⟶ Y} {M : SheafOfModules.{0} X.R}
variable (h : ProperSupport f.base M) (m : Coherent X.R M) (y : Y)

open TraceTower

include h m in
theorem kernel_order (P : Ideals Y.R) (l : Local P) (n : ℕ) :
    ∃ j ≥ n, ∀ r ≥ j, ∀ q : ℕ, ∀ x : G Y.scalars ((image f q).obj M) y,
      morph Y.scalars y ((image f q).map (π f.lift X.scalars P M r)) x = 0 →
      FormalLifts.InPower Y.scalars y (P y) ((image f q).obj M) n x := by
  obtain ⟨j,e,b⟩ := TraceStability.estimates f.lift Y.scalars y X.scalars
    X.atlas Y.atlas h m l n
  refine ⟨j,e,fun r a q x t => ?_⟩
  let _ := structureAt Y.scalars ((image f q).obj M) y
  apply (TraceStability.multiples_iff f.lift q Y.scalars y h P n x).mp
  apply (b r a q).1
  apply LinearMap.mem_ker.mpr
  let k := TraceChart.proper f.lift X.scalars h P r
  exact (SupportTrace.natural f.lift.σ Y.scalars y h k (π f.lift X.scalars P M r) q x).symm.trans
    ((congrArg (SupportTrace.equiv f.lift.σ Y.scalars y _ k q) t).trans (map_zero _))

end BaseChange
end Oka.Grauert.AnalyticSpace
