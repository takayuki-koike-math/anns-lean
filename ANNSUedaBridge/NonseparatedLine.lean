module

public import ANNSUedaBridge.ClosedJetKernel

/-! # ANNS IV.2.27. IV.6.13(iii) without any external continuity input. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open scoped Panels Functions
namespace Families
variable {ι : Type} (P : ι → Panels C)

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
include hr hc

open AnalyticPicard

theorem proposition_2_30_iii (hn : ¬ @T2Space (convergent C).HOne (topology P)) :
    ∃ x ∈ Kfor C,x ≠ 0 := by
  let _ := topology P
  let _ := group P
  exact nonzero_formal (closed_kernel P hr hc) hn

theorem corollary_6_13_iii (hn : ¬ @T2Space (convergent C).HOne (topology P)) :
    ¬ Line.FPLB C ∧ ∃ L : Picard C,L ≠ 1 ∧ rho C L = 1 := by
  let _ := topology P
  let _ := group P
  exact Center.failure_of_closed_kernels hr hc (closed_kernel P hr hc) hn

/-- One and the same analytic line bundle works at all finite orders and on the
completed neighborhood. The hypothesis concerns the locally convex final topology. -/
theorem counterexample (hn : ¬ @T2Space (convergent C).HOne (topology P)) :
    ∃ B : Atlas C,¬ B.line.TrivialNear C ∧ B.line.formalClass B.covers = 1 ∧
      ∀ n,B.line.JetTrivial C n := by
  let _ := topology P
  let _ := group P
  exact Center.single_counterexample hr hc (closed_kernel P hr hc) hn

theorem separated_of_formal (hf : Line.FPLB C) :
    @T2Space (convergent C).HOne (topology P) :=
  by_contradiction fun hn => (corollary_6_13_iii P hr hc hn).1 hf

end Families

end
end ANNS.ChapterIV.JetTopology
