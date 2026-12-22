module

public import ANNS.ChapterIII.OhsawaVanishTop
public import ANNS.ChapterIII.LineBundleClasses

/-! # ANNS III.2.196. Vanishing for a plurisubharmonic exhaustion strictly plurisubharmonic off a compact set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2570000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open ClosedRange Dolbeault Atlas Atlas.Pure
open Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {φ : X → ℝ}

theorem StrictEnd.positive_line [NoncompactSpace X] (s : StrictEnd A φ) (b : A.Pure n) :
    PositiveSomewhere b (weightedMetric b s.smooth) := by
  refine ⟨fun x => ?_,?_⟩
  · rw [weighted_curvature]
    exact levi_nonneg b s.smooth s.psh x
  obtain ⟨K,c,d⟩ := s.strict
  have a : (Kᶜ : Set X).Nonempty := nonempty_compl.mpr fun h =>
    NoncompactSpace.noncompact_univ (h ▸ c)
  obtain ⟨x,hx⟩ := a
  refine ⟨x,?_⟩
  rw [weighted_curvature]
  refine (Atlas.strict_hessian_at (b.admitted x) (b.mem x) ?_).mp (d x hx)
  exact (Atlas.realC_iff (b.admitted x) (b.mem x)).mpr
    (((Atlas.realC_iff (b.admitted x) (b.mem x)).mp (s.smooth x trivial)).of_le (by simp))

theorem StrictEnd.vanish [T2Space X] [SigmaCompactSpace X]
    [PreconnectedSpace X] [NoncompactSpace X] (s : StrictEnd A φ)
    (g : Fundamental.Metric b) (kg : g.Kahler) (e : q+1 ≤ n) :
    Subsingleton (Dol (ScalarForms.line A) n (q+1)) :=
  vanish_top g kg s (HolBundle.Line.trivial A) (weightedMetric b s.smooth)
    (s.positive_line b) e

end ANNS.ChapterIII.Ohsawa

