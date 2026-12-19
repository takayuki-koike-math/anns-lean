module

public import ANNS.ChapterIII.PerturbedHermitianMetric

/-! # ANNS III.2.111. Completeness ascends along a Lipschitz identity map with unchanged topology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 65536
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace Fundamental

open Atlas Atlas.Pure
variable {A : Atlas X} (h : A.Pure n) {c d : OpenPartialHomeomorph X (H n)} {z : H n} {x : X}

variable {h}

open Manifold Bundle Bornology
open scoped Bundle InnerProductSpace

namespace Metric

variable (a : Metric h)
local notation "T" => 𝓘(ℝ,H n)

variable (b : Metric h)
open HodgeVolume Bidegree.FiberHodge
set_option backward.defeqAttrib.useBackward true

open scoped NNReal ENNReal

theorem transfer {W : Type*} (d e : EMetricSpace W)
    (hT : d.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace =
      e.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace)
    (k : ℝ≥0) (hl : @LipschitzWith W W d.toPseudoEMetricSpace e.toPseudoEMetricSpace k id)
    (he : @CompleteSpace W e.toPseudoEMetricSpace.toUniformSpace) :
    @CompleteSpace W d.toPseudoEMetricSpace.toUniformSpace := by
  refine @CompleteSpace.mk W d.toPseudoEMetricSpace.toUniformSpace ?_
  intro f hf
  have hc := @Cauchy.map W W d.toPseudoEMetricSpace.toUniformSpace
    e.toPseudoEMetricSpace.toUniformSpace f id hf
    (@LipschitzWith.uniformContinuous W W d.toPseudoEMetricSpace e.toPseudoEMetricSpace k id hl)
  rw [Filter.map_id] at hc
  obtain ⟨x,hx⟩ := @CompleteSpace.complete W e.toPseudoEMetricSpace.toUniformSpace he f hc
  exact ⟨x,by rw [hT]; exact hx⟩

end Metric

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
