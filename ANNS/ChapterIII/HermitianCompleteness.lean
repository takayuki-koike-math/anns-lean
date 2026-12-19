module

public import ANNS.ChapterIII.HermitianRiemannianMetric

/-! # ANNS III.2.107. Completeness for the length distance, allowing infinite distance between components -/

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

variable [T2Space X]

/-- The original topology, with the extended length distance (infinite
between different connected components). -/
abbrev lengthSpace (a : Metric h) : EMetricSpace X :=
  letI := h.charted
  letI := h.real ∞
  letI := a.bundle
  letI := a.smooth_bundle
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  EMetricSpace.ofRiemannianMetric T X

def Complete (a : Metric h) : Prop :=
  letI := a.lengthSpace
  CompleteSpace X

theorem length_distance (x y : X) :
    letI := h.charted
    letI := h.real ∞
    letI := a.bundle
    letI := a.lengthSpace
    edist x y = riemannianEDist T x y := by
  let := h.charted
  let := h.real ∞
  let := a.bundle
  let := a.lengthSpace
  rfl

theorem length_compatible :
    letI := h.charted
    letI := h.real ∞
    letI := a.bundle
    letI := a.lengthSpace
    IsRiemannianManifold T X := by
  let := h.charted
  let := h.real ∞
  let := a.bundle
  let := a.lengthSpace
  exact ⟨fun _ _ ↦ rfl⟩

theorem complete_compact [CompactSpace X] : a.Complete := by
  let := a.lengthSpace
  exact inferInstanceAs (CompleteSpace X)

end Metric

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
