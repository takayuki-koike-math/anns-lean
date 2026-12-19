module

public import ANNS.ChapterIII.ExhaustionLength
public import ANNS.ChapterIII.ExhaustionGradient
public import ANNS.ChapterIII.CompactSublevelCompleteness

/-! # ANNS III.2.113. The complete Kähler metric constructed from a smooth psh exhaustion -/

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

open Plurisubharmonic Plurisubharmonic.Chain Plurisubharmonic.Strict
open Levi Hypersurface
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

variable [T2Space X] {φ : X → ℝ} (hφ : PshExhaustion A φ)

theorem ofExhaustion_complete {s : ℝ} (hs : ∀ x,1 ≤ φ x + s) :
    (a.ofExhaustion hφ hs).Complete := by
  let := (a.ofExhaustion hφ hs).lengthSpace
  exact complete_of_sublevels φ hφ.compact ((a.ofExhaustion hφ hs).controls_distance
    hφ.smooth (a.ofExhaustion_bound hφ hs))

include hφ in
theorem complete_of_exhaustion (ha : a.Kahler) :
    ∃ G : Metric h,G.Complete ∧ G.Kahler := by
  obtain ⟨s,hs⟩ := hφ.shift
  exact ⟨a.ofExhaustion hφ hs,a.ofExhaustion_complete hφ hs,a.ofExhaustion_kahler hφ hs ha⟩

end Metric

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
