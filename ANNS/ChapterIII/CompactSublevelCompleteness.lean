module

public import ANNS.ChapterIII.HermitianCompleteness

/-! # ANNS III.2.113. An exhaustion controlling an extended metric implies completeness -/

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

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open scoped ENNReal NNReal

theorem complete_of_sublevels {M : Type*} [EMetricSpace M] (f : M → ℝ)
    (hf : ∀ r : ℝ, IsCompact (closure {x | f x < r}))
    (hd : ∀ x y,edist (f x) (f y) ≤ edist x y) : CompleteSpace M := by
  have hl : LipschitzWith 1 f := by
    intro x y
    simpa only [ENNReal.coe_one,one_mul] using hd x y
  constructor
  intro l hc
  obtain ⟨r,hr⟩ := CompleteSpace.complete (hc.map hl.uniformContinuous)
  refine ((hf (r+1)).isComplete l hc ?_).imp (fun _ hx ↦ hx.2)
  exact le_principal_iff.mpr (mem_of_superset
    (show {x | f x < r + 1} ∈ l from hr (gt_mem_nhds (lt_add_one r))) subset_closure)

end Metric

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
