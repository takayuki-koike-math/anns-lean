module

public import ANNS.ChapterIII.RankCriterion

/-! # ANNS III.2.52. The singular locus in a local presentation, including nonradical ideals -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace SingularLocus

open Reduction DefiningIdeal Components

open Branches

theorem quotient (J : DefiningIdeal (model D)) (hf : LocallyFinitelyGenerated J.asModule) :
    AnalyticSubset J.object (singular J.object) := by
  have h := J.isComplexSpace (example_2_3_domain D) hf
  apply analytic_all.mpr
  intro p
  obtain ⟨W,hp,m,s,hs⟩ := J.finite_iff.mp hf p.val
  let E := fun d : ℕ ↦ J.inclusionMap.val.base ⁻¹'
    {y : D | (Jacobian.matrix (W := W) s y).rank < n - d}
  refine test h p E (fun d ↦ Analytic.preimage J.inclusionMap
    (Jacobian.rank_lt s hp (n-d))) ?_
  filter_upwards [(J.pre W).isOpen.eventually_mem (show p ∈ J.pre W from hp)]
    with q hq i hi d hd
  exact Jacobian.component_criterion s J q h (J.finite_iff.mp hf q.val) hq
    (hs q.val hq) i hi hd

end SingularLocus

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
