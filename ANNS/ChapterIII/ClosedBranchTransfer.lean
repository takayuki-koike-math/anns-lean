module

public import ANNS.ChapterIII.ClosedGermDimension

/-! # ANNS III.2.47. Restricting germs contained in the support of a closed subspace -/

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

namespace Branches

variable (K : DefiningIdeal R) (p : K.base) (A B : Set R.space)

theorem closed_trace (ha : setGerm R p.val A ≤ setGerm R p.val K.support) :
    setGerm R p.val (K.j '' (K.j ⁻¹' A)) = setGerm R p.val A := by
  apply setGerm_eq.mpr
  filter_upwards [set_le.mp ha] with x hx
  change (∃ z : K.base, K.j z ∈ A ∧ K.j z = x) ↔ x ∈ A
  exact ⟨fun ⟨z,hz,e⟩ ↦ e ▸ hz,fun h ↦ ⟨⟨x,hx h⟩,h,rfl⟩⟩

theorem trace_le (ha : setGerm R p.val A ≤ setGerm R p.val K.support)
    (hb : setGerm R p.val B ≤ setGerm R p.val K.support) :
    setGerm K.object p (K.j ⁻¹' A) ≤ setGerm K.object p (K.j ⁻¹' B) ↔
    setGerm R p.val A ≤ setGerm R p.val B := by
  rw [← closed_le,closed_trace _ _ _ ha,closed_trace _ _ _ hb]

theorem trace_dimension (ha : setGerm R p.val A ≤ setGerm R p.val K.support) :
    Dimension.ofGerm K.object p (setGerm K.object p (K.j ⁻¹' A)) =
      Dimension.ofGerm R p.val (setGerm R p.val A) := by
  rw [← closed_dimension,closed_trace _ _ _ ha]

theorem trace_irreducible (hR : IsComplexSpace R) (hk : IsComplexSpace K.object)
    (ha : setGerm R p.val A ≤ setGerm R p.val K.support)
    (hi : Irreducible R p.val (setGerm R p.val A)) :
    Irreducible K.object p (setGerm K.object p (K.j ⁻¹' A)) := by
  refine of_prime hk (Analytic.preimage K.inclusionMap hi.1) ?_
  rw [← prime_equiv (closedRing K p (K.j ⁻¹' A)),closed_trace _ _ _ ha]
  exact hi.prime hR

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
