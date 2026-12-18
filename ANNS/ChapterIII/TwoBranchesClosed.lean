module

public import ANNS.ChapterIII.ClosedBranchTransfer
public import ANNS.ChapterIII.TwoBranches

/-! # ANNS III.2.47. Reading an ambient two-branch decomposition inside a closed subspace -/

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

variable {P Q Z : SetGerm R x} {I J : Ideal (LocalRing R x)}

variable (K : DefiningIdeal R) (p : K.base)
    (A B : Set R.space)

theorem Two.of_trace (h : IsComplexSpace R) (hk : IsComplexSpace K.object)
    (ha : Irreducible R p.val (setGerm R p.val A))
    (hb : Irreducible R p.val (setGerm R p.val B))
    (hi : ¬ setGerm R p.val A ≤ setGerm R p.val B)
    (hj : ¬ setGerm R p.val B ≤ setGerm R p.val A)
    (hu : setGerm R p.val A ⊔ setGerm R p.val B = setGerm R p.val K.support) :
    Two (setGerm K.object p (K.j ⁻¹' A)) (setGerm K.object p (K.j ⁻¹' B)) := by
  have hl := le_sup_left.trans_eq hu
  have hr := le_sup_right.trans_eq hu
  refine ⟨trace_irreducible K p A h hk hl ha,trace_irreducible K p B h hk hr hb,
    mt (trace_le K p A B hl hr).mp hi,mt (trace_le K p B A hr hl).mp hj,?_⟩
  rw [← set_union,← preimage_union]
  rw [← set_union] at hu
  have ht : K.j ⁻¹' (A ∪ B) =ᶠ[𝓝 p] (univ : Set K.base) := by
    filter_upwards [K.inclusion_closed.continuous.continuousAt.eventually (setGerm_eq.mp hu)]
      with z hz
    exact iff_of_true (hz.mpr z.property) (mem_univ z)
  exact (setGerm_eq (R := K.object) (x := p) (A := K.j ⁻¹' (A ∪ B)) (B := univ)).mpr ht

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
