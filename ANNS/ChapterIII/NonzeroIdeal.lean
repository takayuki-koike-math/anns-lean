module

public import ANNS.ChapterIII.SpaceDimension

/-! # ANNS III.2.49. A dimension drop detects a nonzero ideal in the ambient stalk -/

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

namespace Dimension

open Branches
open scoped ENat

theorem nonzero_ideal (J : DefiningIdeal R) (p : J.base)
    (h : localDim J.object p < localDim R p.val) :
    J.atPoint p.val ≠ ⊥ := by
  intro e
  have hker : RingHom.ker (J.germRestrict p) = ⊥ := (J.germRestrict_ker p).trans e
  let u := RingEquiv.ofBijective (J.germRestrict p)
    ⟨(RingHom.injective_iff_ker_eq_bot _).mpr hker,J.germRestrict_surjective p⟩
  exact h.ne (ringKrullDim_eq_of_ringEquiv u).symm

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
