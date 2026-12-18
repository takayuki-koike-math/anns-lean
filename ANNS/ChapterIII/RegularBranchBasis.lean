module

public import ANNS.ChapterIII.RegularSlice
public import ANNS.ChapterIII.ClosedGermDimension
public import ANNS.ChapterIII.ClosedSmoothLocus

/-! # ANNS III.2.44. Connected regular pieces of a branch on an arbitrary complex space -/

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

open DefiningIdeal
namespace SmoothLocus

open Branches

theorem on_quotient (K : DefiningIdeal (model D)) (hk : K.IsCoherent)
    (p : K.base) (E F : Set K.base) (hi : Branches.Irreducible K.object p (setGerm K.object p E))
    (hd : Dimension.ofGerm K.object p (setGerm K.object p E) = m)
    (hy : Branches.Analytic K.object p (setGerm K.object p F))
    (hn : ¬ setGerm K.object p E ≤ setGerm K.object p F) :
    ConnectedBasis E p {z | z ∉ F ∧ At K.object E z m} := by
  have h := example_2_3_domain D
  have hK := K.isComplexSpace h hk.1
  have ha := closed_irreducible K p E (example_2_31_i h) hK hk.1 hi
  have hh := Euclidean.regular_slice ha ((closed_dimension K p E).trans hd)
    (closed_analytic K hk.1 hy) (mt (closed_le K).mp hn)
  exact ConnectedBasis.pull (f := K.j) K.inclusion_closed.isEmbedding hh
    (fun z _ hg ↦ ⟨fun hF ↦ hg.1 ⟨z,hF,rfl⟩,(closed_iff K E z).mp hg.2⟩)

theorem regular_basis (h : IsComplexSpace R)
    (hi : Branches.Irreducible R x (setGerm R x A))
    (hd : Dimension.ofGerm R x (setGerm R x A) = m)
    (hy : Branches.Analytic R x (setGerm R x B))
    (hn : ¬ setGerm R x A ≤ setGerm R x B) :
    ConnectedBasis A x {z | z ∉ B ∧ At R A z m} := by
  let P := h.patch x
  have hk := P.ideal.isComplexSpace (example_2_3_domain P.domain) P.coherent.1
  have hi' := open_irreducible P.i P.center A hk h (by rw [P.atCenter]; exact hi)
  have hd' := (open_dimension P.i P.center A).symm.trans
    (show Dimension.ofGerm R (P.i.val.base P.center) (setGerm R (P.i.val.base P.center) A) = m
      by rw [P.atCenter]; exact hd)
  have hy' := Analytic.preimage (x := P.center) (E := B) P.i (by rw [P.atCenter]; exact hy)
  have hn' := mt (open_le P.i P.center A B).mpr (by rw [P.atCenter]; exact hn)
  have he := on_quotient P.ideal P.coherent P.center _ _ hi' hd' hy' hn'
  rw [← P.atCenter]
  exact ConnectedBasis.push (f := P.i.val.base) P.immersion.base_open he
    (fun _ _ hz ↦ ⟨hz.1,open_image P.i A hz.2⟩)

end SmoothLocus

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
