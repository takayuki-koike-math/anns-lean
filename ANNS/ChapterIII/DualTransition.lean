module

public import ANNS.ChapterIII.DualSheaf
public import ANNS.ChapterIII.BundleActualAtlas

/-! # ANNS pp.404,407,409. The inverse transpose in the bundle and the sheaf frames. -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame

namespace Dual

variable {i j : P.I}

theorem transpose_action (hi : x ∈ P.U i) (hj : x ∈ P.U j) (v w : H r) :
    (((bundle P).data.transition i j x).val *ᵥ v) ⬝ᵥ w =
      v ⬝ᵥ ((P.transition j i x).val *ᵥ w) := by
  let Q := (bundle P).data
  rw [Q.transition_apply (i := i) (j := j) hi hj,P.transition_apply hj hi]
  have h := pairing P (i := i) hi (Q.write j x v) (P.write i x w)
  have k := pairing P (i := j) hj (Q.write j x v) (P.write i x w)
  rw [P.read_write hi] at h
  rw [Q.read_write (i := j) hj] at k
  exact h.trans k.symm

theorem transpose (hi : x ∈ P.U i) (hj : x ∈ P.U j) :
    ((bundle P).data.transition i j x).val = (P.transition j i x).valᵀ := by
  ext a b
  simpa using transpose_action P hi hj (Pi.single b 1) (Pi.single a 1)

theorem det (hi : x ∈ P.U i) (hj : x ∈ P.U j) :
    ((bundle P).data.transition i j x).val.det = (P.transition j i x).val.det := by
  rw [transpose P hi hj,Matrix.det_transpose]

end Dual

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
