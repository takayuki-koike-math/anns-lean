module

public import ANNS.ChapterIII.AxesModel
public import ANNS.ChapterIII.ChartFromInverse

/-! # ANNS III.2.31(iii). An affine adapted frame for either branch at every point -/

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

namespace Node

open Atlas


open Oka.Grauert.Coordinate

def perm (i : Fin 2) : H 2 ≃ₜ H 2 where
  toFun z j := z (Equiv.swap 1 i j)
  invFun z j := z (Equiv.swap 1 i j)
  left_inv z := funext fun _ ↦ by simp
  right_inv z := funext fun _ ↦ by simp
  continuous_toFun := continuous_pi fun _ ↦ continuous_apply _
  continuous_invFun := continuous_pi fun _ ↦ continuous_apply _

theorem perm_good (i : Fin 2) (x : H 2) : A.Good (perm i) x :=
  good_pi.mpr fun j ↦ plain_iff.mpr (analytic_coord (Equiv.swap 1 i j) x)

theorem perm_admitted (i : Fin 2) : A.Admits ⟨2,(perm i).toOpenPartialHomeomorph⟩ :=
  admits_of_inverse _ (fun x _ ↦ perm_good i x)
    (fun x _ ↦ regular_plain.mpr (perm_good i x))

def axisFrame (i : Fin 2) (p : axis i) : Slice.Frame A p 1 1 where
  e := (perm i).toOpenPartialHomeomorph.trans (translate (perm i p.val))
  admitted := admits_shift (perm_admitted i) _
  mem := ⟨mem_univ _,mem_univ _⟩
  zero := sub_self _
  locus := by
    intro z _
    have e : (perm i z - perm i p.val) 1 = z i := by
      change z (Equiv.swap 1 i 1) - p.val (Equiv.swap 1 i 1) = _
      rw [Equiv.swap_apply_left,show p.val i = 0 from p.property,sub_zero]
    constructor
    · intro hz
      funext j
      rw [Subsingleton.elim j 0]
      exact e.trans hz
    exact fun h ↦ e.symm.trans (congrFun h 0)

theorem smooth (i : Fin 2) : IsSubmanifold A (axis i) :=
  ⟨isClosed_eq (continuous_apply i) continuous_const,fun p ↦ ⟨1,1,⟨axisFrame i p⟩⟩⟩

theorem axis_dimension (i : Fin 2) (p : axis i) : (smooth i).atlas.dim p = 1 :=
  ((smooth i).dimension_eq (axisFrame i p) (axisFrame i p).here).1

end Node

end ANNS.ChapterIII.ComplexGeometry
