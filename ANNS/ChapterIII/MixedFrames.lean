module

public import ANNS.ChapterIII.DimensionExamples

/-! # ANNS III.2.41. A plane and a transverse line in three-space, with explicit adapted charts -/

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

namespace Mixed

open Atlas

abbrev ambient := plain 3

def plane : Set (H 3) := {z | z 2 = 0}
def axis : Set (H 3) := {z | z 0 = 0 ∧ z 1 = 0}

def flip : H 3 ≃ₜ H 3 where
  toFun z j := z (Equiv.swap 0 2 j)
  invFun z j := z (Equiv.swap 0 2 j)
  left_inv z := funext fun _ ↦ by simp
  right_inv z := funext fun _ ↦ by simp
  continuous_toFun := continuous_pi fun _ ↦ continuous_apply _
  continuous_invFun := continuous_pi fun _ ↦ continuous_apply _

theorem flip_good (x : H 3) : ambient.Good flip x :=
  good_pi.mpr fun j ↦ plain_iff.mpr (Oka.Grauert.Coordinate.analytic_coord (Equiv.swap 0 2 j) x)

theorem flip_admits : ambient.Admits ⟨3,flip.toOpenPartialHomeomorph⟩ :=
  admits_of_inverse _ (fun x _ ↦ flip_good x) (fun x _ ↦ regular_plain.mpr (flip_good x))

def planeFrame (p : plane) : Slice.Frame ambient p 2 1 where
  e := translate p.val
  admitted := admits_of_inverse _ (fun _ _ ↦ plain_iff.mpr (analyticAt_id.sub analyticAt_const))
    (fun _ _ ↦ regular_plain.mpr (plain_iff.mpr (analyticAt_id.add analyticAt_const)))
  mem := mem_univ _
  zero := sub_self _
  locus := by
    intro z _
    have e : (z - p.val) 2 = z 2 := by rw [Pi.sub_apply,show p.val 2 = 0 from p.property,sub_zero]
    constructor
    · intro h
      funext i
      rw [Subsingleton.elim i 0]
      exact e.trans h
    exact fun h ↦ e.symm.trans (congrFun h 0)

def axisFrame (p : axis) : Slice.Frame ambient p 1 2 where
  e := flip.toOpenPartialHomeomorph.trans (translate (flip p.val))
  admitted := admits_shift flip_admits _
  mem := ⟨mem_univ _,mem_univ _⟩
  zero := sub_self _
  locus := by
    intro z _
    have e : (flip z - flip p.val) 1 = z 1 := by
      change z (Equiv.swap 0 2 1) - p.val (Equiv.swap 0 2 1) = _
      rw [show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide,p.property.2,sub_zero]
    have f : (flip z - flip p.val) 2 = z 0 := by
      change z (Equiv.swap 0 2 2) - p.val (Equiv.swap 0 2 2) = _
      rw [Equiv.swap_apply_right,p.property.1,sub_zero]
    constructor
    · intro h
      funext i
      fin_cases i
      · exact e.trans h.2
      exact f.trans h.1
    exact fun h ↦ ⟨f.symm.trans (congrFun h 1),e.symm.trans (congrFun h 0)⟩

theorem plane_smooth : IsSubmanifold ambient plane :=
  ⟨isClosed_eq (continuous_apply 2) continuous_const,fun p ↦ ⟨2,1,⟨planeFrame p⟩⟩⟩

theorem axis_smooth : IsSubmanifold ambient axis :=
  ⟨(isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_eq (continuous_apply 1) continuous_const),fun p ↦ ⟨1,2,⟨axisFrame p⟩⟩⟩

end Mixed

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
