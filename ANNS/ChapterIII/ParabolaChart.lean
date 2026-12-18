module

public import ANNS.ChapterIII.SquareRamification
public import ANNS.ChapterIII.AxisFrame
public import ANNS.ChapterIII.SubmanifoldMaps

/-! # ANNS III.2.42. A global holomorphic change of coordinates straightens the parabola -/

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

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace Ramification

namespace Square

open Metric

open Oka.Grauert.Coordinate

def curve : Set (H 2) := {z | sq (z 1) = z 0}

def straighten (z : H 2) : H 2 := ![z 1,z 0 - sq (z 1)]
def restore (u : H 2) : H 2 := ![u 1 + sq (u 0),u 0]

theorem good_straighten (z : H 2) : (plain 2).Good straighten z := by
  apply good_pi.mpr
  intro i
  apply plain_iff.mpr
  fin_cases i
  · exact analytic_coord 1 z
  exact (analytic_coord 0 z).sub ((analytic _).comp (analytic_coord 1 z))

theorem good_restore (u : H 2) : (plain 2).Good restore u := by
  apply good_pi.mpr
  intro i
  apply plain_iff.mpr
  fin_cases i
  · exact (analytic_coord 1 u).add ((analytic _).comp (analytic_coord 0 u))
  exact analytic_coord 0 u

def e : H 2 ≃ₜ H 2 where
  toFun := straighten
  invFun := restore
  left_inv z := by
    funext i
    fin_cases i
    · exact sub_add_cancel _ _
    rfl
  right_inv u := by
    funext i
    fin_cases i
    · rfl
    exact add_sub_cancel_right _ _
  continuous_toFun := continuous_iff_continuousAt.mpr fun z ↦ (good_straighten z).continuousAt
  continuous_invFun := continuous_iff_continuousAt.mpr fun z ↦ (good_restore z).continuousAt

theorem admits_straighten : (plain 2).Admits ⟨2,e.toOpenPartialHomeomorph⟩ :=
  admits_of_inverse _ (fun x _ ↦ good_straighten x) (fun x _ ↦ regular_plain.mpr (good_restore x))

def frame (p : curve) : Slice.Frame (plain 2) p 1 1 where
  e := e.toOpenPartialHomeomorph.trans (translate (e p.val))
  admitted := admits_shift admits_straighten _
  mem := ⟨mem_univ _,mem_univ _⟩
  zero := sub_self _
  locus := by
    intro z _
    have he : (e z - e p.val) 1 = 0 ↔ z ∈ curve := by
      change z 0 - sq (z 1) - (p.val 0 - sq (p.val 1)) = 0 ↔ sq (z 1) = z 0
      rw [p.property,sub_self,sub_zero,sub_eq_zero,eq_comm]
    constructor
    · intro h
      funext i
      rw [Subsingleton.elim i 0]
      exact he.mpr h
    exact fun h ↦ he.mp (congrFun h 0)

theorem smooth : IsSubmanifold (plain 2) curve :=
  ⟨isClosed_eq ((continuous_iff_continuousAt.mpr fun w ↦ (analytic w).continuousAt).comp
    (continuous_apply 1)) (continuous_apply 0),fun p ↦ ⟨1,1,⟨frame p⟩⟩⟩

theorem pure : smooth.atlas.Pure 1 := smooth.pure_iff.mpr fun p ↦ ⟨1,⟨frame p⟩⟩

end Square

end Ramification

end Atlas

end ANNS.ChapterIII.ComplexGeometry
