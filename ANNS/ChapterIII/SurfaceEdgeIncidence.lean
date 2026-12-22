module

public import ANNS.ChapterIII.SurfaceTriangleBasis

/-! # ANNS III.2.141. Oriented faces and the dual graph for a triangulated closed surface -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.SurfaceDegree

open ANNS.CechCochains ANNS.Integral ANNS.Integral.NonnegativeCohomology

variable {X ι : Type} {U : ι → Set X} {i j k l : ι} {x : X}
set_option backward.defeqAttrib.useBackward true

variable [LinearOrder ι]

abbrev Edge (ι : Type) := ι × ι

def unitEdge (e : Edge ι) (i j : ι) : ℤ := if (i,j) = e then 1 else 0

def incidence (t : Face U) (e : Edge ι) :=
  unitEdge e t.b t.c - unitEdge e t.a t.c + unitEdge e t.a t.b

theorem incidence_eval (t : Face U) (e : Edge ι) :
    evaluate U (δ U 1 (edges U (unitEdge e))) t = incidence t e := by
  obtain ⟨x,hi,hj,hk⟩ := t.common
  exact edge_boundary _ hi hj hk

def mark (a t : Face U) : ℤ := if t = a then 1 else 0

/-- After orienting the triangles, the column of a common edge has opposite entries. -/
def Joined (s : Face U → ℤ) (a b : Face U) : Prop :=
  ∃ e : Edge ι,∀ t,s t * incidence t e = mark a t - mark b t

/-- Combinatorial data of a connected, oriented closed triangulation.
All hypotheses refer to faces, signed incidences and paths of the dual graph. -/
structure Orientation (U : ι → Set X) where
  dim : OrderTwo U
  nonempty : Nonempty (Face U)
  sign : Face U → ℤ
  unit : ∀ t,sign t = 1 ∨ sign t = -1
  paired : ∀ e : Edge ι,(∀ t : Face U,incidence t e = 0) ∨
    ∃ a b : Face U,a ≠ b ∧ ∀ t,sign t * incidence t e = mark a t - mark b t
  connected : ∀ a b,Relation.EqvGen (Joined sign) a b

namespace Orientation
variable (o : Orientation U)

theorem square (t : Face U) : o.sign t * o.sign t = 1 := by
  rcases o.unit t with h|h <;> rw [h] <;> decide

theorem edge_sum [Finite ι] (e : Edge ι) :
    ∑ t : Face U,o.sign t * incidence t e = 0 := by
  rcases o.paired e with h|⟨a,b,_,h⟩
  · simp [h]
  simp only [h,mark,Finset.sum_sub_distrib]
  simp

end Orientation

end ANNS.ChapterIII.SurfaceDegree