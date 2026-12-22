module

public import ANNS.ChapterIII.SimplicialOpen

/-! # Sign cells of a locally finite affine hyperplane arrangement

Use both orientations of every wall. A point is encoded by the indices
of its strictly positive tests. Inclusion of the codes is the order
between the corresponding faces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Function Topology Filter ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


structure Walls (E J : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  linear : J → E →L[ℝ] ℝ
  bias : J → ℝ
  opposite : ∀ i, ∃ j, ∀ x, linear j x + bias j = -(linear i x + bias i)

namespace Walls

variable (A : Walls E J)

def test (i : J) (x : E) := A.linear i x + A.bias i

def wall (i : J) : Set E := {x | A.test i x = 0}

def positive (x : E) := {i | 0 < A.test i x}

abbrev Label := ↥(range A.positive)

def code (x : E) : A.Label := ⟨_,mem_range_self x⟩

def cell (q : A.Label) : Set E := {x | A.code x ≤ q}

variable {A} {x y z : E} {i j : J} {p q : A.Label}

def center (q : A.Label) : E := q.property.choose

theorem code_center (q : A.Label) : A.code (center q) = q :=
  Subtype.ext q.property.choose_spec

theorem center_mem (q : A.Label) : center q ∈ A.cell q := (code_center q).le

theorem positive_center (q : A.Label) : 0 < A.test i (center q) ↔ i ∈ q.val := by
  change i ∈ (A.code (center q)).val ↔ _
  rw [code_center]

theorem test_continuous (A : Walls E J) (i : J) : Continuous (A.test i) :=
  (A.linear i).continuous.add continuous_const

theorem inside (hx : x ∈ A.cell q) (hi : i ∈ q.val) : 0 ≤ A.test i x := by
  obtain ⟨j,hj⟩ := A.opposite i
  change ∀ x, A.test j x = - A.test i x at hj
  by_contra! hn
  have ha := (positive_center (i := j) q).mpr
    (hx (show 0 < A.test j x by rw [hj]; exact neg_pos.mpr hn))
  rw [hj] at ha
  exact (not_lt.mpr ((positive_center q).mpr hi).le) (neg_pos.mp ha)

theorem outside (hx : x ∈ A.cell q) (hi : i ∉ q.val) : A.test i x ≤ 0 :=
  not_lt.mp fun h => hi (hx h)

theorem zero_on (hp : p ≤ q) (hi : i ∈ q.val) (hi' : i ∉ p.val) :
    A.test i (center p) = 0 :=
  le_antisymm (outside (center_mem p) hi') (inside (show center p ∈ A.cell q from
    (code_center p).le.trans hp) hi)

theorem closed_cell (q : A.Label) : IsClosed (A.cell q) := by
  have he : A.cell q = ⋂ i ∈ q.valᶜ, {x | A.test i x ≤ 0} := by
    ext x
    constructor
    · intro hx
      exact mem_iInter₂.mpr fun i hi => outside hx hi
    intro h i hi
    by_contra hn
    exact not_lt.mpr (show A.test i x ≤ 0 from mem_iInter₂.mp h i hn) hi
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le (test_continuous _ i) continuous_const

theorem smaller (hp : p ≤ q) : A.cell p ⊆ A.cell q :=
  fun _ h => le_trans (show A.code _ ≤ p from h) hp

end Walls
end ANNS.ChapterIII.Triangulations
