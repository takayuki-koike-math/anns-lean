module

public import ANNS.ChapterIII.UedaIntegralKernel
public import ANNS.ChapterIII.UedaClassCover

/-! # ANNS III.2.204. A finite list of integral turns on triple intersections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate.Cech

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I J G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {U : I → Opens X} {V : J → Opens X}

theorem half_bound (z : Torus) : |angle z| ≤ 1 / 2 := by
  have h := norm_sub_le (UedaEstimate.point z) 1
  rw [point_norm,norm_one] at h
  linarith [angle_bound z]

abbrev Phases (I : Type) := (Fin 2 → I) → Torus

def defect (z : Phases I) (i j k : I) : ℝ :=
  angle (z ![i,j]) + angle (z ![j,k]) - angle (z ![i,k])

theorem defect_round (z : Phases I) (i j k : I) :
    round (defect z i j k) ∈ Set.Icc (-2:ℤ) 2 := by
  have h := abs_le.mp (abs_sub_round (defect z i j k))
  have a := abs_le.mp (half_bound (z ![i,j]))
  have b := abs_le.mp (half_bound (z ![j,k]))
  have c := abs_le.mp (half_bound (z ![i,k]))
  have v : (-2:ℝ) ≤ (round (defect z i j k) : ℝ) ∧ (round (defect z i j k) : ℝ) ≤ 2 := by
    unfold defect at *
    constructor <;> linarith
  exact_mod_cast v

abbrev Profile (I : Type) := I → I → I → Set.Icc (-2:ℤ) 2

def profile (z : Phases I) : Profile I :=
  fun i j k => ⟨_,defect_round z i j k⟩

theorem profile_eq {z : Phases I} (h : Closed (marks U z)) {i j k : I} {x : X}
    (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    ((profile z i j k).val : ℝ) = defect z i j k := by
  apply integral_of_turn
  have e := Transition.value_add _ h i j k x hi hj hk
  rw [marks_value _ _ hi hj,marks_value _ _ hj hk,marks_value _ _ hi hk] at e
  rw [defect,map_sub,map_add,turn_angle,turn_angle,turn_angle,e,sub_self]

def diff (z w : Phases I) : ArrayOf I := fun t => angle (z t) - angle (w t)

variable {z w : Phases I}

theorem diff_closed (hz : Closed (marks U z)) (hw : Closed (marks U w))
    (e : profile z = profile w) : Closed (marks U (diff z w)) := by
  apply Transition.closed_of_add
  intro i j k x hi hj hk
  rw [marks_value _ _ hi hj,marks_value _ _ hj hk,marks_value _ _ hi hk]
  have H : defect z i j k = defect w i j k := by
    rw [← profile_eq hz hi hj hk,← profile_eq hw hi hj hk,e]
  unfold diff defect at *
  linarith

theorem diff_small (U : I → Opens X) (z w : Phases I) :
    Small (marks U (diff z w)) 1 := by
  intro i j x hi hj
  rw [marks_value _ _ hi hj,diff]
  exact (abs_sub _ _).trans (by linarith [half_bound (z ![i,j]),half_bound (w ![i,j])])

end ANNS.ChapterIII.UedaEstimate.Cech
