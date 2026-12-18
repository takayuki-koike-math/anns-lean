module

public import ANNS.ChapterIII.PanelGraph
public import ANNS.ChapterIII.CuspPushforward

/-! # ANNS III.2.73. The strict cusp after the first and second blow-ups, including all points over the centers. -/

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

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

namespace Cusp

open PlaneCusp Panel Principal Cartier Cartier.Pullback LocalEquation Fractions Twist
open ANNS.ChapterIII.VanishingOrder
open scoped ENat

attribute [local instance] Center.separated Center.countable

theorem c₁_uv (z : H 2) : A₁.loc z ∈ C₁.val ↔ z 1 ^ 2 = z 0 := by
  refine A₀.first_trace divisorC (graph_part 0 2) (fun w hw ↦ ?_) z
  change (w 0 * w 1) ^ 2 = w 0 ^ 3 ↔ w 1 ^ 2 = w 0
  rw [mul_pow,pow_succ (w 0) 2,mul_right_inj' (pow_ne_zero 2 hw)]

theorem c₁_st (z : H 2) : A₀.second.loc z ∈ C₁.val ↔ 1 = z 0 ^ 3 * z 1 := by
  let S := {w : H 2 | 1 = w 0 ^ 3 * w 1}
  have hs : Part 1 S := Part.away (isClosed_eq continuous_const
    (((continuous_apply 0).pow 3).mul (continuous_apply 1))) (by
      intro w hw h
      change 1 = w 0 ^ 3 * w 1 at hw
      rw [h,mul_zero] at hw
      exact one_ne_zero hw)
  refine A₀.second_trace divisorC hs (fun w hw ↦ ?_) z
  change w 1 ^ 2 = (w 0 * w 1) ^ 3 ↔ 1 = w 0 ^ 3 * w 1
  have eq : (w 0*w 1)^3 = (w 1)^2 * ((w 0)^3*w 1) := by ring
  rw [eq]
  simpa only [mul_one] using (mul_right_inj' (pow_ne_zero 2 hw) (b := 1) (c := w 0 ^ 3 * w 1))

theorem c₂_ab (z : H 2) : A₂.loc z ∈ C₂.val ↔ z 1 = z 0 := by
  have h : z ∈ graph 1 ↔ z 1 = z 0 := by change z 1 ^ 1 = z 0 ↔ _;rw [pow_one]
  refine (A₁.second_trace C₁ (graph_part 1 1) (fun w hw ↦ ?_) z).trans h
  rw [c₁_uv]
  change w 1 ^ 2 = w 0 * w 1 ↔ w 1 ^ 1 = w 0
  rw [pow_two,pow_one,mul_left_inj' hw]

theorem c₂_cd (z : H 2) : A₁.first.loc z ∈ C₂.val ↔ z 0 * z 1 ^ 2 = 1 := by
  let S := {w : H 2 | w 0 * w 1 ^ 2 = 1}
  have hs : Part 0 S := Part.away (isClosed_eq
    ((continuous_apply 0).mul ((continuous_apply 1).pow 2)) continuous_const) (by
      intro w hw h
      change w 0 * w 1 ^ 2 = 1 at hw
      rw [h,zero_mul] at hw
      exact zero_ne_one hw)
  refine A₁.first_trace C₁ hs (fun w hw ↦ ?_) z
  rw [c₁_uv]
  change (w 0 * w 1) ^ 2 = w 0 ↔ w 0 * w 1 ^ 2 = 1
  rw [mul_pow,pow_two,mul_assoc]
  simpa only [mul_one] using (mul_right_inj' hw (b := w 0 * w 1 ^ 2) (c := 1))

end Cusp

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
