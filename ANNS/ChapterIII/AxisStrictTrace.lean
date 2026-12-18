module

public import ANNS.ChapterIII.PanelGraph

/-! # ANNS III.2.73. Strict transform of each coordinate axis in the two blow-up charts. -/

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

namespace Panel

open Principal Cartier Cartier.Pullback LocalEquation Fractions Twist Along
open ANNS.ChapterIII.VanishingOrder
open scoped ENat

variable (a : Panel M) [T2Space X] [SecondCountableTopology X]

variable {P : Weil.Component M.object}

theorem lift_x (h : ∀ z : H 2, a.loc z ∈ P.val ↔ z 0 = 0) (z : H 2) :
    a.first.loc z ∉ (a.lift P).val ∧
      (a.second.loc z ∈ (a.lift P).val ↔ z 0 = 0) := by
  constructor
  · refine (a.first_trace P (none_part 0) (fun w hw ↦ ?_) z).mp
    rw [h]
    exact iff_of_false hw id
  apply a.second_trace P (vertical 0)
  intro w hw
  rw [h]
  exact mul_eq_zero.trans (or_iff_left hw)

theorem lift_y (h : ∀ z : H 2, a.loc z ∈ P.val ↔ z 1 = 0) (z : H 2) :
    (a.first.loc z ∈ (a.lift P).val ↔ z 1 = 0) ∧ a.second.loc z ∉ (a.lift P).val := by
  constructor
  · refine a.first_trace P (horizontal 0) (fun w hw ↦ ?_) z
    rw [h]
    exact mul_eq_zero.trans (or_iff_right hw)
  refine (a.second_trace P (none_part 1) (fun w hw ↦ ?_) z).mp
  rw [h]
  exact iff_of_false hw id

theorem lift_diagonal (h : ∀ z : H 2, a.loc z ∈ P.val ↔ z 1 = z 0) (z : H 2) :
    (a.first.loc z ∈ (a.lift P).val ↔ z 1 = 1) ∧
      (a.second.loc z ∈ (a.lift P).val ↔ z 0 = 1) := by
  constructor
  · refine a.first_trace P (horizontal 1) (fun w hw ↦ ?_) z
    rw [h]
    change w 0 * w 1 = w 0 ↔ w 1 = 1
    simpa only [mul_one] using (mul_right_inj' hw (b := w 1) (c := 1))
  refine a.second_trace P (vertical 1) (fun w hw ↦ ?_) z
  rw [h]
  change w 1 = w 0 * w 1 ↔ w 0 = 1
  rw [eq_comm]
  simpa only [one_mul] using (mul_left_inj' hw (a := w 0) (b := 1))

end Panel

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
