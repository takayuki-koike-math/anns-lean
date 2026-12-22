module

public import ANNSUedaBridge.HermanBranchCover

/-! # ANNS III.3.11. A missing representative is close to one of the two exceptional heights. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem missing_position (i : 0 ≤ z.re) (j : z.re < A) (h : z ∉ branchRegion A d) :
    A-3 ≤ z.re ∧ d-4 ≤ |z.im| ∧ |z.im| ≤ d+4 := by
  have p : z ∉ outerBands d := by
    intro u
    rcases lt_or_ge (z.re-A) (-1+1/100) with q|q
    · exact h (Or.inl ⟨by linarith,q,Or.inl u⟩)
    exact h (Or.inr ⟨by linarith,by linarith,u⟩)
  refine ⟨?_,not_lt.mp (fun l => p (Or.inl l)),not_lt.mp (fun l => p (Or.inr l))⟩
  by_contra! m
  exact h (Or.inl ⟨by linarith,by linarith,Or.inr (by linarith)⟩)

theorem missing_near (i : 0 ≤ z.re) (j : z.re < A) (h : z ∉ branchRegion A d) :
    ‖(z-A)-d*I‖ ≤ 7 ∨ ‖-(z-A)-d*I‖ ≤ 7 := by
  obtain ⟨a,b,c⟩ := missing_position i j h
  have l : |z.re-A| ≤ 3 := by exact abs_le.mpr (by constructor <;> linarith)
  rcases le_total 0 z.im with p|p
  · left
    rw [abs_of_nonneg p] at b c
    apply (norm_le_abs_re_add_abs_im _).trans
    simp
    linarith [show |z.im-d| ≤ 4 from abs_le.mpr (by constructor <;> linarith)]
  right
  rw [abs_of_nonpos p] at b c
  apply (norm_le_abs_re_add_abs_im _).trans
  simp
  rw [abs_sub_comm A]
  linarith [show |-z.im-d| ≤ 4 from abs_le.mpr (by constructor <;> linarith)]
end Herman
end
end ANNS.ChapterIII.Dynamics
