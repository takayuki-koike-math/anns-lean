module

public import ANNSUedaBridge.HermanBranchRepresentatives

/-! # ANNS III.3.11. The single-valued displacement on the exponential cylinder. -/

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
theorem PeriodData.unit_agree (a : PeriodData A d r F J) (i : z ∈ branchRegion A d)
    (j : w ∈ branchRegion A d) (e : periodExp A z = periodExp A w) :
    unitAdvance A d F J z = unitAdvance A d F J w := by
  rcases branch_choices a.long i j e with h|h|h
  · rw [h]
  · subst z
    rw [unitAdvance,unitAdvance,a.advance_shift j i,add_sub_add_right_eq_sub]
  subst w
  rw [unitAdvance,unitAdvance,a.advance_shift i j,add_sub_add_right_eq_sub]

def cylinderStep (A d : ℝ) (F J : ℂ → ℂ) (v : ℂ) :=
  if h : ∃ z ∈ branchRegion A d, periodExp A z = v then unitAdvance A d F J h.choose else 1

theorem PeriodData.step_apply (a : PeriodData A d r F J) (i : z ∈ branchRegion A d) :
    cylinderStep A d F J (periodExp A z) = unitAdvance A d F J z := by
  have l : ∃ w ∈ branchRegion A d, periodExp A w = periodExp A z := ⟨z,i,rfl⟩
  rw [cylinderStep]
  split
  next h => exact a.unit_agree h.choose_spec.1 i h.choose_spec.2
  contradiction

theorem PeriodData.step_bound (a : PeriodData A d r F J) (v : ℂ) :
    ‖cylinderStep A d F J v-1‖ ≤ 1/10000 := by
  rw [cylinderStep]
  split
  next h => exact a.step_size h.choose_spec.1
  norm_num
end Herman
end
end ANNS.ChapterIII.Dynamics
