module

public import ANNSUedaBridge.HermanBranchAdvance

/-! # ANNS III.3.11. Translation at both representatives, including periods close to one. -/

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
theorem branch_width (p : 1 < A) (h : z ∈ branchRegion A d) :
    -1/100 < z.re ∧ z.re-A < 1/100 := by
  rcases h with h|h
  · exact ⟨h.1,by linarith [h.2.1]⟩
  exact ⟨by linarith [h.1],h.2.1⟩

theorem PeriodData.advance_shift (a : PeriodData A d r F J) (i : z ∈ branchRegion A d)
    (j : z+A ∈ branchRegion A d) :
    advanceAt A d F J (z+A) = advanceAt A d F J z + A := by
  have t : z+A ∈ crossingRegion A d := by
    rcases j with j|j
    · have u := j.2.1
      rw [add_re,ofReal_re] at u
      linarith [(branch_width a.long i).1]
    exact j
  have h : z ∈ straightRegion A d := by
    rcases i with i|i
    · exact i
    exact short_period_overlap a.long i t
  rw [a.advance_cross t,advance_straight h,a.offset h t]

def unitAdvance (A d : ℝ) (F J : ℂ → ℂ) (z : ℂ) := advanceAt A d F J z - z

theorem PeriodData.step_size (a : PeriodData A d r F J) (i : z ∈ branchRegion A d) :
    ‖unitAdvance A d F J z - 1‖ ≤ 1/10000 := by
  rw [unitAdvance,sub_sub]
  rcases i with h|h
  · rw [advance_straight h]
    exact a.straight_size h
  rw [a.advance_cross h]
  exact a.crossing_size h
end Herman
end
end ANNS.ChapterIII.Dynamics
