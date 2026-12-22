module

public import ANNS.ChapterIII.NemirovskiCollar

/-! # ANNS III.2.191. A two-sided smooth cutoff with a uniform bound for the derivative multiplied by the distance in level space. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1540000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Set Filter Function
open scoped ContDiff Topology
variable {X : Type} [TopologicalSpace X] {ψ g : X → ℝ} {x y : X} {a b t : ℝ}
variable {V W U K M : Set X}
open Real (smoothTransition)
open MeasureTheory
variable {s r C : ℝ} {n : ℕ}

theorem transition_smooth : ContDiff ℝ ∞ smoothTransition :=
  Real.smoothTransition.contDiff (n := ⊤)

theorem continuous_derivative {u : ℝ → ℝ} (h : ContDiff ℝ ∞ u) : Continuous (deriv u) :=
  ((contDiff_succ_iff_deriv (n := 0)).mp (h.of_le (by simp))).2.2.continuous

theorem transition_left (h : s ≤ 0) : deriv smoothTransition s = 0 :=
  IsLocalMin.deriv_eq_zero (show IsLocalMin smoothTransition s from
    Eventually.of_forall (fun x => (Real.smoothTransition.zero_of_nonpos h).le.trans
      (Real.smoothTransition.nonneg x)))

theorem transition_right (h : 1 ≤ s) : deriv smoothTransition s = 0 :=
  IsLocalMax.deriv_eq_zero (show IsLocalMax smoothTransition s from
    Eventually.of_forall (fun x => (Real.smoothTransition.le_one x).trans
      (Real.smoothTransition.one_of_one_le h).ge))

theorem transition_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ s : ℝ, |s * deriv smoothTransition s| ≤ C := by
  obtain ⟨q,b⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_id.mul (continuous_derivative transition_smooth)).continuousOn
  refine ⟨max q 0,le_max_right _ _,fun s => ?_⟩
  rcases le_total s 0 with z|z
  · rw [transition_left z,mul_zero,abs_zero]
    exact le_max_right _ _
  rcases le_total 1 s with h|h
  · rw [transition_right h,mul_zero,abs_zero]
    exact le_max_right _ _
  exact (b s ⟨z,h⟩).trans (le_max_left _ _)

def lower (a t : ℝ) : ℝ := (t + a) * smoothTransition (t + a)
def upper (n : ℕ) (t : ℝ) : ℝ := smoothTransition (-(n:ℝ) * t)
def weight (a : ℝ) (n : ℕ) (t : ℝ) := lower a t * upper n t

theorem lower_smooth (a : ℝ) : ContDiff ℝ ∞ (lower a) := by
  have p : ContDiff ℝ ∞ (fun t : ℝ => t + a) := contDiff_id.add contDiff_const
  exact p.mul (transition_smooth.comp p)

theorem upper_smooth (n : ℕ) : ContDiff ℝ ∞ (upper n) :=
  transition_smooth.comp (contDiff_const.mul contDiff_id)

theorem weight_smooth (a : ℝ) (n : ℕ) : ContDiff ℝ ∞ (weight a n) :=
  (lower_smooth a).mul (upper_smooth n)

end ANNS.ChapterIII.Nemirovski
