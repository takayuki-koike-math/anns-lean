module

public import ANNS.ChapterI.MultiIndexPartials

/-! # Canonical partial derivatives depend only on the germ

This locality statement needs no smoothness premise; it is inherited from
mathlib's total Frechet derivative at each recursive step.
-/

@[expose] public section
noncomputable section
open Set Filter Topology

namespace ANNS.SmoothPartials

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem word_congr_on {U : Set E} (hU : IsOpen U) {f g : E → F} (he : EqOn f g U)
    (w : List E) : EqOn (word w f) (word w g) U := by
  induction w with
  | nil => exact he
  | cons v w ih =>
    intro x hx
    exact congrArg (fun L : E →L[ℝ] F ↦ L v)
      ((ih.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq)

theorem partial_congr_on {n m : ℕ} (b : Fin n → E) (α : MultiIndex n m)
    {U : Set E} (hU : IsOpen U) {f g : E → F} (he : EqOn f g U) :
    EqOn (coordinatePartial b α f) (coordinatePartial b α g) U :=
  word_congr_on hU he _

end ANNS.SmoothPartials
