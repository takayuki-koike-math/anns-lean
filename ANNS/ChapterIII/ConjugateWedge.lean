module

public import ANNS.ChapterI.ScalarExteriorProduct
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # ANNS III.1.2. Conjugating a current induced by a smooth form -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.FormConjugation

open Complex
open scoped ComplexConjugate Classical

open MeasureTheory ExteriorPairing ScalarExteriorProduct
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}

abbrev FormC (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℕ) :=
  Form E ℂ (Fin p)

def bar (a : FormC E p) : FormC E p :=
  Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap a

@[simp] theorem bar_apply (a : FormC E p) (v : Fin p → E) : bar a v = conj (a v) := rfl

@[simp] theorem bar_bar (a : FormC E p) : bar (bar a) = a := by
  exact ContinuousAlternatingMap.ext (fun _ ↦ conj_conj _)

theorem bar_wedge (a : FormC E p) (b : FormC E q) :
    bar (ScalarExteriorProduct.wedge a b) = ScalarExteriorProduct.wedge (bar a) (bar b) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [bar_apply,ScalarExteriorProduct.wedge_apply,ScalarExteriorProduct.wedge_apply,map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp [Units.smul_def]

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (frame : X → Fin (p+q) → E)

/-- Evaluate the current of a form on test forms in oriented coordinates. -/
def induced (a : X → FormC E p) (b : X → FormC E q) : ℂ :=
  ∫ x, ScalarExteriorProduct.wedge (a x) (b x) (frame x) ∂μ

def conjugate (T : (X → FormC E q) → ℂ) (b : X → FormC E q) : ℂ :=
  conj (T (bar ∘ b))

/-- This identity holds before imposing the bidegrees, regularity and support conditions. -/
theorem mini_exercise_1_2 (a : X → FormC E p) :
    conjugate (induced μ frame a) = induced μ frame (bar ∘ a) := by
  funext b
  rw [conjugate,induced,← integral_conj,induced]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Function.comp_apply,← bar_apply,bar_wedge,bar_bar]

end ANNS.ChapterIII.FormConjugation
