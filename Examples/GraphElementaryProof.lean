import ANNS.ChapterII.GraphElementary

open Matrix ANNS.ChapterII ANNS.GraphMatrices
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

example {A : Matrix ι ι ℝ} {r : ℝ} (hA : GraphMatrix A) (hr : GreatestEigenvalue A r)
    {x : ι → ℝ} (he : EigenAt A r x) (hx : x ≠ 0) : Positive x ∨ Positive (-x) :=
  mini_exercise_2_3_sign hA hr he hx

example {A : Matrix ι ι ℝ} {r : ℝ} (hA : GraphMatrix A) (hr : GreatestEigenvalue A r) :
    r < 0 ↔ ∃ w, Positive w ∧ Positive (-(A.mulVec w)) :=
  (mini_exercise_2_3_real hA hr).2.2

example (A : Matrix ι ι ℤ) (hA : GraphMatrix (A.map (Int.cast : ℤ → ℝ)))
    (hr : GreatestEigenvalue (A.map (Int.cast : ℤ → ℝ)) 0) :
    ∃ z : ι → ℤ,(∀ i,0 < z i) ∧ A.mulVec z = 0 :=
  (mini_exercise_2_3_integer A hA hr).2.1.mp rfl
