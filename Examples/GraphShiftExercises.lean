module

import ANNS

noncomputable section

open Matrix ANNS.GraphMatrices ANNS.ChapterII

-- Negative diagonal entries are permitted; the explicit shift here is five.
example : positiveDiagonalShift (!![-2, 1; 1, -2] : Matrix (Fin 2) (Fin 2) ℝ) = 5 := by
  norm_num [positiveDiagonalShift, Fin.sum_univ_two]

example {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : GraphMatrix A) {lam : ℝ}
    (hlam : GreatestEigenvalue A lam) {v : ι → ℝ}
    (he : EigenAt A lam v) (hv : v ≠ 0) : Positive v ∨ Positive (-v) :=
  mini_exercise_2_4_sign hA hlam he hv

-- The zero-eigenvalue case returns an actual positive integer kernel vector.
example {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℤ) (hA : GraphMatrix (A.map (Int.cast : ℤ → ℝ)))
    (hzero : GreatestEigenvalue (A.map (Int.cast : ℤ → ℝ)) 0) :
    ∃ z : ι → ℤ, (∀ i, 0 < z i) ∧ A.mulVec z = 0 :=
  (mini_exercise_2_4_integer A hA hzero).2.1.mp rfl
