module

import ANNS.ChapterI.SphereDimension

/-! Invariance of dimension for spaces and normed vector spaces. -/

noncomputable section
open ANNS

example {n m : ℕ} (e : (Fin n → ℝ) ≃ₜ (Fin m → ℝ)) : n = m :=
  Spheres.mini_exercise_7_18 e

example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ₜ F) : Module.finrank ℝ E = Module.finrank ℝ F :=
  Spheres.finrank_eq_of_homeomorph e
