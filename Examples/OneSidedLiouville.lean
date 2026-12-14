module

import ANNS.ChapterI.PositiveHarmonic

/-! ANNS I.9.3. Liouville's theorem for a harmonic function bounded below. -/

noncomputable section
open ANNS

open InnerProductSpace

example (h : ℂ → ℝ) (hh : HarmonicOnNhd h Set.univ) (hp : ∀ z,0 < h z) :
    ∃ a : ℝ,0 < a ∧ ∀ z,h z = a := OneVariable.mini_exercise_9_3 hh hp

example (h : ℂ → ℝ) (hh : HarmonicOnNhd h Set.univ) {b : ℝ}
    (hb : ∀ z,b ≤ h z) (z : ℂ) : h z = h 0 := OneVariable.harmonic_lower_bound hh hb _ _
