module

import ANNS.ChapterI.RotateOrbits
import ANNS.ChapterI.RotateGauge

/-! ANNS I.7.29 and I.7.33. The discrete companion and the ordinary line. -/

noncomputable section
open ANNS

open ANNS.AlgebraicTopology ANNS.AlgebraicTopology.CircleSuspension
open ANNS.CousinData.Flat

example (θ : ℝ) : restriction θ 0 = ⇑(zeroSection θ) := example_7_29_zero θ

example (q : ℚ) (z : ℂ) (hz : z ≠ 0) (x : Circle) :
    Nat.card {v : Leaf q z // restriction q z v = x} = orderOf (circleCover q) :=
  (example_7_29_rational q hz ⟨q,rfl⟩).2.2.2.2.2 x

example (θ : ℝ) (h : ¬ ∃ q : ℚ, θ = q) (z : ℂ) (hz : z ≠ 0) :
    ∃ e : Leaf θ z ≃ₜ ℝ, restriction θ z = circleCover ∘ e :=
  (example_7_29_irrational θ hz h).1

example (θ φ : ℝ) :
    (line θ).Isomorphic (line φ) ↔ ∃ k : ℤ, θ = φ + k :=
  (remark_7_33_flat θ φ).trans (circleCover_eq_iff θ φ)

example :
    (line 0).space.atlas.Isomorphic (line (1/2)).space.atlas ∧
      ¬ (line 0).Isomorphic (line (1/2)) := remark_7_33_strict
