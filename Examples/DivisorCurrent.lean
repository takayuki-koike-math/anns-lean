module

import ANNS.ChapterI.SubharmonicCurrent

/-! ANNS I.9.5. Subharmonicity and the right-hand side of (58). -/

noncomputable section
open ANNS

open TopologicalSpace OneVariable

variable {Ω : Opens ℂ} (f : ℂ → ℂ)

example (hf : DifferentiableOn ℂ f Ω) :
    SubharmonicOn (logSq f) Ω := mini_exercise_9_5_subharmonic Ω.isOpen hf

example (hf : AnalyticOnNhd ℂ f Ω) (hΩ : IsConnected (Ω : Set ℂ))
    (p : ℂ) (hp : p ∈ Ω) (hn : f p ≠ 0) (φ : TestFunction Ω ℂ ⊤) :
    divisorCurrent hf hΩ hp hn φ = ∑' x,(OneVariable.multiplicity f x : ℂ) * φ x :=
  divisorCurrent_apply hf hΩ hp hn φ
