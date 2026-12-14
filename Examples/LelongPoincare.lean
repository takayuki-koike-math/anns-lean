import ANNS.ChapterI.LelongPoincare

/-! Equation (58) holds on arbitrary open connected domains. -/
open ANNS.OneVariable TopologicalSpace MeasureTheory Real
open scoped Laplacian ContDiff

variable {Ω : Opens ℂ} {f : ℂ → ℂ} {p : ℂ}

example (hf : AnalyticOnNhd ℂ f Ω) (hΩ : IsConnected (Ω : Set ℂ))
    (hp : p ∈ Ω) (hn : f p ≠ 0) :
    lelongPoincare Ω f = divisorCurrent hf hΩ hp hn :=
  mini_exercise_9_5 hf hΩ hp hn

example (φ : Test Ω) (c : ℂ) :
    (∫ z, Real.log (‖z-c‖^2) • Δ (⇑φ) z) = (4*π) • φ c :=
  Radial.fundamental_solution φ.contDiff φ.hasCompactSupport c

example (φ : Test Ω) (z : ℂ) : dz (dbar φ) z = (4 : ℂ)⁻¹ * Δ (⇑φ) z :=
  wirtinger φ z
