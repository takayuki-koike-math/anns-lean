import ANNS.ChapterIII.CuspBlowups

open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry AnalyticGeometry.Principal AnalyticGeometry.Crossings
open AnalyticGeometry.Resolution AnalyticGeometry.Surface
open AnalyticGeometry.Surface.Cusp

attribute [local instance] PointBlowup.Center.separated PointBlowup.Center.countable

example : ¬NormalAt A₀.up.object S₁ A₁.origin := tangency_not_normal
example : ¬NormalAt A₁.up.object S₂ A₂.origin := triple_not_normal

example : pull₃ D₀ = single C₃ + (2 : ℤ) • single E₁ + (3 : ℤ) • single E₂ +
    (6 : ℤ) • single E₃ := formula_169

example (p : A₂.center.space) : p ∈ C₃.val ∧ p ∈ E₃.val ↔ p = q₁ := meet_one p

example : push ⟨single C₃,strict_admitted⟩ = D₀ := push_cusp

example : HasSNC D₃ := snc

example : LogResolution idealF π₃ := example_2_73
