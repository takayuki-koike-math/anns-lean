import ANNS.ChapterIII.GradientFromResolution

open CategoryTheory TopologicalSpace ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry AnalyticGeometry AnalyticGeometry.Resolution

open ANNS.ChapterIII
open scoped Topology

example (p : PrincipalizationInput) (n : ℕ) : Gradient.PrincipalResolution n :=
  GradientBridge.principal_resolution p n

example (p : PrincipalizationInput) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Set E} {a : E} {f : E → ℝ}
    (ha : Ω ∈ 𝓝 a) (hf : AnalyticAt ℝ f a) : Gradient.Inequality f a Ω :=
  GradientBridge.gradient_inequality p ha hf

example {Ω : Set ℝ} {a : ℝ} {f : ℝ → ℝ} (ha : Ω ∈ 𝓝 a) (hf : AnalyticAt ℝ f a) :
    Gradient.Inequality f a Ω := Gradient.real_line ha hf
