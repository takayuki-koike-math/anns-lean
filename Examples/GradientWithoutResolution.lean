import ANNS.ChapterIII.GradientWithoutResolution

open Filter Set ANNS.ChapterIII GradientGraph
open scoped Topology

variable {m : ℕ}

example {Ω : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (ho : IsOpen Ω) (hf : AnalyticOnNhd ℝ f Ω)
    {a : EuclideanSpace ℝ (Fin m)} (ha : a ∈ Ω) :
    ∃ U : Set (EuclideanSpace ℝ (Fin m)), IsOpen U ∧ a ∈ U ∧ U ⊆ Ω ∧
      ∃ c > (0 : ℝ), ∃ θ ∈ Ioo (0 : ℝ) 1,
        ∀ x ∈ U, c * |f x - f a| ^ θ ≤ ‖fderiv ℝ f x‖ :=
  theorem_2_57 ho hf ha

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} {a : E} {f : E → ℝ} (ha : Ω ∈ 𝓝 a)
    (hf : AnalyticAt ℝ f a) : Gradient.Inequality f a Ω :=
  formula_164 ha hf
