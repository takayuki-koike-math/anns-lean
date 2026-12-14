module

public import ANNS.ChapterI.TorusMollifierConvergence
public import ANNS.ChapterI.CircleDerivativeAverages

/-! Actual torus L² convergence and preservation of circle weak derivative graphs. -/

@[expose] public section
noncomputable section
open Set Function Filter Topology MeasureTheory

namespace ANNS.Examples.TorusMollification

example (n : ℕ) (θ : ℕ → (Fin n → ℝ) → ℝ)
    (hc : ∀ j,Continuous (θ j)) (hk : ∀ j,HasCompactSupport (θ j))
    (hn : ∀ j y,0 ≤ θ j y) (hm : ∀ j,∫ y,θ j y=1)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hs : ∀ j y,θ j y ≠ 0 → ‖y‖ ≤ r j) (u : TorusL2.Space n) :
    Tendsto (fun j ↦ TorusL2.mollify n (θ j) u) atTop (𝓝 u) :=
  TorusL2.mollify_tendsto n θ hc hk hn hm atTop r hr hs u

open CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

example (ν : ℕ → Measure (AddCircle (2*Real.pi))) [∀ j,IsProbabilityMeasure (ν j)]
    (hc : ConcentratingAverages.ConcentratesAt ν atTop 0)
    {m : ℕ} {u v : CircleL2} (h : HasWeakCircleDerivative m u v) :
    (∀ j,HasWeakCircleDerivative m (L2Translations.averageCLM AddCircle.haarAddCircle (ν j) u)
      (L2Translations.averageCLM AddCircle.haarAddCircle (ν j) v)) ∧
    Tendsto (fun j ↦ (L2Translations.averageCLM AddCircle.haarAddCircle (ν j) u,
      L2Translations.averageCLM AddCircle.haarAddCircle (ν j) v)) atTop (𝓝 (u,v)) :=
  weakCircleDerivative_average_tendsto ν atTop hc h

end ANNS.Examples.TorusMollification
