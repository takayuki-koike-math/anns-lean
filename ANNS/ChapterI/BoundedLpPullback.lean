module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! # Bounded pullback of actual Lp classes

A measurable map whose pushforward is dominated by a finite multiple of
the target measure induces a continuous real-linear pullback. The map is
identified with composition of almost-everywhere representatives.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Function
open scoped ENNReal

namespace ANNS.BoundedLpPullback

variable {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure X} {ν : Measure Y} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {q : X → Y} (hq : Measurable q) {C : ℝ≥0∞} (hC : C ≠ ∞) (h : μ.map q ≤ C • ν)

def map : Lp F p ν →L[ℝ] Lp F p μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ q (show MeasurePreserving q μ (μ.map q) from ⟨hq,rfl⟩)).toContinuousLinearMap.comp
    (Lp.LpToLpOfMeasureLeSMul hC h)

theorem coe_map (u : Lp F p ν) : (map hq hC h u : X → F)=ᵐ[μ] (u : Y → F) ∘ q := by
  have hq' : MeasurePreserving q μ (μ.map q) := ⟨hq,rfl⟩
  have h₁ := Lp.coeFn_compMeasurePreserving (Lp.LpToLpOfMeasureLeSMul hC h u) hq'
  have h₂ := Lp.coeFn_LpToLpOfMeasureLeSMul hC h u
  exact h₁.trans (h₂.comp_tendsto hq'.quasiMeasurePreserving.tendsto_ae)

end ANNS.BoundedLpPullback
