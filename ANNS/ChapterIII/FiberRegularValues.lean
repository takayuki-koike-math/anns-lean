module

public import ANNS.ChapterIII.AreaFormula

/-! # ANNS III.2.99. Sard's lemma and avoidance of a prescribed null set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Slicing

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Classical ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {s : Set E} {F : E → E} {v : E → ℂ}


theorem regular_values (μ : Measure E) [μ.IsAddHaarMeasure]
    (hf : ∀ z ∈ s,ContDiffAt ℝ 1 F z) {P : E → Prop}
    (hp : ∀ᵐ z ∂μ,z ∈ s → P z) :
    ∀ᵐ y ∂μ,∀ z ∈ s,F z = y → P z ∧ (fderiv ℝ F z).det ≠ 0 := by
  let t := {z | z ∈ s ∧ ¬ P z}
  have hn : μ t = 0 := by
    apply measure_mono_null _ (ae_iff.mp hp)
    intro z hz e
    exact hz.2 (e hz.1)
  have hc := ignored μ hf (t := {z | (fderiv ℝ F z).det ≠ 0})
    (fun z _ h ↦ not_ne_iff.mp h)
  have hi := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
    (show DifferentiableOn ℝ F t from fun z hz ↦
      ((hf z hz.1).differentiableAt one_ne_zero).differentiableWithinAt) hn
  filter_upwards [hc,ae_iff.mpr (show μ {y | ¬ y ∉ F '' t} = 0 by simp only [not_not]; exact hi)] with y hy he
  exact fun z hz h ↦ ⟨Classical.byContradiction fun hp ↦ he ⟨z,⟨hz,hp⟩,h⟩,hy z hz h⟩

end ANNS.ChapterIII.Slicing
