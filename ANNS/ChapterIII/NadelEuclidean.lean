module

public import ANNS.ChapterIII.NadelChartMeasure
public import ANNS.ChapterIII.NadelPositiveDensity

/-! # ANNS III.2.134. Passing from product coordinates to the Euclidean norm on the chart -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier

open PointBlowup Hardy ComplexTangent HodgeVolume
open scoped ContDiff NNReal
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X} {n k : ℕ}
    (c : Center A x n)

theorem Near.to_model {φ : H (n+1) → EReal} {f : H (n+1) → ℂ}
    (h : Near volume φ f 0) :
    Near volume (φ ∘ space (Fin (n+1))) (f ∘ space (Fin (n+1))) 0 := by
  let e := space (Fin (n+1))
  let := e.isAddHaarMeasure_map volume
  obtain ⟨U,hx,hU⟩ := h
  have hm : (∫⁻ y in (U : Set _), density f φ y ∂Measure.map e volume) < ⊤ := by
    rw [Measure.isAddLeftInvariant_eq_smul (Measure.map e volume) volume,
      Measure.restrict_smul,lintegral_smul_measure,ENNReal.smul_def,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hU
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [Measure.restrict_map e.continuous.measurable U.isOpen.measurableSet,
    he.lintegral_map] at hm
  refine near_iff.mpr ⟨e ⁻¹' (U : Set _), (U.isOpen.preimage e.continuous).mem_nhds ?_, hm⟩
  show e 0 ∈ U
  rwa [map_zero]

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
