module

public import ANNS.ChapterIII.NadelEuclidean
public import ANNS.ChapterIII.NadelNearChart

/-! # ANNS III.2.136. Invariance of multiplier integrability under the centered parametrization -/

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


theorem Near.of_model {φ : H (n+1) → EReal} {f : H (n+1) → ℂ}
    (h : Near volume (φ ∘ space (Fin (n+1))) (f ∘ space (Fin (n+1))) 0) :
    Near volume φ f 0 := by
  let e := (space (Fin (n+1))).symm
  let := e.isAddHaarMeasure_map volume
  obtain ⟨U,hx,hU⟩ := h
  have hm : (∫⁻ y in (U : Set _), density (f ∘ e.symm) (φ ∘ e.symm) y
      ∂Measure.map e volume) < ⊤ := by
    rw [Measure.isAddLeftInvariant_eq_smul (Measure.map e volume) volume,
      Measure.restrict_smul,lintegral_smul_measure,ENNReal.smul_def,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hU
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [Measure.restrict_map e.continuous.measurable U.isOpen.measurableSet,
    he.lintegral_map] at hm
  simp only [density,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] at hm
  refine near_iff.mpr ⟨e ⁻¹' (U : Set _), (U.isOpen.preimage e.continuous).mem_nhds ?_, hm⟩
  show e 0 ∈ U
  rwa [map_zero]

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {b : A.Pure k} (g : Fundamental.Metric b) {φ : X → EReal} {f : X → ℂ}

theorem near_parameter :
    Near (dV g) φ f x ↔ Near volume (φ ∘ parameter c) (f ∘ parameter c) 0 := by
  rw [near_in_chart g c.admitted c.mem,c.zero]
  exact ⟨Near.to_model,Near.of_model (φ := φ ∘ c.e.symm) (f := f ∘ c.e.symm)⟩
end Multiplier

end ANNS.ChapterIII.ComplexGeometry
