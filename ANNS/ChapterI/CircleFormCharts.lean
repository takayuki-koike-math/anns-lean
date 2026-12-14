module

public import ANNS.ChapterI.CircleCotangent
public import ANNS.ChapterI.ManifoldFormOperators

/-! # Angular coordinates of genuine smooth manifold forms on the circle

The adapted chart inverse derivatives agree with the global frame obtained
from the actual covering map. Evaluating any smooth form on that frame
therefore gives a genuine smooth periodic function.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold Classical

namespace ANNS.CircleForms
open CircleSobolev CircleStandard ManifoldSimplexCurrents
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

abbrev Centers := SmoothBundle.AdaptedCenters (E := Fin 1 → ℝ) (Fin 1 → ℂ)
  (Trivial (AddCircle (2*Real.pi)) (Fin 1 → ℂ))

variable (A : Centers)

theorem adapted_inverse (j : A.Index) (y : Fin 1 → ℝ) :
    (A.chart j).symm y=(covering (2*Real.pi)).projection y := by
  change (chartAt (Fin 1 → ℝ) (A.point j)).symm y=_
  exact congrFun ((covering (2*Real.pi)).liftChart_symm _) y

theorem adapted_inverseTangent (j : A.Index) {y : Fin 1 → ℝ} (hy : y ∈ (A.chart j).target) :
    ChartTangentMaps.inverseTangent (A.chart j) y=
      ((covering (2*Real.pi)).tangentFrame ((A.chart j).symm y)).toContinuousLinearMap := by
  rw [A.inverseTangent_eq_symmL j hy]
  apply tangentFrame_symmL
  exact ((A.chart_source j) ▸ (A.chart j).map_target hy).1

def frameEvaluation {p : ℕ} (v : Fin p → (Fin 1 → ℝ)) (η : SmoothForms (m := p) A)
    (x : AddCircle (2*Real.pi)) : ℂ :=
  scalarForm A η x (fun i ↦ (covering (2*Real.pi)).tangentFrame x (v i))

theorem frameEvaluation_coordinate {p : ℕ} (v : Fin p → (Fin 1 → ℝ))
    (η : SmoothForms (m := p) A) (j : A.Index) {y : Fin 1 → ℝ} (hy : y ∈ (A.chart j).target) :
    ManifoldExteriorDerivative.coordinate (A.chart j) (scalarForm A η) y v=
      frameEvaluation A v η ((A.chart j).symm y) := by
  simp only [ManifoldExteriorDerivative.coordinate,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [adapted_inverseTangent A j hy]
  rfl

theorem frameEvaluation_contMDiff {p : ℕ} (v : Fin p → (Fin 1 → ℝ))
    (η : SmoothForms (m := p) A) :
    ContMDiff 𝓘(ℝ,Fin 1 → ℝ) 𝓘(ℝ,ℂ) ∞ (frameEvaluation A v η) := by
  intro x
  obtain ⟨j,hj⟩ := A.modelCover.covers x
  have hs : ContDiffOn ℝ ∞
      (fun y ↦ ManifoldExteriorDerivative.coordinate (A.chart j) (scalarForm A η) y v)
      (A.chart j).target :=
    ((ExteriorPairing.evaluate v).restrictScalars ℝ).contDiff.comp_contDiffOn
      (ManifoldExteriorDerivative.coordinate_smooth A η j)
  have hc := hs.contMDiffOn.comp
    (contMDiffOn_of_mem_maximalAtlas (A.modelCover.chart_smooth j)) (A.chart j).mapsTo
  apply (hc.contMDiffAt ((A.chart j).open_source.mem_nhds hj)).congr_of_eventuallyEq
  filter_upwards [(A.chart j).open_source.mem_nhds hj] with z hz
  change frameEvaluation A v η z=
    ManifoldExteriorDerivative.coordinate (A.chart j) (scalarForm A η) (A.chart j z) v
  rw [frameEvaluation_coordinate A v η j ((A.chart j).map_source hz),(A.chart j).left_inv hz]

def coefficientFunction {p : ℕ} (v : Fin p → (Fin 1 → ℝ)) (η : SmoothForms (m := p) A) : smoothCircle :=
  ⟨⟨frameEvaluation A v η,(frameEvaluation_contMDiff A v η).continuous⟩,
    (contMDiff_iff_periodic_lift (2*Real.pi)).mp (frameEvaluation_contMDiff A v η)⟩

end ANNS.CircleForms
