module

public import ANNS.ChapterIII.NadelEuclidean

/-! # ANNS III.2.134. Local Lebesgue integrability from a finite Hermitian mass -/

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
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {b : A.Pure k} (g : Fundamental.Metric b) {φ : X → EReal}

theorem near_chart (hs : ∀ y, y ∈ c.e.source) {f : X → ℂ}
    (h : FiniteMass (dV g) φ f) :
    Near volume (φ ∘ parameter c) (f ∘ parameter c) 0 := by
  have he : Continuous c.e := continuous_iff_continuousAt.mpr fun y ↦ c.e.continuousAt (hs y)
  have hi : FiniteMass ((dV g).map c.e) (φ ∘ c.e.symm) (f ∘ c.e.symm) := by
    refine lt_of_le_of_lt (lintegral_map_le _ he.aemeasurable) ?_
    simpa only [density,Function.comp_apply,c.e.left_inv (hs _)] using
      (show (∫⁻ y, density f φ y ∂dV g) < ⊤ from h)
  rw [chart_measure c g hs] at hi
  have h0 := (hi.near 0).unrestrict (c.e.open_target.mem_nhds c.target)
  have hc := (factor_smooth g c.admitted).continuousOn.continuousAt
    (c.e.open_target.mem_nhds c.target)
  exact (h0.of_positive_density hc (factor_pos g c.admitted c.target)).to_model

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
