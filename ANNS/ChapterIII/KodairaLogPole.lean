module

public import ANNS.ChapterIII.KodairaRadial
public import ANNS.ChapterIII.EuclideanOrder

/-! # ANNS III.2.136. Logarithmic singularities modulo continuous terms in (190) -/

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


open NormalCoordinates

def LogPole (j : ℕ) (u : X → ℝ) : Prop :=
  ∃ v : X → ℝ, ContinuousAt v x ∧ ∀ᶠ y in 𝓝 x,
    u y = ((n+1 : ℕ) + (j : ℝ)) * Real.log (radiusSq (c.e y)) + v y

theorem log_of_pole {j : ℕ} {u : X → ℝ} (h : LogPole c j u) :
    BoundedOff ((fun y => (u y : EReal)) ∘ parameter c)
      (ballLog ((n+1 : ℕ) + (j : ℝ))) (fun v ↦ v ≠ 0) := by
  obtain ⟨v,hv,he⟩ := h
  refine ⟨|v x| + 1,?_⟩
  have hw := hv.abs.eventually (Iio_mem_nhds (show |v x| < |v x|+1 by linarith))
  have ht : ∀ᶠ z in 𝓝 (0 : model n), space (Fin (n+1)) z ∈ c.e.target :=
    ((c.e.open_target.preimage (space (Fin (n+1))).continuous).eventually_mem
      (show space (Fin (n+1)) 0 ∈ c.e.target by rw [map_zero];exact c.target))
  filter_upwards [(parameter_tendsto c).eventually he,(parameter_tendsto c).eventually hw,ht]
    with z hz h' h'' _
  refine ⟨u (parameter c z),rfl,?_⟩
  have hi : c.e (parameter c z) = space (Fin (n+1)) z := c.e.right_inv h''
  rw [hz,hi,ballLog,show radiusSq (space (Fin (n+1)) z) = ∑ i, ‖z i‖ ^ 2 from rfl,
    add_sub_cancel_left]
  exact le_of_lt h'

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {b : A.Pure k} (g : Fundamental.Metric b) {φ : X → EReal}


theorem log_stalk {j : ℕ} {u : X → ℝ} (hφ : Admissible (dV g) (fun y => (u y : EReal)))
    (h : LogPole c j u) :
    (ideal A hφ).atPoint x =
      IsLocalRing.maximalIdeal (LocalRing A.object x) ^ (j+1) :=
  chart_formula_190 c g hφ j (log_of_pole c h)
end Multiplier

end ANNS.ChapterIII.ComplexGeometry
