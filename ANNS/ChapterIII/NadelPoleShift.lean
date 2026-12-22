module

public import ANNS.ChapterIII.NadelWeightedSolution

/-! # ANNS III.2.134. The logarithmic perturbation is continuous away from the pole -/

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

def jetShift (d : ℕ) (y : X) : ℝ := pole d (coordinates c y) + ‖coordinates c y‖ ^ 2

theorem jetWeight_eq (φ : X → EReal) (d : ℕ) (y : X) :
    jetWeight c φ d y = φ y + (jetShift c d y : EReal) := by
  rw [jetWeight,jetShift,add_assoc,EReal.coe_add]

theorem coordinates_ne (hs : ∀ y,y ∈ c.e.source) {y : X} (hy : y ≠ x) :
    coordinates c y ≠ 0 := by
  intro h
  exact hy ((parameters_inv c (hs y)).symm.trans
    ((congrArg (parameter c) (h.trans (coordinates_center c).symm)).trans (parameters_inv c (hs x))))

theorem coordinates_continuous (hs : ∀ y,y ∈ c.e.source) : Continuous (coordinates c) :=
  (space (Fin (n+1))).symm.continuous.comp
    (continuous_iff_continuousAt.mpr fun y ↦ c.e.continuousAt (hs y))

theorem pole_norm (d : ℕ) (z : model n) :
    pole d z = ((n+1+d : ℕ) : ℝ) * Real.log (‖z‖ ^ 2) := by
  rw [pole,ballLog,Fintype.card_fin,EuclideanSpace.norm_sq_eq]

theorem jetShift_continuous (hs : ∀ y,y ∈ c.e.source) (d : ℕ)
    {K : Set X} (hk : x ∉ K) : ContinuousOn (jetShift c d) K := by
  have he : jetShift c d = fun y ↦ ((n+1+d : ℕ) : ℝ) * Real.log (‖coordinates c y‖ ^ 2) +
      ‖coordinates c y‖ ^ 2 := by funext y; rw [jetShift,pole_norm]
  rw [he]
  intro y hy
  have hc := ((coordinates_continuous c hs).norm.pow 2).continuousAt (x := y)
  have hn := coordinates_ne c hs (show y ≠ x from fun h ↦ hk (h ▸ hy))
  exact ((continuousAt_const.mul (hc.log (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)))).add
    hc).continuousWithinAt

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
