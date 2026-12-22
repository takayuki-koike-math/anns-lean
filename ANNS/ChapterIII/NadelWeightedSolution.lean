module

public import ANNS.ChapterIII.NadelChartNear
public import ANNS.ChapterIII.NadelCorrection

/-! # ANNS III.2.134. Both estimates from the single pole-weighted equation on a bounded chart -/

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

open CauchyRiemann

def BoundedChart : Prop := ∃ R : ℝ, ∀ z ∈ imageOpen c, ‖z‖ ^ 2 ≤ R

/-- The integral weight away from the center. The value of the logarithm at zero
is irrelevant for the integral with respect to a smooth volume in positive dimension. -/
def jetWeight (φ : X → EReal) (d : ℕ) (y : X) : EReal :=
  φ y + (pole d (coordinates c y) : EReal) + ((‖coordinates c y‖ ^ 2 : ℝ) : EReal)

theorem pole_le (d : ℕ) (z : model n) :
    pole d z ≤ ((Fintype.card (Fin (n+1)) + d : ℕ) : ℝ) * ‖z‖ ^ 2 := by
  unfold pole ballLog
  rw [EuclideanSpace.norm_sq_eq]
  exact mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {b : A.Pure k} (g : Fundamental.Metric b) {φ : X → EReal}

theorem corrects_of_weighted (hs : ∀ y, y ∈ c.e.source) (hb : BoundedChart c)
    {w v : X → ℂ} {d : ℕ}
    (he : WeakSolution (imageOpen c) ((w - v) ∘ parameter c))
    (h : FiniteMass (dV g) (jetWeight c φ d) v) : Corrects c g φ d w v := by
  obtain ⟨R,hR⟩ := hb
  have hi : FiniteMass (dV g)
      (fun y ↦ φ y + (pole d (coordinates c y) : EReal)) v :=
    FiniteMass.weaken (u := fun y ↦ ‖coordinates c y‖ ^ 2) h
      (Eventually.of_forall fun y ↦ hR _ (in_image c (hs y)))
  refine ⟨he,hi.weaken (u := fun y ↦ pole d (coordinates c y))
    (C := ((Fintype.card (Fin (n+1)) + d : ℕ) : ℝ) * R) ?_,?_⟩
  · exact Eventually.of_forall fun y ↦ (pole_le d _).trans
      (mul_le_mul_of_nonneg_left (hR _ (in_image c (hs y))) (by positivity))
  apply (near_chart c g hs hi).dominate (C := 1)
  filter_upwards [(imageOpen c).isOpen.mem_nhds (origin_mem c)] with z hz
  simp only [density,poleWeight,Function.comp_apply,coordinates_inv c hz,
    ENNReal.ofReal_one,one_mul,le_refl]

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
