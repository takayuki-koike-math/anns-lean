module

public import ANNS.ChapterIII.NadelCurrentLimit
public import ANNS.ChapterIII.NadelSingularChart

/-! # ANNS III.2.134. The local regularization input and the distributional lower bound are conclusions -/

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

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge CauchyRiemann
open Bundle
variable {V : X → Type} [∀ y,AddCommGroup (V y)] [∀ y,Module ℂ (V y)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
open Bidegree Bidegree.WithFrame DisplayProbe
open scoped TensorProduct
open HodgeVolume Atlas Atlas.Pure
open OneOne Bidegree.FiberHodge
open scoped ComplexOrder
open Matrix
variable {b : A.Pure n} (g : Fundamental.Metric b)
    {d : OpenPartialHomeomorph X (H n)} (hd : A.Admits ⟨n,d⟩)
    (hs : ∀ y,y ∈ d.source) (e : P.Frame ⊤)

open Plurisubharmonic
variable {f : H n → ℝ} {w : H n → WithBot ℝ} {F : ℕ → H n → ℝ}
    (hu : Representation.RepOn d.target f w)

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

theorem from_chart_weight :
    (from_chart hd hs e hu).weight (P.display ⟨n,d⟩ hd e) =ᵐ[dV g] f ∘ d := by
  have hc : Continuous d := continuous_iff_continuousAt.mpr fun y ↦ d.continuousAt (hs y)
  filter_upwards [ae_of_ae_map hc.aemeasurable ((chart_ac g hd hs).ae_le hu.ae)] with y hy
  change Plurisubharmonic.realValue (w ∘ d) y +
    (chartLine (P.display ⟨n,d⟩ hd e) (global_display hd hs e) (fun _ ↦ 0)
      contDiffOn_const).weight _ y = f (d y)
  rw [chart_weight,add_zero]
  change (w (d y)).unbotD 0 = _
  rw [hy]
  rfl

theorem from_chart_lower
    (hF : Representation.Regularizes d.target f w (fun v ↦ (OneOne.h (1:Mat n) v v).re) F) :
    SingularLower g (from_chart hd hs e hu) (lowerScale g d) ∧
    RegularizationInput g (from_chart hd hs e hu) (lowerScale g d) := by
  have ha := chart_regularization g hd hs e (from_chart_weight g hd hs e hu) hF
  refine ⟨lower_of_monotone g (lowerScale_continuous g hd hs) (fun y ↦ (lowerScale_pos g d y).le)
      ha.increases ?_,fun _ _ _ _ _ ↦ ⟨_,_,ha⟩⟩
  intro j
  have hi := ha.lower j
  rw [show (fun _ : X ↦ (0 : ℝ)) = 0 from rfl,sub_zero] at hi
  exact hi

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
