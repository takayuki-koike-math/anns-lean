module

public import ANNSUedaBridge.HermanFractionImage

/-! # ANNS III.3.11. Exact angular multiplier over every valid representative. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem PeriodData.factor_value (h : PeriodData A d r F J) (i : z ∈ branchRegion A d)
    (e : w = discShift (markRadius A d) (periodExp A z))
    (t : 1 - (markRadius A d:ℂ)*periodExp A z ≠ 0) :
    stepFactor A d F J w * periodExp A z = periodExp A (advanceAt A d F J z) := by
  have b := (discBack_apply h.den_ne t).2
  rw [stepFactor,e,b,h.step_apply i,← periodExp_add,unitAdvance,sub_add_cancel]

theorem PeriodData.ratio_step (h : PeriodData A d r F J) (i : z ∈ branchRegion A d)
    (j : InAnnulus r w) (e : w = discShift (markRadius A d) (periodExp A z))
    (t : 1 - (markRadius A d:ℂ)*periodExp A z ≠ 0) :
    rotationRatio A d F J w * w = discShift (markRadius A d) (periodExp A (advanceAt A d F J z)) := by
  rw [h.ratio_image j e t,h.factor_value i e t]
end Herman
end
end ANNS.ChapterIII.Dynamics
