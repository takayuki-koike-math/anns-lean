module

public import ANNSUedaBridge.HermanFractionFixed

/-! # ANNS III.3.11. The new angular lift is univalent on the requested band. -/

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
theorem PeriodData.lift_signal (a : PeriodData A d r F J) :
    Signal (motion (quotientLift A d F J) A⁻¹) (r+2) 1 := by
  refine ⟨by linarith [a.wide],?_,?_,?_⟩
  · intro z i
    have t : z ∈ strip (r+3) := lt_of_le_of_lt (show |z.im| ≤ r+2 from i) (by linarith)
    exact (a.lift_reg t).sub (analyticAt_id.add analyticAt_const)
  · intro z _
    rw [motion,quotientLift_period,motion]
    abel
  intro z i
  exact (a.lift_near (band_mono (by linarith) i)).trans (by norm_num)

theorem PeriodData.lift_univalent (a : PeriodData A d r F J) :
    InjOn (quotientLift A d F J) (band r) := motion_injective a.lift_signal

theorem PeriodData.lift_bounded (a : PeriodData A d r F J)
    (b : ∀ x : ℝ, quotientLift A d F J x = ((W:CircleDeg1Lift) x:ℂ))
    (j : (W:CircleDeg1Lift).translationNumber = A⁻¹) :
    BoundedLift W (quotientLift A d F J) A⁻¹ r := by
  refine ⟨⟨by linarith [a.wide],?_,a.lift_univalent,b,j⟩,?_⟩
  · intro z i
    exact a.lift_reg (lt_of_le_of_lt (show |z.im| ≤ r from i) (by linarith))
  exact fun z i => (a.lift_near (band_mono (by linarith) i)).trans (by norm_num)
end Herman
end
end ANNS.ChapterIII.Dynamics
