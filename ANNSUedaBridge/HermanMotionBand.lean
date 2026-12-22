module

public import ANNSUedaBridge.HermanMotionTail

/-! # ANNS III.3.11. Removing the mean by the real displacement identity. -/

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
variable {D A M d s t r u v R : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem BoundedLift.exponential (a : BoundedLift V F A s) (p : |z.im|+1 ≤ s) :
    ‖motion F A z‖ ≤ 6 * Real.exp (|z.im|-s) := by
  let h := s-|z.im|
  have i : 1 ≤ h := by unfold h;linarith
  have j : s-h = |z.im| := by unfold h;ring
  have k : z ∈ band (s-h) := by rw [j];exact le_refl |z.im|
  obtain ⟨x,t⟩ := a.vanish
  have l := unit_oscillation a.signal i (real_mem (show 0 ≤ s-h by
    rw [j];exact abs_nonneg _) x)
  rw [t,zero_sub,norm_neg] at l
  rw [show |z.im|-s = -h by unfold h;ring]
  apply (norm_le_norm_sub_add (motion F A z) (coeff (motion F A) 0)).trans
  linarith only [l,unit_oscillation a.signal i k]

theorem BoundedLift.mirror (a : BoundedLift V F A s) (p : z ∈ band s) :
    motion F A (conj z) = conj (motion F A z) := by
  have h : AnalyticOnNhd ℂ (imageConj (motion F A)) (band s) :=
    fun w h => flip_reg (a.hol_motion _ (flip_mem h))
  have e : EqOn (motion F A) (imageConj (motion F A)) (band s) := by
    apply band_identity a.pos.le a.hol_motion h
    intro x
    rw [imageConj,conj_ofReal,a.axis x]
  simpa only [imageConj,starRingEnd_self_apply] using e (flip_mem p)
end Herman
end
end ANNS.ChapterIII.Dynamics
