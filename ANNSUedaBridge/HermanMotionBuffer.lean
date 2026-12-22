module

public import ANNSUedaBridge.HermanMotionStep

/-! # ANNS III.3.11. An analytic inverse away from the two horizontal transition lines. -/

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
def clearOfCuts (d : ℝ) (z : ℂ) := |z.im| ≤ d-1 ∨ d+1 ≤ |z.im|

theorem MotionBound.buffer (h : MotionBound A d F) (p : clearOfCuts d z) :
    Buffer (edgeMove A d F) z := by
  refine ⟨fun z => (h.near z).trans (by norm_num),?_⟩
  intro w u
  rw [dist_eq_norm] at u
  have b := (abs_im_le_norm _).trans_lt u
  rw [sub_im] at b
  rcases p with p|p
  · exact (h.reg_inside (by linarith [abs_sub_abs_le_abs_sub w.im z.im])).differentiableAt
  have k := abs_sub_abs_le_abs_sub z.im w.im
  rw [abs_sub_comm] at k
  exact (edgeMove_reg_outside (by linarith)).differentiableAt

theorem MotionBound.local_period (h : MotionBound A d F) (z : ℂ) :
    edgeMove A d F (z+1) = edgeMove A d F z + 1 := by
  simp only [edgeMove,add_im,one_im,add_zero]
  split
  next i =>
    rw [h.period z (show |z.im| ≤ d+4 by linarith)]
    abel
  rfl
end Herman
end
end ANNS.ChapterIII.Dynamics
