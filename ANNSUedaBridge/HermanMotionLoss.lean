module

public import ANNSUedaBridge.HermanMotionBand

/-! # ANNS III.3.11. Fixed loss of height from the uniform motion estimate. -/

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
def edgeLoss (M : ℝ) := 5 + max 0 (Real.log (6/M))

theorem edgeLoss_lower (M : ℝ) : 5 ≤ edgeLoss M := by
  unfold edgeLoss;linarith [le_max_left (0:ℝ) (Real.log (6/M))]

theorem edgeLoss_exp (l : 0 < M) (v : d+edgeLoss M ≤ s) (z : ℂ) :
    6 * Real.exp (|z.im|-s) ≤ M * Real.exp (|z.im|-d-4) := by
  have i : 4 + Real.log (6/M) ≤ edgeLoss M := by
    unfold edgeLoss;linarith [le_max_right (0:ℝ) (Real.log (6/M))]
  rw [← Real.log_le_log_iff (by positivity : 0 < 6*Real.exp (|z.im|-s)) (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_mul l.ne' (by positivity),
    Real.log_exp,Real.log_exp]
  rw [Real.log_div (by norm_num) l.ne'] at i
  linarith

theorem BoundedLift.edge (a : BoundedLift V F A s) (l : 0 < M) (v : d+edgeLoss M ≤ s) :
    EdgeJet d 4 M (motion F A) := by
  have k := edgeLoss_lower M
  refine ⟨l.le,fun z _ h => a.hol_motion z (show |z.im| ≤ s by linarith),?_⟩
  intro z _ h
  exact (a.exponential (by linarith)).trans (edgeLoss_exp l v z)
end Herman
end
end ANNS.ChapterIII.Dynamics
