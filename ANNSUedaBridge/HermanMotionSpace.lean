module

public import ANNSUedaBridge.HermanMotionBuffer

/-! # ANNS III.3.11. Uniform numerical margins in the new period. -/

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
structure Spacious (A d r : ℝ) : Prop where
  long : 1 < A
  tall : 10000000000 ≤ d
  wide : 3 ≤ r
  gap : 100000000 * Real.exp (2*Real.pi*(r+20-d/A)) ≤ min A d

def stepFloor (M : ℝ) := 2*edgeLoss M + 10000000000

theorem stepFloor_large (M : ℝ) : 10000000000 ≤ stepFloor M := by
  unfold stepFloor
  linarith [edgeLoss_lower M]

theorem height_tall (p : stepFloor M ≤ s) : 10000000000 ≤ s-edgeLoss M := by
  unfold stepFloor at p
  linarith [edgeLoss_lower M]

theorem minimum_cost (p : stepFloor M ≤ s) (e : 0 ≤ A) :
    min A s ≤ 2 * min A (s-edgeLoss M) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),le_min_iff]
  unfold stepFloor at p
  exact ⟨by linarith [min_le_left A s],by linarith [min_le_right A s]⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
