module

public import ANNSUedaBridge.CollarBuffer

/-! # ANNS III.3.12. A unique preimage in the full plane. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}


open scoped NNReal
theorem Buffer.inj (d : Buffer J z) : InjOn J (closedBall z (1/200)) := by
  apply d.approx.injOn
  right
  change (1/2:ℝ≥0) < ‖ContinuousLinearMap.id ℂ ℂ‖₊⁻¹
  norm_num

theorem Buffer.preimage (d : Buffer J z) (hw : dist w z < 1/1000) : w ∈ range J := by
  let L := ContinuousLinearEquiv.refl ℂ ℂ
  have h := d.approx.surjOn_closedBall_of_nonlinearRightInverse L.toNonlinearRightInverse
    (b := z) (ε := 1/200) (by norm_num) Subset.rfl
  have ht : dist w (J z) ≤ 1/2*(1/200) := by
    have b : dist z (J z) ≤ 1/10000 := by rw [dist_comm,dist_eq_norm]; exact d.near z
    linarith [dist_triangle w z (J z)]
  apply image_subset_range J (closedBall z (1/200))
  apply h
  rw [mem_closedBall]
  change dist w (J z) ≤ ((↑‖ContinuousLinearMap.id ℂ ℂ‖₊ : ℝ)⁻¹ - ↑(1/2:ℝ≥0)) * (1/200)
  norm_num at ht ⊢
  exact ht

theorem Buffer.locate (d : Buffer J z) (hw : dist (J w) z < 1/1000) :
    w ∈ ball z (1/200) := by
  have h : dist w (J w) ≤ 1/10000 := by rw [dist_comm,dist_eq_norm]; exact d.near w
  rw [mem_ball]
  linarith [dist_triangle w (J w) z]

theorem Buffer.undo (d : Buffer J z) (hw : dist (J w) z < 1/1000) :
    invFun J (J w) = w := by
  have e := invFun_eq ⟨w,rfl⟩ (f := J)
  exact d.inj (ball_subset_closedBall (d.locate (by rw [e]; exact hw : dist (J (invFun J (J w))) z < _)))
    (ball_subset_closedBall (d.locate hw)) e

end Renormalization
end
end ANNS.ChapterIII.Dynamics
