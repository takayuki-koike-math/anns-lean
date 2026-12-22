module

public import ANNSUedaBridge.CollarParent

/-! # ANNS III.3.12. The multiplier and the normalized class. -/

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
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}


@[simp] theorem parent_zero (A : ℝ) (F J : ℂ → ℂ) : parent A F J 0 = 0 := by
  simp [parent]

theorem Collar.parent_first (d : Collar A F J) (hp : Periodic F 1) :
    deriv (parent A F J) 0 = rot (-1/A : ℝ) := by
  let G := adjusted A F J
  have h : AnalyticAt ℂ G 0 := (d.adjusted_estimates hp (by norm_num : ‖(0:ℂ)‖ < 2)).1
  have a := h.differentiableAt.hasDerivAt
  have i := hasDerivAt_id' (0:ℂ)
  have b := (i.mul a).div
    ((((i.mul (a.sub_const 1)).div_const (node A)).const_add 1)) (by simp)
  simpa [G,d.adjusted_zero,parent] using! b.deriv

theorem Collar.parent_class (d : Collar A F J) (hp : Periodic F 1) :
    Transfer.BoundedGerm (rot (-1/A : ℝ)) (parent A F J) := by
  have he {z : ℂ} (h : z ∈ closedBall (0:ℂ) 1) :=
    d.parent_regular hp ((mem_closedBall_zero_iff.mp h).trans_lt (by norm_num : (1:ℝ) < 2))
  exact ⟨fun _ h => (he h).1,parent_zero _ _ _,d.parent_first hp,fun z hz =>
    (he hz).2.trans (by linarith [mem_closedBall_zero_iff.mp hz])⟩

theorem project_action {q t u : ℂ} (hq : q ≠ 0) (ht : t ≠ 0) (ht' : t ≠ 1)
    (hu : u ≠ 1) :
    (q*t/(t-1)) * (u/t) / (1 + (q*t/(t-1))*(u/t-1)/q) = q*u/(u-1) := by
  have hp := sub_ne_zero.mpr ht'
  have h : 1 + q*t/(t-1)*(u/t-1)/q = (u-1)/(t-1) := by
    field_simp
    ring
  rw [h]
  have hn := sub_ne_zero.mpr hu
  field_simp

end Renormalization
end
end ANNS.ChapterIII.Dynamics
