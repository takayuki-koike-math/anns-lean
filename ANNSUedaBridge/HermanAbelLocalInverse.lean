module

public import ANNSUedaBridge.HermanAbelRange

/-! # ANNS III.3.11. The inverse of the complex chart has the required real values. -/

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
open CircleKAM CircleDeg1Lift
variable {V W : CircleDeg1Liftˣ} {b c : ℝ → ℝ} {x y t α r : ℝ} {m n : ℤ} {k : ℕ}
open Complex
variable {F G B : ℂ → ℂ} {z w : ℂ} {ε : ℝ} {A : ℝ ≃o ℝ}

theorem Compatible.inverse (c : Compatible V B A) (a : PeriodChart V F B r)
    (j : 1 ≤ r) (p : 0 < firstLength V) (h : x ∈ shortInterval) :
    invFun B x = (A (firstLength V*x):ℂ) := by
  have u := c.match_at a (c.back_inside a p h)
  rw [A.symm_apply_apply,ofReal_mul] at u
  have d := (mul_left_cancel₀ (ofReal_ne_zero.mpr p.ne') u).symm
  have k := a.buffer (z:=x) (by rw [ofReal_re]; exact short_inside h)
    (by simp only [ofReal_im,abs_zero]; linarith)
  exact (congrArg (invFun B) d.symm).trans (k.undo (by rw [d,dist_self]; norm_num))

theorem PeriodChart.undo (a : PeriodChart V F B r) (j : z.re ∈ longInterval)
    (p : |z.im| < r+40) :
    AnalyticAt ℂ (invFun B) z ∧ ‖invFun B z-z‖ ≤ 1/10000 ∧ B (invFun B z) = z := by
  have k := a.buffer j p
  have d : dist z z < 1/1000 := by rw [dist_self]; norm_num
  exact ⟨k.inverse d,k.inv_near d,k.back d⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
