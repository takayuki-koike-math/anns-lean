module

public import ANNSUedaBridge.CollarRadius

/-! # ANNS III.3.12. The same disk for all Cesàro averages of the normalized iterates. -/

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
open Transfer
variable {δ η θ : ℝ} {φ ψ : ℂ → ℂ}


open ANNS.ChapterIII
variable {Y : Germ} {n : ℕ}

theorem mean_control (h : Confined Y.e δ (1/4))
    (a : AnalyticOnNhd ℂ Y.e (ball 0 (1/4))) (u : ‖Y.multiplier‖ = 1)
    (hz : z ∈ ball (0:ℂ) δ) (n : ℕ) :
    AnalyticAt ℂ (Y.meanSum n) z ∧ ‖Y.meanSum n z‖ ≤ (n:ℝ) := by
  induction n with
  | zero => exact ⟨analyticAt_const,by simp [Germ.meanSum]⟩
  | succ n ih =>
    have e : Y.meanSum (n+1) = fun w =>
        Y.meanSum n w + Y.multiplier⁻¹ ^ n * (Y.e : ℂ → ℂ)^[n] w :=
      funext fun w => Y.mean_succ n w
    rw [e]
    refine ⟨ih.1.add (analyticAt_const.mul (h.regular a n _ hz)),(norm_add_le _ _).trans ?_⟩
    rw [norm_mul,norm_pow,norm_inv,u,inv_one,one_pow,one_mul,Nat.cast_succ]
    exact add_le_add ih.2 ((mem_ball_zero_iff.mp (h n hz)).le.trans (by norm_num))

theorem averages_control (h : Confined Y.e δ (1/4))
    (a : AnalyticOnNhd ℂ Y.e (ball 0 (1/4))) (u : ‖Y.multiplier‖ = 1)
    (hz : z ∈ ball (0:ℂ) δ) (n : ℕ) :
    AnalyticAt ℂ (Y.average n) z ∧ ‖Y.average n z‖ ≤ 1 := by
  have t := mean_control h a u hz n
  refine ⟨analyticAt_const.mul t.1,?_⟩
  by_cases hn : n = 0
  · simp [Germ.average,hn]
  rw [Germ.average,norm_mul,norm_inv,norm_natCast,inv_mul_le_iff₀ (by positivity),mul_one]
  exact t.2

end Renormalization
end
end ANNS.ChapterIII.Dynamics
