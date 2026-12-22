module

public import ANNSUedaBridge.CircleBrjunoTurns

/-! # ANNS III.3.11. The holomorphic chart and its inverse on the actual circle. -/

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
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}
variable {K : ℕ → ℂ → ℂ}

def descend (H : ℂ → ℂ) (w : ℂ) := turn (H (invFun turn w))

theorem Chart.descend_turn (c : Chart H r A B) (z : ℂ) :
    descend H (turn z) = turn (H z) := by
  obtain ⟨n,v⟩ := turn_equal (invFun_eq (show ∃ t, turn t = turn z from ⟨z,rfl⟩))
  rw [descend,v,c.add_int,turn_int]

theorem Chart.descend_hol (c : Chart H r A B) (hz : z ∈ band r) :
    AnalyticAt ℂ (descend H) (turn z) := by
  apply (analyticAt_comp_iff_of_deriv_ne_zero (turn_hol z) (turn_deriv z)).mp
  rw [show descend H ∘ turn = turn ∘ H from funext c.descend_turn]
  exact (turn_hol _).comp (c.analytic _ hz)

theorem Chart.descend_inj (c : Chart H r A B) : InjOn (descend H) (turn '' band r) := by
  rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ e
  rw [c.descend_turn,c.descend_turn] at e
  obtain ⟨n,t⟩ := turn_equal e
  rw [← c.add_int] at t
  have e' : w+n ∈ band r := by simpa using shifted hw (n:ℝ)
  rw [c.univalent hz e' t,turn_int]

theorem Chart.inverse_hol (c : Chart H r A B) (x : ℝ) :
    AnalyticAt ℂ (invFunOn (descend H) (turn '' band r)) (turn (H x)) := by
  have a := (turn_hol _).comp (c.axis_reg x)
  have b : deriv (turn ∘ H) (x:ℂ) ≠ 0 := by
    rw [deriv_comp _ (turn_hol _).differentiableAt (c.axis_reg x).differentiableAt]
    exact mul_ne_zero (turn_deriv _) (c.nonzero (real_mem c.pos.le _))
  apply (analyticAt_comp_iff_of_deriv_ne_zero a b).mp
  apply (turn_hol x).congr
  filter_upwards [ball_mem_nhds (x:ℂ) c.pos] with z hz
  have v : z ∈ band r := buffer (real_mem (le_refl 0) x) (zero_add r).le (ball_subset_closedBall hz)
  simp only [comp_apply,← c.descend_turn]
  exact (c.descend_inj.leftInvOn_invFunOn (mem_image_of_mem _ v)).symm

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
