module

public import ANNSUedaBridge.CircleBrjunoLimit

/-! # ANNS III.3.11. Holomorphicity and derivative bound for the limit. -/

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

theorem Solution.analytic (a : Solution F θ t i K H) :
    AnalyticOnNhd ℂ H (band (34*t)) := by
  intro z hz
  have b : ball z t ⊆ band (36*t) :=
    ball_subset_closedBall.trans (buffer hz (by linarith [a.room.pos]))
  apply ((a.uniform.mono b).tendstoLocallyUniformlyOn.differentiableOn ?_ isOpen_ball).analyticAt
    (ball_mem_nhds _ a.room.pos)
  exact Eventually.of_forall fun n =>
    ((a.seq.genuine n).chart.analytic.mono (b.trans (narrow _ _ _))).differentiableOn

theorem Solution.chart (a : Solution F θ t i K H) : Chart H (32*t) t (1/2) := by
  have ht := a.room.pos
  have b : band (34*t) ⊆ band (36*t) := band_mono (by linarith)
  have c : band (32*t) ⊆ band (34*t) := band_mono (by linarith)
  refine ⟨by linarith,a.analytic.mono c,a.axis,a.periodic,
    fun z hz => a.close (b (c hz)),?_,le_rfl⟩
  intro z hz
  have l : Signal (fun z => H z - z) (34*t) t := by
    refine ⟨by linarith,fun x hx => (a.analytic x hx).sub analyticAt_id,?_,
      fun _ hx => a.close (b hx)⟩
    intro z _
    simp [a.periodic]
  have w := l.cauchy (by linarith : 0 < 2*t) (show z ∈ band (34*t-2*t) by
    rwa [show 34*t-2*t=32*t by ring])
  change ‖deriv (H - fun x => x) z‖ ≤ t / (2*t) at w
  rw [((a.analytic z (c hz)).differentiableAt.hasDerivAt.sub (hasDerivAt_id' z)).deriv] at w
  exact w.trans (by rw [div_le_iff₀ (by linarith : 0 < 2*t)];linarith)

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
