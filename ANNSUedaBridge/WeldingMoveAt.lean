module

public import ANNSUedaBridge.WeldingInvertMotion

/-! # ANNS III.3.11. Continuity at infinity and along the closed exterior. -/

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

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}
variable {H : unitInterval × ℂ → ℂ}

theorem Pushes.move_at (p : Pushes f (edge f) H) (j : f 0 = 0)
    {z : unitInterval × ℂ} (h : z.2 ∈ shell f) : ContinuousAt (move H) z := by
  by_cases t : z.2 = 0
  · apply (continuousAt_snd (p:=z)).congr
    have a := continuousAt_snd (p:=z) |>.tendsto
    rw [t] at a
    filter_upwards [a.eventually p.near_zero] with y k
    exact (k y.1).symm
  have e : z.2⁻¹ ∉ domain f := h.resolve_left t
  have n : H (z.1,z.2⁻¹) ≠ 0 := by
    have m : (0:ℂ) ∈ domain f := ⟨0,mem_ball_self zero_lt_one,j⟩
    rcases p.direction _ e z.1 with b|b
    · rw [b]; exact inv_ne_zero t
    exact fun d => b (d.symm ▸ image_mono ball_inside m)
  have a := continuousAt_fst.prodMk (continuousAt_snd.inv₀ t)
  have b : ContinuousAt (fun w : unitInterval × ℂ => (H (w.1,w.2⁻¹))⁻¹) z :=
    (p.cont.continuousAt.comp a).inv₀ n
  apply b.congr
  filter_upwards [continuousAt_snd.eventually_mem (isOpen_ne.mem_nhds t)] with y k
  simp [move,show y.2 ≠ 0 from k]

theorem Pushes.motion_cont (p : Pushes f (edge f) H) (j : f 0 = 0) :
    Continuous (fun z : unitInterval × basin f => move H (z.1,z.2)) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  exact (p.move_at j (z:=(z.1,z.2)) (basin_sub z.2.property)).comp
    (f:=fun w : unitInterval × basin f => (w.1,(w.2:ℂ)))
    (continuousAt_fst.prodMk (continuous_subtypeVal.continuousAt.comp continuousAt_snd))

theorem Pushes.final_cont (p : Pushes f (edge f) H) (q : JordanDisk f) (j : f 0 = 0) :
    Continuous (fun y : ℂ => move H (1,retract f y)) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  exact (p.move_at j (z:=(1,retract f y)) (q.retract_maps j y)).comp (f:=fun w => ((1:unitInterval),retract f w))
    (continuousAt_const.prodMk (q.retract_cont j).continuousAt)

end Welding
end
end ANNS.ChapterIII.Dynamics
