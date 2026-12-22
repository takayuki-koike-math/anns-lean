module

public import ANNSUedaBridge.CollarOnDisk

/-! # ANNS III.3.12. The periodic factor extends across the origin and stays nonzero. -/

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
variable {Y : ℝ} {Q : ℂ → ℂ}


def centered (η A : ℝ) (J H : ℂ → ℂ) := fill (onDisk η A J H) 0

theorem Bridge.centered_reg (d : Bridge η A r G F J H) :
    AnalyticOnNhd ℂ (centered η A J H) (ball 0 (opening η (height A r))) ∧
    ∀ z ∈ ball (0:ℂ) (opening η (height A r)), ‖centered η A J H z‖ ≤ Real.exp A := by
  have p := fill_estimates (H := onDisk η A J H) (M := Real.exp A) (N := Real.exp A+1)
    (U := ball 0 (opening η (height A r))) isOpen_ball 0 (by
      intro w hw hz
      have b := (d.onDisk_bounds hz (mem_ball_zero_iff.mp hw)).2
      exact ⟨d.onDisk_reg hz (mem_ball_zero_iff.mp hw),b,
        (norm_sub_le _ _).trans (add_le_add b norm_one.le)⟩)
  have q : DifferentiableOn ℂ (centered η A J H) (ball 0 (opening η (height A r))) :=
    fun w hw => (p w hw).1.differentiableWithinAt
  exact ⟨q.analyticOnNhd isOpen_ball,fun w hw => (p w hw).2.1⟩

theorem Bridge.centered_lower (d : Bridge η A r G F J H) :
    Real.exp (-A) ≤ ‖centered η A J H 0‖ := by
  have hp := opening_pos d.data.size (height A r)
  have h := (d.centered_reg.1 0 (mem_ball_self hp)).continuousAt
  have t : Tendsto (centered η A J H) (𝓝[≠] (0:ℂ)) (𝓝 (centered η A J H 0)) :=
    h.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto t.norm
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hp)]
    with w hw hv
  rw [centered,fill_off _ (show w ≠ 0 from hw)]
  exact (d.onDisk_bounds hw (mem_ball_zero_iff.mp hv)).1

theorem Bridge.centered_ne (d : Bridge η A r G F J H) : centered η A J H 0 ≠ 0 :=
  norm_pos_iff.mp ((Real.exp_pos _).trans_le d.centered_lower)

theorem Bridge.centered_eq (d : Bridge η A r G F J H) (p : Upper A r w) :
    centered η A J H (child η w) = liftGauge A J H w :=
  (fill_off _ (child_ne d.data.size.pos w)).trans (d.onDisk_eq p)

end Renormalization
end
end ANNS.ChapterIII.Dynamics
