module

public import ANNSUedaBridge.CollarRemoval

/-! # ANNS III.3.12. The bounded exponential factor on the whole disk. -/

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


def adjusted (A : ℝ) (F J : ℂ → ℂ) := fill (fill (raw A F J) (node A)) 0

theorem adjusted_off (hz : z ≠ 0) (hu : z ≠ node A) (F J : ℂ → ℂ) :
    adjusted A F J z = raw A F J z := by
  rw [adjusted,fill_off _ hz,fill_off _ hu]

theorem Collar.adjusted_zero (d : Collar A F J) :
    adjusted A F J 0 = rot (-1/A : ℝ) := by
  apply fill_at
  apply d.raw_limit.congr'
  exact (fill_eq _ (node_ne (zero_lt_one.trans_le d.long)).symm).symm.filter_mono
    nhdsWithin_le_nhds

theorem Collar.adjusted_estimates (d : Collar A F J) (hp : Periodic F 1) (h : ‖z‖ < 2) :
    AnalyticAt ℂ (adjusted A F J) z ∧ ‖adjusted A F J z‖ ≤ 5/4 ∧
      ‖adjusted A F J z - 1‖ ≤ factor/A := by
  have h₁ := fill_estimates (U := ball 0 2 ∩ ({0}ᶜ : Set ℂ))
    (isOpen_ball.inter isOpen_compl_singleton)
    (H := raw A F J) (node A) (fun w hw hu => d.raw_regular hp
      (mem_ball_zero_iff.mp hw.1).le hw.2 hu)
  have h₂ := fill_estimates (U := ball 0 2) isOpen_ball 0
    (fun w hw hz => h₁ w ⟨hw,hz⟩)
  have h₃ : DifferentiableOn ℂ (adjusted A F J) (ball 0 2) :=
    fun w hw => (h₂ w hw).1.differentiableWithinAt
  have hv := mem_ball_zero_iff.mpr h
  exact ⟨h₃.analyticAt (isOpen_ball.mem_nhds hv),(h₂ z hv).2⟩

end Renormalization
end
end ANNS.ChapterIII.Dynamics
