module

public import ANNSUedaBridge.CollarMontel

/-! # ANNS III.3.12. The initial common chart from one linearizable quadratic polynomial. -/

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


theorem initial_radius (u : ‖μ‖ = 1) (hb : 0 < δ) (hs : δ ≤ 1)
    (h : ∀ G, BoundedGerm μ G → Confined G δ (1/4)) :
    Good μ (δ^2/16) := by
  have lt : δ^2/16 ≤ δ := by nlinarith
  refine ⟨by positivity,lt.trans hs,fun G d => ?_⟩
  have a : AnalyticOnNhd ℂ G (ball 0 (1/4)) :=
    d.1.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  have hm : deriv G 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [d.2.2.1,u];norm_num)
  obtain ⟨Y,rfl⟩ := Germ.represents (a _ (mem_ball_self (by norm_num))) d.2.1 hm
  have hy : Y.multiplier = μ := d.2.2.1
  obtain ⟨g,p,b,h₀,he,hg⟩ := uniform_limit (h _ d) hb a (hy.symm ▸ u)
  rw [hy] at hg
  refine ⟨g,p.mono (ball_subset_ball lt),h₀,he,fun z hz => ?_,hg⟩
  rw [← he]
  refine (slope_delta p h₀ b (hz.trans_le lt)).trans ?_
  calc
    _ ≤ 2 * (1 / δ) / δ * (δ^2/16) := by gcongr
    _ = 1/8 := by field_simp;ring

theorem quadratic_initial {θ : ℝ} (d : Quadratic.Linearizable θ) :
    ∃ r : ℝ, Good (rot θ) r := by
  obtain ⟨_,h⟩ := d
  obtain ⟨δ,hδ,hs,e⟩ := common_radius (rot_norm θ) h
  exact ⟨_,initial_radius (rot_norm θ) hδ hs e⟩

end Renormalization
end
end ANNS.ChapterIII.Dynamics
