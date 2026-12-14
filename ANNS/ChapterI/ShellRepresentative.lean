module

public import ANNS.ChapterI.ShellComparison

/-! # From positive currents to a subharmonic representative
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology ContDiff Laplacian
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}

namespace Radial
variable {a d t : ℝ}

open TopologicalSpace
variable {Ω : Opens ℂ}

theorem shell_clip_int (hu : UpperSemicontinuousOn u (disk a z)) (ha : 0 < a) (b : ℝ) :
    Integrable (fun x ↦ shell a z x * clip b u x) := by
  simp_rw [mul_comm (shell a z _)]
  exact int_on_support (isCompact_closedBall _ _)
    (clip_compact (isCompact_closedBall _ _) hu b) (shell_smooth _ _).continuous (shell_support ha z)

theorem shell_comparison (hu : UpperSemicontinuousOn u (closedBall 0 R))
    (b : ℝ) (hl : ∀ x a,0 < a → disk a x ⊆ ball (0 : ℂ) R →
      clip b u x ≤ mean a (clip b u) x) : Comparison (clip b u) R := by
  intro g hg ho hS z hz
  have hs : UpperSemicontinuousOn (clip b u - g) (closedBall 0 R) := by
    rw [sub_eq_add_neg]
    exact (upper_clip hu b).add ho
  apply sub_nonpos.mp
  refine weak_maximum hs ?_ (fun _ hx ↦ sub_nonpos.mpr (hS _ hx)) hz
  intro x hx ε hε
  have hi (r : ℝ) (hr : 0 < r) (h : closedBall x r ⊆ ball (0 : ℂ) R) :
      CircleIntegrable (clip b u) x r :=
    clip_integrable hu hr.le (sphere_subset_closedBall.trans (h.trans ball_subset_closedBall)) b
  obtain ⟨r,hr,he,hm⟩ := weak_circle (isOpen_ball.mem_nhds hx)
    (fun a ha h ↦ ⟨shell_clip_int (hu.mono (h.trans ball_subset_closedBall)) ha b,
      hl x a ha h⟩) hi ε hε
  have h' := hg.mono (show closedBall x |r| ⊆ ball (0 : ℂ) R by rw [abs_of_pos hr];exact he)
  have hj : CircleIntegrable g x r := (h'.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
  refine ⟨r,hr,he,(hi _ hr he).sub hj,?_⟩
  rw [circleAverage_sub (hi _ hr he) hj,h'.circleAverage_eq,Pi.sub_apply]
  linarith

theorem mean_shift (v : ℂ → ℝ) (a : ℝ) (z c : ℂ) :
    mean a (fun y ↦ v (y+c)) z = mean a v (z+c) := by
  unfold mean
  rw [← integral_add_right_eq_self (fun y ↦ shell a (z+c) y * v y) c]
  simp only [shell,Function.comp_apply,sqr,add_sub_add_right_eq_sub]

theorem of_shell (hU : IsOpen U) (hu : UpperSemicontinuousOn u U)
    (h : ∀ x a,0 < a → disk a x ⊆ U → ∀ b : ℝ,clip b u x ≤ mean a (clip b u) x) :
    SubharmonicOn u U := by
  refine ⟨hu,?_⟩
  intro c hc
  filter_upwards [small_discs (hU.mem_nhds hc)] with R hR
  intro b
  let g := fun x ↦ u (x+c)
  have hg : UpperSemicontinuousOn g (closedBall 0 R) :=
    hu.comp (continuous_id.add continuous_const).continuousOn
      (fun y hy ↦ hR.2 (by simpa [mem_closedBall,dist_eq_norm] using hy))
  have H : Comparison (clip b g) R := by
    apply shell_comparison hg b
    intro x a ha hs
    have he : disk a (x+c) ⊆ U := by
      intro y hy
      have e : y-c ∈ disk a x := by
        rw [mem_closedBall_iff_norm,show y-c-x = y-(x+c) by abel]
        exact mem_closedBall_iff_norm.mp hy
      simpa using hR.2 (show y-c+c ∈ closedBall c R by
        rw [mem_closedBall_iff_norm,add_sub_cancel_right]
        simpa [mem_ball,dist_eq_norm] using (le_of_lt (mem_ball.mp (hs e))))
    exact (h (x+c) a ha he b).trans_eq (mean_shift _ a x c).symm
  have e := circle_mono_of_compare (upper_clip hg b) (floor_le _ _) H le_rfl hR.1
  rw [circleAverage_zero] at e
  rw [← circleAverage_map_add_const]
  exact (le_clip b u c).trans (WithBot.coe_le_coe.mpr
    ((show clip b u c = clip b g 0 by simp [g,clip]).le.trans e))

theorem representative (hv : LocallyIntegrableOn v Ω) (hp : SemiPositive Ω v) :
    Represents Ω v (precise Ω v) :=
  ⟨of_shell Ω.isOpen (precise_upper hv hp) (fun _ _ ha hs ↦ mean_lower hv hp ha hs),precise_ae hv hp⟩

end Radial

end ANNS.OneVariable
