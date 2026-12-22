module

public import ANNSUedaBridge.WeldingSpeeds

/-! # ANNS III.3.11. Equality of first-order velocities forces equality of parameter velocities. -/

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

variable {c q s : ℝ → ℂ} {t : ℝ}

theorem depart_speed (ht : 0 < t) : speed (depart y b) y t = b*y := by
  have u := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [speed,depart,div_eq_iff u]
  ring

theorem approach_speed (ht : 0 < t) : speed (approach x a) x t = -(a*x) := by
  have u := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [speed,approach,div_eq_iff u]
  ring

theorem same_speed (m : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖s t-q t‖ ≤ ‖c t-q t‖)
    (h : Tendsto (speed q z) (𝓝[>] 0) (𝓝 d))
    (p : Tendsto (speed c z) (𝓝[>] 0) (𝓝 d)) :
    Tendsto (speed s z) (𝓝[>] 0) (𝓝 d) := by
  have u := (p.sub h)
  rw [sub_self] at u
  have v : Tendsto (fun t => speed s z t-speed q z t) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at u ⊢
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ u
    filter_upwards [m] with t ht
    simp only [speed,← sub_div,sub_sub_sub_cancel_right,norm_div]
    exact div_le_div_of_nonneg_right ht (norm_nonneg _)
  simpa only [sub_add_cancel,zero_add] using v.add h

theorem off_center (hb : 0 < b.re)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), c t ∈ sphere (depart y b t) (t*(b.re/2))) :
    ¬ Tendsto (speed c y) (𝓝[>] 0) (𝓝 (b*y)) := by
  intro u
  have v := u.eventually (ball_mem_nhds _ (half_pos hb))
  have a : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,r,w⟩ := (a.and (h.and v)).exists
  have i : 0 < t := ht
  rw [dist_eq_norm,← depart_speed (y:=y) (b:=b) i,
    speed,speed,← sub_div,sub_sub_sub_cancel_right,norm_div,Complex.norm_of_nonneg i.le,
    div_lt_iff₀ i] at w
  rw [mem_sphere,dist_eq_norm,mul_comm] at r
  exact w.ne r

end Welding
end
end ANNS.ChapterIII.Dynamics
