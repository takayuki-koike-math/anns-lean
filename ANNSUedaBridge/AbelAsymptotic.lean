module

public import ANNSUedaBridge.AbelScale

/-! # ANNS III.3.16. Every orbit in the sector has the prescribed limiting direction. -/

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

namespace Fatou
variable {f E : ℂ → ℂ} {x y z w : ℂ} {R C p : ℝ} {n m k : ℕ} {ε : ℕ → ℝ}

variable {N : ℕ} {r : ℝ}

variable {a d e : ℂ} {F : ℂ → ℂ}
open Parabolic

variable {T : ℂ → ℂ}

theorem branch_scaled (u : Advances T R) (hR : 0 < R) (hz : z ∈ Half R)
    (v : Tendsto (fun y => T y-y) right (𝓝 1)) (k : ℕ) (d : ℂ) :
    Tendsto (fun n : ℕ => ((n:ℝ) ^ (k:ℝ)⁻¹) • branch k d (T^[n] z)) atTop (𝓝 d) := by
  have t := (branch_regular k d (z:=1) (by norm_num)).continuousAt.tendsto.comp (orbit_scale u hz v)
  rw [show branch k d 1 = d by simp [branch]] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [comp_apply,← Complex.ofReal_natCast]
  exact scale_identity (by positivity) (half_ne hR.le (u.maps.iterate n hz)) _ _

theorem lifted_asymptotic (v : Lifted F k d E R) (hE : AnalyticAt ℂ E 0) (h0 : E 0 = 0)
    (hk : 0 < k) (hw : w ∈ branch k d '' Half R) :
    Tendsto (fun n : ℕ => ((n:ℝ) ^ (k:ℝ)⁻¹) • F^[n] w) atTop (𝓝 d) := by
  obtain ⟨z,hz,rfl⟩ := hw
  have ht : Tendsto (E ∘ branch k d) right (𝓝 0) := by
    simpa only [h0] using hE.continuousAt.tendsto.comp (branch_limit hk d)
  refine (branch_scaled v.advances v.pos hz (shift_increment ht) k d).congr' ?_
  filter_upwards with n
  congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',← ih,v.conjugacy _ (v.advances.maps.iterate n hz)]

end Fatou
end
end ANNS.ChapterIII.Dynamics
