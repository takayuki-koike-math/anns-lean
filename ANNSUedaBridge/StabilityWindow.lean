module

public import ANNSUedaBridge.StabilitySchwarz

/-! # ANNS III.3.11. Cauchy bounds linear in the angle displacement. -/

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
namespace Stability
open Schroeder SmallCycles
variable {α β C c M : ℝ} {q n m j N : ℕ}

open Welding
variable {r s R : ℝ} {h k : ℂ → ℂ} {x y z : ℂ}

variable {p : Series} {u : ℂ}

theorem Disc.nearby (a : Disc α r h) (hs : 0 < s) (lt : s < r) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ β : ℝ in 𝓝[>] α,
      Safe h r s β ∧ ∃ p : Series, HasFPowerSeriesAt (perturb h r s β) p 0 ∧
        ∀ j : ℕ, 2 ≤ j → ‖p.coeff j‖ ≤ B * (β-α) := by
  obtain ⟨d,hd,v⟩ := a.tube hs lt
  have hr := a.pos
  refine ⟨2*(r/s)/d,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show α < α+d by linarith)] with β hβ
  have l : β-α < d := by linarith [hβ.2]
  have w : Safe h r s β := v _ (by
    rw [mem_ball,dist_eq_norm_sub,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hβ.1.le)]
    exact l)
  have b := a.analytic_perturb hs lt w
  obtain ⟨p,hp⟩ := b _ (mem_closedBall_self zero_le_one)
  exact ⟨w,p,hp,coeff_perturbation hp b (a.schwarz hs lt hd v hβ.1 l)⟩

end Stability
end
end ANNS.ChapterIII.Dynamics
