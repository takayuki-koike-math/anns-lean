module

public import ANNSUedaBridge.FatouBranchLift

/-! # ANNS III.3.16. Lifting on a sufficiently far right half-plane. -/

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

variable {F G f g : ℂ → ℂ} {a c z w : ℂ} {k q n m : ℕ}

namespace Fatou
variable {R r s : ℝ} {U V : Set ℂ} {φ ψ T Z Φ : ℂ → ℂ}

open Parabolic
variable {d e : ℂ}

variable {E : ℂ → ℂ}

/-- The increment in the lifted coordinate, including the analytic error. -/
def shift (u : ℂ → ℂ) (z : ℂ) := z + 1 + u z

theorem shift_increment (h : Tendsto f right (𝓝 0)) :
    Tendsto (fun z => shift f z - z) right (𝓝 1) := by
  have t := h.const_add (1:ℂ)
  rw [add_zero] at t
  apply t.congr'
  filter_upwards with z
  unfold shift
  ring

structure Lifted (F : ℂ → ℂ) (k : ℕ) (d : ℂ) (E : ℂ → ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  regular : AnalyticOnNhd ℂ F (branch k d '' Half R)
  advances : Advances (shift (E ∘ branch k d)) R
  conjugacy : ∀ z ∈ Half R, F (branch k d z) = branch k d (shift (E ∘ branch k d) z)

theorem lifted (p : Parabolic F k a) (hd : d^k = center k a)
    (hE : AnalyticAt ℂ E 0) (h0 : E 0 = 0)
    (u : ∀ᶠ w in 𝓝[≠] (0:ℂ), zeta k a (F w) = zeta k a w + 1 + E w) :
    ∃ R, Lifted F k d E R := by
  have hk := p.positive
  have hv := along hk (dir_ne hk p.ne hd)
  have t : Tendsto (E ∘ branch k d) right (𝓝 0) := by
    simpa only [h0] using hE.continuousAt.tendsto.comp (branch_limit hk d)
  have v := shift_increment t
  have y : ∀ᶠ z in right, zeta k a (F (branch k d z)) = shift (E ∘ branch k d) z := by
    filter_upwards [hv.eventually u,ne_right] with z e hz
    rw [e,branch_left hk p.ne hd hz]
    rfl
  obtain ⟨R,pos,w⟩ := on_half (((lift p hd v y).and (increment_small v)).and
    ((branch_limit hk d).eventually p.analytic.eventually_analyticAt))
  refine ⟨R,pos,?_,fun z hz => (w z hz).1.2.1,fun z hz => (w z hz).1.1⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (w z hz).2

end Fatou
end
end ANNS.ChapterIII.Dynamics
