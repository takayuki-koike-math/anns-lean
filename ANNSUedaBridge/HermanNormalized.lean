module

public import ANNSUedaBridge.HermanOperator

/-! # ANNS III.3.13. A uniform contraction on a closed ball of normalized functions. -/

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

namespace Schwarzian.Space
open Schroeder

variable {s t n m : ℕ} {a b u v : H} {x z μ : ℂ} {c : ℝ} {f g : ℂ → ℂ} {p : Schroeder.Series}

variable {δ : ℂ} {r : ℝ} {U : Set H} {T : H → H}

/-- Closed ball relative to the affine space of functions with jet (0,1,0). -/
def normalized (r : ℝ) : Set H :=
  closedBall (center 0) r ∩ {x | Schwarzian.Jet (realize 4 x) 1}

theorem normalized_closed (r : ℝ) : IsClosed (normalized r) := by
  have e : {x : H | Schwarzian.Jet (realize 4 x) 1} = {x | center (third x) = x} := by
    ext x
    exact ⟨fun h => center_third h,fun h => (normalized_iff _).mpr
      ⟨third x,h,fun a t => by rw [← t,third_center]⟩⟩
  have h : Continuous center := by
    rw [show center = fun a => center 0 + triple a from funext center_eq]
    exact continuous_const.add triple.continuous
  rw [normalized,e]
  exact isClosed_closedBall.inter (isClosed_eq (h.comp third.continuous) continuous_id)

theorem normalized_ne (hr : 0 ≤ r) : (normalized r).Nonempty :=
  ⟨center 0,mem_closedBall_self hr,chart_jet 0⟩

def stepT (w : Gap μ c) (p : Schroeder.Series) (δ : ℂ) (a : H) := operator w p (δ,a)

structure Valid (w : Gap μ c) (p : Schroeder.Series) (f : ℂ → ℂ) (δ : ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  half : HalfOn (stepT w p δ) (normalized r)
  jet : ∀ a, Schwarzian.Jet (realize 4 (stepT w p δ a)) 1
  equation : ∀ a ∈ normalized r, D μ (S (realize 4 (stepT w p δ a))) =ᶠ[𝓝 0]
    pull (scale δ f) (realize 4 a)

theorem contraction (w : Gap μ c) (h : Regular f 0) (hp : HasFPowerSeriesAt (S f) p 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℂ, δ ≠ 0 → ‖δ‖ ≤ r → Valid w p f δ r := by
  obtain ⟨r,hr,y⟩ := shrinking (strict_operator w hp.radius_pos (center 0))
    (operator_zero w _ _) (operator_eq w h hp (center 0))
  refine ⟨r,hr,fun δ u v => ?_⟩
  obtain ⟨h₁,h₂⟩ := y δ v
  exact ⟨hr,⟨fun a ha => ⟨h₁.maps ha.1,operator_jet w p _⟩,
    h₁.lip.mono inter_subset_left⟩,fun _ => operator_jet w p _,
    fun a ha => h₂ a ha.1 u (show Schwarzian.Jet _ _ from ha.2).zero⟩

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
