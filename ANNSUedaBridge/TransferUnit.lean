module

public import ANNSUedaBridge.TransferCauchy

/-! # ANNS III.3.12. A single radius for the whole normalized class. -/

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
namespace Transfer
variable {r s R K δ : ℝ} {a b c z w μ ζ : ℂ} {f g : ℂ → ℂ} {m n q : ℕ}


def BoundedGerm (μ : ℂ) (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f (closedBall 0 1) ∧ f 0 = 0 ∧ deriv f 0 = μ ∧
    ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 2

/-- A radius independent of the germ and of the iterate. -/
theorem common_radius (hu : ‖μ‖ = 1) (hg : Linearizing (fun z => μ*z + z^2) μ g) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ f, BoundedGerm μ f → Confined f r (1/4) := by
  obtain ⟨δ,hp,hb,h⟩ := confined_of_linearizing (by fun_prop) hu hg
    (by norm_num : (0:ℝ) < 4)
  refine ⟨min 1 (1/16 / 2 * (δ^3/4^2)),by positivity,min_le_left _ _,?_⟩
  rintro f ⟨hf,hz,hd,hf'⟩ n
  have d := unit_scale hf hz (hd ▸ hu) hf'
  rw [← hd] at h
  have v := d.transfer hp hb h n
  rw [show (1:ℝ)/16*4 = 1/4 by norm_num] at v
  exact fun _ hx => v (ball_subset_ball (min_le_right _ _) hx)

end Transfer
end
end ANNS.ChapterIII.Dynamics
