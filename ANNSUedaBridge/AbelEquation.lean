module

public import ANNSUedaBridge.AbelLimit

/-! # ANNS III.3.16. The difference limit satisfies Abel's equation. -/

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

namespace Control
variable (h : Control f R ε)
include h

theorem step (hw : w ∈ Half R) (hx : x ∈ Half R) :
    potential f w (shift f x) = potential f w x + 1 := by
  have he : potential f x (shift f x) = 1 := by
    apply tendsto_nhds_unique (h.limit (h.growth.maps hx) hx)
    have t := (h.vanishes.comp (h.growth.tends hx)).const_add (1:ℂ)
    rw [add_zero] at t
    apply t.congr'
    filter_upwards with n
    rw [comp_apply,← iterate_succ_apply,iterate_succ_apply']
    simp only [shift]
    ring
  have t := h.difference hw (h.growth.maps hx) hx
  rw [he] at t
  exact sub_eq_iff_eq_add'.mp t

theorem differentiable : DifferentiableOn ℂ (shift f) (Half R) :=
  fun z hz => ((analyticAt_id.add analyticAt_const).add (h.hol z hz)).differentiableAt.differentiableWithinAt

theorem defect_regular (w : ℂ) (n : ℕ) :
    DifferentiableOn ℂ (fun z => defect f n z w) (Half R) := by
  have d := h.differentiable.iterate h.growth.maps n
  exact (h.hol.differentiableOn.comp d (h.growth.maps.iterate n)).sub_const _

end Control
end Fatou
end
end ANNS.ChapterIII.Dynamics
