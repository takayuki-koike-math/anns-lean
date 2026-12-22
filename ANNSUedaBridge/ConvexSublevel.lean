module

public import ANNSUedaBridge.ConvexCharts

/-! # ANNS V.3.6. Holomorphic sublevels on a ball. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterV.Pseudoconvexity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open TopologicalSpace Metric
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open Cartan Cartan.Boundary
variable {X E : Type} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  {Z U W : Set X} {x : X} {n : ℕ} {z : ℂ} {r : ℝ}
local notation "Iₑ" => 𝓘(ℂ,E)


variable {p : H n} {f : H n → ℂ} {c : ℝ}

theorem cut (hf : ContDiffOn ℂ ∞ f (ball p r)) (c : ℝ) :
    ∃ V : Opens (H n), DomainConvex V ∧
      ∀ u, u ∈ V ↔ u ∈ ball p r ∧ ‖f u‖ < c := by
  let V : Opens (H n) := ⟨ball p r ∩ {u | ‖f u‖ < c},by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    have ht := isOpen_ball.mem_nhds hu.1
    exact inter_mem ht ((hf.continuousOn.continuousAt ht).norm.eventually
      (gt_mem_nhds hu.2))⟩
  refine ⟨V,domain_iff_no_contact.mpr ?_,fun _ => Iff.rfl⟩
  intro z g h
  have hn : g z ∈ ball p r := by
    rw [mem_ball,dist_eq_norm]
    apply norm_limit (g := fun y => g y - p)
    · exact h.analytic.eventually_analyticAt.mono fun y hy =>
        hy.differentiableAt.sub_const _
    filter_upwards [h.punctured] with y hy hne
    rw [← dist_eq_norm]
    exact mem_ball.mp (hy hne).1
  apply h.hit
  refine ⟨hn,norm_limit (g := f ∘ g) ?_ ?_⟩
  · filter_upwards [h.analytic.eventually_analyticAt,
      h.analytic.continuousAt.eventually (isOpen_ball.mem_nhds hn)] with y ha hy
    exact ((hf.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
      (by simp)).comp y ha.differentiableAt
  exact h.punctured.mono fun _ hy he => (hy he).2

end
end ANNS.ChapterV.Pseudoconvexity
