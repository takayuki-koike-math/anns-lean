module

public import ANNSUedaBridge.WeldingLiftConsequences

/-! # ANNS III.3.11. Combined version of the first and last paragraphs on page 566. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open Welding Herman CircleKAM

/-- For every disk with the geometric properties used in the first proof
of [ABC], the conjugacy, the circle map and the arithmetic obstruction
belong to one and the same rotation class. -/
theorem remark_3_11_of_smooth_disk {θ : ℝ} {k : ℂ → ℂ} (a : SmoothDisc θ k) :
    Irrational θ ∧ Quadratic.Linearizable θ ∧ IsBrjuno θ ∧ ¬ IsHerman θ ∧
      (∀ r > 0, LocalOnStrip θ r) ∧
      ∃ (g h : Circle ≃ₜ Circle) (o : PreservesUnitOrientation g)
        (b : PreservesUnitOrientation h), SmoothCounterexample θ g h o b := by
  obtain ⟨l,q⟩ := exterior_uniformization _ a.disc a.inj a.loop
  obtain ⟨u,v,w⟩ := a.separate q
  exact ⟨a.irrational,a.linearizable,u,v,w,_,_,_,_,(a.weld q).example_data⟩

/-- Existence requires no extra hypotheses on boundary regularity,
perturbation or uniformization. -/
theorem remark_3_11_smooth_rotation :
    ∃ θ : ℝ, Irrational θ ∧ Quadratic.Linearizable θ ∧ IsBrjuno θ ∧ ¬ IsHerman θ ∧
      (∀ r > 0, LocalOnStrip θ r) ∧
      ∃ (g h : Circle ≃ₜ Circle) (o : PreservesUnitOrientation g)
        (b : PreservesUnitOrientation h), SmoothCounterexample θ g h o b := by
  obtain ⟨θ,_,v⟩ := smooth_disc Stability.perturbation
  exact ⟨θ,remark_3_11_of_smooth_disk v⟩
end
end ANNS.ChapterIII.Dynamics
