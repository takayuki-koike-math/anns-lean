module

public import ANNSUedaBridge.WeldingLiftQuadratic

/-! # ANNS III.3.11. Conformal welding associates the two rotation classes. -/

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
namespace Welding
open Complex CircleKAM Herman _root_.ANNS.ChapterIII.Dynamics.Collar
open scoped ContDiff
variable {θ c x y r : ℝ} {k l u v F G H : ℂ → ℂ} {f : ℝ → ℝ} {d z w : ℂ}
  {g h : Circle ≃ₜ Circle} {T V : CircleDeg1Liftˣ}
open ANNS.ChapterIII.SmallCycles

theorem SmoothDisc.separate (a : SmoothDisc θ k) (b : Exterior k l) :
    IsBrjuno θ ∧ ¬ IsHerman θ ∧ ∀ r > 0, LocalOnStrip θ r :=
  ⟨a.brjuno,(a.weld b).non_herman,fun _ p => (remark_3_11_local_iff a.irrational p).mpr
    a.brjuno⟩

theorem SmoothDisc.arithmetic (a : SmoothDisc θ k) :
    IsBrjuno θ ∧ ¬ IsHerman θ ∧ ∀ r > 0, LocalOnStrip θ r := by
  obtain ⟨l,b⟩ := exterior_uniformization _ a.disc a.inj a.loop
  exact a.separate b
end Welding
end
end ANNS.ChapterIII.Dynamics
