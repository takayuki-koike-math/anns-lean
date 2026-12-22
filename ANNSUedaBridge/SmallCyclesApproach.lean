module

public import ANNSUedaBridge.SmallCyclesFiber

/-! # ANNS IV.7.4. Compact leaves disjoint from the zero section and arbitrarily close to it. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open Metric ANNS.ChapterIII.SmallCycles SmoothCurve
namespace Data
variable (S : Data) {z w a : ℂ} {n m : ℕ} {U : Set S.Surface} {R L : ℝ}
variable {x y : S.Surface} {b u v : ℂ}

open EllipticVariation

/-- The leaf, the transverse orbit and the degree over the base are recorded together. -/
structure CompactLeaf (w : ℂ) : Prop where
  periodic : S.Periodic w
  leaf : S.leaf (S.point (0,w)) = S.cycleCurve w
  compact : IsCompact (S.cycleCurve w)
  connected : IsPathConnected (S.cycleCurve w)
  smooth : SmoothCurve.Smooth (S.cycleCurve w)
  away : Disjoint (S.cycleCurve w) S.center
  degree : ∀ b : Torus, (S.cycleCurve w ∩ S.down ⁻¹' {b}).ncard = minimalPeriod S.f w

variable {S} {c : ℕ → ℂ}

theorem Periodic.leaf_of_cycle (hp : S.Periodic w) (hw : CycleAt S.f w) :
    S.CompactLeaf w := by
  refine ⟨hp,hp.leaf,hp.compact,hp.connected,hp.smooth,Set.disjoint_left.mpr ?_,hp.degree⟩
  rintro _ ⟨⟨z,u⟩,⟨hz,hu⟩,rfl⟩ hc
  have ht := (S.point_center (p := (z,u)) ⟨hz,hp.inside hu⟩).mp hc
  change u ∈ S.cycle w at hu
  obtain ⟨n,rfl⟩ := hu
  exact hw.nonzero n ht

theorem approach (h : Small S.f c) (ho : IsOpen U) (hc : S.center ⊆ U) :
    ∀ᶠ k in atTop, S.CompactLeaf (c k) ∧ S.cycleCurve (c k) ⊆ U := by
  obtain ⟨R,hR,hcore⟩ := S.core ho hc
  filter_upwards [h.shrinks R hR] with k hk
  have bound : ∀ v ∈ S.cycle (c k), ‖v‖ ≤ R := by
    rintro _ ⟨n,rfl⟩
    exact (hk n).le
  have hp : S.Periodic (c k) :=
    ⟨(h.cycle k).pos, fun v hv => (hcore v (bound v hv)).1⟩
  refine ⟨hp.leaf_of_cycle (h.cycle k),?_⟩
  rintro _ ⟨⟨a,t⟩,⟨ha,ht⟩,rfl⟩
  obtain ⟨z,hz,v,hv,e⟩ := hp.row ht ha
  rw [← e]
  exact (hcore v (bound v hv)).2 z hz

theorem degree_tendsto (h : Small S.f c) (b : Torus) :
    Tendsto (fun k => (S.cycleCurve (c k) ∩ S.down ⁻¹' {b}).ncard) atTop atTop := by
  apply h.periods.congr'
  filter_upwards [approach h isOpen_univ (subset_univ _)] with k hk
  exact (hk.1.degree b).symm

end Data

end
end ANNS.ChapterIV.Suspension
