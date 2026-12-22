module

public import ANNSUedaBridge.SmallCyclesApproach

/-! # ANNS IV.7.4. Pairwise disjoint leaves converging on both sides in the Vietoris sense. -/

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

variable {S} {c : ℕ → ℂ}

theorem CompactLeaf.unique (hu : S.CompactLeaf u) (hv : S.CompactLeaf v)
    (hx : x ∈ S.cycleCurve u) (hy : x ∈ S.cycleCurve v) :
    S.cycleCurve u = S.cycleCurve v := by
  rw [← hu.leaf] at hx
  rw [← hv.leaf] at hy
  ext y
  rw [← hu.leaf,← hv.leaf]
  exact ⟨fun e => Relation.EqvGen.trans _ _ _ hy
      (.trans _ _ _ (.symm _ _ hx) e),fun e => Relation.EqvGen.trans _ _ _ hx
      (.trans _ _ _ (.symm _ _ hy) e)⟩

theorem CompactLeaf.disjoint (hu : S.CompactLeaf u) (hv : S.CompactLeaf v)
    (hne : minimalPeriod S.f u ≠ minimalPeriod S.f v) :
    Disjoint (S.cycleCurve u) (S.cycleCurve v) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hne
  rw [← hu.degree 0,← hv.degree 0,hu.unique hv hx hy]

theorem hit (h : Small S.f c) (hx : x ∈ S.center) (hu : U ∈ 𝓝 x) :
    ∀ᶠ k in atTop, (S.cycleCurve (c k) ∩ U).Nonempty := by
  obtain ⟨b,rfl⟩ := hx
  let z := (S.fundamental b).choose
  have hz : z ∈ S.strip := S.fundamental_mem b
  have ht : Tendsto c atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [h.shrinks ε he] with k hk
    rw [dist_zero_right]
    exact hk 0
  have ht' : Tendsto (fun k => S.point (z,c k)) atTop (𝓝 (S.zeroSection b)) :=
    (S.point_hol (S.middle hz)).continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds ht)
  filter_upwards [ht'.eventually_mem hu] with k hk
  exact ⟨_,⟨(z,c k),⟨hz,0,rfl⟩,rfl⟩,hk⟩

end Data

end
end ANNS.ChapterIV.Suspension
