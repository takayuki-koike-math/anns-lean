module

public import ANNSUedaBridge.SmallCyclesCompact

/-! # ANNS IV.7.4. Moving along the whole horizontal strip by actual plaques. -/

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

theorem same_sheet (hu : u ∈ S.f.source) (hz : z ∈ S.strip) :
    ∀ᶠ t in 𝓝 z, S.samePlaque (S.point (z,u)) (S.point (t,u)) := by
  have hb : (z,u) ∈ S.box z := S.box_self ⟨hz,hu⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    ((continuous_id.prodMk (continuous_const (y := u))).continuousAt
      (x := z) ((S.open_box z).mem_nhds hb))
  have hd : S.diskFits z z u r := fun _ hk => hs hk
  filter_upwards [ball_mem_nhds z hr] with t ht
  exact ⟨z,z,u,r,hd,⟨z,mem_ball_self hr,rfl⟩,t,ht,rfl⟩

theorem along_sheet (hu : u ∈ S.f.source) (hz : z ∈ S.strip) (ha : a ∈ S.strip) :
    Relation.EqvGen S.samePlaque (S.point (z,u)) (S.point (a,u)) := by
  let _ := isPreconnected_iff_preconnectedSpace.mp S.convex_strip.isPreconnected
  let x := S.point (z,u)
  have hl : IsLocallyConstant (fun y : S.strip => S.point (y.val,u) ∈ S.leaf x) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro y
    filter_upwards [continuous_subtypeVal.continuousAt.eventually
      (S.same_sheet hu y.property)] with t ht
    have he : Relation.EqvGen S.samePlaque (S.point (y.val,u)) (S.point (t.val,u)) :=
      .rel _ _ ht
    exact propext ⟨fun h => Relation.EqvGen.trans _ _ _ h (.symm _ _ he),
      fun h => Relation.EqvGen.trans _ _ _ h he⟩
  exact Eq.mp (hl.apply_eq_of_preconnectedSpace ⟨z,hz⟩ ⟨a,ha⟩) (Relation.EqvGen.refl x)

theorem joined_sheet (hu : u ∈ S.cycle w) (hz : z ∈ S.strip) (ha : a ∈ S.strip)
    (hw : u ∈ S.f.source) :
    JoinedIn (S.cycleCurve w) (S.point (z,u)) (S.point (a,u)) := by
  have ht := S.convex_strip.isPathConnected ⟨z,hz⟩
  have hj := ht.image' (S.continuous_point.comp
    (continuous_id.prodMk (continuous_const (y := u))).continuousOn (fun _ h => ⟨h,hw⟩))
  exact (hj.joinedIn _ (mem_image_of_mem _ hz) _ (mem_image_of_mem _ ha)).mono
    (by rintro _ ⟨y,hy,rfl⟩; exact ⟨(y,u),⟨hy,hu⟩,rfl⟩)

end Data

end
end ANNS.ChapterIV.Suspension
