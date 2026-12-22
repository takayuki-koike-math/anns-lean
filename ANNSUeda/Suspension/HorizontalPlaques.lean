module

public import ANNSUeda.Suspension.FirstReturn

/-! # ANNS IV.7. Horizontal plaques and the compact leaf. -/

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

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

open Metric

/-- Horizontal discs in the actual suspension atlas, before taking the quotient. -/
def plaques (_a b t : ℂ) (r : ℝ) : Set S.Surface :=
  (fun z => S.point (z,t)) '' ball b r

def diskFits (a b t : ℂ) (r : ℝ) : Prop :=
  ∀ z ∈ ball b r, (z,t) ∈ S.box a

def samePlaque (x y : S.Surface) : Prop :=
  ∃ a b t r, S.diskFits a b t r ∧ x ∈ S.plaques a b t r ∧ y ∈ S.plaques a b t r

def leaf (x : S.Surface) := {y | Relation.EqvGen S.samePlaque x y}

theorem plaque_chart {a b t : ℂ} {r : ℝ} (h : S.diskFits a b t r) {x : S.Surface}
    (hx : x ∈ (S.chart a).source) :
    x ∈ S.plaques a b t r ↔ (S.chart a x).1 ∈ ball b r ∧ S.wcoord a x = t := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [S.chart_point (h _ hz),S.wcoord_point (h _ hz)]
    exact ⟨hz,rfl⟩
  · rintro ⟨hz,he⟩
    refine ⟨(S.chart a x).1,hz,?_⟩
    change (S.chart a x).2 = t at he
    rw [← he]
    exact S.point_chart hx

theorem plaque_connected {a b t : ℂ} {r : ℝ} (h : S.diskFits a b t r) (hr : 0 < r) :
    IsPathConnected (S.plaques a b t r) := by
  have he : IsPathConnected (ball b r) := (convex_ball _ _).isPathConnected ⟨_,mem_ball_self hr⟩
  exact he.image' (S.continuous_point.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun z hz => (h z hz).1))

theorem invariant {x y : S.Surface} (h : Relation.EqvGen S.samePlaque x y) :
    x ∈ S.center ↔ y ∈ S.center := by
  induction h with
  | rel x y h =>
    obtain ⟨a,b,t,r,hd,⟨z,hz,rfl⟩,u,hu,rfl⟩ := h
    exact (S.point_center (hd _ hz).1).trans (S.point_center (hd _ hu).1).symm
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h k => exact h.trans k

theorem plaque_near (x : S.center) : ∀ᶠ y : S.center in 𝓝 x, S.samePlaque x.val y.val := by
  obtain ⟨a,ha⟩ := S.chart_cover x.val
  let b := (S.chart a x.val).1
  have he := (S.chart_center ha).mp x.property
  have hb : (b,0) ∈ S.box a := by
    rw [← he]
    exact (S.chart a).map_source ha
  obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp
    ((continuous_id.prodMk (continuous_const (y := (0:ℂ)))).continuousAt
      (x := b) ((S.open_box a).mem_nhds hb))
  have hd' : S.diskFits a b 0 r := fun _ hz => hd hz
  have hc := ((S.chart a).continuousAt ha).fst.comp
    (continuous_subtypeVal.continuousAt (x := x))
  filter_upwards [hc (ball_mem_nhds _ hr),
    continuous_subtypeVal.continuousAt ((S.chart a).open_source.mem_nhds ha)] with y hy hy'
  exact ⟨a,b,0,r,hd',(S.plaque_chart hd' ha).mpr ⟨mem_ball_self hr,he⟩,
    (S.plaque_chart hd' hy').mpr ⟨hy,(S.chart_center hy').mp y.property⟩⟩

theorem center_leaf {x : S.Surface} (hx : x ∈ S.center) : S.leaf x = S.center := by
  let _ := isConnected_iff_connectedSpace.mp S.connected
  have hl : IsLocallyConstant (fun z : S.center => z.val ∈ S.leaf x) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    filter_upwards [S.plaque_near z] with v hv
    have h : Relation.EqvGen S.samePlaque z.val v.val := .rel _ _ hv
    exact propext ⟨fun e => Relation.EqvGen.trans _ _ _ e (.symm _ _ h),
      fun e => Relation.EqvGen.trans _ _ _ e h⟩
  ext y
  refine ⟨fun h => (S.invariant h).mp hx,fun hy => ?_⟩
  exact Eq.mp (hl.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩) (Relation.EqvGen.refl x)

end Data

end
end ANNS.ChapterIV.Suspension
