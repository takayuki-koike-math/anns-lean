module

public import ANNSUedaBridge.FormalPullCompletion
public import ANNSUedaBridge.SchroederPicard

/-! # ANNS IV.7.4. The common zero section and the holomorphic retraction. -/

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
open ANNS.ChapterIII.SmallCycles SmoothCurve
open Infinitesimal Ueda.Formal Ueda.Geometry
namespace Data
variable (S : Data) (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ)
variable {n m : ℕ} {a b : ℂ} {x : S.Surface}
variable {p : S.center}

theorem zero_down_on (hx : x ∈ S.center) : S.zeroSection (S.down x) = x := by
  obtain ⟨t,rfl⟩ := hx
  rw [S.down_zero t]

theorem continuous_down : Continuous S.down := by
  let := S.lattice.chartedSpace
  exact S.down_hol.continuous

def centerRetract (p : S.center) : PointMap p p where
  f := S.zeroSection ∘ S.down
  fixed := S.zero_down_on p.property
  hol := by
    let := S.lattice.chartedSpace
    exact Eventually.of_forall fun x => (S.zero_hol _).comp x (S.down_hol x)
  center := Eventually.of_forall fun _ _ => S.zero_mem _

theorem centerRetract_id (p : S.center) :
    ∀ᶠ x in 𝓝 p.val, x ∈ S.center → (S.centerRetract p).f x = x :=
  Eventually.of_forall fun _ hx => S.zero_down_on hx

/-- Identity on the marked elliptic curve, with the two realizations as zero sections. -/
def centerEquiv : S.center ≃ₜ S.model.center where
  toFun x := ⟨S.model.zeroSection (S.down x.val),S.model.zero_mem _⟩
  invFun y := ⟨S.zeroSection (S.model.down y.val),S.zero_mem _⟩
  left_inv x := by
    apply Subtype.ext
    exact (congrArg S.zeroSection (S.model.down_zero _)).trans (S.zero_down_on x.property)
  right_inv y := by
    apply Subtype.ext
    exact (congrArg S.model.zeroSection (S.down_zero _)).trans (S.model.zero_down_on y.property)
  continuous_toFun := (S.model.zero_continuous.comp
    (S.continuous_down.comp continuous_subtypeVal)).subtype_mk _
  continuous_invFun := (S.zero_continuous.comp
    (S.model.continuous_down.comp continuous_subtypeVal)).subtype_mk _

theorem carry_chart (hi : p.val ∈ (S.chart a).source) :
    (S.centerEquiv p).val ∈ (S.model.chart a).source ∧
    S.model.chart a (S.centerEquiv p).val = S.chart a p.val := by
  have h : S.chart a p.val ∈ S.model.box a := by
    refine ⟨⟨(S.chart_window hi).1,?_⟩,((S.chart a).map_source hi).2⟩
    rw [(S.chart_center hi).mp p.property]
    exact S.model.germ.zero
  have he : S.model.point (S.chart a p.val) = (S.centerEquiv p).val := by
    change _ = S.model.zeroSection (S.down p.val)
    rw [S.down_chart hi]
    exact (congrArg S.model.point (show S.chart a p.val = ((S.chart a p.val).1,0) from
      Prod.ext rfl ((S.chart_center hi).mp p.property))).trans
      (S.model.point_zero (S.chart_window hi).1)
  rw [← he]
  exact ⟨(S.model.chart a).map_target h,S.model.chart_point h⟩

end Data

end
end ANNS.ChapterIV.Suspension
