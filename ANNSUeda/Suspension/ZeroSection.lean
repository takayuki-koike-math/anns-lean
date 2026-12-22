module

public import ANNSUeda.Suspension.SurfaceAtlas

/-! # ANNS IV.7. The projection to the elliptic curve and its zero section. -/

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

def down : S.Surface → Torus :=
  Quotient.lift (fun p : S.window => S.base p.val.1) (by
    intro p q h
    exact (show S.Related p.val q.val from h).1)

theorem down_point (hp : p ∈ S.window) : S.down (S.point p) = S.base p.1 := by
  rw [S.point_of hp]
  rfl

def zeroSection (x : Torus) : S.Surface := S.point ((S.fundamental x).choose,0)

theorem fundamental_mem (x : Torus) : (S.fundamental x).choose ∈ S.strip :=
  S.contains (S.fundamental x).choose_spec.2.1 (S.fundamental x).choose_spec.2.2.le

theorem point_zero (hz : z ∈ S.strip) : S.point (z,0) = S.zeroSection (S.base z) := by
  have hw := S.fundamental_mem (S.base z)
  have he := (S.fundamental (S.base z)).choose_spec.1.symm
  apply (S.point_eq (S.middle hz) (S.middle hw)).mpr
  refine ⟨he,?_⟩
  rcases S.alternatives hz hw he with h|h|h
  · exact .inl ⟨h,rfl⟩
  · exact .inr (.inl ⟨h,S.germ.fixed.symm⟩)
  · exact .inr (.inr ⟨h,S.germ.fixed.symm⟩)

theorem down_zero : LeftInverse S.down S.zeroSection := by
  intro x
  unfold zeroSection
  rw [S.down_point (S.middle (S.fundamental_mem x))]
  exact (S.fundamental x).choose_spec.1

def center : Set S.Surface := range S.zeroSection

theorem zero_mem (x : Torus) : S.zeroSection x ∈ S.center := mem_range_self x

theorem point_center (hp : p ∈ S.window) : S.point p ∈ S.center ↔ p.2 = 0 := by
  constructor
  · rintro ⟨x,hx⟩
    have h := (S.point_eq hp (S.middle (S.fundamental_mem x))).mp hx.symm
    rcases h.2 with h|h|h
    · exact h.2
    · exact h.2.trans S.germ.fixed
    · exact (S.germ.zero_iff hp.2).mp h.2.symm
  · intro hw
    have e : p = (p.1,0) := Prod.ext rfl hw
    rw [e,S.point_zero hp.1]
    exact S.zero_mem _

theorem chart_center {a : ℂ} {x : S.Surface} (hx : x ∈ (S.chart a).source) :
    x ∈ S.center ↔ (S.chart a x).2 = 0 := by
  have h := S.point_center (S.chart_window hx)
  rwa [S.point_chart hx] at h

theorem down_chart {a : ℂ} {x : S.Surface} (hx : x ∈ (S.chart a).source) :
    S.down x = S.base (S.chart a x).1 := by
  have h := S.down_point (S.chart_window hx)
  rwa [S.point_chart hx] at h

end Data

end
end ANNS.ChapterIV.Suspension
