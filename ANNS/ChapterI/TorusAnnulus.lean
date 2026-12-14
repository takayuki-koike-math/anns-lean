module

public import ANNS.ChapterI.TorusBand

/-! # I.8.11. The closed middle sublevel is an annulus -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff

namespace ANNS.TorusHeight

open Real
variable {c : ℝ}

theorem offset_mem (lo : -1 < c) (hi : c < 1) {x : Space} (hx : x ∈ closedLevel c) :
    offset c x ∈ Icc (-1:ℝ) 1 := by
  have hr := (radius_bounds hx.1).1
  have hpos : 0 < radial x + c := by linarith
  have hs : offset c x ^ 2 ≤ 1 := by
    rw [offset,div_pow,sq_sqrt hpos.le,div_le_iff₀ hpos,one_mul,
      along_sq (hx.2.trans_lt (hi.trans_le hr))]
    exact add_le_add_right hx.2 _
  constructor <;> nlinarith [sq_nonneg (offset c x - 1),sq_nonneg (offset c x + 1)]

theorem band_left (lo : -1 < c) (hi : c < 1) (x : closedLevel c) :
    band c (latitude ⟨x.val,x.property.1⟩) (offset c x.val) = x.val := by
  have hr := (radius_bounds x.property.1).1
  rw [band,major_latitude,offset,div_mul_cancel₀ _
    (sqrt_pos_of_pos (by linarith : 0 < radial x.val + c)).ne']
  exact rebuild_along (x.property.2.trans_lt (hi.trans_le hr))

def annulus (c : ℝ) (lo : -1 < c) (hi : c < 1) :
    closedLevel c ≃ₜ Circle × Icc (-1:ℝ) 1 where
  toFun x := (latitude ⟨x.val,x.property.1⟩,⟨offset c x.val,offset_mem lo hi x.property⟩)
  invFun q := ⟨band c q.1 q.2.val,band_mem lo hi q.1 q.2.property⟩
  left_inv x := Subtype.ext (band_left lo hi x)
  right_inv q := Prod.ext (band_recover lo hi q.1 q.2.property).1
    (Subtype.ext (band_recover lo hi q.1 q.2.property).2)
  continuous_toFun := by
    refine Continuous.prodMk (continuous_latitude.comp
      (continuous_subtypeVal.subtype_mk (fun x : closedLevel c ↦ x.property.1))) ?_
    apply Continuous.subtype_mk
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hr := (radius_bounds x.property.1).1
    have hh : ContinuousAt (offset c) x.val :=
      (continuous_along (x.property.2.trans_lt (hi.trans_le hr))).div
        ((continuous_radial.add continuous_const).sqrt.continuousAt)
        (sqrt_pos_of_pos (by linarith : 0 < radial x.val + c)).ne'
    exact hh.comp continuous_subtypeVal.continuousAt
  continuous_invFun := by
    apply Continuous.subtype_mk
    unfold band rebuild major
    fun_prop

end ANNS.TorusHeight
