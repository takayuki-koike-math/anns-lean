module

public import ANNSUeda.Suspension.AnnularHolomorphic

/-! # ANNS IV.7. The two components of the intersection, in the coordinate on B. -/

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
variable {ε : ℝ} {ζ ξ : ℂ}

def shift (ζ : ℂ) := cyl (logarithm ζ - S.τ)

theorem shift_value (h : ζ ≠ 0) : S.shift ζ = ζ / S.annularRatio := by
  refine (eq_div_iff (cyl_nonzero _)).mpr ?_
  rw [shift,← cyl_add,sub_add_cancel,cyl_log h]

theorem projection_shift (ζ : ℂ) : S.projection (S.shift ζ) = S.projection ζ := by
  rw [shift,S.proj_cyl,map_sub,S.tau,sub_zero];rfl

theorem inner_negative (he : S.Narrow ε) (h : ζ ∈ collar ε) (hn : ‖ζ‖ < 1) : ζ ∈ S.innerA := by
  have hl := (S.collar_height he h).1
  have h0 := cyl_log (S.collar_ne_zero he h)
  have hd := cyl_neg.mp ((congrArg norm h0).trans_lt hn)
  rw [← h0,S.cyl_inner]
  exact ⟨by linarith [S.upper],hd⟩

theorem collar_positive (he : S.Narrow ε) (h : ζ ∈ collar ε) (hn : 1 < ‖ζ‖) :
    0 < (logarithm ζ).im ∧ (logarithm ζ).im < S.τ.im := by
  have hd := cyl_pos.mp (hn.trans_eq (congrArg norm (cyl_log (S.collar_ne_zero he h))).symm)
  exact ⟨hd,by linarith [(S.collar_height he h).2,S.upper]⟩

theorem inner_positive (he : S.Narrow ε) (h : ζ ∈ collar ε) (hn : 1 < ‖ζ‖) :
    S.shift ζ ∈ S.innerA := by
  obtain ⟨hl,hr⟩ := S.collar_positive he h hn
  rw [shift,S.cyl_inner,Complex.sub_im]
  constructor <;> linarith

theorem strip_from_collar (he : S.Narrow ε) (h : ζ ∈ collar ε) :
    logarithm ζ ∈ S.strip := by
  obtain ⟨hl,hr⟩ := S.collar_height he h
  exact ⟨hl,by linarith [S.upper]⟩

theorem same_radius (he : S.Narrow ε) (h : ζ ∈ collar ε) (hr : ‖ζ‖ = 1) :
    S.projection ζ ∉ S.projection '' S.innerA := by
  rintro ⟨ξ,hx,hs⟩
  have h0 := cyl_log (S.collar_ne_zero he h)
  have h1 := (congrArg norm h0).trans hr
  have hz : (logarithm ζ).im = 0 := le_antisymm
    (not_lt.mp (fun k => h1.not_gt (cyl_pos.mpr k)))
    (not_lt.mp (fun k => h1.not_lt (cyl_neg.mpr k)))
  have ht : S.base (S.sheet ξ) = S.base (logarithm ζ) := (S.proj_sheet _).trans hs
  obtain ⟨hl,hu⟩ := S.inner_height hx
  have la : (S.sheet ξ).im = (logarithm ξ).im + S.τ.im := Complex.add_im _ _
  rcases S.alternatives (S.thinA.inside _ hx) (S.strip_from_collar he h) ht with h'|h'|h'
    <;> linarith [S.upper]

end Data

end
end ANNS.ChapterIV.Suspension
