module

public import ANNSUeda.Suspension.LiftSection

/-! # ANNS IV.7. A prescribed conormal generator fixes the first derivative on each transverse line. -/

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

open SmoothCurve

variable {S} {hu : ‖S.μ‖ = 1} {J : Type} {Ω : Set S.Surface}
    {B : System S.center J Ω} {ι : J → ℂ}

namespace Lift

theorem fiber_hol (S : Data) (hz : z ∈ S.strip) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ (fun t => S.point (z,t)) 0 := by
  have h : ContDiff ℂ ∞ (fun t : ℂ => (z,t)) := contDiff_const.prodMk contDiff_id
  exact (S.point_hol (S.middle hz)).comp 0 h.contMDiff.contMDiffAt

theorem first_jet (hm : (S.system hu).Matches B ι) (hz : z ∈ S.strip)
    {i : J} (hi : S.point (z,0) ∈ B.domain i) :
    HasDerivAt (fun t => B.coord i (S.point (z,t)))
      (S.factor (S.chart (ι i) (S.point (z,0))) (z,0)) 0 := by
  let x := S.point (z,0)
  let c := S.factor (S.chart (ι i) x) (z,0)
  have hx : x ∈ S.center := (S.point_center (S.middle hz)).mpr rfl
  have ha : x ∈ (S.chart (ι i)).source := hm.sub i hi
  have hb : x ∈ (S.chart z).source := (S.chart z).map_target (S.box_self (S.middle hz))
  let V := B.domain i ∩ (S.chart z).source
  have hV : IsOpen V := (B.isOpen i).inter (S.chart z).open_source
  have hv : x ∈ V := ⟨hi,hb⟩
  let g := S.wcoord z
  let f := fun y => c * g y - B.coord i y
  have hg : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ g V :=
    (S.wcoord_hol z).mono inter_subset_right
  have hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f V :=
    (contMDiffOn_const.mul hg).sub ((B.holomorphic i).mono inter_subset_left)
  have hgen : Ideal.span {Ueda.Main.scalarPointGerm V hV g hg x hv} = ideal S.center x :=
    S.cover.generates z x ⟨hx,hb⟩
  have hmem : Ueda.Main.scalarPointGerm V hV f hf x hv ∈ ideal S.center x ^ 2 := by
    have h₁ := S.order hu (ι i) z x ⟨hx,ha,hb⟩
    have h₂ := hm.first i x ⟨hx,hi⟩
    have he : (S.system hu).transition (ι i) z x = c := by
      change S.factor _ (S.chart z x) = _
      rw [show S.chart z x = (z,0) from S.chart_point (S.box_self (S.middle hz))]
    rw [he] at h₁
    have h := (ideal S.center x ^ 2).sub_mem h₁ h₂
    rw [sub_sub_sub_cancel_right] at h
    exact h
  obtain ⟨W,a,hW,hxW,_,hhol,hfac⟩ :=
    Ueda.exists_local_factor_of_center_power S.center V hV g f hg hf x hv hgen 2 hmem
  let l := fun t => S.point (z,t)
  have hl := fiber_hol S hz
  have hd : DifferentiableAt ℂ (a ∘ l) 0 :=
    ((hhol.contMDiffAt (hW.mem_nhds hxW)).comp 0 hl).contDiffAt.differentiableAt (by simp)
  have he : (fun t => B.coord i (l t)) =ᶠ[𝓝 (0:ℂ)] fun t => c * t - t^2 * (a ∘ l) t := by
    have ht : ContinuousAt (fun t : ℂ => (z,t)) 0 := (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [ht.preimage_mem_nhds ((S.open_box z).mem_nhds (S.box_self (S.middle hz))),
      hl.continuousAt.preimage_mem_nhds (hW.mem_nhds hxW)] with t ht' ht''
    have hw : g (l t) = t := S.wcoord_point ht'
    have e : c * g (l t) - B.coord i (l t) = g (l t) ^ 2 * (a ∘ l) t := hfac ht''
    rw [hw] at e
    rw [← e,sub_sub_cancel]
  have h := ((hasDerivAt_id' (0:ℂ)).const_mul c).sub
    (((hasDerivAt_id' (0:ℂ)).pow 2).mul hd.hasDerivAt)
  simpa using h.congr_of_eventuallyEq he

end Lift

end Data

end
end ANNS.ChapterIV.Suspension
