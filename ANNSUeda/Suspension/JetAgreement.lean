module

public import ANNSUeda.Suspension.Higher
public import ANNSUeda.Suspension.Proposition71

/-! # ANNS IV.7. The k-th transverse coefficient is independent of the patch. -/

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
variable {k : ℕ}

namespace Higher
variable {S} (L : Higher S k) {i j : L.J}

theorem common_contact (hz : z ∈ S.strip) (hi : L.onPatch i z) (hj : L.onPatch j z) :
    ∃ H, Jet.Contact (L.valueAt i z) (L.valueAt j z) (k+1) H := by
  let x := S.point (z,0)
  let V := L.B.domain i ∩ L.B.domain j ∩ (S.chart z).source
  have hV : IsOpen V := ((L.B.isOpen i).inter (L.B.isOpen j)).inter (S.chart z).open_source
  have hb : x ∈ (S.chart z).source := S.point_source hz
  have hv : x ∈ V := ⟨⟨hi,hj⟩,hb⟩
  have hx : x ∈ S.center := (S.point_center (S.middle hz)).mpr rfl
  let g := S.wcoord z
  let f := fun y => L.B.coord i y - L.B.coord j y
  have hg : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ g V :=
    (S.wcoord_hol z).mono inter_subset_right
  have hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f V :=
    ((L.B.holomorphic i).mono (show V ⊆ L.B.domain i from fun _ h => h.1.1)).sub
      ((L.B.holomorphic j).mono (show V ⊆ L.B.domain j from fun _ h => h.1.2))
  have hgen : Ideal.span {Ueda.Main.scalarPointGerm V hV g hg x hv} = ideal S.center x :=
    S.cover.generates z x ⟨hx,hb⟩
  have hmem : Ueda.Main.scalarPointGerm V hV f hf x hv ∈ ideal S.center x ^ (k+1) :=
    L.diff_mem hx hi hj
  obtain ⟨W,a,hW,hxW,_,hhol,hfac⟩ :=
    Ueda.exists_local_factor_of_center_power S.center V hV g f hg hf x hv hgen (k+1) hmem
  let l := fun t => S.point (z,t)
  have hl := Lift.fiber_hol S hz
  refine ⟨a ∘ l,Jet.analytic (((hhol.contMDiffAt (hW.mem_nhds hxW)).comp 0 hl).contDiffAt),?_⟩
  have ht : ContinuousAt (fun t : ℂ => (z,t)) 0 := continuousAt_const.prodMk continuousAt_id
  filter_upwards [ht ((S.open_box z).mem_nhds (S.box_self (S.middle hz))),
    hl.continuousAt (hW.mem_nhds hxW)] with t ht' ht''
  have hw : g (l t) = t := S.wcoord_point ht'
  have h : L.valueAt i z t - L.valueAt j z t = g (l t) ^ (k+1) * (a ∘ l) t := hfac ht''
  rwa [hw] at h

theorem common (hz : z ∈ S.strip) (hi : L.onPatch i z) (hj : L.onPatch j z) :
    iteratedDeriv k (L.valueAt i z) 0 = iteratedDeriv k (L.valueAt j z) 0 := by
  obtain ⟨H,hH⟩ := L.common_contact hz hi hj
  have he : Jet.Contact (L.valueAt i z) (L.valueAt j z) k (fun t => t * H t) := by
    refine ⟨analyticAt_id.mul hH.1,?_⟩
    filter_upwards [hH.2] with w hw
    rw [hw,pow_succ,mul_assoc]
  simpa only [zero_mul,mul_zero,sub_eq_zero] using Jet.leading (L.hol hz hi) (L.hol hz hj) he

end Higher

end Data

end
end ANNS.ChapterIV.Suspension
