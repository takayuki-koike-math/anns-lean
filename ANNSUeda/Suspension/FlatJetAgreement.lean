module

public import ANNSUeda.Suspension.FlatJet

/-! # ANNS IV.7. The jets after any number of input iterates are independent of the patch. -/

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

namespace FlatJet
variable {S} (L : FlatJet S k) {i j : L.J}

theorem common_contact (hz : z ∈ S.strip) (hi : L.patch i z) (hj : L.patch j z) :
    ∃ H, Jet.Contact (L.coord i z) (L.coord j z) (k+1) H := by
  let x := S.point (z,0)
  let V := L.B.domain i ∩ L.B.domain j ∩ (S.chart z).source
  have hV : IsOpen V := ((L.B.isOpen i).inter (L.B.isOpen j)).inter (S.chart z).open_source
  have hb : x ∈ (S.chart z).source := S.point_source hz
  have hv : x ∈ V := ⟨⟨hi,hj⟩,hb⟩
  have hx : x ∈ S.center := (S.point_center (S.middle hz)).mpr rfl
  let g := S.wcoord z
  let f := fun y => L.twist i z * L.B.coord i y - L.twist j z * L.B.coord j y
  have hg : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ g V :=
    (S.wcoord_hol z).mono inter_subset_right
  have hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f V :=
    (contMDiffOn_const.mul ((L.B.holomorphic i).mono (show V ⊆ L.B.domain i from fun _ h => h.1.1))).sub
      (contMDiffOn_const.mul ((L.B.holomorphic j).mono (show V ⊆ L.B.domain j from fun _ h => h.1.2)))
  have hgen : Ideal.span {Ueda.Main.scalarPointGerm V hV g hg x hv} = ideal S.center x :=
    S.cover.generates z x ⟨hx,hb⟩
  have hmem : Ueda.Main.scalarPointGerm V hV f hf x hv ∈ ideal S.center x ^ (k+1) :=
    by
      have e := Ideal.mul_mem_left (ideal S.center x ^ (k+1)) (scalar x (L.twist j z))
        (L.order j i x ⟨hx,hj,hi⟩)
      rw [mul_sub,← mul_assoc,← scalar_mul,show L.twist j z * L.B.transition j i x = _ from
        L.equation hz hj hi] at e
      exact e
  obtain ⟨W,a,hW,hxW,_,hhol,hfac⟩ :=
    Ueda.exists_local_factor_of_center_power S.center V hV g f hg hf x hv hgen (k+1) hmem
  let l := fun t => S.point (z,t)
  have hl := Lift.fiber_hol S hz
  refine ⟨a ∘ l,Jet.analytic (((hhol.contMDiffAt (hW.mem_nhds hxW)).comp 0 hl).contDiffAt),?_⟩
  have ht : ContinuousAt (fun t : ℂ => (z,t)) 0 := continuousAt_const.prodMk continuousAt_id
  filter_upwards [ht ((S.open_box z).mem_nhds (S.box_self (S.middle hz))),
    hl.continuousAt (hW.mem_nhds hxW)] with t ht' ht''
  have hw : g (l t) = t := S.wcoord_point ht'
  have h : L.coord i z t - L.coord j z t = g (l t) ^ (k+1) * (a ∘ l) t := hfac ht''
  rwa [hw] at h

def coefficient (r : ℕ) (z : ℂ) : ℂ :=
  if hz : z ∈ S.strip then
    iteratedDeriv k (L.coord (L.available hz).choose z ∘ (S.f : ℂ → ℂ)^[r]) 0 else 0

theorem coefficient_eq (r : ℕ) (hz : z ∈ S.strip) (hi : L.patch i z) :
    L.coefficient r z = iteratedDeriv k (L.coord i z ∘ (S.f : ℂ → ℂ)^[r]) 0 := by
  rw [coefficient,dite_eq_left hz]
  obtain ⟨H,h⟩ := L.common_contact hz (L.available hz).choose_spec hi
  exact Jet.same_after (L.hol hz (L.available hz).choose_spec) (L.hol hz hi) h
    (S.germ.iterate_analytic r) (S.germ.iterate_fixed_zero r)

theorem coeff_zero (hz : z ∈ S.strip) (hi : L.patch i z) :
    L.coefficient 0 z = iteratedDeriv k (L.coord i z) 0 := by
  rw [L.coefficient_eq _ hz hi,iterate_zero,comp_id]

end FlatJet

end Data

end
end ANNS.ChapterIV.Suspension
