module

public import ANNSUeda.Suspension.NormalCharacter

/-! # ANNS IV.7. A trivial power gives a locally constant frame on the whole strip. -/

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

open SmoothCurve Ueda

theorem convex_strip : Convex ℝ S.strip := by
  exact (convex_halfSpace_gt Complex.imLm.isLinear (-S.τ.im/4)).inter (convex_halfSpace_lt Complex.imLm.isLinear (5*S.τ.im/4))

theorem zero_strip : (0:ℂ) ∈ S.strip := S.zero.1
theorem tau_strip : S.τ ∈ S.strip := S.contains S.upper.le le_rfl

def pathPoint (z : ℂ) : S.center := ⟨S.zeroSection (S.base z),S.zero_mem _⟩

theorem pathPoint_val (hz : z ∈ S.strip) : (S.pathPoint z).val = S.point (z,0) :=
  (S.point_zero hz).symm

theorem pathPoint_continuous : Continuous S.pathPoint :=
  (S.zero_continuous.comp S.lattice.local_homeomorph.continuous).subtype_mk _

theorem pathPoint_patch (hu : ‖S.μ‖ = 1) {a : ℂ} (h : (z,0) ∈ S.box a) :
    S.pathPoint z ∈ (S.system hu).patches a := by
  change (S.pathPoint z).val ∈ (S.chart a).source
  rw [S.pathPoint_val h.1.1]
  exact (S.chart a).map_target h

theorem cochain_local (hu : ‖S.μ‖ = 1)
    (u : Flat.Cochain (S.system hu).patches) (z : S.strip) :
    ∀ᶠ w : S.strip in 𝓝 z, ∃ h : (w.val,0) ∈ S.box z.val,
      u z.val ⟨S.pathPoint w,S.pathPoint_patch hu h⟩ =
      u z.val ⟨S.pathPoint z,S.pathPoint_patch hu (S.box_self (S.middle z.property))⟩ := by
  let x : ↥((S.system hu).patches z.val) :=
    ⟨S.pathPoint z,S.pathPoint_patch hu (S.box_self (S.middle z.property))⟩
  have h := (IsLocallyConstant.iff_eventually_eq _).mp (u z.val).isLocallyConstant x
  obtain ⟨V,hV,hx⟩ := mem_nhds_iff.mp h
  obtain ⟨W,hW,he⟩ := isOpen_induced_iff.mp hx.1
  have hx' : S.pathPoint z ∈ W := show x ∈ Subtype.val ⁻¹' W by rw [he]; exact hx.2
  have ht : Continuous (fun t : S.strip => ((t.val,(0:ℂ)))) :=
    continuous_subtypeVal.prodMk continuous_const
  filter_upwards [(S.pathPoint_continuous.comp continuous_subtypeVal).continuousAt.preimage_mem_nhds
    (hW.mem_nhds hx'),ht.continuousAt.preimage_mem_nhds
    ((S.open_box z.val).mem_nhds (S.box_self (S.middle z.property)))] with w hw hb
  refine ⟨hb,hV ?_⟩
  rw [← he]
  exact hw

end Data

end
end ANNS.ChapterIV.Suspension
