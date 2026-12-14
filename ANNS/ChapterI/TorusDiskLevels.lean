module

public import ANNS.ChapterI.TorusCap

/-! # I.8.11. The first disk and the disk cut out by the last saddle -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff

namespace ANNS.TorusHeight

def capDisk (c : ℝ) (hc : c < -1) :
    closedLevel c ≃ₜ planar (c+3) where
  toFun x := ⟨toCap x.val,by
    have h : x.val ∈ cap := ⟨x.property.1,x.property.2.trans_lt hc⟩
    exact (cap_norm h).le.trans (add_le_add_left x.property.2 _)⟩
  invFun p := ⟨fromCap p.val,by
    have h : p.val.1^2 + p.val.2^2 ≤ c+3 := p.property
    exact ⟨(cap_recover p.val (by linarith)).1,by rw [cap_height]; linarith⟩⟩
  left_inv x := Subtype.ext (cap_left ⟨x.property.1,x.property.2.trans_lt hc⟩)
  right_inv p := by
    have h : p.val.1^2 + p.val.2^2 ≤ c+3 := p.property
    exact Subtype.ext (cap_recover p.val (by linarith)).2
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have h : x.val ∈ cap := ⟨x.property.1,x.property.2.trans_lt hc⟩
    exact (smooth_toCap h).continuousAt.comp continuous_subtypeVal.continuousAt
  continuous_invFun := by
    apply Continuous.subtype_mk
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    have h : p.val.1^2 + p.val.2^2 ≤ c+3 := p.property
    exact (smooth_fromCap (p:=p.val) (by linarith)).continuousAt.comp
      continuous_subtypeVal.continuousAt

def reflect (x : Space) : Space := (-x.1,x.2)

theorem reflect_mem (x : Space) : reflect x ∈ torus ↔ x ∈ torus := by
  rw [meridian_iff,meridian_iff]
  simp [reflect,radial]

def missingDisk (c : ℝ) := {x ∈ torus | c < x.1}

theorem punctured_level (c : ℝ) : closedLevel c = torus \ missingDisk c := by
  ext x
  simp only [closedLevel,missingDisk,mem_ofPred_eq,Set.mem_sdiff,← not_lt]
  tauto

def topDisk (c : ℝ) (hc : 1 < c) :
    missingDisk c ≃ₜ {p : ℝ × ℝ | p.1^2 + p.2^2 < 3-c} where
  toFun x := ⟨toCap (reflect x.val),by
    have h : reflect x.val ∈ cap :=
      ⟨(reflect_mem _).mpr x.property.1,neg_lt_neg (hc.trans x.property.2)⟩
    change _ ^ 2 + _ ^ 2 < _
    rw [cap_norm h]
    change -x.val.1 + 3 < 3-c
    linarith [x.property.2]⟩
  invFun p := ⟨reflect (fromCap p.val),by
    have h : p.val.1^2 + p.val.2^2 < 3-c := p.property
    refine ⟨(reflect_mem _).mpr (cap_recover p.val (by linarith)).1,?_⟩
    change c < -(fromCap p.val).1
    rw [cap_height]
    linarith⟩
  left_inv x := by
    have h : reflect x.val ∈ cap :=
      ⟨(reflect_mem _).mpr x.property.1,neg_lt_neg (hc.trans x.property.2)⟩
    apply Subtype.ext
    change reflect (fromCap (toCap (reflect x.val))) = _
    rw [cap_left h]
    simp [reflect]
  right_inv p := by
    have h : p.val.1^2 + p.val.2^2 < 3-c := p.property
    apply Subtype.ext
    change toCap (reflect (reflect (fromCap p.val))) = _
    rw [show reflect (reflect (fromCap p.val)) = fromCap p.val by simp [reflect]]
    exact (cap_recover _ (by linarith)).2
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have h : reflect x.val ∈ cap :=
      ⟨(reflect_mem _).mpr x.property.1,neg_lt_neg (hc.trans x.property.2)⟩
    have r : Continuous reflect := by unfold reflect; fun_prop
    exact ((smooth_toCap h).continuousAt.comp r.continuousAt).comp continuous_subtypeVal.continuousAt
  continuous_invFun := by
    apply Continuous.subtype_mk
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    have h : p.val.1^2 + p.val.2^2 < 3-c := p.property
    have r : Continuous reflect := by unfold reflect; fun_prop
    exact r.continuousAt.comp ((smooth_fromCap (p:=p.val) (by linarith)).continuousAt.comp
      continuous_subtypeVal.continuousAt)

end ANNS.TorusHeight
