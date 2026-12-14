module

public import ANNS.ChapterI.NormalLineFrame

/-! # I.8.56. A normal frame coherently labels the germ of each side -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.Hypersurface

variable {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : Set X}

namespace NormalFrame

variable (A : NormalFrame Y F)

theorem basis (i : Y) {s : Set X} (hs : s ∈ 𝓝 i.val) :
    ∃ W : Set X, IsOpen W ∧ i.val ∈ W ∧ W ⊆ s ∧ W ⊆ (A.chart i).source ∧
      ∀ b, IsOpen (W ∩ side Y (A.label i) b) ∧ IsConnected (W ∩ side Y (A.label i) b) ∧
        i.val ∈ closure (W ∩ side Y (A.label i) b) := by
  obtain ⟨W,wo,wi,wc,ws,hw⟩ := chart_halves (A.chart i) (A.mem i) (A.center i) (A.normal i i) hs
  refine ⟨W,wo,wi,ws,wc,fun b ↦ ?_⟩
  have he : W ∩ side Y (A.label i) b=W ∩ {z | A.eqn i z ∈ half b} := by
    ext z
    exact and_congr_right fun hz ↦ A.side_iff i (wc hz) b
  rw [he]
  have aux (T : Set X) (ht : T ∈ 𝓝 i.val) :
      (T ∩ (W ∩ {z | A.eqn i z ∈ half b})).Nonempty := by
    obtain ⟨z,⟨hz,hz'⟩,h,_⟩ := A.crossing i i (A.mem i) (mul_self_pos.mpr (A.nonzero i)) b
      (inter_mem ht (wo.mem_nhds wi))
    exact ⟨z,hz,hz',h⟩
  exact ⟨(hw b).1,⟨(aux _ univ_mem).mono inter_subset_right,(hw b).2⟩,
    mem_closure_iff_nhds.mpr aux⟩

theorem labels_agree (i j : Y) (hj : j.val ∈ (A.chart i).source)
    (hi : 0 < A.normal i i*A.normal i j) : A.label i =ᶠ[𝓝 j.val] A.label j := by
  obtain ⟨W,wo,wj,wi,wc,hw⟩ := A.basis j ((A.chart i).open_source.mem_nhds hj)
  filter_upwards [wo.mem_nhds wj] with x hx
  by_cases hy : x ∈ Y
  · simp only [label,(A.eqn_zero i (wi hx)).mp hy,(A.eqn_zero j (wc hx)).mp hy]
  let b := A.label j x
  let S := W ∩ side Y (A.label j) b
  obtain ⟨z,hz,hzi,hzj⟩ := A.crossing i j hj hi b (wo.mem_nhds wj)
  have hzm : z ∈ S := ⟨hz,(A.side_iff j (wc hz) b).mpr hzj⟩
  have hn : ∀ y ∈ S,A.eqn i y ≠ 0 := fun y h ↦ mt (A.eqn_zero i (wi h.1)).mpr h.2.1
  have hxm : x ∈ S := ⟨hx,hy,rfl⟩
  have h := same_half (hw b).2.1.isPreconnected
    ((A.eqn_continuous i).mono (inter_subset_left.trans wi)) hn hzm hxm hzi
  exact (half_sign.mp h).2

def coorientation : Coorientation Y where
  label := A.label
  compatible i := by
    have h : ContinuousAt (fun j ↦ A.normal i i*A.normal i j) i :=
      continuousAt_const.mul (A.cont i)
    filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
      ((A.chart i).open_source.mem_nhds (A.mem i)),
      h.preimage_mem_nhds (isOpen_Ioi.mem_nhds (mul_self_pos.mpr (A.nonzero i)))]
      with j hj hpos
    exact A.labels_agree i j hj hpos
  local_sides i _ hs := by
    obtain ⟨W,wo,wi,ws,_,hw⟩ := A.basis i hs
    exact ⟨W,wo,wi,ws,hw⟩

end NormalFrame

end ANNS.Hypersurface
