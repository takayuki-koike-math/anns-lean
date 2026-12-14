module

public import ANNS.ChapterI.LocalInverseGerms

/-! # I.8.4. Global inverse with regularity inherited from ambient inverse germs -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.NormalTube

open Classical
variable {V C : Type*} [TopologicalSpace V] [TopologicalSpace C]
    {S : Set V} {F : S → C} {P : (C → V) → C → Prop} {U : Set S}

def back (F : S → C) (U : Set S) (d : S) (y : C) : S :=
  if h : y ∈ F '' U then h.choose else d

omit [TopologicalSpace V] [TopologicalSpace C] in
theorem back_spec (d : S) {y : C} (hy : y ∈ F '' U) :
    back F U d y ∈ U ∧ F (back F U d y)=y := by
  rw [back,dite_eq_left hy];exact hy.choose_spec

theorem back_regular (d : S) (ho : IsOpen U) (hin : InjOn F U)
    (hl : ∀ z ∈ U, LocalInverse F P z) {y : C} (hy : y ∈ F '' U) :
    ContinuousAt (back F U d) y ∧ ∃ g : C → V, P g y ∧
      Subtype.val ∘ back F U d =ᶠ[𝓝 y] g := by
  obtain ⟨z,hz,rfl⟩ := hy
  obtain ⟨g,he,hh⟩ := hl _ hz
  have hc := hh.self_of_nhds
  obtain ⟨A,hA,hU⟩ := Filter.mem_comap.mp
    ((show IsInducing (Subtype.val : S → V) from IsInducing.subtypeVal).nhds_eq_comap z ▸
      ho.mem_nhds hz : U ∈ Filter.comap Subtype.val (𝓝 z.val))
  have hg : A ∈ 𝓝 (g (F z)) := by rwa [he.self_of_nhds]
  have hB : Subtype.val ∘ back F U d =ᶠ[𝓝 (F z)] g := by
    filter_upwards [hh,hc.1.preimage_mem_nhds hg] with t ht hat
    obtain ⟨w,hw,hwt⟩ := ht.2.2
    have hw' : w ∈ U := hU (show w.val ∈ A from hw ▸ (show g t ∈ A from hat))
    have hs := back_spec d (F:=F) (U:=U) (y:=t) ⟨w,hw',hwt⟩
    rw [comp_apply,hin hs.1 hw' (hs.2.trans hwt.symm),hw]
  exact ⟨IsInducing.subtypeVal.continuousAt_iff.mpr (hc.1.congr_of_eventuallyEq hB),
    g,hc.2.1,hB⟩

def inverseChart (d : S) (ho : IsOpen U) (hin : InjOn F U)
    (hc : ContinuousOn F U) (hl : ∀ z ∈ U, LocalInverse F P z) :
    OpenPartialHomeomorph S C where
  source := U
  target := F '' U
  toFun := F
  invFun := back F U d
  map_source' z hz := ⟨z,hz,rfl⟩
  map_target' _ h := (back_spec d h).1
  left_inv' z hz := by
    have hs := back_spec d (F:=F) (U:=U) (y:=F z) ⟨z,hz,rfl⟩
    exact hin hs.1 hz hs.2
  right_inv' _ h := (back_spec d h).2
  open_source := ho
  open_target := open_range ho hl
  continuousOn_toFun := hc
  continuousOn_invFun := fun _ h ↦ (back_regular d ho hin hl h).1.continuousWithinAt

end ANNS.NormalTube
