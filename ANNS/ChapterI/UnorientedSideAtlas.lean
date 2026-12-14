module

public import ANNS.ChapterI.CoorientedSides
public import ANNS.ChapterI.GlobalBinaryLabel

/-! # I.8.58. Local two-sidedness without a chosen normal orientation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.Hypersurface

variable {X : Type*} [TopologicalSpace X] {Y : Set X}

/-- Both sides occur near every point of the hypersurface in a chart.
Small connected halves are only required at the center. -/
structure SideAtlas (Y : Set X) where
  U : X → Set X
  openU : ∀ i, IsOpen (U i)
  mem : ∀ i, i ∈ U i
  label : X → X → Bool
  sides : ∀ i b, IsOpen (U i ∩ side Y (label i) b)
  boundary : ∀ i x, x ∈ Y → x ∈ U i → ∀ b, x ∈ closure (U i ∩ side Y (label i) b)
  basis : ∀ x, x ∈ Y → ∀ s ∈ 𝓝 x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ s ∧
    ∀ b, IsPreconnected (W ∩ side Y (label x) b)

namespace SideAtlas

variable (A : SideAtlas Y)

include A in
theorem dense : Dense Yᶜ := by
  intro x
  by_cases hx : x ∈ Y
  · exact closure_mono (show A.U x ∩ side Y (A.label x) false ⊆ Yᶜ from fun _ h ↦ h.2.1) (A.boundary x x hx (A.mem x) false)
  · exact subset_closure hx

theorem see_both {x : X} (hx : x ∈ Y) {i : X} (hi : x ∈ A.U i) (b : Bool)
    {W : Set X} (hw : W ∈ 𝓝 x) : (W ∩ side Y (A.label i) b).Nonempty := by
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp (A.boundary i x hx hi b) _ hw
  exact ⟨z,hz,hz'.2⟩

theorem constant_label (i : X) {S : Set X} (hs : IsPreconnected S) (hu : S ⊆ A.U i)
    (hn : S ⊆ Yᶜ) : ∃ b, ∀ z ∈ S,A.label i z=b := by
  have hd : Disjoint (A.U i ∩ side Y (A.label i) false) (A.U i ∩ side Y (A.label i) true) :=
    disjoint_left.mpr fun _ h h' ↦ Bool.false_ne_true (h.2.2.symm.trans h'.2.2)
  have hsub : S ⊆ A.U i ∩ side Y (A.label i) false ∪ A.U i ∩ side Y (A.label i) true := by
    intro z hz
    cases h : A.label i z
    · exact Or.inl ⟨hu hz,hn hz,h⟩
    · exact Or.inr ⟨hu hz,hn hz,h⟩
  rcases hs.subset_or_subset (A.sides i false) (A.sides i true) hd hsub with h|h
  · exact ⟨false,fun _ hz ↦ (h hz).2.2⟩
  · exact ⟨true,fun _ hz ↦ (h hz).2.2⟩

theorem to_center (i x : X) (hi : x ∈ A.U i) :
    ∃ σ, Matches Y (A.label i) (A.label x) x σ := by
  by_cases hx : x ∈ Y
  · obtain ⟨W,wo,wx,wi,hW⟩ := A.basis x hx _ ((A.openU i).mem_nhds hi)
    choose p hp using fun b ↦ A.constant_label i (hW b) (inter_subset_left.trans wi) (fun _ hz ↦ hz.2.1)
    have hsur : Surjective p := by
      intro b
      obtain ⟨z,hz,hz'⟩ := A.see_both hx hi b (wo.mem_nhds wx)
      exact ⟨A.label x z,(hp _ z ⟨hz,hz'.1,rfl⟩).symm.trans hz'.2⟩
    refine ⟨Equiv.ofBijective p ⟨Finite.injective_iff_surjective.mpr hsur,hsur⟩,?_⟩
    filter_upwards [wo.mem_nhds wx] with z hz hn
    exact hp _ z ⟨hz,hn,rfl⟩
  · refine ⟨Equiv.swap (A.label x x) (A.label i x),?_⟩
    filter_upwards [(A.sides i (A.label i x)).mem_nhds (show x ∈ _ from ⟨hi,hx,rfl⟩),
      (A.sides x (A.label x x)).mem_nhds (show x ∈ _ from ⟨A.mem x,hx,rfl⟩)] with z hz hz' _
    rw [hz.2.2,hz'.2.2,Equiv.swap_apply_left]

def cover : LabelCover Y where
  U := A.U
  openU := A.openU
  mem := A.mem
  label := A.label
  dense := A.dense
  overlap i j x hi hj := by
    obtain ⟨p,hp⟩ := A.to_center i x hi
    obtain ⟨q,hq⟩ := A.to_center j x hj
    refine ⟨q.symm.trans p,?_⟩
    filter_upwards [hp,hq] with z hz hz' hn
    rw [hz hn,hz' hn,Equiv.trans_apply,Equiv.symm_apply_apply]

end SideAtlas

end ANNS.Hypersurface
