module

public import ANNS.ChapterI.GreeneThresholds

/-! # The open regions of the sign decomposition and their colours
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

open Metric
variable {M : Type*} [TopologicalSpace M] {K L U V D : Set M}

namespace RoomCover
variable {n : ℕ} [ChartedSpace (Chart n) M] (C : RoomCover n M)
variable (u : C.Index → ℝ)


/-- A label records the strictly positive signs and those treated as cuts.
The cut indices have smaller absolute values than all unmarked indices. -/
def region (P T : Finset C.Index) : Set M :=
  {x | P.Nonempty ∧ Disjoint P T ∧
    (∀ i ∈ P,0 < C.score u i x) ∧
    (∀ i ∈ T,|C.score u i x| < 1) ∧
    (∀ i ∉ T,i ∉ P → C.score u i x < 0) ∧
    ∀ i ∈ T,∀ j ∉ T,|C.score u i x| < |C.score u j x|}

theorem controls {x : M} {P T : Finset C.Index} (hx : x ∈ C.region u P T)
    {i} (hi : i ∈ P ∨ i ∈ T) : x ∈ C.domain i := by
  by_contra he
  rcases hi with h|h
  · have ht := hx.2.2.1 i h
    rw [C.outside u i he] at ht
    norm_num at ht
  · have ht := hx.2.2.2.1 i h
    rw [C.outside u i he] at ht
    norm_num at ht

theorem score_eventually {x : M} (q : C.Index → ℝ → Prop)
    (ha : ∀ i, q i (-1)) (hh : ∀ i,∀ᶠ y in 𝓝 x, q i (C.score u i y)) :
    ∀ᶠ y in 𝓝 x,∀ i,q i (C.score u i y) := by
  obtain ⟨W,hw,hf⟩ := C.finite x
  let S := {i | (C.domain i ∩ W).Nonempty}
  let : Finite S := hf
  filter_upwards [hw,eventually_all.mpr (fun i : S ↦ hh i.val)] with y hy h i
  by_cases hi : y ∈ C.domain i
  · exact h ⟨i,y,hi,hy⟩
  rw [C.outside u i hi]
  exact ha i

theorem region_open (P T : Finset C.Index) : IsOpen (C.region u P T) := by
  classical
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨he,hd,hp,ht,hn,hlt⟩
  have hpos (i : P) : ∀ᶠ y in 𝓝 x,0 < C.score u i y :=
    (C.score_continuous u i).continuousAt.eventually (lt_mem_nhds (hp i i.property))
  have habs (i : T) : ∀ᶠ y in 𝓝 x,|C.score u i y| < 1 :=
    (C.score_continuous u i).abs.continuousAt.eventually (gt_mem_nhds (ht i i.property))
  have hlow := C.score_eventually u (x := x) (fun i t ↦ i ∉ T → i ∉ P → t < 0)
    (fun _ _ _ ↦ by norm_num) (by
      intro i
      by_cases h1 : i ∈ T
      · exact Eventually.of_forall fun _ h ↦ (h h1).elim
      by_cases h2 : i ∈ P
      · exact Eventually.of_forall fun _ _ h ↦ (h h2).elim
      exact ((C.score_continuous u i).continuousAt.eventually (gt_mem_nhds (hn i h1 h2))).mono
        fun _ h _ _ ↦ h)
  have hgap (i : T) :
      ∀ᶠ y in 𝓝 x,∀ j ∉ T,|C.score u i y| < |C.score u j y| := by
    obtain ⟨W,hw,hf⟩ := C.finite x
    let S := {j | (C.domain j ∩ W).Nonempty}
    let : Finite S := hf
    have hall (j : S) : ∀ᶠ y in 𝓝 x,j.val ∉ T → |C.score u i y| < |C.score u j y| := by
      by_cases hj : j.val ∈ T
      · exact Eventually.of_forall fun _ h ↦ (h hj).elim
      filter_upwards [(isOpen_lt (C.score_continuous u i).abs
        (C.score_continuous u j).abs).mem_nhds (hlt i i.property j hj)] with z hz
      exact fun _ ↦ hz
    filter_upwards [hw,habs i,eventually_all.mpr hall] with y hy hi h j hj
    by_cases h0 : y ∈ C.domain j
    · exact h ⟨j,y,h0,hy⟩ hj
    rw [C.outside u _ h0,abs_neg,abs_one]
    exact hi
  filter_upwards [eventually_all.mpr hpos,eventually_all.mpr habs,hlow,eventually_all.mpr hgap]
    with y hy hz hn' hg
  exact ⟨he,hd,fun i hi ↦ hy ⟨i,hi⟩,fun i hi ↦ hz ⟨i,hi⟩,hn',fun i hi ↦ hg ⟨i,hi⟩⟩

end RoomCover

end ANNS.GreeneWu
