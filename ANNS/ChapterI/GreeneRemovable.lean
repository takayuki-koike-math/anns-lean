module

public import ANNS.ChapterI.GreeneOpenIntersection

/-! # Passing nonseparation from a cell to every open neighbourhood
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


theorem connected_overlap [LocallyPathConnectedSpace M]
    (hd : IsOpen D) [SimplyConnectedSpace D] (hu : IsOpen U) (hv : IsOpen V)
    (ha : IsPreconnected U) (hb : IsPreconnected V) (hs : U ∪ V = D) :
    IsPreconnected (U ∩ V) := by
  let : LocallyPathConnectedSpace D := hd.locallyPathConnectedSpace
  have he {W : Set M} (hw : W ⊆ D) :
      (Subtype.val : D → M) '' (Subtype.val ⁻¹' W) = W := by
    rw [image_preimage_eq_of_subset]
    rwa [Subtype.range_coe]
  have hut : U ⊆ D := hs ▸ subset_union_left
  have hvt : V ⊆ D := hs ▸ subset_union_right
  have h := intersection (hu.preimage (show Continuous (Subtype.val : D → M) from continuous_subtypeVal))
    (hv.preimage continuous_subtypeVal)
    (IsInducing.subtypeVal.isPreconnected_image.mp (by rw [he hut]; exact ha))
    (IsInducing.subtypeVal.isPreconnected_image.mp (by rw [he hvt]; exact hb))
    (by rw [← preimage_union,hs]; exact eq_univ_of_forall fun z ↦ z.property)
  rw [← preimage_inter] at h
  have hc := IsInducing.subtypeVal.isPreconnected_image.mpr h
  rwa [he (inter_subset_left.trans hut)] at hc

/-- A connected compactum whose complement is connected in a simply connected
chart can be removed from *any* connected open neighbourhood. -/
theorem removable [LocallyPathConnectedSpace M] (hd : IsOpen D)
    [SimplyConnectedSpace D] (hk : IsClosed K) (hc : IsConnected K)
    (hs : K ⊆ D) (he : IsPreconnected (D \ K)) (hu : IsOpen U)
    (ha : IsPreconnected U) (ht : K ⊆ U) : IsPreconnected (U \ K) := by
  obtain ⟨x,hx⟩ := hc.nonempty
  let W := connectedComponentIn (U ∩ D) x
  have h1 : W ⊆ U ∩ D := connectedComponentIn_subset _ _
  have h2 : IsOpen W := (hu.inter hd).connectedComponentIn
  have h3 : K ⊆ W := hc.2.subset_connectedComponentIn hx (subset_inter ht hs)
  have h4 : W ∪ (D \ K) = D := by
    have hh : W ⊆ D := h1.trans inter_subset_right
    grind
  refine collar_sdiff ha hk h2 h3 (h1.trans inter_subset_left) ?_
  have H := connected_overlap hd h2 (hd.sdiff hk) isPreconnected_connectedComponentIn he h4
  rwa [show W ∩ (D \ K) = W \ K from by have := h1.trans inter_subset_right; grind] at H

end ANNS.GreeneWu
