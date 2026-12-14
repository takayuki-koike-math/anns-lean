module

public import ANNS.ChapterI.SmoothSliceEmbedding

/-! # I.8.67. Relative opens and connected components of smooth slices -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.SmoothSlices

variable {E M F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K] {S : Set M}

namespace Atlas

def openPart (A : Atlas E F K S) {T : Set M} (ht : T ⊆ S)
    (ho : IsOpen ((Subtype.val : S → M) ⁻¹' T)) : Atlas E F K T := by
  let V := (isOpen_induced_iff.mp ho).choose
  have hv : IsOpen V := (isOpen_induced_iff.mp ho).choose_spec.1
  have eq : (Subtype.val : S → M) ⁻¹' V=Subtype.val ⁻¹' T := (isOpen_induced_iff.mp ho).choose_spec.2
  have he (z : M) (hz : z ∈ S) : z ∈ V ↔ z ∈ T :=
    Set.ext_iff.mp eq ⟨z,hz⟩
  let i (p : T) : S := ⟨p.val,ht p.property⟩
  refine ⟨fun p ↦ (A.box (i p)).restr V,fun p ↦ ?_,?_,?_,?_,fun p ↦ A.model (i p)⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ hv]
    exact ⟨A.mem (i p),(he _ (ht p.property)).mpr p.property⟩
  · intro p z hz
    rw [OpenPartialHomeomorph.restr_source' _ _ hv] at hz
    exact ⟨fun h ↦ (A.slice (i p) z hz.1).mp (ht h),fun h ↦
      (he z ((A.slice (i p) z hz.1).mpr h)).mp hz.2⟩
  · intro p
    exact (A.smooth (i p)).mono (by rw [OpenPartialHomeomorph.restr_source]; exact inter_subset_left)
  · intro p
    exact (A.inverse (i p)).mono (by rw [OpenPartialHomeomorph.restr_target]; exact inter_subset_left)

def component (A : Atlas E F K S) (x : M) (hx : x ∈ S) : Atlas E F K (connectedComponentIn S x) := by
  let := A.chartedSpace
  let : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace K S
  apply A.openPart (connectedComponentIn_subset _ _)
  rw [connectedComponentIn_eq_image hx,Set.preimage_image_eq _ Subtype.val_injective]
  exact isClopen_connectedComponent.isOpen

end Atlas

end ANNS.SmoothSlices
