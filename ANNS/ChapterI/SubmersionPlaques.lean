module

public import ANNS.ChapterI.RegularFiberEmbedding
public import ANNS.ChapterI.RegularSubmersion

/-! # I.8.67. Leaf partition and openness of the connected plaques -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.SmoothSlices

section Leaves

variable {M N : Type*} [TopologicalSpace M] (f : M → N)

theorem mem_leaf (x : M) : x ∈ leaf f x := mem_connectedComponentIn (show x ∈ f ⁻¹' {f x} from rfl)

theorem leaf_constant (x : M) {y : M} (hy : y ∈ leaf f x) : f y=f x :=
  connectedComponentIn_subset _ _ hy

theorem leaf_eq {x y : M} (hy : y ∈ leaf f x) : leaf f x=leaf f y := by
  unfold leaf
  rw [leaf_constant f x hy]
  exact connectedComponentIn_eq hy

theorem leaf_disjoint_or_eq (x y : M) : Disjoint (leaf f x) (leaf f y) ∨ leaf f x=leaf f y := by
  by_cases h : Disjoint (leaf f x) (leaf f y)
  · exact Or.inl h
  obtain ⟨z,hx,hy⟩ := not_disjoint_iff.mp h
  exact Or.inr ((leaf_eq f hx).trans (leaf_eq f hy).symm)

end Leaves

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    {f : M → N}

namespace Projection

variable {p : M} (P : Projection E F f p)

def plaque (x : M) : Set M :=
  connectedComponentIn (P.box.source ∩ f ⁻¹' {f x}) x

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M]
    [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem level_iff {x z : M} (hx : x ∈ P.box.source) (hz : z ∈ P.box.source) :
    f z=f x ↔ (P.box z).1=(P.box x).1 := by
  rw [P.proj z hz,P.proj x hx,sub_left_inj]
  exact ⟨congrArg _,(chartAt F (f p)).injOn (P.maps hz) (P.maps hx)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M]
    [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem plaque_eq {x : M} (hx : x ∈ P.box.source) :
    P.plaque x=connectedComponentIn {z | z ∈ P.box.source ∧ (P.box z).1=(P.box x).1} x := by
  have he : P.box.source ∩ f ⁻¹' {f x}={z | z ∈ P.box.source ∧ (P.box z).1=(P.box x).1} := by
    ext z
    exact and_congr_right fun hz ↦ P.level_iff hx hz
  rw [plaque,he]

theorem plaque_window (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hr : ∀ x,Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x)) {x : M} (hx : x ∈ P.box.source) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ P.box.source ∧
      P.plaque x=W ∩ f ⁻¹' {f x} ∧ P.plaque x=W ∩ leaf f x := by
  let D := P.box.source ∩ f ⁻¹' {f x}
  have hm : x ∈ D := ⟨hx,rfl⟩
  let A := regularAtlas hf (f x) (fun z _ ↦ hr z)
  have ho : IsOpen ((Subtype.val : ↥(f ⁻¹' {f x}) → M) ⁻¹' D) := by
    have he : (Subtype.val : ↥(f ⁻¹' {f x}) → M) ⁻¹' D=Subtype.val ⁻¹' P.box.source := by
      ext z
      exact and_iff_left z.property
    rw [he]
    exact P.box.open_source.preimage continuous_subtypeVal
  let := (A.openPart (T := D) inter_subset_right ho).chartedSpace
  let : LocallyPathConnectedSpace D := ChartedSpace.locallyPathConnectedSpace (FiberModel E F) D
  obtain ⟨V,hv,he⟩ := isOpen_induced_iff.mp
    (show IsOpen (connectedComponent (⟨x,hm⟩ : D)) from isClopen_connectedComponent.isOpen)
  have hP : P.plaque x=V ∩ D := by
    rw [plaque,connectedComponentIn_eq_image hm,← he,image_preimage_eq_inter_range,
      Subtype.range_val]
  have hp : x ∈ P.plaque x := mem_connectedComponentIn hm
  have hs : P.plaque x ⊆ leaf f x :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hp
      ((connectedComponentIn_subset D x).trans inter_subset_right)
  have hW : P.plaque x=(V ∩ P.box.source) ∩ f ⁻¹' {f x} := by rw [hP,inter_assoc]
  refine ⟨V ∩ P.box.source,hv.inter P.box.open_source,(hW.subset hp).1,inter_subset_right,hW,
    Subset.antisymm (fun z hz ↦ ⟨(hW.subset hz).1,hs hz⟩) ?_⟩
  exact fun z hz ↦ hW.symm.subset ⟨hz.1,leaf_constant f x hz.2⟩

end Projection

end ANNS.SmoothSlices
