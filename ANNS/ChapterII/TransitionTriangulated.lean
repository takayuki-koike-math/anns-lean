module

public import ANNS.ChapterII.TransitionProduct
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! # Mini-Exercise II.3.88(ii) for arbitrary triangulable connected spaces

The realization is a quotient of its topological sum of closed simplices. This
supplies local path connectedness, while open stars provide simply connected
neighborhoods. No compactness, finite triangulation or chosen good cover is needed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open Function Set Topology
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars

theorem locally_path_connected_of_closed_cover {Y ι : Type*} [TopologicalSpace Y]
    (U : ι → Set Y) (hf : LocallyFinite U) (hc : ∀ i, IsClosed (U i))
    (hu : ∀ y, ∃ i, y ∈ U i) (hp : ∀ i, LocallyPathConnectedSpace (U i)) :
    LocallyPathConnectedSpace Y := by
  let p : (Σ i, ↥(U i)) → Y := fun z ↦ z.2.val
  have hcl : IsClosedMap p := by
    intro s hs
    let V (i : ι) := (Subtype.val : U i → Y) '' ((fun x : U i ↦ (⟨i,x⟩ : Σ j, ↥(U j))) ⁻¹' s)
    have hV : p '' s = ⋃ i, V i := by
      ext y
      constructor
      · rintro ⟨⟨i,z⟩,hz,rfl⟩
        exact mem_iUnion.mpr ⟨i,z,hz,rfl⟩
      · intro h
        obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp h
        exact ⟨⟨i,z⟩,hz,rfl⟩
    rw [hV]
    have hsub (i : ι) : V i ⊆ U i := by
      rintro _ ⟨z,_,rfl⟩
      exact z.property
    exact (hf.subset hsub).isClosed_iUnion fun i ↦
      (hc i).isClosedMap_subtypeVal _ (hs.preimage continuous_sigmaMk)
  have he : Surjective p := by
    intro y
    obtain ⟨i,hi⟩ := hu y
    exact ⟨⟨i,y,hi⟩,rfl⟩
  let : ∀ i, LocallyPathConnectedSpace (U i) := hp
  exact (hcl.isQuotientMap (continuous_sigma_iff.mpr fun _ ↦ continuous_subtypeVal)
    he).locallyPathConnectedSpace

variable {X ι : Type} [TopologicalSpace X]

theorem locally_path_connected (T : Triangulation X ι) : LocallyPathConnectedSpace X := by
  let K := T.complex
  have hl : LocallyPathConnectedSpace (realization K) := by
    refine locally_path_connected_of_closed_cover (closedFaceIn K) T.locallyFinite
      (fun s ↦ (GreeneWu.Stars.compact_face s).isClosed) ?_ ?_
    · intro x
      obtain ⟨s,hs,hx⟩ := x.property
      exact ⟨⟨s,hs⟩,hx⟩
    · intro s
      let e : closedFace s.val ≃ₜ closedFaceIn K s := {
        toFun x := ⟨⟨x.val,s.val,s.property,x.property⟩,x.property⟩
        invFun x := ⟨x.val.val,x.property⟩
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ }
      let := (convex_closedFace s.val).locallyPathConnectedSpace
      exact e.locallyPathConnectedSpace
  exact T.homeomorph.symm.locallyPathConnectedSpace

theorem simple_neighborhoods (T : Triangulation X ι) : SimpleNeighborhoods X := by
  intro x
  obtain ⟨i,hi⟩ := (stars T).cover x
  let := (stars T).single i
  exact ⟨_,(stars T).op i,hi,SimplyConnectedSpace.ofContractible _⟩

variable [ConnectedSpace X] [Module.Finite ℤ (IntegralSingularHomology X 1)]
    [Module.IsTorsionFree ℤ (IntegralSingularHomology X 1)]

/-- Every flat complex line bundle is isomorphic as a topological complex line
bundle to the product. The target atlas is on the literal projection X × ℂ → X. -/
theorem mini_exercise_3_88_ii (h : Triangulable X) (P : Presented X ℂˣ ℂ) :
    P.space.atlas.Isomorphic (productAtlas X) := by
  obtain ⟨_,⟨T⟩⟩ := h
  let := metric_of_triangulation T
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let := locally_path_connected T
  let := PathConnectedSpace.of_locallyPathConnectedSpace (X := X)
  exact product_of_simple_neighborhoods (Classical.arbitrary X) (simple_neighborhoods T) P

end ANNS.ChapterII.Transition
