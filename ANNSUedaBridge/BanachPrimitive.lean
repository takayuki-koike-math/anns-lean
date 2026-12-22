module

public import ANNSUedaBridge.PrimitiveSharp

/-! # ANNS IV.3.5–9. Using the open mapping theorem on the closed preimage of coboundaries -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Best
section Banach
variable {𝕜 A G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]

/-- Restrict the norm on the space of bounded one-cochains, not the
quotient norm from the space of zero-cochains. -/
def coboundary (D : A →L[𝕜] G) : Problem A G where
  exactSet := range D
  primitive g a := D a = g
  source a := ‖a‖
  target g := ‖g‖
  source_nonneg _ a _ := norm_nonneg a
  target_nonneg g _ := norm_nonneg g

variable (D : A →L[𝕜] G)

theorem finite_of_closed (e : IsClosed (range D)) : (coboundary D).FiniteCost := by
  let S := LinearMap.range D.toLinearMap
  let f : A →L[𝕜] S := D.codRestrict S (fun a => ⟨a,rfl⟩)
  have hs : IsClosed (S : Set G) := e
  let _ : CompleteSpace S := hs.isComplete.completeSpace_coe
  have h : Surjective f := by
    rintro ⟨y,a,rfl⟩
    exact ⟨a,rfl⟩
  obtain ⟨K,k,v⟩ := f.exists_preimage_norm_le h
  refine ⟨K,k,fun y hy => ?_⟩
  obtain ⟨a,fa,u⟩ := v ⟨y,hy⟩
  exact ⟨a,congrArg Subtype.val fa,u⟩

/-- Use the inclusion into ordinary cochains. The range identity is the
boundedness-on-the-smaller-cover step in Lemma IV.3.5. -/
theorem finite_of_preimage {H : Type*} [TopologicalSpace H]
    (j : G → H) (c : Continuous j) (Z : Set H) (t : IsClosed Z)
    (e : range D = j ⁻¹' Z) : (coboundary D).FiniteCost :=
  finite_of_closed D (e ▸ t.preimage c)

theorem lemma_3_5_banach (e : IsClosed (range D)) (g : G) (hg : g ∈ range D) :
    ∃ a : A, D a = g ∧ ‖a‖ ≤ 2 * (coboundary D).C * ‖g‖ :=
  (coboundary D).lemma_3_5 (finite_of_closed D e) g hg

end Banach
end Best
end
end ANNS.ChapterIV.JetTopology
