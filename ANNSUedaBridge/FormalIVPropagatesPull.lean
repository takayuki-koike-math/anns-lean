module

public import ANNSUedaBridge.FormalIVPropagationTransfer

/-! # ANNS IV.2.14. Restriction of the uniform neighbourhood to an open subspace -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open Filter Topology
namespace Along
variable {X : Type} [TopologicalSpace X] {x y : X}
variable {D G K B : Set X}

variable {Y : Type} [TopologicalSpace Y] {j : X → Y}

theorem Propagates.restrict {L : Set X} (r : Propagates K G x) (l : L ⊆ K)
    (e : ∀ᶠ z in 𝓝 x, z ∈ K → z ∈ L) : Propagates L G x := by
  intro W w
  obtain ⟨V,v,b⟩ := r _ (inter_mem w e)
  refine ⟨_,v,?_⟩
  intro B h u y hy t
  exact b B (fun p k m => h p (m.2 k) m.1) u y (l hy) t

theorem Propagates.pull {S : Set Y} (i : IsOpenEmbedding j)
    (p : Propagates S (j '' G) (j x)) : Propagates (j ⁻¹' S) G x := by
  apply Propagates.of_image i.isEmbedding
  apply p.restrict (image_preimage_subset _ _)
  filter_upwards [i.isOpen_range.mem_nhds (mem_range_self x)] with z hz
  obtain ⟨u,rfl⟩ := hz
  exact fun h => ⟨u,h,rfl⟩

end Along

end ANNS.ChapterIV.SteinLimit
