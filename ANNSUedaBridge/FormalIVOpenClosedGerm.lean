module

public import ANNSUedaBridge.FormalIVPropagationTransfer

/-! # ANNS IV.2.14. A relatively closed germ in an open subset -/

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

theorem open_closed (o : IsOpenEmbedding j) (k : IsClosed K) (x : X) :
    ∀ᶠ y in 𝓝 (j x), y ∈ j '' K ↔ y ∈ closure (j '' K) := by
  filter_upwards [o.isOpen_range.mem_nhds (mem_range_self x)] with y hy
  obtain ⟨u,rfl⟩ := hy
  rw [image_iff o.injective]
  have e := o.isInducing.closure_eq_preimage_closure_image K
  rw [k.closure_eq] at e
  exact Set.ext_iff.mp e u

theorem Propagates.open_image (o : IsOpenEmbedding j) (k : IsClosed K)
    (r : ∀ C : Set Y, IsClosed C → (∀ᶠ t in 𝓝 (j x), t ∈ j '' K ↔ t ∈ C) →
      Propagates (j '' K) (j '' G) (j x)) : Propagates K G x :=
  Propagates.of_image o.isEmbedding (r _ isClosed_closure (open_closed o k x))

end Along

end ANNS.ChapterIV.SteinLimit
