module

public import ANNS.ChapterI.RegularProjectionBox
public import ANNS.ChapterI.SmoothSliceComponents

/-! # Mini-Exercise I.8.1(ii) and I.8.67. Embedded regular fibers and their leaves -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.SmoothSlices

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    {f : M → N}

def regularAtlas (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (q : N)
    (hr : ∀ x,f x=q → Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x)) :
    Atlas E F (FiberModel E F) (f ⁻¹' {q}) := by
  let A (p : ↥(f ⁻¹' {q})) := (projection_exists hf p.val (hr p.val p.property)).some
  refine ⟨fun p ↦ (A p).box,fun p ↦ (A p).mem,?_,fun p ↦ (A p).smooth,
    fun p ↦ (A p).inverse,fun p ↦ (A p).model⟩
  intro p z hz
  change f z=q ↔ _
  have hp : f p.val=q := p.property
  simpa only [hp] using (A p).level z hz

theorem regular_fiber [T1Space N] (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (q : N)
    (hr : ∀ x,f x=q → Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x)) :
    IsClosed (f ⁻¹' {q}) ∧ ∃ (_ : ChartedSpace (FiberModel E F) ↥(f ⁻¹' {q})),
      IsManifold 𝓘(ℝ,FiberModel E F) ∞ ↥(f ⁻¹' {q}) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,FiberModel E F) 𝓘(ℝ,E) ∞
        (Subtype.val : ↥(f ⁻¹' {q}) → M) :=
  ⟨isClosed_singleton.preimage hf.continuous,(regularAtlas hf q hr).embedded⟩

/-- The leaf through x, as a subset of the original manifold. -/
def leaf (f : M → N) (x : M) := connectedComponentIn (f ⁻¹' {f x}) x

theorem regular_leaf [T1Space N] (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hr : ∀ x,Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x)) (x : M) :
    IsConnected (leaf f x) ∧ IsClosed (leaf f x) ∧
      ∃ (_ : ChartedSpace (FiberModel E F) ↥(leaf f x)),
        IsManifold 𝓘(ℝ,FiberModel E F) ∞ ↥(leaf f x) ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ,FiberModel E F) 𝓘(ℝ,E) ∞
          (Subtype.val : ↥(leaf f x) → M) := by
  have hx : x ∈ f ⁻¹' {f x} := rfl
  let A := regularAtlas hf (f x) (fun z _ ↦ hr z)
  refine ⟨⟨⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩,?_,
    (A.component x hx).embedded⟩
  have hc : IsClosed (f ⁻¹' {f x}) := isClosed_singleton.preimage hf.continuous
  rw [leaf,connectedComponentIn_eq_image hx]
  exact hc.isClosedMap_subtypeVal _ isClosed_connectedComponent

end ANNS.SmoothSlices
