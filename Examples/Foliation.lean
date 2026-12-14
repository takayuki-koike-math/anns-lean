module

import ANNS.ChapterI.FlatPlaqueTransversality
import ANNS.ChapterI.HorizontalCoordinateGerm

/-! Mini-Exercise I.8.1, I.8.67 and I.8.68. -/

open Set Function ANNS ANNS.SmoothSlices
open scoped ContDiff Manifold Topology

section

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    {f : M → N}

example [T1Space N] (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (q : N) (hr : ∀ x,f x=q → Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x)) :
    ∃ (_ : ChartedSpace (FiberModel E F) ↥(f ⁻¹' {q})),
      IsManifold 𝓘(ℝ,FiberModel E F) ∞ ↥(f ⁻¹' {q}) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,FiberModel E F) 𝓘(ℝ,E) ∞
        (Subtype.val : ↥(f ⁻¹' {q}) → M) :=
  (regular_fiber hf q hr).2

example (P : ∀ p,Projection E F f p) {x : M} (γ : Path x x)
    (h : ∀ t,γ t ∈ leaf f x) :
    ∃ n t j, Itinerary P γ n t j ∧ holonomy f F j n =ᶠ[𝓝 (0 : F)] id := by
  obtain ⟨n,t,j,hj,hx⟩ := itinerary_exists P γ x (P x).mem
  refine ⟨n,t,j,hj,?_⟩
  have he : transverse F (f (j 0)) (f x)=0 := by rw [hx]; exact sub_self _
  simpa only [he] using holonomy_identity P γ hj h

end

open ANNS.CousinData

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [MulAction G F] (c : Cocycle ι X G)

example [TopologicalSpace F] [ContinuousSMul G F] [FaithfulSMul G F]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] (hc : c.IsFlat)
    {x : X} (i : ι) (hi : x ∈ c.U i) (v : F)
    (hv : ∀ a,c.flatMonodromy (F := F) hc i hi a • v=v) :
    ∃ w : c.ParallelValues F,w.val i x=v ∧ c.horizontal (w.graph x)=range w.graph := by
  obtain ⟨w,hw⟩ := c.parallelValues_of_fixed hc i hi v hv
  exact ⟨w,hw,w.graph_leaf x⟩
