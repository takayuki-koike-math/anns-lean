module

public import ANNS.ChapterI.BundleOpenTestEquiv

/-! # The actual closed support of an open-domain test section

Its compact carrier lies inside the domain and inside every closed support
bound. The canonical global inclusion is continuous for the actual LF spaces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)

def openToGlobal (K : CompactExhaustion M) (U : Opens M) :
    C.OpenTestSpace U →L[ℂ] C.TestSpace K :=
  (C.openTopEquiv K).toContinuousLinearMap.comp (C.openInclusion U ⊤ le_top)

theorem openToGlobal_val (K : CompactExhaustion M) (U : Opens M) (f : C.OpenTestSpace U) :
    (C.openToGlobal K U f).val=f.val := rfl

variable [T2Space M]

def openCarrier (U : Opens M) (f : C.OpenTestSpace U) : Compacts M :=
  ⟨C.closedSupport f.val,by
    obtain ⟨L,_,hf⟩ := f.property
    exact L.isCompact.of_isClosed_subset isClosed_closure
      ((C.mem_supported_iff L.isCompact.isClosed f.val).mp hf)⟩

theorem openCarrier_subset (U : Opens M) (f : C.OpenTestSpace U) (L : Compacts M)
    (hf : f.val ∈ C.supported L) : (C.openCarrier U f : Set M) ⊆ L :=
  (C.mem_supported_iff L.isCompact.isClosed f.val).mp hf

theorem openCarrier_inside (U : Opens M) (f : C.OpenTestSpace U) : (C.openCarrier U f : Set M) ⊆ U := by
  obtain ⟨L,hLU,hf⟩ := f.property
  exact (C.openCarrier_subset U f L hf).trans hLU

theorem openCarrier_supported (U : Opens M) (f : C.OpenTestSpace U) :
    f.val ∈ C.supported (C.openCarrier U f) :=
  (C.mem_supported_iff isClosed_closure f.val).mpr Subset.rfl

end ANNS.SmoothBundle.CoordinateCover
