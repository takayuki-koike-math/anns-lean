module

public import ANNS.ChapterI.ChartOpenForms
public import ANNS.ChapterI.ManifoldCompactDeRham
public import ANNS.ChapterI.CompactDeRhamQuotient

/-! # Compact manifold forms become genuine Euclidean test forms in a global chart

The coordinate support is contained in the image of the actual compact
support. This image is compact and lies inside the chart target; consequently
extension by zero is globally smooth, including across the target boundary.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Manifold Topology Distributions

namespace ANNS.ChartCompactForms
open ManifoldExteriorDerivative ManifoldSimplexCurrents ChartScalarReconstruction

theorem globalChart_continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (c : OpenPartialHomeomorph X Y) (hs : c.source=univ) : Continuous c := by
  rw [← continuousOn_univ,← hs]
  exact c.continuousOn

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hs : c.source=univ) {p : ℕ}

theorem coordinates_zero_outside_image (f : SmoothForms (m := p) A) {S : Set M}
    (hf : f ∈ (A.formCover (Fin p)).supported S) {y : E} (hy : y ∉ c '' S) :
    toOpenForm c hc A f y=0 := by
  by_cases hyt : y ∈ c.target
  · have hn : c.symm y ∉ S := fun h ↦ hy ⟨c.symm y,h,c.right_inv hyt⟩
    rw [toOpenForm_apply c hc A f hyt]
    ext v
    change ScalarLineForms.scalarFormEquiv _ _ ((A.formCover (Fin p)).globalEvaluation (c.symm y) f) _=0
    rw [hf _ hn,map_zero]
    rfl
  · exact OpenEuclideanForms.apply_notMem (targetOpen c) _ hyt

include hs in
theorem coordinate_tsupport (f : SmoothForms (m := p) A) {S : Set M} (hS : IsCompact S)
    (hf : f ∈ (A.formCover (Fin p)).supported S) :
    tsupport (toOpenForm c hc A f : E → _) ⊆ c '' S := by
  apply closure_minimal _ (hS.image (globalChart_continuous c hs)).isClosed
  intro y hy
  by_contra hn
  exact hy (coordinates_zero_outside_image A c hc f hf hn)

include hs in
theorem coordinates_contDiff (f : SmoothForms (m := p) A) {S : Set M} (hS : IsCompact S)
    (hf : f ∈ (A.formCover (Fin p)).supported S) :
    ContDiff ℝ ∞ (toOpenForm c hc A f : E → _) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ c.target
  · exact ((ChartScalarReconstruction.coordinate_smooth c hc A f).contDiffAt
      (c.open_target.mem_nhds hy)).congr_of_eventuallyEq
        (OpenEuclideanForms.pack_eventuallyEq (targetOpen c) _
          (ChartScalarReconstruction.coordinate_smooth c hc A f) hy)
  · have hn : y ∉ c '' S := by
      rintro ⟨x,_,rfl⟩
      exact hy (c.map_source (hs ▸ mem_univ x))
    have heq : (toOpenForm c hc A f : E → _)=ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [(hS.image (globalChart_continuous c hs)).isClosed.isOpen_compl.mem_nhds hn] with z hz
      exact coordinates_zero_outside_image A c hc f hf hz
    exact contDiffAt_const.congr_of_eventuallyEq heq

variable (K : CompactExhaustion M)

def toTest (f : ManifoldCompactDeRham.Space A K p) : CompactDeRham.Space (F := ℂ) (targetOpen c) p :=
  ⟨toOpenForm c hc A f.val,by
    obtain ⟨S,hS,hf⟩ := f.property
    exact coordinates_contDiff A c hc hs f.val hS hf,
  by
    obtain ⟨S,hS,hf⟩ := f.property
    exact (hS.image (globalChart_continuous c hs)).of_isClosed_subset (isClosed_tsupport _)
      (coordinate_tsupport A c hc hs f.val hS hf),
  by
    obtain ⟨S,hS,hf⟩ := f.property
    intro y hy
    obtain ⟨x,_,rfl⟩ := coordinate_tsupport A c hc hs f.val hS hf hy
    exact c.map_source (hs ▸ mem_univ x)⟩

theorem toTest_apply (f : ManifoldCompactDeRham.Space A K p) (y : E) :
    toTest A c hc hs K f y=toOpenForm c hc A f.val y := rfl

end ANNS.ChartCompactForms
