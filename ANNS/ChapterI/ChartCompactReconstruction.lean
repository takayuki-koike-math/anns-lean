module

public import ANNS.ChapterI.ChartCompactSupport

/-! # Reconstruction of compact manifold forms from Euclidean test forms

A test form supported in the chart target reconstructs a genuine smooth
tangent form with compact support. The support is bounded by the inverse
chart image of the original support; both coordinate inverses are proved.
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def toOpenTest (U : Opens E) {p : ℕ} (η : CompactDeRham.Space (F := ℂ) U p) :
    OpenEuclideanForms.Space (F := ℂ) U p :=
  ⟨η,η.contDiff.contDiffOn,fun _ hx ↦ image_eq_zero_of_notMem_tsupport
    (fun h ↦ hx (η.tsupport_subset h))⟩

theorem toOpenTest_apply (U : Opens E) {p : ℕ} (η : CompactDeRham.Space (F := ℂ) U p) (x : E) :
    toOpenTest U η x=η x := rfl

variable {M : Type*} [FiniteDimensional ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hs : c.source=univ)
    (K : CompactExhaustion M) {p : ℕ}

theorem reconstruct_supported (η : CompactDeRham.Space (F := ℂ) (targetOpen c) p) :
    ofOpenForm c hc A hs (toOpenTest (targetOpen c) η) ∈
      (A.formCover (Fin p)).supported (c.symm '' tsupport η) := by
  intro x hx
  have hcx : c x ∉ tsupport η := fun h ↦ hx ⟨c x,h,c.left_inv (hs ▸ mem_univ x)⟩
  apply (ScalarLineForms.scalarFormEquiv _ _).injective
  rw [map_zero]
  change scalarForm A (ofOpenForm c hc A hs (toOpenTest (targetOpen c) η)) x=0
  rw [scalarForm_ofOpenForm]
  ext v
  change η (c x) _=0
  rw [image_eq_zero_of_notMem_tsupport hcx]
  rfl

def fromTest (η : CompactDeRham.Space (F := ℂ) (targetOpen c) p) :
    ManifoldCompactDeRham.Space A K p :=
  ⟨ofOpenForm c hc A hs (toOpenTest (targetOpen c) η),
    c.symm '' tsupport η,
    η.hasCompactSupport.image_of_continuousOn
      (c.continuousOn_symm.mono η.tsupport_subset),
    reconstruct_supported A c hc hs η⟩

theorem fromTest_val (η : CompactDeRham.Space (F := ℂ) (targetOpen c) p) :
    (fromTest A c hc hs K η).val=ofOpenForm c hc A hs (toOpenTest (targetOpen c) η) := rfl

theorem toOpenTest_toTest (f : ManifoldCompactDeRham.Space A K p) :
    toOpenTest (targetOpen c) (toTest A c hc hs K f)=toOpenForm c hc A f.val := rfl

theorem toTest_fromTest (η : CompactDeRham.Space (F := ℂ) (targetOpen c) p) :
    toTest A c hc hs K (fromTest A c hc hs K η)=η := by
  apply TestFunction.ext
  intro y
  change toOpenForm c hc A (ofOpenForm c hc A hs (toOpenTest (targetOpen c) η)) y=η y
  rw [toOpenForm_ofOpenForm]
  rfl

theorem fromTest_toTest (f : ManifoldCompactDeRham.Space A K p) :
    fromTest A c hc hs K (toTest A c hc hs K f)=f := by
  apply Subtype.ext
  change ofOpenForm c hc A hs (toOpenTest (targetOpen c) (toTest A c hc hs K f))=f.val
  rw [toOpenTest_toTest,ofOpenForm_toOpenForm]

end ANNS.ChartCompactForms
