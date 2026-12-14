module

public import ANNS.ChapterI.ChartCompactReconstruction

/-! # Global chart comparison of the compact de Rham complexes

The coordinate equivalence between actual manifold LF test forms and
Euclidean test functions is complex linear and commutes with differentiation.
This file asserts an algebraic equivalence, not an unproved topological one.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle TopologicalSpace
open scoped ContDiff Manifold Distributions

namespace ANNS.ChartCompactForms
open ManifoldExteriorDerivative ChartScalarReconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem toOpenTest_injective (U : Opens E) (p : ℕ) :
    Injective (toOpenTest (p := p) U) := by
  intro η ζ h
  apply TestFunction.ext
  intro x
  exact congrArg (fun f : OpenEuclideanForms.Space (F := ℂ) U p ↦ f x) h

theorem toOpenTest_d (U : Opens E) {p : ℕ} (η : CompactDeRham.Space (F := ℂ) U p) :
    toOpenTest U (CompactDeRham.d U p η)=OpenEuclideanForms.d U (toOpenTest U η) := by
  apply OpenEuclideanForms.ext_of_eqOn U
  intro x hx
  rw [OpenEuclideanForms.d_apply_mem U _ hx]
  exact ExteriorDerivative.testD_apply E ℂ p U η x

variable {M : Type*} [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hs : c.source=univ)
    (K : CompactExhaustion M) {p : ℕ}

def toTestLM : ManifoldCompactDeRham.Space A K p →ₗ[ℂ]
    CompactDeRham.Space (F := ℂ) (targetOpen c) p where
  toFun := toTest A c hc hs K
  map_add' f g := by
    apply TestFunction.ext
    intro y
    exact congrArg (fun η : OpenEuclideanForms.Space (F := ℂ) (targetOpen c) p ↦ η y)
      ((ChartOpenForms.toOpenLM A c hc).map_add f.val g.val)
  map_smul' z f := by
    apply TestFunction.ext
    intro y
    exact congrArg (fun η : OpenEuclideanForms.Space (F := ℂ) (targetOpen c) p ↦ η y)
      ((ChartOpenForms.toOpenLM A c hc).map_smul z f.val)

def equiv : ManifoldCompactDeRham.Space A K p ≃ₗ[ℂ]
    CompactDeRham.Space (F := ℂ) (targetOpen c) p :=
  { toTestLM A c hc hs K with
    invFun := fromTest A c hc hs K
    left_inv := fromTest_toTest A c hc hs K
    right_inv := toTest_fromTest A c hc hs K }

omit [T2Space M] in
theorem equiv_apply (f : ManifoldCompactDeRham.Space A K p) :
    equiv A c hc hs K f=toTest A c hc hs K f := rfl

omit [T2Space M] in
theorem equiv_symm_apply (η : CompactDeRham.Space (F := ℂ) (targetOpen c) p) :
    (equiv A c hc hs K).symm η=fromTest A c hc hs K η := rfl

theorem equiv_d (f : ManifoldCompactDeRham.Space A K p) :
    equiv A c hc hs K (ManifoldCompactDeRham.d A K p f)=
      CompactDeRham.d (targetOpen c) p (equiv A c hc hs K f) := by
  apply toOpenTest_injective (targetOpen c) (p+1)
  rw [toOpenTest_d]
  exact ChartOpenForms.equiv_d A c hc hs f.val

theorem equiv_symm_d (η : CompactDeRham.Space (F := ℂ) (targetOpen c) p) :
    (equiv A c hc hs K).symm (CompactDeRham.d (targetOpen c) p η)=
      ManifoldCompactDeRham.d A K p ((equiv A c hc hs K).symm η) := by
  apply (equiv A c hc hs K).injective
  rw [LinearEquiv.apply_symm_apply,equiv_d,LinearEquiv.apply_symm_apply]

end ANNS.ChartCompactForms
