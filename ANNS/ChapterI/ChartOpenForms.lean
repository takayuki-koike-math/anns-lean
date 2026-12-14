module

public import ANNS.ChapterI.ChartScalarReconstruction
public import ANNS.ChapterI.ManifoldExteriorContinuity

/-! # A global smooth chart identifies the actual de Rham form complexes

The identification is constructed on genuine tangent alternating sections,
is complex linear, and commutes with the actual exterior derivatives.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace ANNS.ChartOpenForms

open ManifoldExteriorDerivative ChartScalarReconstruction

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {p : ℕ}
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instChartOpenForms1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instChartOpenForms2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instChartOpenForms3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instChartOpenForms4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

def scalarFormLM : ManifoldSimplexCurrents.SmoothForms (m := p) A →ₗ[ℂ]
    Section (E := E) (M := M) p where
  toFun := ManifoldSimplexCurrents.scalarForm A
  map_add' f g := by
    funext x
    change ScalarLineForms.scalarFormEquiv _ _ ((A.formCover (Fin p)).globalEvaluation x (f+g))=_
    rw [map_add,map_add]
    rfl
  map_smul' z f := by
    funext x
    change ScalarLineForms.scalarFormEquiv _ _ ((A.formCover (Fin p)).globalEvaluation x (z • f))=_
    rw [map_smul,map_smul]
    rfl

variable (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)

def toOpenLM : ManifoldSimplexCurrents.SmoothForms (m := p) A →ₗ[ℂ]
    OpenEuclideanForms.Space (F := ℂ) (targetOpen c) p where
  toFun := toOpenForm c hc A
  map_add' f g := by
    apply OpenEuclideanForms.ext_of_eqOn (targetOpen c)
    intro y hy
    rw [OpenEuclideanForms.add_apply,toOpenForm_apply c hc A _ hy,
      toOpenForm_apply c hc A _ hy,toOpenForm_apply c hc A _ hy]
    have h := congrFun ((scalarFormLM A (p := p)).map_add f g) (c.symm y)
    ext v
    exact congrArg (fun η ↦ η (fun i ↦ ChartTangentMaps.inverseTangent c y (v i))) h
  map_smul' z f := by
    apply OpenEuclideanForms.ext_of_eqOn (targetOpen c)
    intro y hy
    rw [OpenEuclideanForms.smul_apply,toOpenForm_apply c hc A _ hy,
      toOpenForm_apply c hc A _ hy]
    have h := congrFun ((scalarFormLM A (p := p)).map_smul z f) (c.symm y)
    ext v
    exact congrArg (fun η ↦ η (fun i ↦ ChartTangentMaps.inverseTangent c y (v i))) h

def equiv (hs : c.source=univ) : ManifoldSimplexCurrents.SmoothForms (m := p) A ≃ₗ[ℂ]
    OpenEuclideanForms.Space (F := ℂ) (targetOpen c) p :=
  { toOpenLM A c hc with
    invFun := ofOpenForm c hc A hs
    left_inv := ofOpenForm_toOpenForm c hc A hs
    right_inv := toOpenForm_ofOpenForm c hc A hs }

theorem equiv_apply (hs : c.source=univ)
    (f : ManifoldSimplexCurrents.SmoothForms (m := p) A) :
    equiv A c hc hs f=toOpenForm c hc A f := rfl

theorem equiv_symm_apply (hs : c.source=univ)
    (η : OpenEuclideanForms.Space (F := ℂ) (targetOpen c) p) :
    (equiv A c hc hs).symm η=ofOpenForm c hc A hs η := rfl

theorem toOpenLM_d (f : ManifoldSimplexCurrents.SmoothForms (m := p) A) :
    toOpenLM A c hc (smoothDCLM A f)=OpenEuclideanForms.d (targetOpen c) (toOpenLM A c hc f) := by
  apply OpenEuclideanForms.ext_of_eqOn (targetOpen c)
  intro y hy
  rw [OpenEuclideanForms.d_apply_mem _ _ hy]
  change toOpenForm c hc A (smoothD A f) y=extDeriv (toOpenForm c hc A f) y
  rw [toOpenForm_apply c hc A _ hy,smoothD_scalarForm]
  unfold toOpenForm
  rw [(OpenEuclideanForms.pack_eventuallyEq (targetOpen c) _ (coordinate_smooth c hc A f) hy).extDeriv_eq]
  exact (pullback_d A c.symm _ c.open_target (contMDiffOn_symm_of_mem_maximalAtlas hc)
    (ManifoldExteriorDerivative.coordinate_smooth A f) hy).symm

theorem equiv_d (hs : c.source=univ)
    (f : ManifoldSimplexCurrents.SmoothForms (m := p) A) :
    equiv A c hc hs (smoothDCLM A f)=OpenEuclideanForms.d (targetOpen c) (equiv A c hc hs f) :=
  toOpenLM_d A c hc f

theorem equiv_symm_d (hs : c.source=univ)
    (η : OpenEuclideanForms.Space (F := ℂ) (targetOpen c) p) :
    (equiv A c hc hs).symm (OpenEuclideanForms.d (targetOpen c) η)=
      smoothDCLM A ((equiv A c hc hs).symm η) := by
  apply (equiv A c hc hs).injective
  rw [LinearEquiv.apply_symm_apply,equiv_d,LinearEquiv.apply_symm_apply]

end ANNS.ChartOpenForms
