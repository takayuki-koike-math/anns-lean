module

public import ANNS.ChapterI.PrincipalSymbolSmoothMatrices
public import ANNS.ChapterI.PrincipalSymbolCoverChange

/-! # The principal symbol is a smooth map to the genuine endomorphism bundle

The endomorphism fibers are the actual complex continuous linear maps on
the coefficient fibers. The construction uses the native Hom bundle and
the native complex-valued cotangent bundle, with their real smooth atlases.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    {m : ℕ} (P : C.DifferentialOperator m)

local instance principalHom_real :
    VectorBundle ℝ ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ)) (fun x ↦ B x →L[ℂ] B x) :=
  ComplexBundle.realHomVectorBundle

local instance principalHom_smooth :
    ContMDiffVectorBundle ∞ ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ)) (fun x ↦ B x →L[ℂ] B x)
      𝓘(ℝ,Fin n → ℝ) := ComplexBundle.smoothHomVectorBundle _

def coordinateSymbolContinuous (j : C.Index) (x : M)
    (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℂ) : B x →L[ℂ] B x :=
  ((C.trivialization j).symmL ℂ x).comp
    ((CoordinatePDE.matrixToCLM r
      (CoordinatePDE.symbolMatrix (P.coefficients j) (C.chart j x) (C.covectorCoordinates j x ξ))).comp
        ((C.trivialization j).continuousLinearMapAt ℂ x))

def principalSymbolContinuous (x : M)
    (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℂ) : B x →L[ℂ] B x :=
  C.coordinateSymbolContinuous P (C.covers x).choose x ξ

omit [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem principalSymbolContinuous_toLinearMap (x : M)
    (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℂ) :
    (C.principalSymbolContinuous P x ξ).toLinearMap=C.principalSymbol P x ξ := rfl

omit [∀ x,IsScalarTower ℝ ℂ (B x)] in
theorem principalSymbolContinuous_eq (j : C.Index) {x : M} (hx : x ∈ (C.chart j).source)
    (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℂ) :
    C.principalSymbolContinuous P x ξ=C.coordinateSymbolContinuous P j x ξ := by
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun L : B x →ₗ[ℂ] B x ↦ L v) (C.principalSymbol_eq P j hx ξ)

def principalBundleMap (p : CotangentCoordinates.Space (E := Fin n → ℝ) (M := M)) :
    TotalSpace ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ)) (fun x ↦ B x →L[ℂ] B x) :=
  ⟨p.proj,C.principalSymbolContinuous P p.proj p.snd⟩

omit [∀ x,IsScalarTower ℝ ℂ (B x)] in
theorem principalBundleMap_coordinate (j : C.Index)
    (p : CotangentCoordinates.Space (E := Fin n → ℝ) (M := M))
    (hp : p.proj ∈ (C.chart j).source) :
    ((C.trivialization j).continuousLinearMap (RingHom.id ℂ) (C.trivialization j)
      (C.principalBundleMap P p)).2=CoordinatePDE.matrixToCLM r (C.principalMatrix P j p) := by
  apply ContinuousLinearMap.ext
  intro v
  change (C.trivialization j).continuousLinearMapAt ℂ p.proj
    ((C.principalSymbolContinuous P p.proj p.snd) ((C.trivialization j).symmL ℂ p.proj v))=_
  rw [C.principalSymbolContinuous_eq P j hp]
  change (C.trivialization j).linearMapAt ℂ p.proj
    ((C.trivialization j).symmₗ ℂ p.proj
      (CoordinatePDE.symbol (P.coefficients j) (C.chart j p.proj) (C.covectorCoordinates j p.proj p.snd)
        ((C.trivialization j).linearMapAt ℂ p.proj ((C.trivialization j).symmₗ ℂ p.proj v))))=_
  rw [(C.trivialization j).linearMapAt_symmₗ (C.source_subset j hp),
    (C.trivialization j).linearMapAt_symmₗ (C.source_subset j hp)]
  rfl

theorem principalBundleMap_contMDiff :
    ContMDiff (𝓘(ℝ,Fin n → ℝ).prod 𝓘(ℝ,CotangentCoordinates.Model (E := Fin n → ℝ)))
      (𝓘(ℝ,Fin n → ℝ).prod 𝓘(ℝ,(Fin r → ℂ) →L[ℂ] (Fin r → ℂ))) ∞ (C.principalBundleMap P) := by
  intro p
  obtain ⟨j,hj⟩ := C.covers p.proj
  let e := (C.trivialization j).continuousLinearMap (RingHom.id ℂ) (C.trivialization j)
  apply (e.contMDiffAt_iff (show C.principalBundleMap P p ∈ e.source from
    ⟨C.source_subset j hj,C.source_subset j hj⟩)).mpr
  refine ⟨Bundle.contMDiffAt_proj _,?_⟩
  apply (C.principalMatrixCLM_contMDiffAt P j p hj).congr_of_eventuallyEq
  filter_upwards [(FiberBundle.continuous_proj
    (CotangentCoordinates.Model (E := Fin n → ℝ)) (CotangentCoordinates.Fiber (E := Fin n → ℝ) (M := M))).continuousAt.preimage_mem_nhds
      ((C.chart j).open_source.mem_nhds hj)] with q hq
  exact C.principalBundleMap_coordinate P j q hq

end ANNS.SmoothBundle.CoordinateCover
