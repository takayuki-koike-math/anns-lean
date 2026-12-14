module

public import ANNS.ChapterI.PrincipalSymbolIndependence
public import ANNS.ChapterI.EllipticLocalEstimate

/-! # Passing from intrinsic ellipticity to the coordinate principal matrices

A real tuple is realized as a covector by the inverse tangent equivalence.
The comparison uses the previously proved chart independence of the symbol.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.EllipticLocal

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    {m : ℕ} (Q : C.DifferentialOperator m)


def IsElliptic : Prop :=
  ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℝ), ξ ≠ 0 →
    Bijective (C.realPrincipalSymbol Q x ξ)

variable [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]

omit [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem covector_tuple (j : C.Index) {y : Fin n → ℝ} (hy : y ∈ (C.chart j).target)
    (u : Fin n → ℝ) (hu : u ≠ 0) :
    ∃ ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) ((C.chart j).symm y) →L[ℝ] ℝ, ξ ≠ 0 ∧
      C.covectorCoordinates j ((C.chart j).symm y) (Complex.ofRealCLM.comp ξ) = realCovector u := by
  let e := ChartTangentMaps.inverseTangentEquiv (C.chart j) (C.chart_smooth j) hy
  let L : (Fin n → ℝ) →L[ℝ] ℝ := ∑ i, u i • ContinuousLinearMap.proj i
  let ξ := L.comp e.symm.toContinuousLinearMap
  have h (i : Fin n) : ξ (ChartTangentMaps.inverseTangent (C.chart j) y
      (Pi.basisFun ℝ (Fin n) i)) = u i := by
    change L (e.symm (e (Pi.basisFun ℝ (Fin n) i))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    simp [L,sum_apply,Pi.basisFun_apply,Pi.single_apply]
  refine ⟨ξ,?_,?_⟩
  · intro hz
    apply hu
    funext i
    rw [← h i,hz]
    rfl
  · funext i
    change (ξ (ChartTangentMaps.inverseTangent (C.chart j)
      (C.chart j ((C.chart j).symm y)) (Pi.basisFun ℝ (Fin n) i)) : ℂ) = (u i : ℂ)
    rw [(C.chart j).right_inv hy,h]

theorem ellipticAt_chart (h : C.IsElliptic Q) (j : C.Index)
    {y : Fin n → ℝ} (hy : y ∈ (C.chart j).target) :
    EllipticAt (Q.coefficients j) y := by
  intro u hu
  obtain ⟨ξ,hξ,he⟩ := C.covector_tuple j hy u hu
  have hi := (h _ ξ hξ).injective
  have hx := (C.chart j).map_target hy
  have hb := C.source_subset j hx
  rw [realPrincipalSymbol,C.principalSymbol_eq Q j hx] at hi
  intro v w hvw
  let T := (C.trivialization j).symmₗ ℂ ((C.chart j).symm y)
  have ht : T v = T w := by
    apply hi
    simp only [coordinateSymbol,LinearMap.comp_apply,T,(C.trivialization j).linearMapAt_symmₗ hb,
      he,(C.chart j).right_inv hy,hvw]
  have H := congrArg ((C.trivialization j).linearMapAt ℂ ((C.chart j).symm y)) ht
  simpa only [T,(C.trivialization j).linearMapAt_symmₗ hb] using H

end ANNS.SmoothBundle.CoordinateCover
