module

public import ANNS.ChapterI.ManifoldHomotopyIntegral
public import ANNS.ChapterI.ManifoldCohomologyPullback

/-! # I.8.42: the actual homotopy operator on genuine manifold forms

The source and target are general finite-dimensional smooth manifolds.
The operator integrates the actual tangent pullback, produces a genuine
smooth section, and satisfies the cochain identity on scalar forms.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Bundle
open scoped ContDiff Manifold Topology

namespace ANNS.ManifoldHomotopy
open ManifoldExteriorDerivative ManifoldSimplexCurrents ManifoldFormMaps

variable {E M V N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (D : SmoothBundle.AdaptedCenters (E := V) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ)))
    (H : Data (E := E) (M := M) (V := V) (N := N)) {p : ℕ}

def operator (f : SmoothForms (m := p+1) A) : SmoothForms (m := p) D :=
  ofScalarSection D (rawOperator H (scalarForm A f))
    (fun j ↦ rawOperator_coordinate_smooth H A _ (coordinate_smooth A f)
      (D.chart j) (D.modelCover.chart_smooth j))

theorem operator_scalarForm (f : SmoothForms (m := p+1) A) :
    scalarForm D (operator A D H f)=rawOperator H (scalarForm A f) :=
  scalarForm_ofScalarSection D _ _

theorem operator_coordinate (f : SmoothForms (m := p+1) A) (j : D.Index)
    {y : V} (hy : y ∈ (D.chart j).target) :
    coordinate (D.chart j) (scalarForm D (operator A D H f)) y=
      ManifoldTargetHomotopy.operator (H.map ∘ sourceLift (D.chart j)) (scalarForm A f) 0 1 y := by
  rw [operator_scalarForm]
  exact rawOperator_coordinate H A _ (coordinate_smooth A f) (D.chart j) (D.modelCover.chart_smooth j) hy

def atTime (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : SmoothForms (m := p) A →L[ℂ] SmoothForms (m := p) D :=
  smoothPullbackCLM A D (fun x ↦ H.map (t,x)) (H.sliceSmooth t ht)

theorem atTime_coordinate (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1)
    (f : SmoothForms (m := p) A) (j : D.Index) {y : V} (hy : y ∈ (D.chart j).target) :
    coordinate (D.chart j) (scalarForm D (atTime A D H t ht f)) y=
      pullback (fun z ↦ H.map (t,(D.chart j).symm z)) (scalarForm A f) y := by
  change coordinate (D.chart j) (scalarForm D (smoothPullback A D
    (fun x ↦ H.map (t,x)) (H.sliceSmooth t ht) f)) y=_
  rw [smoothPullback_scalarForm]
  exact coordinate_sectionPullback _ (H.sliceSmooth t ht) _ (D.chart j) (D.modelCover.chart_smooth j) hy

theorem homotopy_formula (f : SmoothForms (m := p+1) A) :
    operator A D H (smoothD A f)+smoothD D (operator A D H f)=
      atTime A D H 1 right_mem_uIcc f-atTime A D H 0 left_mem_uIcc f := by
  apply forms_ext D
  intro j y hy
  rw [map_add,map_sub,coordinateCLM_apply D j hy,coordinateCLM_apply D j hy,
    coordinateCLM_apply D j hy,coordinateCLM_apply D j hy,
    operator_coordinate A D H _ j hy,smoothD_coordinate D _ j hy,
    atTime_coordinate A D H _ _ _ j hy,atTime_coordinate A D H _ _ _ j hy,
    smoothD_scalarForm]
  have heq : coordinate (D.chart j) (scalarForm D (operator A D H f)) =ᶠ[𝓝 y]
      ManifoldTargetHomotopy.operator (H.map ∘ sourceLift (D.chart j)) (scalarForm A f) 0 1 := by
    filter_upwards [(D.chart j).open_target.mem_nhds hy] with z hz
    exact operator_coordinate A D H f j hz
  rw [heq.extDeriv_eq]
  exact ManifoldTargetHomotopy.homotopy_formula A (H.localDomain (D.chart j)).isOpen
    (D.chart j).open_target (H.local_smooth _ (D.modelCover.chart_smooth j)) (H.local_cylinder _)
    _ (coordinate_smooth A f) hy

theorem operator_zero : operator (p := p) A D H 0=0 := by
  apply scalarForm_injective D
  rw [operator_scalarForm]
  have hz : scalarForm A (0 : SmoothForms (m := p+1) A)=0 := by
    funext x
    exact (scalarValueCLM A x).map_zero
  rw [hz]
  funext x
  change (∫ t in (0 : ℝ)..1,(integrand (V := V) H.map 0 x t : V [⋀^Fin p]→L[ℝ] ℂ))=scalarValueCLM D x 0
  rw [map_zero]
  have ht (t : ℝ) : integrand (V := V) H.map (0 : Section (E := E) (M := M) (p+1)) x t=0 := by ext v; rfl
  simp only [ht,intervalIntegral.integral_zero]

theorem closed_primitive (f : SmoothForms (m := p+1) A) (hf : smoothD A f=0) :
    smoothD D (operator A D H f)=
      atTime A D H 1 right_mem_uIcc f-atTime A D H 0 left_mem_uIcc f := by
  have he := homotopy_formula A D H f
  rwa [hf,operator_zero,zero_add] at he

end ANNS.ManifoldHomotopy
