module

public import ANNS.ChapterI.ManifoldHomotopyOperator

/-! # Complex linearity of the genuine manifold homotopy integral

Linearity is derived from tangent evaluation and actual Bochner integration.
Together with `homotopy_formula` this is a complex-linear cochain homotopy.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle MeasureTheory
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

omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ N] in
theorem integrand_add (f g : SmoothForms (m := p+1) A) (x : N) (t : ℝ) :
    integrand (V := V) H.map (scalarForm A (f+g)) x t=
      integrand (V := V) H.map (scalarForm A f) x t+integrand (V := V) H.map (scalarForm A g) x t := by
  have he := (scalarValueCLM A (H.map (t,x))).map_add f g
  ext v
  exact congrArg (fun η ↦ η (fun i ↦ mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) 𝓘(ℝ,E) H.map (t,x)
    (Matrix.vecCons (1,0) (fun j ↦ (0,v j)) i))) he

omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ N] in
theorem integrand_smul (z : ℂ) (f : SmoothForms (m := p+1) A) (x : N) (t : ℝ) :
    integrand (V := V) H.map (scalarForm A (z • f)) x t=
      z • integrand (V := V) H.map (scalarForm A f) x t := by
  have he := (scalarValueCLM A (H.map (t,x))).map_smul z f
  ext v
  exact congrArg (fun η ↦ η (fun i ↦ mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) 𝓘(ℝ,E) H.map (t,x)
    (Matrix.vecCons (1,0) (fun j ↦ (0,v j)) i))) he

include D in
theorem form_integrand_integrable (f : SmoothForms (m := p+1) A) (x : N) :
    IntervalIntegrable (integrand (V := V) H.map (scalarForm A f) x) volume 0 1 := by
  obtain ⟨j,hj⟩ := D.modelCover.covers x
  exact (integrand_continuous H A _ (coordinate_smooth A f)
    (D.chart j) (D.modelCover.chart_smooth j) hj).intervalIntegrable

theorem operator_add (f g : SmoothForms (m := p+1) A) :
    operator A D H (f+g)=operator A D H f+operator A D H g := by
  apply scalarForm_injective D
  funext x
  change scalarForm D (operator A D H (f+g)) x=scalarValueCLM D x (operator A D H f+operator A D H g)
  rw [map_add]
  change scalarForm D (operator A D H (f+g)) x=scalarForm D (operator A D H f) x+scalarForm D (operator A D H g) x
  rw [operator_scalarForm,operator_scalarForm,operator_scalarForm]
  change (∫ t in (0 : ℝ)..1,integrand (V := V) H.map (scalarForm A (f+g)) x t)=_
  simp_rw [integrand_add]
  exact intervalIntegral.integral_add (form_integrand_integrable A D H f x) (form_integrand_integrable A D H g x)

theorem operator_smul (z : ℂ) (f : SmoothForms (m := p+1) A) :
    operator A D H (z • f)=z • operator A D H f := by
  apply scalarForm_injective D
  funext x
  change scalarForm D (operator A D H (z • f)) x=scalarValueCLM D x (z • operator A D H f)
  rw [map_smul]
  change scalarForm D (operator A D H (z • f)) x=z • scalarForm D (operator A D H f) x
  rw [operator_scalarForm,operator_scalarForm]
  change (∫ t in (0 : ℝ)..1,integrand (V := V) H.map (scalarForm A (z • f)) x t)=_
  simp_rw [integrand_smul]
  exact intervalIntegral.integral_smul z _

def operatorLM : SmoothForms (m := p+1) A →ₗ[ℂ] SmoothForms (m := p) D where
  toFun := operator A D H
  map_add' := operator_add A D H
  map_smul' := operator_smul A D H

end ANNS.ManifoldHomotopy
