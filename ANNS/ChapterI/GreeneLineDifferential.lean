module

public import ANNS.ChapterI.GreeneLineFunctions
public import ANNS.ChapterI.GreeneLineExterior

/-! # Differentials of smooth complex-valued functions on the flat line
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

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace FlatLine
open Module ExteriorSymbol ScalarLineForms ManifoldSimplexCurrents
open scoped ComplexConjugate
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a x : M} {p : ℕ} {U K : Set M} {f g : M → ℝ} {y : Chart n}

open ManifoldExteriorDerivative
attribute [local instance] Hodge.modelGroup Hodge.modelReal Hodge.modelComplex
  Hodge.oneGroup Hodge.oneReal Hodge.oneComplex Hodge.altGroup Hodge.altNorm Hodge.altComplex
variable (A : Centers n M)
open ManifoldZeroCohomology ContinuousAlternatingMap
variable {F G : M → ℂ}

theorem d_chart (hF : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ,ℂ) ∞ F) (j : A.Index)
    (hy : y ∈ (A.chart j).target) (v : Fin 1 → Chart n) :
    coordinate (A.chart j)
      (scalarForm A ((Hodge.derivative A (connection A) 0).map (ofFunction A hF))) y v =
      mfderiv 𝓘(ℝ,Chart n) 𝓘(ℝ,ℂ) F ((A.chart j).symm y) (inverseTangent (A.chart j) y (v 0)) := by
  have hr := mfderiv_comp y (hF.mdifferentiable (by simp) ((A.chart j).symm y))
    ((chart_mdifferentiable (A.chart j) (A.modelCover.chart_smooth j)).symm.mdifferentiableAt hy)
  rw [mfderiv_eq_fderiv] at hr
  have hc : coordinate (A.chart j) (asSection n F) = fun t ↦
      constOfIsEmpty ℝ (Chart n) (Fin 0) ((F ∘ (A.chart j).symm) t) :=
    funext (asSection_coord A F j)
  rw [derivative_coordinate A _ j hy,scalar_ofFunction,hc,extDeriv_constOfIsEmpty]
  exact congrArg (fun L ↦ L (v 0)) hr

theorem d_function (hF : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ,ℂ) ∞ F) (x : M)
    (v : Fin 1 → TangentSpace 𝓘(ℝ,Chart n) x) :
    scalarForm A ((Hodge.derivative A (connection A) 0).map (ofFunction A hF)) x v =
      mfderiv 𝓘(ℝ,Chart n) 𝓘(ℝ,ℂ) F x (v 0) := by
  obtain ⟨j,hj⟩ := A.modelCover.covers x
  have hh (y : Chart n) (hy : y ∈ (A.chart j).target)
      (w : Fin 1 → TangentSpace 𝓘(ℝ,Chart n) ((A.chart j).symm y)) :
      scalarForm A ((Hodge.derivative A (connection A) 0).map (ofFunction A hF))
        ((A.chart j).symm y) w = mfderiv 𝓘(ℝ,Chart n) 𝓘(ℝ,ℂ) F ((A.chart j).symm y) (w 0) := by
    let S := inverseTangentEquiv (A.chart j) (A.modelCover.chart_smooth j) hy
    have he := d_chart A hF j hy (S.symm ∘ w)
    rw [coordinate,compContinuousLinearMap_apply] at he
    have hw : inverseTangent (A.chart j) y ∘ (S.symm ∘ w) = w :=
      funext fun _ ↦ S.apply_symm_apply _
    rwa [hw,show inverseTangent (A.chart j) y ((S.symm ∘ w) 0) = w 0
      from S.apply_symm_apply _] at he
  have h := hh _ ((A.chart j).map_source hj)
  rw [(A.chart j).left_inv hj] at h
  exact h v


end FlatLine

end ANNS.GreeneWu
