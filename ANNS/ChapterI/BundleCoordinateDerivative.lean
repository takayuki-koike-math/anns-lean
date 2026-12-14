module

public import ANNS.ChapterI.BundleChartCompactValues

/-! # Continuous first-jet evaluation in the actual bundle section topology -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.SmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) (K : CompactCover U) (y : E) (hy : y ∈ U)

def fderivEvaluation : Space hU K →L[ℂ] (E →L[ℝ] ℂ) := by
  let r : Space hU K →ₗ[ℂ] (E →L[ℝ] ℂ) :=
    { toFun f := fderiv ℝ f.val y
      map_add' f g := fderiv_add
        ((f.property.1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy))
        ((g.property.1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy))
      map_smul' c f := fderiv_const_smul
        ((f.property.1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)) c }
  refine ⟨r,?_⟩
  apply WithSeminorms.continuous_normedSpace_rng _ (withSeminorms hU K) r
  obtain ⟨j,hj⟩ := K.covers y hy
  refine ⟨{(j,1)},1,?_⟩
  intro f
  simp only [one_smul,Finset.sup_singleton,coe_normSeminorm,Seminorm.comp_apply]
  change ‖fderiv ℝ f.val y‖ ≤ seminorm hU K (j,1) f
  have h := norm_jet_le_seminorm hU K j 1 f hj
  rw [norm_iteratedFDerivWithin_one f.val (hU.uniqueDiffOn y hy),
    fderivWithin_of_isOpen hU hy] at h
  exact h

theorem fderivEvaluation_apply (f : Space hU K) : fderivEvaluation hU K y hy f=fderiv ℝ f.val y := rfl

end ANNS.SmoothFunctions

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B) (j : C.Index) (y : E)
    (hy : y ∈ (C.chart j).target)

def coordinateDerivative : C.compatible →L[ℂ] (E →L[ℝ] (Fin r → ℂ)) where
  toFun f := ContinuousLinearMap.pi (fun i ↦
    SmoothFunctions.fderivEvaluation (C.chart j).open_target (C.compact j) y hy (f.val j i))
  map_add' f g := by
    ext v i
    exact congrArg (fun L : E →L[ℝ] ℂ ↦ L v)
      (map_add (SmoothFunctions.fderivEvaluation (C.chart j).open_target (C.compact j) y hy) _ _)
  map_smul' z f := by
    ext v i
    exact congrArg (fun L : E →L[ℝ] ℂ ↦ L v)
      (map_smul (SmoothFunctions.fderivEvaluation (C.chart j).open_target (C.compact j) y hy) z _)
  cont := (ContinuousLinearMap.piEquivL ℝ E (fun _ : Fin r ↦ ℂ)).continuous.comp
    (continuous_pi fun i ↦ (SmoothFunctions.fderivEvaluation
      (C.chart j).open_target (C.compact j) y hy).continuous.comp
        ((continuous_apply i).comp ((continuous_apply j).comp continuous_subtypeVal)))

theorem coordinateDerivative_apply (f : C.compatible) :
    C.coordinateDerivative j y hy f=fderiv ℝ (C.coordinateValue f j) y := by
  change _=fderiv ℝ (fun z i ↦ (f.val j i).val z) y
  rw [fderiv_pi (fun i ↦
    ((f.val j i).property.1.differentiableOn (by simp)).differentiableAt
      ((C.chart j).open_target.mem_nhds hy))]
  rfl

end ANNS.SmoothBundle.CoordinateCover
