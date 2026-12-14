module

public import ANNS.ChapterI.ManifoldSimplexCurrents
public import ANNS.ChapterI.SimplexReparametrization

/-! # Orientation and reparametrization of simplices in general manifolds -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.ManifoldSimplexCurrents
open SmoothBundle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))) {m : ℕ}
    (σ : NearSimplex E M m) (R : SmoothSimplexCurrents.Reparametrization m)

local instance instManifoldSimplexReparametrizationLocal1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instManifoldSimplexReparametrizationLocal2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instManifoldSimplexReparametrizationLocal3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instManifoldSimplexReparametrizationLocal4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin m) x) :=
  fun _ ↦ inferInstance

def reparametrize : NearSimplex E M m where
  map := σ.map ∘ R.change
  neighborhood := R.change.source ∩ R.change ⁻¹' σ.neighborhood
  isOpen := R.change.isOpen_inter_preimage σ.isOpen
  contains := fun _ hx ↦ ⟨R.contains hx,σ.contains (R.image_eq ▸ mem_image_of_mem R.change hx)⟩
  smooth := σ.smooth.comp (R.smooth.contMDiffOn.mono inter_subset_left) (fun _ hx ↦ hx.2)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem reparametrize_image :
    (reparametrize σ R).map '' SimplexCurrents.simplex m=σ.map '' SimplexCurrents.simplex m := by
  change (σ.map ∘ R.change) '' SimplexCurrents.simplex m=_
  rw [image_comp,R.image_eq]

def pullbackCoefficient (f : SmoothForms (m := m) A) (x : Fin m → ℝ) : ℂ :=
  scalarForm A f (σ.map x)
    (fun i ↦ mfderiv 𝓘(ℝ,Fin m → ℝ) 𝓘(ℝ,E) σ.map x (Pi.basisFun ℝ (Fin m) i))

theorem reparametrize_coefficient (f : SmoothForms (m := m) A) {x : Fin m → ℝ}
    (hx : x ∈ SimplexCurrents.simplex m) :
    pullbackCoefficient A (reparametrize σ R) f x=
      (fderiv ℝ R.change x).det • pullbackCoefficient A σ f (R.change x) := by
  have hR := R.smooth.contMDiffOn.contMDiffAt (R.change.open_source.mem_nhds (R.contains hx))
  have hσ := σ.smooth.contMDiffAt
    (σ.isOpen.mem_nhds (σ.contains (R.image_eq ▸ mem_image_of_mem R.change hx)))
  unfold pullbackCoefficient
  change scalarForm A f (σ.map (R.change x))
    (fun i ↦ mfderiv 𝓘(ℝ,Fin m → ℝ) 𝓘(ℝ,E) (σ.map ∘ R.change) x (Pi.basisFun ℝ (Fin m) i))=_
  rw [mfderiv_comp x (hσ.mdifferentiableAt (by simp)) (hR.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv]
  exact OrientedTopForm.pullback_coefficient (Pi.basisFun ℝ (Fin m))
    (((scalarForm A f (σ.map (R.change x))).compContinuousLinearMap
      (mfderiv 𝓘(ℝ,Fin m → ℝ) 𝓘(ℝ,E) σ.map (R.change x))).toAlternatingMap)
    (fderiv ℝ R.change x).toLinearMap

theorem current_eq_pullbackIntegral (τ : NearSimplex E M m) (f : SmoothForms (m := m) A) :
    current A τ f=∫ x in SimplexCurrents.simplex m,pullbackCoefficient A τ f x := rfl

theorem current_reparametrize_positive
    (hpos : ∀ x ∈ SimplexCurrents.simplex m,0 < (fderiv ℝ R.change x).det) :
    current A (reparametrize σ R)=current A σ := by
  apply ContinuousLinearMap.ext
  intro f
  rw [current_eq_pullbackIntegral,current_eq_pullbackIntegral]
  have H := integral_image_eq_integral_abs_det_fderiv_smul volume
    (SimplexCurrents.simplex_isCompact m).measurableSet
    (fun x hx ↦ ((R.smooth.differentiableOn (by simp)).differentiableAt
      (R.change.open_source.mem_nhds (R.contains hx))).hasFDerivAt.hasFDerivWithinAt)
    (R.change.injOn.mono R.contains) (pullbackCoefficient A σ f)
  rw [R.image_eq] at H
  rw [H]
  apply setIntegral_congr_fun (SimplexCurrents.simplex_isCompact m).measurableSet
  intro x hx
  dsimp only
  rw [reparametrize_coefficient A σ R f hx,abs_of_pos (hpos x hx)]

theorem current_reparametrize_negative
    (hneg : ∀ x ∈ SimplexCurrents.simplex m,(fderiv ℝ R.change x).det < 0) :
    current A (reparametrize σ R)=-current A σ := by
  apply ContinuousLinearMap.ext
  intro f
  change current A (reparametrize σ R) f=-(current A σ f)
  rw [current_eq_pullbackIntegral,current_eq_pullbackIntegral]
  have H := integral_image_eq_integral_abs_det_fderiv_smul volume
    (SimplexCurrents.simplex_isCompact m).measurableSet
    (fun x hx ↦ ((R.smooth.differentiableOn (by simp)).differentiableAt
      (R.change.open_source.mem_nhds (R.contains hx))).hasFDerivAt.hasFDerivWithinAt)
    (R.change.injOn.mono R.contains) (pullbackCoefficient A σ f)
  rw [R.image_eq] at H
  rw [H,← integral_neg]
  apply setIntegral_congr_fun (SimplexCurrents.simplex_isCompact m).measurableSet
  intro x hx
  dsimp only
  rw [reparametrize_coefficient A σ R f hx,abs_of_neg (hneg x hx),neg_smul,neg_neg]

end ANNS.ManifoldSimplexCurrents
