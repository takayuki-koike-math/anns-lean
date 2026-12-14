module

public import ANNS.ChapterI.ManifoldHomotopyData

/-! # The actual integrated homotopy section on a manifold source

Integrability is derived in a source chart, then transported by the actual
chart tangent map. Continuous linear maps commute with the Bochner integral,
which proves that the resulting section has exactly the local cylinder formula.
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
open ManifoldExteriorDerivative FormHomotopy

variable {E M V N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] {p : ℕ}
    (H : Data (E := E) (M := M) (V := V) (N := N))

theorem integrand_reconstruct (η : Section (E := E) (M := M) (p+1))
    (c : OpenPartialHomeomorph N V) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ N)
    {x : N} (hx : x ∈ c.source) {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) :
    (timeContraction (pullback (H.map ∘ sourceLift c) η (t,c x))).compContinuousLinearMap
      (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) c x)=integrand (V := V) H.map η x t := by
  rw [integrand_coordinate H.map η c hc t (c.map_source hx)
    ((H.smoothAt t ht (c.symm (c x))).mdifferentiableAt (by simp))]
  exact ChartScalarReconstruction.section_coordinate c hc (fun z ↦ integrand (V := V) H.map η z t) hx

def rawIntegral (η : Section (E := E) (M := M) (p+1)) (x : N) : V [⋀^Fin p]→L[ℝ] ℂ :=
  ∫ t in (0 : ℝ)..1,integrand (V := V) H.map η x t

def rawOperator (η : Section (E := E) (M := M) (p+1)) : Section (E := V) (M := N) p :=
  fun x ↦ rawIntegral (V := V) H η x

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

include A in
theorem integrand_continuous (η : Section (E := E) (M := M) (p+1))
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) η) (A.chart j).target)
    (c : OpenPartialHomeomorph N V) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ N)
    {x : N} (hx : x ∈ c.source) :
    ContinuousOn (integrand (V := V) H.map η x) (uIcc (0 : ℝ) 1) := by
  have hp := pullback_smooth A (H.map ∘ sourceLift c) η (H.localDomain c).isOpen (H.local_smooth c hc) hη
  have hl := (timeContraction (E := V) (F := ℂ) (p := p)).continuous.comp_continuousOn (hp.continuousOn.comp
    (continuousOn_id.prodMk continuousOn_const) (fun t ht ↦ H.local_cylinder c ⟨ht,c.map_source hx⟩))
  have hr := (ContinuousAlternatingMap.compContinuousLinearMapCLM
    (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) c x)).continuous.comp_continuousOn hl
  exact hr.congr (fun t ht ↦ (integrand_reconstruct H η c hc hx ht).symm)

theorem rawOperator_coordinate (η : Section (E := E) (M := M) (p+1))
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) η) (A.chart j).target)
    (c : OpenPartialHomeomorph N V) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ N)
    {y : V} (hy : y ∈ c.target) :
    coordinate c (rawOperator H η) y=
      ManifoldTargetHomotopy.operator (H.map ∘ sourceLift c) η 0 1 y := by
  let L : (V [⋀^Fin p]→L[ℝ] ℂ) →L[ℝ] (V [⋀^Fin p]→L[ℝ] ℂ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ChartTangentMaps.inverseTangent c y)
  have hi : IntervalIntegrable (integrand (V := V) H.map η (c.symm y)) volume 0 1 :=
    (integrand_continuous H A η hη c hc (c.map_target hy)).intervalIntegrable
  have hcomm := L.intervalIntegral_comp_comm hi
  change L (∫ t in (0 : ℝ)..1,integrand (V := V) H.map η (c.symm y) t)=_
  rw [← hcomm]
  change (∫ t in (0 : ℝ)..1,(integrand (V := V) H.map η (c.symm y) t).compContinuousLinearMap
    (ChartTangentMaps.inverseTangent c y))=
      ∫ t in (0 : ℝ)..1,timeContraction (pullback (H.map ∘ sourceLift c) η (t,y))
  apply intervalIntegral.integral_congr
  intro t ht
  exact (integrand_coordinate H.map η c hc t hy
    ((H.smoothAt t ht (c.symm y)).mdifferentiableAt (by simp))).symm

theorem rawOperator_coordinate_smooth (η : Section (E := E) (M := M) (p+1))
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) η) (A.chart j).target)
    (c : OpenPartialHomeomorph N V) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ N) :
    ContDiffOn ℝ ∞ (coordinate c (rawOperator H η)) c.target :=
  (ManifoldTargetHomotopy.operator_smooth A (H.localDomain c).isOpen c.open_target
    (H.local_smooth c hc) (H.local_cylinder c) η hη).congr
      (fun _ hy ↦ rawOperator_coordinate H A η hη c hc hy)

end ANNS.ManifoldHomotopy
