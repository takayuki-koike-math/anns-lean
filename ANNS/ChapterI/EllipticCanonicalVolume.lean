module

public import ANNS.ChapterI.EllipticRiemannianRegularity

/-! # Canonical positive densities and the Riemannian volume for every bundle coordinate cover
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
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (ρ : C.PositiveChartDensity)

open RiemannianDensity
open scoped Bundle
variable [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

theorem canonicalDensity_data (c : OpenPartialHomeomorph M (Chart n))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M) :
    ContinuousOn (coordinateDensity c) c.target ∧ ∀ y ∈ c.target,0 < coordinateDensity c y := by
  obtain ⟨A⟩ := nonempty_adaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))
  have h : A.bundleCoordinateCover.RiemannianFactors A.tangentChartDensity :=
    fun j _ hy ↦ A.tangentChartDensity_formula j hy
  exact ⟨A.bundleCoordinateCover.coordinateDensity_regular _ h c hc,
    fun _ ↦ A.bundleCoordinateCover.coordinateDensity_positive _ h c hc⟩

def canonicalDensity : C.PositiveChartDensity where
  density j := coordinateDensity (C.chart j)
  continuous j := (canonicalDensity_data _ (C.chart_smooth j)).1
  positive j := (canonicalDensity_data _ (C.chart_smooth j)).2

theorem canonicalDensity_riemannian : C.RiemannianFactors C.canonicalDensity :=
  fun _ _ _ ↦ rfl

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
    (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

theorem canonicalDensity_smooth : C.SmoothDensity C.canonicalDensity := by
  obtain ⟨A⟩ := nonempty_adaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))
  have h : A.bundleCoordinateCover.RiemannianFactors A.tangentChartDensity :=
    fun j _ hy ↦ A.tangentChartDensity_formula j hy
  exact fun j ↦ A.bundleCoordinateCover.coordinateDensity_smooth _ A.tangentDensity_smooth h
    (C.chart j) (C.chart_smooth j)

end ANNS.SmoothBundle.CoordinateCover
