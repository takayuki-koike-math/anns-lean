module

public import ANNS.ChapterII.ParallelDualMixed

/-! # ANNS II.3.65, II.3.73. Integral transfer when two coefficient pairings agree, including different supports. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000



namespace ANNS.ChapterII.LocalDeRham.LinearPull

open Set Function Filter Topology TopologicalSpace Bundle MeasureTheory
open scoped Manifold ContDiff
open SmoothBundle SmoothBundle.CoordinateCover ExteriorPairing ChartTangentMaps
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)
    {s : ℕ} {B' : M → Type*} [∀ x,NormedAddCommGroup (B' x)]
    [∀ x,NormedSpace ℝ (B' x)] [∀ x,NormedSpace ℂ (B' x)] [∀ x,IsScalarTower ℝ ℂ (B' x)]
    [TopologicalSpace (TotalSpace (Fin s → ℂ) B')]
    [FiberBundle (Fin s → ℂ) B'] [VectorBundle ℂ (Fin s → ℂ) B']
    (D : CoordinateCover (E := E) (r := s) B')
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : Module.Basis (ι ⊕ κ) ℝ E)
    (α : FormSection (E := E) (B := B) ι) (η : DualFormSection (E := E) (B := B) κ)
    (β : FormSection (E := E) (B := B') ι) (θ : DualFormSection (E := E) (B := B') κ)
    (hp : ∀ x v w, η x w (α x v) = θ x w (β x v))
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Measure.IsAddHaarMeasure μ] (O : OrientedAtlasIntegral.OrientedCover C.chart)
    (O' : OrientedAtlasIntegral.OrientedCover D.chart)


include hp in
theorem transfer_integral (K : Compacts M)
    (hC : ∀ j,LocallyIntegrableOn (C.pairedFormCoefficients b α η j) (C.chart j).target μ)
    (hD : ∀ j,LocallyIntegrableOn (D.pairedFormCoefficients b β θ j) (D.chart j).target μ)
    (sC : OrientedAtlasIntegral.Supported C.chart K (C.pairedFormCoefficients b α η))
    (sD : OrientedAtlasIntegral.Supported D.chart K (D.pairedFormCoefficients b β θ))
    (hpos : ∀ i j y,y ∈ ((C.chart i).symm.trans (D.chart j)).source →
      0 < (fderiv ℝ ((C.chart i).symm.trans (D.chart j)) y).det) :
    C.formIntegral b α η μ O K = D.formIntegral b β θ μ O' K :=
  OrientedAtlasIntegral.integral_change_cover μ C.chart D.chart O O' K _ _ hC hD sC sD hpos
    (fun i j _ hy ↦ mixed C D b α η β θ hp i j hy)

end ANNS.ChapterII.LocalDeRham.LinearPull
