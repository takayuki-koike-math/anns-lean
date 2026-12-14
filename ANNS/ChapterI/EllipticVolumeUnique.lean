module

public import ANNS.ChapterI.EllipticRiemannianVolume

/-! # The canonical Riemannian measure, independent of the cover, bundle and partition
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
variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

variable [MeasurableSpace M] [BorelSpace M]

/-- Uses the full maximal atlas, including orientation-reversing charts. -/
def IsRiemannianVolume (n : ℕ) {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X]
    [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)] [MeasurableSpace X]
    (μ : Measure X) : Prop :=
  ∀ c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ X,
    ∀ s : Set X,MeasurableSet s → s ⊆ c.source →
      μ s = ∫⁻ y in inChart c s,ENNReal.ofReal (coordinateDensity c y)

theorem partitionVolume_riemannian (hρ : C.RiemannianFactors ρ) :
    IsRiemannianVolume n (C.partitionVolume P ρ) :=
  fun c hc _ ↦ C.partitionVolume_chart P ρ hρ c hc

include C in
theorem riemannianVolume_unique {μ ν : Measure M}
    (hμ : IsRiemannianVolume n μ) (hν : IsRiemannianVolume n ν) : μ = ν := by
  have hc : (⋃ j,(C.chart j).source) = univ := eq_univ_of_forall fun x ↦ mem_iUnion.mpr (C.covers x)
  apply Measure.ext_of_iUnion_eq_univ hc
  intro j
  ext s hs
  have hm := hs.inter (C.chart j).open_source.measurableSet
  rw [Measure.restrict_apply hs,Measure.restrict_apply hs,
    hμ _ (C.chart_smooth j) _ hm inter_subset_right,hν _ (C.chart_smooth j) _ hm inter_subset_right]

include P in
theorem riemannianVolume_existsUnique (hρ : C.RiemannianFactors ρ) :
    ∃! μ : Measure M,IsRiemannianVolume n μ :=
  ⟨_,C.partitionVolume_riemannian P ρ hρ,fun _ hμ ↦ C.riemannianVolume_unique hμ
    (C.partitionVolume_riemannian P ρ hρ)⟩

end ANNS.SmoothBundle.CoordinateCover
