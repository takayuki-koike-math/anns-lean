module

public import ANNS.ChapterI.RegionAtlasIntegral
public import ANNS.ChapterI.LocalHalfSpaceStokes

/-! # Ordinary boundary-adapted charts of a region

A region in a boundaryless ambient manifold may be empty, full, or a closed
coordinate half-space in each adapted chart. These geometric membership
conditions are the only new data. The outward boundary coefficient and local
Stokes identity are derived from actual tangent forms.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open Set Function Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS
open BoxFormStokes OrientedAtlasIntegral ManifoldExteriorDerivative

inductive DomainChartKind (n : ℕ) where
  | outside
  | inside
  | boundary (i : Fin (n+1))

namespace DomainChartKind
variable {n : ℕ}

def region : DomainChartKind n → Set (Model n)
  | .outside => ∅
  | .inside => univ
  | .boundary i => halfSpace i

theorem measurable_region (s : DomainChartKind n) : MeasurableSet s.region := by
  cases s with
  | outside => exact MeasurableSet.empty
  | inside => exact MeasurableSet.univ
  | boundary i => exact measurableSet_halfSpace i

def boundaryIntegral (s : DomainChartKind n) (U : Set (Model n)) (η : Model n → Form n) : ℂ :=
  match s with
  | .outside => 0
  | .inside => 0
  | .boundary i => -(∫ y in {y : Fin n → ℝ | i.insertNth 0 y ∈ U},
      faceCoefficient n i (η (i.insertNth 0 y)))

end DomainChartKind

variable {n : ℕ} {M A : Type*} [TopologicalSpace M]
    (c : A → OpenPartialHomeomorph M (Model n)) (Ω : Set M)

/-- An adapted chart description, with no analytic or Stokes conclusion supplied. -/
structure BoundaryDomainCharts where
  kind : A → DomainChartKind n
  mem_iff : ∀ j y,y ∈ (c j).target → (y ∈ (kind j).region ↔ (c j).symm y ∈ Ω)

namespace BoundaryDomainCharts
variable {c Ω} (R : BoundaryDomainCharts c Ω)

def toRegionCharts : RegionCharts c Ω where
  region := fun j ↦ (R.kind j).region
  measurable := fun j ↦ (R.kind j).measurable_region
  mem_iff := R.mem_iff

variable [ChartedSpace (Model n) M]

def chartBoundary (j : A) (η : Section (E := Model n) (M := M) n) : ℂ :=
  (R.kind j).boundaryIntegral (c j).target (coordinate (c j) η)

variable [IsManifold 𝓘(ℝ,Model n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (C : OrientedCover c)

theorem single_chart_stokes (K : Compacts M)
    (η : Section (E := Model n) (M := M) n)
    (hη : ∀ i,ContDiffOn ℝ ∞ (coordinate (c i) η) (c i).target)
    (hηK : ∀ x ∉ K,η x=0) (j : A) (hKj : (K : Set M) ⊆ (c j).source) :
    R.toRegionCharts.integral volume C K (derivativeCoefficients c η)=R.chartBoundary j η := by
  rw [RegionCharts.integral_eq_chart R.toRegionCharts volume C K _
    (derivativeCoefficients_locallyIntegrable c η hη)
    (derivativeCoefficients_supported c η K.isCompact.isClosed hηK)
    (derivativeCoefficients_compatible c C η hη) j hKj]
  change (∫ y in (c j).target ∩ (R.kind j).region,
    extDeriv (coordinate (c j) η) y (frame n))=
      (R.kind j).boundaryIntegral (c j).target (coordinate (c j) η)
  cases R.kind j with
  | outside => simp [DomainChartKind.region,DomainChartKind.boundaryIntegral]
  | inside =>
      simpa only [DomainChartKind.region,inter_univ,DomainChartKind.boundaryIntegral] using
        chart_stokes (c j) η K hKj hηK (hη j)
  | boundary i =>
      exact local_halfSpace_stokes i (coordinate (c j) η) (c j).open_target
        (coordinateCarrier (c j) K hKj).isCompact (coordinateCarrier_subset (c j) K hKj)
        (hη j) (fun _ ↦ coordinate_zero_outside_carrier (c j) η K hKj hηK)

end BoundaryDomainCharts
end ANNS
