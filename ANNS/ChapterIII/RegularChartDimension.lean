module

public import ANNS.ChapterIII.RegularDensityBound
public import ANNS.ChapterIII.GermParameterChart
public import ANNS.ChapterIII.OpenGermDimension
public import ANNS.ChapterIII.AnalyticDomainGerm

/-! # ANNS III.2.96. Projection bounds from the intrinsic local dimension via the parameter chart. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open ANNS.ChapterIII ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules
open ComplexGeometry.AnalyticGeometry
open LocalCoordinates
open ComplexGeometry.AnalyticGeometry.Integration
open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat
variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k p q : ℕ}
    {A B : Set R.space} {D : Opens (H n)}
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral
open ManifoldSimplexCurrents ManifoldExteriorDerivative
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (Centers Form Test basis localForm)
variable (s : Param R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)
    (C : Centers h a) (K : CompactExhaustion R.space)
open Bidegree Bidegree.Frame Metric
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (field carrier)
variable {ι : Type} (t : ι → s.domain.space) {u : ι → s.domain.space → ℝ}

open Branches

/-- The subset in ambient Euclidean coordinates. -/
def chartSet (A : Set R.space) (q : R.space) : Set (H n) :=
  Euclidean.ambient ((Lelong.param h a q).val.base ⁻¹' A)

theorem chartSet_mem {q y : R.space} (hy : y ∈ (a.coord q).source) (ha : y ∈ A) :
    a.coord q y ∈ chartSet h a A q := by
  let z : Lelong.domain h a q := ⟨_, (a.coord q).map_source hy⟩
  refine ⟨z,?_,rfl⟩
  change (a.coord q).symm (a.coord q y) ∈ A
  rwa [(a.coord q).left_inv hy]

theorem analytic_chartSet (ha : AnalyticSubset R A) {q y : R.space}
    (hy : y ∈ (a.coord q).source) :
    Oka.Second.AnalyticSetAt (chartSet h a A q) (a.coord q y) := by
  let z : Lelong.domain h a q := ⟨_, (a.coord q).map_source hy⟩
  apply (Euclidean.analytic_iff z _).mp
  exact Analytic.preimage (x := (show (model (Lelong.domain h a q)).space from z)) (E := A) (Lelong.param h a q) (analytic_germ ha _)

theorem dimension_chartSet (ha : AnalyticSubset R A)
    (hp : ∀ z, localDim (subspace R A) z = p)
    {q y : R.space} (hy : y ∈ (a.coord q).source) (hx : y ∈ A) :
    ringKrullDim (Oka.Third.LocalRing (chartSet h a A q) (a.coord q y)) = p := by
  let z : Lelong.domain h a q := ⟨_, (a.coord q).map_source hy⟩
  have he : (Lelong.param h a q).val.base z = y := (a.coord q).left_inv hy
  refine (Euclidean.dimension z _).symm.trans
    ((Branches.open_dimension (Lelong.param h a q) z A).symm.trans ?_)
  rw [he]
  let r : (vanishing R A).base := ⟨y,(support_vanishing ha).ge hx⟩
  exact (Dimension.closed_germ A r).symm.trans (hp r)

/-- Uniform projection bounds around an arbitrary point of the analytic set,
including a point on its singular locus. -/
theorem chart_control (ha : AnalyticSubset R A)
    (hp : ∀ z, localDim (subspace R A) z = p)
    {q y : R.space} (hy : y ∈ (a.coord q).source) (hx : y ∈ A) :
    ∃ U ∈ 𝓝 (a.coord q y), Nonempty (Control (chartSet h a A q ∩ U) p) :=
  control_at (analytic_chartSet h a ha hy) (chartSet_mem h a hy hx)
    (dimension_chartSet h a ha hp hy hx)

end ANNS.ChapterIII.RegularIntegration

