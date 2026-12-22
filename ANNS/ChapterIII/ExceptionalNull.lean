module

public import ANNS.ChapterIII.ResolutionDimension
public import ANNS.ChapterIII.AnalyticPluripolar
public import ANNS.ChapterIII.ManifoldOrientation

/-! # ANNS III.2.96. The exceptional set has measure zero in every source chart. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open MeasureTheory

theorem analytic_atlas (g : IsComplexManifold T) {Z : Set T.space} (hZ : AnalyticSubset T Z) :
    g.chart.atlas.AnalyticSubset Z :=
  (atlas_iff _).mp (analytic_preimage hZ g.chart.identification.hom)

theorem exceptional_polar (a : Over π A) (g : IsComplexManifold T) :
    g.chart.atlas.LocallyCompletePluripolar (π.val.base ⁻¹' A) :=
  Atlas.analytic_polar (analytic_atlas g (analytic_preimage a.analytic π))
    (hits_component a g)

theorem exceptional_null (a : Over π A) (g : IsComplexManifold T)
    {c : Chart T.space} (hc : g.chart.atlas.Admits c)
    (μ : Measure (H c.dim)) [μ.IsAddHaarMeasure] :
    μ (Atlas.coordsOn c (π.val.base ⁻¹' A)) = 0 :=
  (exceptional_polar a g).pluripolar.null hc μ

theorem exceptional_ae (a : Over π A) (g : IsComplexManifold T)
    {c : Chart T.space} (hc : g.chart.atlas.Admits c)
    (μ : Measure (H c.dim)) [μ.IsAddHaarMeasure] :
    ∀ᵐ z ∂μ,z ∈ c.e.target → π.val.base (c.e.symm z) ∉ A := by
  have h := (exceptional_polar a g).pluripolar.ae_outside hc μ univ
  exact ((ae_restrict_iff' (Atlas.open_coords c isOpen_univ).measurableSet).mp h).mono
    fun _ hz h' ↦ hz ⟨h',trivial⟩

theorem exceptional_ae_pure (a : Over π A) (g : IsComplexManifold T)
    (k : g.chart.atlas.Pure p) (y : T.space) (μ : Measure (H p)) [μ.IsAddHaarMeasure] :
    ∀ᵐ z ∂μ,z ∈ (k.coord y).target → π.val.base ((k.coord y).symm z) ∉ A :=
  exceptional_ae a g (k.admitted y) μ

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
