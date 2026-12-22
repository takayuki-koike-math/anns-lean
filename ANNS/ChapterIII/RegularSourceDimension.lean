module

public import ANNS.ChapterIII.CycleSource
public import ANNS.ChapterIII.NonreducedSingular
public import ANNS.ChapterIII.ComponentMaximum

/-! # ANNS III.2.96. Pure dimension descends along the proper model. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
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
variable (s : Source R A) (h : IsComplexManifold R)
    (b : s.smooth.chart.atlas.Pure p) (ha : AnalyticSubset R A)

/- The reduced analytic set has the dimension of a pure smooth modification,
including at singular points. -/
include b h ha in
theorem pure_downstairs (z : (subspace R A).space) :
    localDim (subspace R A) z = p := by
  obtain ⟨_,hc,hr,_⟩ := canonical (example_2_31_i h) ha
  obtain ⟨y,_,hy,he,_⟩ := Dimension.realized hc z univ_mem
  rw [← SingularLocus.regular_eq hc hr] at hy
  obtain ⟨w,rfl⟩ := s.modification.onto y
  have hw : s.map.val.base w ∉ singular (subspace R A) := by
    rw [singular_eq,mem_compl_iff,not_not]
    exact hy
  exact he.symm.trans ((dimension_off s.modification hw).symm.trans
    ((smooth_iff s.smooth.chart w).mpr ((pure_iff s.smooth.chart).mpr b w)))

end ANNS.ChapterIII.RegularIntegration

