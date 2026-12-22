module

public import ANNS.ChapterIII.SurfaceParametersPair

/-! # ANNS III.2.71–72. The local simple normal crossing criterion for two branches -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open Atlas.ChartModel
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {B C : Set X}
open IsLocalRing LocalCoordinates
open Branches ANNS.ChapterIII.Biholomorphic
open QuotientCoherence (germAt)
variable {a b : LocalRing M.object p}

theorem transverse (h : IsComplexManifold R) (hd : ModeledAt R x 2)
    (hw : Codimension.Hypersurface R W) (he : Codimension.Hypersurface R E)
    (hx : x ∈ W ∩ E) (ht : maximalIdeal (LocalRing R x) ≤ meetIdeal R W E x) :
    SimpleAt R (W ∪ E) x := by
  obtain ⟨u,qu⟩ := of_hypersurface hw x
  obtain ⟨v,qv⟩ := of_hypersurface he x
  have hg := (le_antisymm ht (meet_le hw.2.1 he.2.1 hx)).trans (meet_pair qu qv)
  let i := h.chart.identification.hom
  have : LocallyRingedSpace.IsOpenImmersion i.val := iso_open h.chart.identification
  have k := atlas_space h
  have hp : h.chart.dimension x = 1+1 := h.chart.dimension_iff.mpr hd
  have hf : Function.Bijective (sharp i x) := (openStalk i x).bijective
  have hw' : AnalyticSubset h.chart.atlas.object W := analytic_preimage hw.2.1 i
  have he' : AnalyticSubset h.chart.atlas.object E := analytic_preimage he.2.1 i
  have hu : Equation h.chart.atlas.object W x (sharp i x u) :=
    Equation.pull (π := i) (y := x) (example_2_31_i h) k hw.2.1 hf qu
  have hv : Equation h.chart.atlas.object E x (sharp i x v) :=
    Equation.pull (π := i) (y := x) (example_2_31_i h) k he.2.1 hf qv
  have hb : maximalIdeal (LocalRing h.chart.atlas.object x) =
      Ideal.span {sharp i x u,sharp i x v} := by
    rw [← map_maximalIdeal_of_surjective (sharp i x) hf.2]
    change Ideal.map (sharp i x) (maximalIdeal (LocalRing R x)) = _
    rw [hg,Ideal.map_span,image_insert_eq,image_singleton]
    rfl
  have := iso_open h.chart.identification.symm
  exact SimpleAt.open_pull (y := x) h.chart.identification.symm.hom k
    (example_2_31_i h) (analytic_union hw' he')
    (chart_two k (origin h hp) hw' he' hu hv hb)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
