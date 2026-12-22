module

public import ANNS.ChapterIII.SurfaceBranchAdapt

/-! # ANNS III.2.71–72. Ordinary crossings at the centre become simple above the point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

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

variable (h : IsComplexManifold R) (hp : h.chart.dimension x = 1+1)

/-- Even two branches of one global component separate above the centre. -/
theorem above_normal (hw : AnalyticSubset R W) (hx : x ∈ W) (ha : NormalAt R W x)
    (z : (blowup h hp).space) (hz : (blowdown h hp).val.base z = x) :
    SimpleAt (blowup h hp) ((blowdown h hp).val.base ⁻¹' W) z := by
  let := h.hausdorff
  let := h.countable
  obtain ⟨c,s,_,he⟩ := adapted_center h hp ha
  obtain ⟨j,hj⟩ := PointBlowup.independent h hp c
  have := iso_open j
  have b : AnalyticSubset h.chart.atlas.object W :=
    analytic_preimage hw h.chart.identification.hom
  rw [← hj] at hz ⊢
  have a := simple_above_chart c b hx he
    (z := j.hom.val.base z) hz
  exact SimpleAt.open_pull (y := z) j.hom (example_2_31_i c.manifold)
    (example_2_31_i (PointBlowup.manifold h hp).1) (analytic_preimage b c.morphism) a

theorem blowdown_simple_at (hw : AnalyticSubset R W) (hc : ∀ p ∈ W, SimpleAt R W p)
    (z : (blowup h hp).space) (hz : (blowdown h hp).val.base z ∈ W) :
    SimpleAt (blowup h hp) ((blowdown h hp).val.base ⁻¹' W) z := by
  by_cases he : (blowdown h hp).val.base z = x
  · have hx := he ▸ hz
    exact above_normal h hp hw hx (hc _ hx).1 z he
  exact SimpleAt.away (y := z) (blowdown_over h hp) hw he (hc _ hz)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
