module

public import ANNS.ChapterIII.SurfaceBoundaryDisjoint

/-! # ANNS III.2.71–72. Update the exceptional boundary at a point on the strict curve -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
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
open Branches
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension
variable {K : Set R.space}

theorem next_boundary (h : IsComplexManifold R) (hp : h.chart.dimension x = 1+1)
    (he : Simple R E) :
    Simple (blowup h hp) ((blowdown h hp).val.base ⁻¹' (E ∪ {x})) := by
  by_cases hx : x ∈ E
  · rw [union_eq_self_of_subset_right (singleton_subset_iff.mpr hx)]
    exact blowdown_simple h hp he
  rw [preimage_union]
  apply simple_disjoint (blowdown_simple h hp he) (simple_blowdown h hp)
  apply disjoint_left.mpr
  intro z hz hzx
  exact hx ((show (blowdown h hp).val.base z = x from hzx) ▸
    (show (blowdown h hp).val.base z ∈ E from hz))

theorem isolated_insert (h : IsComplexSpace R) (hw : AnalyticSubset R W)
    (he : AnalyticSubset R E) (p : R.space) (hi : IsolatedMeet R W E x) :
    IsolatedMeet R W (E ∪ {p}) x := by
  apply (isolated_iff h hw (analytic_union he (one_analytic h p))).mpr
  have hp : ∀ᶠ z in 𝓝 x, z ∈ ({p} : Set R.space) → z = x := by
    by_cases hx : x = p
    · subst p
      exact Eventually.of_forall (fun _ h => h)
    filter_upwards [(analytic_closed (one_analytic h p)).isOpen_compl.eventually_mem hx]
      with z hz h'
    exact (hz h').elim
  filter_upwards [hp,(isolated_iff h hw he).mp hi] with z hz he' h
  exact h.2.elim (fun h' => he' ⟨h.1,h'⟩) hz

theorem union_transform (π : T ⟶ R) (hw : AnalyticSubset R W) (hx : x ∈ W)
    (E : Set R.space) :
    π.val.base ⁻¹' (W ∪ E) = strict π {x} W ∪ (π.val.base ⁻¹' (E ∪ {x})) := by
  rw [preimage_union,total_set π (analytic_closed hw) (singleton_subset_iff.mpr hx),
    preimage_union,union_assoc,union_comm (π.val.base ⁻¹' {x})]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
