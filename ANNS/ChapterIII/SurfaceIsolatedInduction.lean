module

public import ANNS.ChapterIII.SurfaceIsolatedSequence

/-! # ANNS III.2.71–72. Resolving all nonlinear curve equations over a compact set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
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
open Dimension Reduction
open ANNS.ChapterIII.RegularIntegration
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension
variable {K : Set R.space}

theorem ControlledCurve.sequence (c : ControlledCurve R W K n) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (Z : Set T.space) (m : ℕ), CurveSequence W π Z m ∧
      ∀ z ∈ π.val.base ⁻¹' K, LinearAt T Z z := by
  induction n generalizing R with
  | zero =>
    exact ⟨R,𝟙 R,W,0,.stop c.curve,fun z hz =>
      (TBound.zero c.curve.1 (c.surface z hz)).mp (c.bound z hz)⟩
  | succ n ih =>
    generalize he : (aboveBound R W K n).ncard = k
    induction k using Nat.strong_induction_on generalizing R with
    | ind k hk =>
      rcases (aboveBound R W K n).eq_empty_or_nonempty with h|⟨x,hx⟩
      · exact ih (c.lower h)
      have hp : c.curve.1.chart.dimension x = 1+1 :=
        c.curve.1.chart.dimension_iff.mpr (c.surface _ hx.1)
      have hl := c.decrease hx hp
      rw [he] at hl
      obtain ⟨T,π,Z,m,a,hz⟩ := hk _ hl (c.transform hx hp) rfl
      exact ⟨T,π ≫ blowdown c.curve.1 hp,Z,1+m,
        .next c.curve hp (c.on_curve hx) (c.nonlinear hx) a,hz⟩

/-- Only points of the hypersurface inside the given compact set need
to have ambient dimension two. Other components cause no constraint. -/
theorem linearize (hw : Hypersurface R W) (hk : IsCompact K)
    (hd : ∀ z ∈ K ∩ W, ModeledAt R z 2) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (Z : Set T.space) (m : ℕ), CurveSequence W π Z m ∧
      Steps π W m ∧ Over π W ∧ Hypersurface T Z ∧
      ∀ z ∈ π.val.base ⁻¹' K, LinearAt T Z z := by
  obtain ⟨_,c⟩ := uniform_curve hw (hk.inter_right (analytic_closed hw.2.1)) hd
  obtain ⟨T,π,Z,m,a,hz⟩ := c.sequence
  have hs := a.steps subset_rfl
  have hn := (nonzero_of_invertible (invertible_hypersurface hw)).dense
    hw.1 (finite_vanishing (example_2_31_i hw.1) hw.2.1)
  rw [support_vanishing hw.2.1] at hn
  refine ⟨T,π,Z,m,a,hs,hs.over hw.2.1 hn,a.source,?_⟩
  intro z he
  by_cases h : z ∈ Z
  · exact hz z ⟨he,a.subset h⟩
  exact LinearAt.off a.source.2.1 h

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
