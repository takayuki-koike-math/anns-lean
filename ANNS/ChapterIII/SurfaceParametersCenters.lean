module

public import ANNS.ChapterIII.SurfaceParametersTransverse

/-! # ANNS III.2.71–72. All blowup centres lie over the original singular locus -/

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
open Branches ANNS.ChapterIII.Biholomorphic
open QuotientCoherence (germAt)
variable {a b : LocalRing M.object p}

theorem CurveSequence.supported (a : CurveSequence W π A n)
    (he : ∀ z, ¬ LinearAt R W z → z ∈ E) : Steps π E n := by
  induction a with
  | stop h => exact Steps.identity (example_2_31_i h.1) (Components.manifold_reduced h.1) _
  | @next R T W Z x n h hp hx hs π _ ih =>
    apply (Steps.point h.1 hp (he x hs)).comp
    apply ih
    intro z hz
    by_cases h' : (blowdown h.1 hp).val.base z = x
    · exact (show (blowdown h.1 hp).val.base z ∈ E by rw [h']; exact he _ hs)
    apply he
    exact fun he' => hz (LinearAt.away (y := z) (blowdown_over h.1 hp) h.2.1 h' he')

theorem CurveSequence.singular_steps (a : CurveSequence W π A n) :
    Steps π (Reduction.singularPart R W) n :=
  a.supported fun _ h => nonlinear_singular a.target h

theorem CurveSequence.over_singular (a : CurveSequence W π A n) :
    Over π (Reduction.singularPart R W) := by
  have hw := a.target
  have h := example_2_31_i hw.1
  have hf := finite_vanishing h hw.2.1
  apply a.singular_steps.over
  · exact IdealComparison.image_analytic (vanishing R W) _ hf
      (SingularLocus.analytic (Reduction.canonical h hw.2.1).2.1)
  have hd := (nonzero_of_invertible (invertible_hypersurface hw)).dense hw.1 hf
  rw [support_vanishing hw.2.1] at hd
  rw [Reduction.parts hw.2.1]
  exact hd.mono (compl_subset_compl.mpr sdiff_subset)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
