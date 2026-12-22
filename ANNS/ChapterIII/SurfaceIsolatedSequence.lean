module

public import ANNS.ChapterIII.SurfaceIsolatedDecrease

/-! # ANNS III.2.71–72. A finite sequence of point blowups on successive strict transforms -/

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
open Dimension Reduction
open ANNS.ChapterIII.RegularIntegration
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension
variable {K : Set R.space}

/-- Each centre belongs to the singular locus of the current curve.
The output curve is the iterated strict transform. -/
inductive CurveSequence : {R T : LocRingSpC} →
    Set R.space → (T ⟶ R) → Set T.space → ℕ → Prop
  | stop {R : LocRingSpC} {W : Set R.space} (hw : Hypersurface R W) :
      CurveSequence W (𝟙 R) W 0
  | next {R T : LocRingSpC} {W : Set R.space} {Z : Set T.space}
      {x : R.space} {n : ℕ} (hw : Hypersurface R W)
      (hp : hw.1.chart.dimension x = 1+1) (hx : x ∈ W) (hs : ¬ LinearAt R W x)
      {π : T ⟶ blowup hw.1 hp}
      (tail : CurveSequence (strict (blowdown hw.1 hp) {x} W) π Z n) :
      CurveSequence W (π ≫ blowdown hw.1 hp) Z (1+n)

namespace CurveSequence

theorem source (a : CurveSequence W π A n) : Hypersurface T A := by
  induction a with
  | stop h => exact h
  | next _ _ _ _ _ ih => exact ih

theorem target (a : CurveSequence W π A n) : Hypersurface R W := by
  cases a with
  | stop h => exact h
  | next h _ _ _ _ => exact h

theorem steps (a : CurveSequence W π A n) (he : W ⊆ E) : Steps π E n := by
  induction a with
  | stop h => exact Steps.identity (example_2_31_i h.1) (Components.manifold_reduced h.1) _
  | next h hp hx _ _ ih =>
    exact (Steps.point h.1 hp (he hx)).comp
      (ih ((strict_subset _ _ (analytic_closed h.2.1)).trans (preimage_mono he)))

theorem subset (a : CurveSequence W π A n) : A ⊆ π.val.base ⁻¹' W := by
  induction a with
  | stop _ => exact subset_rfl
  | next h _ _ _ _ ih =>
    exact ih.trans (preimage_mono (strict_subset _ _ (analytic_closed h.2.1)))

end CurveSequence

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
