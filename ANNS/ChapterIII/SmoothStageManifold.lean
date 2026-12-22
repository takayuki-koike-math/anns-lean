module

public import ANNS.ChapterIII.SmoothStageDimension

/-! # ANNS III.2.71–72. Preservation of smoothness and the reduced exceptional divisor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1930000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {D : Opens (H (n+1))} {p : D}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}

theorem manifold (h : IsComplexManifold R) (a : Stage π Z) : IsComplexManifold T := by
  refine ⟨a.over.source.hausdorff,a.over.source.countable,fun y => ?_⟩
  exact ⟨_,(dimension h a y).mpr (h.chart.at_dimension _)⟩

theorem smooth (h : IsComplexManifold R) (a : Stage π Z) :
    Smooth T (π.val.base ⁻¹' Z) := by
  refine ⟨analytic_preimage a.smooth.1 π,fun y hy => ?_⟩
  obtain ⟨r,_,hr⟩ := above h a (y := y) hy
  exact ⟨_,hr.2⟩

theorem codim (h : IsComplexManifold R) (a : Stage π Z) :
    PureCodim T (π.val.base ⁻¹' Z) 1 := by
  intro y hy
  obtain ⟨r,_,hr⟩ := above h a (y := y) hy
  exact hr.codim

theorem simple (h : IsComplexManifold R) (a : Stage π Z) :
    Simple T (π.val.base ⁻¹' Z) :=
  Adapted.smooth_simple (manifold h a) (smooth h a) (codim h a)

theorem step (h : IsComplexManifold R) (hz : Smooth R Z) (hd : Dense Zᶜ) :
    ∃ (T : LocRingSpC) (π : T ⟶ R),
      Stage π Z ∧ BlowsUp (vanishing R Z) π ∧ IsComplexManifold T ∧
      Smooth T (π.val.base ⁻¹' Z) ∧ Simple T (π.val.base ⁻¹' Z) := by
  obtain ⟨T,π,a,_,d⟩ := Gluing.stage (example_2_31_i h) (Components.manifold_reduced h) hz hd
  exact ⟨_,π,a,d,manifold h a,smooth h a,simple h a⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter
