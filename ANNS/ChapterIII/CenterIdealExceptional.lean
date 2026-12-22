module

public import ANNS.ChapterIII.CenterIdealDescent

/-! # ANNS III.2.71–72. Multiplicity one for the inverse image of any smooth center -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000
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


open PointPrincipal

theorem total_ideal (h : IsComplexManifold R) (a : Stage π Z) :
    extendIdeal π (vanishing R Z) = vanishing T (π.val.base ⁻¹' Z) := by
  apply DefiningIdeal.ext_stalk
  intro y
  by_cases hy : π.val.base y ∈ Z
  · obtain ⟨m,n,⟨b⟩⟩ := Adapted.form h a.smooth a.over.downstairs hy
    obtain ⟨⟨P⟩,⟨Q⟩⟩ := factors m n
    obtain ⟨C,u,⟨A⟩,⟨B⟩⟩ := model_squares P Q b (universal a)
    let _ := coordinates_open P b
    exact descend A.lift (pull_across A B (coordinates_set P b) (model_total P Q))
      (A.above ⟨b.center,b.here⟩)
  have t := analytic_preimage a.smooth.1 π
  rw [DefiningIdeal.off_support _ (by rw [extend_support,support_vanishing a.smooth.1]; exact hy),
    DefiningIdeal.off_support _ (by rw [support_vanishing t]; exact hy)]

theorem total_stalk_eq (h : IsComplexManifold R) (a : Stage π Z) (y : T.space) :
    Ideal.map (Pullback.sharp π y) ((vanishing R Z).atPoint (π.val.base y)) =
      (vanishing T (π.val.base ⁻¹' Z)).atPoint y := by
  rw [← extended_stalk,total_ideal h a]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter
