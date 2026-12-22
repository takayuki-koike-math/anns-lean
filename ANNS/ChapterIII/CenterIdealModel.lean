module

public import ANNS.ChapterIII.SmoothStageTower

/-! # ANNS III.2.71–72. The extended center ideal is reduced on the product model -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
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


variable (P : Data (affine m) (affine (n+1)))
variable (Q : Data (affine m) (totalModel n))

open PointPrincipal

theorem point_ideal {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {M : Atlas X} {p : X} (c : Center M p n) :
    extendIdeal c.morphism (vanishing M.object {p}) = vanishing c.atlas.object c.divisor := by
  have a : FullInitial c (vanishing M.object {p}) 1 := full_maximal c (by rw [point_stalk,pow_one])
  apply DefiningIdeal.ext_stalk
  intro z
  rw [total_stalk c a (support_vanishing (point_over c).analytic),pow_one]

theorem model_total : extendIdeal (project P Q) (vanishing P.obj (axis P)) =
    vanishing Q.obj ((project P Q).val.base ⁻¹' axis P) := by
  have a := point_over (standard n)
  have h := example_2_31_i (affine_manifold m)
  have hr := Components.manifold_reduced (affine_manifold m)
  rw [inverse_axis,axis,← P.fiber_ideal h hr a.target a.analytic,← extend_comp]
  change extendIdeal (P.change Q (standard n).morphism ≫ P.right) _ = _
  rw [P.change_right,extend_comp,point_ideal]
  exact Q.fiber_ideal h hr a.source (analytic_preimage a.analytic (standard n).morphism)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter
