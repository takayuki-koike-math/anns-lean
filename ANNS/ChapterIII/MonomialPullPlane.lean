module

public import ANNS.ChapterIII.MonomialPanelTotal

/-! # ANNS III.2.71–72. The vanishing ideal of a coordinate hyperplane at every stalk -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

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
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

variable {R' : LocRingSpC} {p : Ω} {a : Form R Z x m (n+1)}

attribute [local instance] Panel.immersion
variable {W : Set R.space} (c : Panel π y a)

open Along
variable {i j : Fin m} {A B : Set R.space}

abbrev variableGerm (p : Ω) (j : Fin m) : LocalRing (model Ω) p :=
  globalGerm (model Ω) p (coord Ω j)

theorem radical_axis (p : Ω) (j : Fin m) :
    (Ideal.span {variableGerm p j}).radical = Ideal.span {variableGerm p j} := by
  by_cases hp : p.val j = 0
  · have he : variableGerm p j = LocalCoordinates.parameter p j := by
      rw [← coord_germ,coordSection,hp,map_zero,sub_zero]
    rw [he]
    have h := Crossings.prime p j
    exact ((Ideal.span_singleton_prime h.ne_zero).mpr h).isRadical.radical
  have hu : IsUnit (variableGerm p j) := by
    by_contra hn
    exact hp ((coord_value (Ω := Ω) p j).symm.trans
      (((model Ω).germValue_eq_zero p _).mpr hn))
  rw [Ideal.span_singleton_eq_top.mpr hu,Ideal.radical_top]

theorem plane_ideal (p : Ω) (j : Fin m) :
    (vanishing (model Ω) (plane Ω j)).atPoint p = Ideal.span {variableGerm p j} := by
  let F := Along.Family.ofSection (model Ω) (coord Ω j)
  have hz : plane Ω j = zeros F := by
    ext z
    change (show Ω from z).val j = 0 ↔ ¬IsUnit (variableGerm (Ω := Ω) z j)
    rw [← coord_value]
    exact (model Ω).germValue_eq_zero z _
  rw [hz,AnalyticGeometry.Principal.zeros_ideal (example_2_31_i (example_2_3_domain Ω))]
  exact radical_axis p j

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
