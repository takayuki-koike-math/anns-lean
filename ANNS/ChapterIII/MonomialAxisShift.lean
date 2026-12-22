module

public import ANNS.ChapterIII.CenterIdealResult
public import ANNS.ChapterIII.MonomialPairSchedule

/-! # ANNS III.2.71–72. Affine reindexing of coordinates on arbitrary model domains -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1680000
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

def shift (e : Fin n ≃ Fin m) (v : H m) (z : H n) : H m :=
  fun i => z (e.symm i) + v i

def unshift (e : Fin n ≃ Fin m) (v : H m) (z : H m) : H n :=
  fun i => z (e i) - v (e i)

variable (e : Fin n ≃ Fin m) (v : H m)

theorem shift_continuous : Continuous (shift e v) :=
  continuous_pi fun _ => (continuous_apply _).add continuous_const

theorem unshift_continuous : Continuous (unshift e v) :=
  continuous_pi fun _ => (continuous_apply _).sub continuous_const

theorem shift_unshift (z : H m) : shift e v (unshift e v z) = z := by
  funext i
  simp [shift,unshift]

theorem unshift_shift (z : H n) : unshift e v (shift e v z) = z := by
  funext i
  simp [shift,unshift]

variable (h : ∀ z : Δ, shift e v z.val ∈ Ω)

def chartMap : model Δ ⟶ model Ω :=
  toModel (domain Δ).modeled
    (fun i => Coordinates.axis Δ (e.symm i) + (model Δ).scalar (v i)) (fun z => by
      have he : tuple (R := model Δ)
          (fun i => Coordinates.axis Δ (e.symm i) + (model Δ).scalar (v i)) z =
          shift e v (show Δ from z).val := by
        funext i
        rw [tuple,map_add,map_add]
        exact congrArg₂ (· + ·) (coord_value z _) (scalar_value (model Δ) z (v i))
      rw [he]
      exact h z)

theorem chartMap_pull (i : Fin m) : pull (chartMap e v h) (coord Ω i) =
    Coordinates.axis Δ (e.symm i) + (model Δ).scalar (v i) := toModel_pull _ _ _ _

theorem chartMap_base (z : Δ) :
    (show Ω from (chartMap e v h).val.base z).val = shift e v z.val := by
  funext i
  rw [base_coord,chartMap_pull,map_add,map_add]
  exact congrArg₂ (· + ·) (coord_value z _) (scalar_value (model Δ) z (v i))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
