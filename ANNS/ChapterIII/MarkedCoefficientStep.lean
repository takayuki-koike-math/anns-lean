module

public import ANNS.ChapterIII.MarkedCoefficientTransform

/-! # ANNS III.2.71–72. Simultaneous transforms after one further permissible blowup -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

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
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)

namespace CoefficientTransform
variable (c : CoefficientTransform A n M C)
include c

theorem trace :
    locus (C.pull M.ideal.inclusionMap).ideal (factorial (n+1)) =
      M.ideal.inclusionMap.val.base ⁻¹' locus A.ideal (n+1) := by
  obtain ⟨L,g,P,H,i,k,r,w,p,f,v⟩ := c
  exact p.coefficient_on g w.toSimpleEquation f v

theorem image :
    M.ideal.inclusionMap.val.base '' locus (C.pull M.ideal.inclusionMap).ideal
      (factorial (n+1)) = locus A.ideal (n+1) := by
  obtain ⟨L,g,P,H,i,k,r,w,p,f,v⟩ := c
  exact Route.Follow.coefficient_image w p f v

theorem centre {W : Set M.ideal.object.space} (hw : Smooth M.ideal.object W) :
    AlongCenter (C.pull M.ideal.inclusionMap).ideal W (factorial (n+1)) ↔
      AlongCenter A.ideal (M.ideal.inclusionMap.val.base '' W) (n+1) := by
  obtain ⟨L,g,P,H,i,k,r,w,p,f,v⟩ := c
  exact Route.Follow.coefficient_centres w p f v hw

theorem along_contact (a : AlongCenter A.ideal Z (n+1)) : AlongCenter M.ideal Z 1 :=
  c.contact.along (Nat.add_comm n 1 ▸ a)

theorem along_coefficient (z : Smooth R Z) (a : AlongCenter A.ideal Z (n+1)) :
    AlongCenter C.ideal Z (factorial (n+1)) :=
  (Equivalent.centres c.equivalent c.manifold z).mp a

theorem up (b : Stage π Z) (a : AlongCenter A.ideal Z (n+1)) :
    CoefficientTransform (A.up b a) n (M.up b (c.along_contact a))
      (C.up b (c.along_coefficient b.smooth a)) :=
  c.tail (Route.blow_follow b _) (Route.blow_follow b _) (Route.blow_follow b _)

theorem dense : Dense M.ideal.supportᶜ :=
  c.equation.order.dense c.manifold M.finite

end CoefficientTransform

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
