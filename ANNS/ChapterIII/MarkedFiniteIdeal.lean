module

public import ANNS.ChapterIII.MarkedRestriction

/-! # ANNS III.2.71–72. Locally finitely generated analytic ideals and their stalk arithmetic -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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

structure FiniteIdeal (R : LocRingSpC) where
  ideal : DefiningIdeal R
  finite : LocallyFinitelyGenerated ideal.asModule

namespace FiniteIdeal

variable (A B : FiniteIdeal R)

abbrev atPoint (x : R.space) := A.ideal.atPoint x

theorem locality : Local A.atPoint := local_iff.mpr A.finite

theorem coherent (h : IsComplexSpace R) : A.ideal.IsCoherent :=
  h.coherent.sub A.ideal.sub.ι A.finite

theorem ext {A B : FiniteIdeal R} (e : ∀ x, A.atPoint x = B.atPoint x) : A = B := by
  have h : A.ideal = B.ideal := DefiningIdeal.ext_stalk _ e
  cases A
  cases B
  cases h
  rfl

def realize {P : System R} (p : Local P) : FiniteIdeal R := ⟨conditions P,p.finite⟩

theorem realize_at {P : System R} (p : Local P) (x : R.space) :
    (realize p).atPoint x = P x := p.stalk x

instance : Mul (FiniteIdeal R) := ⟨fun A B => realize (A.locality.mul B.locality)⟩
instance : Max (FiniteIdeal R) := ⟨fun A B => realize (A.locality.sum B.locality)⟩
instance : Pow (FiniteIdeal R) ℕ := ⟨fun A n => realize (A.locality.pow n)⟩

@[simp] theorem mul_at (x : R.space) :
    (A * B).atPoint x = A.atPoint x * B.atPoint x :=
  (A.locality.mul B.locality).stalk x

@[simp] theorem sup_at (x : R.space) :
    (A ⊔ B).atPoint x = A.atPoint x ⊔ B.atPoint x :=
  (A.locality.sum B.locality).stalk x

@[simp] theorem pow_at (n : ℕ) (x : R.space) :
    (A ^ n).atPoint x = A.atPoint x ^ n :=
  (A.locality.pow n).stalk x

def pull (π : T ⟶ R) : FiniteIdeal T := ⟨extendIdeal π A.ideal,extend_finite π A.finite⟩

theorem pull_at (π : T ⟶ R) (y : T.space) :
    (A.pull π).atPoint y = Ideal.map (Pullback.sharp π y) (A.atPoint (π.val.base y)) :=
  extended_stalk _ _ _

theorem pull_mul (π : T ⟶ R) : (A * B).pull π = A.pull π * B.pull π := by
  apply ext
  intro y
  simp only [pull_at,mul_at,Ideal.map_mul]

theorem pull_sup (π : T ⟶ R) : (A ⊔ B).pull π = A.pull π ⊔ B.pull π := by
  apply ext
  intro y
  simp only [pull_at,sup_at,Ideal.map_sup]

theorem pull_pow (π : T ⟶ R) (n : ℕ) : (A ^ n).pull π = A.pull π ^ n := by
  apply ext
  intro y
  simp only [pull_at,pow_at,Ideal.map_pow]

end FiniteIdeal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
