module

public import ANNS.ChapterIII.MarkedFiniteIdeal

/-! # ANNS III.2.71–72. Controlled transforms of marked products, common-weight sums and powers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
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

variable {A B C : FiniteIdeal R}

namespace AlongCenter

theorem mul (a : AlongCenter A.ideal Z n) (b : AlongCenter B.ideal Z m) :
    AlongCenter (A * B).ideal Z (n + m) := by
  intro x
  change (A * B).atPoint x ≤ _
  rw [FiniteIdeal.mul_at,pow_add]
  exact mul_le_mul' (a x) (b x)

theorem sup (a : AlongCenter A.ideal Z n) (b : AlongCenter B.ideal Z n) :
    AlongCenter (A ⊔ B).ideal Z n := by
  intro x
  change (A ⊔ B).atPoint x ≤ _
  rw [FiniteIdeal.sup_at]
  exact sup_le (a x) (b x)

theorem pow (a : AlongCenter A.ideal Z n) (d : ℕ) :
    AlongCenter (A ^ d).ideal Z (n * d) := by
  intro x
  change (A ^ d).atPoint x ≤ _
  rw [FiniteIdeal.pow_at,pow_mul]
  exact Ideal.pow_right_mono (a x) _

end AlongCenter

namespace FiniteIdeal

def up (A : FiniteIdeal R) (g : Stage π Z) (a : AlongCenter A.ideal Z n) : FiniteIdeal T :=
  ⟨control π Z A.ideal n,a.finite A.finite g⟩

variable (g : Stage π Z)

theorem total (a : AlongCenter A.ideal Z n) (y : T.space) :
    (A.pull π).atPoint y = (exceptional π Z).atPoint y ^ n * (A.up g a).atPoint y :=
  a.factors A.finite g y

theorem up_eq (a : AlongCenter A.ideal Z n) {D : FiniteIdeal T}
    (e : ∀ y, (A.pull π).atPoint y = (exceptional π Z).atPoint y ^ n * D.atPoint y) :
    A.up g a = D := by
  have h : Factors (extendIdeal π A.ideal) (exceptional π Z) n D.ideal := e
  have r : (A.up g a).ideal = D.ideal := h.unique (exceptional_invertible g)
  exact ext fun y => congrArg (fun J : DefiningIdeal T => J.atPoint y) r

theorem up_mul (a : AlongCenter A.ideal Z n) (b : AlongCenter B.ideal Z m) :
    (A * B).up g (a.mul b) = A.up g a * B.up g b := by
  apply up_eq
  intro y
  rw [pull_mul,mul_at,mul_at,total g a,total g b,pow_add]
  ac_rfl

theorem up_sup (a : AlongCenter A.ideal Z n) (b : AlongCenter B.ideal Z n) :
    (A ⊔ B).up g (a.sup b) = A.up g a ⊔ B.up g b := by
  apply up_eq
  intro y
  rw [pull_sup,sup_at,sup_at,total g a,total g b,Ideal.mul_sup]

theorem up_pow (a : AlongCenter A.ideal Z n) (d : ℕ) :
    (A ^ d).up g (a.pow d) = A.up g a ^ d := by
  apply up_eq
  intro y
  rw [pull_pow,pow_at,pow_at,total g a,pow_mul,mul_pow]

end FiniteIdeal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
