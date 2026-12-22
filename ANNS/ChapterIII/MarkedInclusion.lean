module

public import ANNS.ChapterIII.MarkedExceptionalOrder

/-! # ANNS III.2.71–72. Stalkwise inclusion of finite ideals and monotonicity of transforms -/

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

open SurfaceDescent.Curve
open scoped ENat
variable {p : Ω}

variable {A B C H₁ : FiniteIdeal R} {F₁ : FiniteIdeal T}
variable (h : IsComplexManifold R) (b : Stage π Z)

namespace FiniteIdeal

instance : PartialOrder (FiniteIdeal R) where
  le A B := ∀ x, A.atPoint x ≤ B.atPoint x
  le_refl _ _ := le_rfl
  le_trans _ _ _ e f x := (e x).trans (f x)
  le_antisymm _ _ e f := ext fun x => le_antisymm (e x) (f x)

instance : SemilatticeSup (FiniteIdeal R) where
  sup := (· ⊔ ·)
  le_sup_left := by
    intro A B x
    rw [sup_at]
    exact le_sup_left
  le_sup_right := by
    intro A B x
    rw [sup_at]
    exact le_sup_right
  sup_le := by
    intro A B C e f x
    rw [sup_at]
    exact sup_le (e x) (f x)

theorem le_iff : A ≤ B ↔ ∀ x, A.atPoint x ≤ B.atPoint x := Iff.rfl

theorem loci (e : A ≤ B) (n : ℕ) : locus B.ideal n ⊆ locus A.ideal n :=
  fun x hx => (e x).trans hx

theorem along (e : A ≤ B) (a : AlongCenter B.ideal Z n) : AlongCenter A.ideal Z n :=
  fun x => (e x).trans (a x)

theorem pull_le (π : T ⟶ R) (e : A ≤ B) : A.pull π ≤ B.pull π := by
  intro y
  rw [pull_at,pull_at]
  exact Ideal.map_mono (e _)

theorem up_le (e : A ≤ B) (a : AlongCenter A.ideal Z n) (v : AlongCenter B.ideal Z n) :
    A.up b a ≤ B.up b v := by
  intro y
  apply cancel_line (k := n) (exceptional_invertible b)
  rw [← total b a,← total b v]
  exact pull_le π e y

theorem pow_le (e : A ≤ B) (n : ℕ) : A ^ n ≤ B ^ n := by
  intro x
  rw [pow_at,pow_at]
  exact Ideal.pow_right_mono (e x) _

theorem mul_le {D : FiniteIdeal R} (e : A ≤ B) (f : C ≤ D) : A * C ≤ B * D := by
  intro x
  rw [mul_at,mul_at]
  exact mul_le_mul' (e x) (f x)

end FiniteIdeal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
