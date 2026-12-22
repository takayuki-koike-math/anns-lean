module

public import ANNS.ChapterIII.MarkedLineTransform

/-! # ANNS III.2.71–72. Contact by a first-order equation and its persistence -/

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
variable {h : IsComplexManifold R} (b : Stage π Z)

/-- A locally principal equation with no zero of order greater than one. -/
structure SimpleEquation (B : FiniteIdeal R) : Prop where
  invertible : Modules.Invertible B.ideal.asModule
  order : MaximalOrder B.ideal 1

/-- The mark is 1+n. An equation in the last proper derivative ideal
continues to contain the order locus after every admissible transform. -/
structure Contact (h : IsComplexManifold R) (A : FiniteIdeal R) (n : ℕ)
    (B : FiniteIdeal R) : Prop extends SimpleEquation B where
  inside : B ≤ A.derived h n

theorem SimpleEquation.pull (e : SimpleEquation B) (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] : SimpleEquation (B.pull i) :=
  ⟨invertible_pull i e.invertible,e.order.pull i⟩

theorem SimpleEquation.up (e : SimpleEquation B) (h : IsComplexManifold R)
    (a : AlongCenter B.ideal Z 1) : SimpleEquation (B.up b a) :=
  ⟨a.invertible h b e.invertible,e.order.transform h B.finite b a⟩

namespace Contact

variable (e : Contact h A n B)
include e

theorem restrict (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    Contact (OpenRestriction.manifold i h) (A.pull i) n (B.pull i) := by
  refine ⟨e.toSimpleEquation.pull i,?_⟩
  rw [← FiniteIdeal.derived_open h]
  exact FiniteIdeal.pull_le i e.inside

theorem subset : locus A.ideal (1+n) ⊆ B.ideal.support := by
  rw [← locus_one,← A.derived_locus h (by decide : 0 < 1) n]
  exact FiniteIdeal.loci e.inside _

theorem maximal : MaximalOrder A.ideal (1+n) := by
  intro x hx
  apply e.order x
  apply FiniteIdeal.loci e.inside
  rw [A.derived_locus h (by decide : 0 < 1+1) n,show 1+1+n = 1+n+1 by omega]
  exact hx

theorem along (a : AlongCenter A.ideal Z (1+n)) : AlongCenter B.ideal Z 1 :=
  FiniteIdeal.along e.inside (FiniteIdeal.derived_along h a)

theorem up (a : AlongCenter A.ideal Z (1+n)) :
    Contact (RegularCenter.manifold h b) (A.up b a) n (B.up b (e.along a)) :=
  ⟨e.toSimpleEquation.up b h _,FiniteIdeal.inherited h b a e.inside⟩

theorem persists (a : AlongCenter A.ideal Z (1+n)) :
    locus (A.up b a).ideal (1+n) ⊆ (B.up b (e.along a)).ideal.support :=
  (e.up b a).subset

end Contact

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
