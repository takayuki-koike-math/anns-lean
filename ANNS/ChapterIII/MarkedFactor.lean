module

public import ANNS.ChapterIII.MarkedDivision

/-! # ANNS III.2.71–72. Removing a specified power of an invertible ideal and transporting the result -/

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

def remove (I J : DefiningIdeal R) (n : ℕ) : DefiningIdeal R :=
  conditions (fun x => divide (I.atPoint x) (J.atPoint x ^ n))

def Divisible (I J : DefiningIdeal R) (n : ℕ) : Prop :=
  ∀ x, I.atPoint x ≤ J.atPoint x ^ n

def Factors (I J : DefiningIdeal R) (n : ℕ) (F : DefiningIdeal R) : Prop :=
  ∀ x, I.atPoint x = J.atPoint x ^ n * F.atPoint x

theorem Factors.divisible (e : Factors I J n F) : Divisible I J n :=
  fun x => (e x).le.trans Ideal.mul_le_left

theorem Factors.pull (e : Factors I J n F) (π : T ⟶ R) :
    Factors (extendIdeal π I) (extendIdeal π J) n (extendIdeal π F) := by
  intro y
  rw [extended_stalk,extended_stalk,extended_stalk,e,Ideal.map_mul,Ideal.map_pow]

theorem Factors.unique (e : Factors I J n F) (b : Modules.Invertible J.asModule) :
    remove I J n = F :=
  ((line_iff.mpr b).pow n).unique (P := I.atPoint) e

theorem Divisible.pull (e : Divisible I J n) (π : T ⟶ R) :
    Divisible (extendIdeal π I) (extendIdeal π J) n := by
  intro y
  rw [extended_stalk,extended_stalk,← Ideal.map_pow]
  exact Ideal.map_mono (e _)

variable (a : LocallyFinitelyGenerated I.asModule) (b : Modules.Invertible J.asModule)

include a b

theorem Divisible.local_quotient (h : Divisible I J n) :
    Local (R := R) (fun x => divide (I.atPoint x) (J.atPoint x ^ n)) :=
  (local_iff.mpr a).quotient ((line_iff.mpr b).pow n) h

theorem Divisible.finite (h : Divisible I J n) :
    LocallyFinitelyGenerated (remove I J n).asModule := (h.local_quotient a b).finite

theorem Divisible.stalk (h : Divisible I J n) (x : R.space) :
    (remove I J n).atPoint x = divide (I.atPoint x) (J.atPoint x ^ n) :=
  (h.local_quotient a b).stalk x

theorem Divisible.factors (h : Divisible I J n) : Factors I J n (remove I J n) := by
  intro x
  obtain ⟨s,_,e⟩ := ((line_iff.mpr b).pow n).generator x
  rw [h.stalk a b]
  exact (divide_exact e (h x)).symm

theorem Divisible.existsUnique (h : Divisible I J n) :
    ∃! F, Factors I J n F :=
  ⟨_,h.factors a b,fun _ e => (e.unique b).symm⟩

theorem Divisible.remove_pull (h : Divisible I J n) (π : T ⟶ R)
    (k : Modules.Invertible (extendIdeal π J).asModule) :
    extendIdeal π (remove I J n) = remove (extendIdeal π I) (extendIdeal π J) n :=
  (((h.factors a b).pull π).unique k).symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
