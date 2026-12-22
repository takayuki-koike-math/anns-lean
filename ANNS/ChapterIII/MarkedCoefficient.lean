module

public import ANNS.ChapterIII.MarkedDominance

/-! # ANNS III.2.71–72. The factorial-weight coefficient ideal on the ambient manifold -/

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

variable {A B C H₁ : FiniteIdeal R} {D E F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)

namespace FiniteIdeal

/-- Parameter n represents the mark n+1. The coefficient ideal has
mark (n+1)! and contains all derivatives up to order n with their
respective weights. No choice of a hypersurface occurs here. -/
def coefficient (A : FiniteIdeal R) (h : IsComplexManifold R) : ℕ → FiniteIdeal R
  | 0 => A
  | n+1 => A.mix (n+2) ((A.derived h 1).coefficient h n) (factorial (n+1))

theorem coefficient_open (A : FiniteIdeal R) (h : IsComplexManifold R)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] (n : ℕ) :
    (A.coefficient h n).pull i =
      (A.pull i).coefficient (OpenRestriction.manifold i h) n := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => rw [coefficient,pull_mix,ih,derived_open,coefficient]

theorem coefficient_equiv (A : FiniteIdeal R) (h : IsComplexManifold R) (n : ℕ) :
    Equivalent (A.coefficient h n) (factorial (n+1)) A (n+1) := by
  induction n generalizing A with
  | zero => exact Equivalent.refl A 1
  | succ n ih =>
    rw [coefficient,factorial_succ (n+1)]
    have e : Dominates A (n+2) (A.derived h 1) (n+1) :=
      Dominates.derivative (d := 1) h (Nat.succ_pos _) le_rfl
    have t : Dominates (A.derived h 1) (n+1) ((A.derived h 1).coefficient h n)
        (factorial (n+1)) :=
      Equivalent.dominates (Equivalent.symm (ih (A.derived h 1)))
    intro T π k r Y
    exact Dominates.mix h (Nat.succ_pos _) (factorial_pos _) (Dominates.trans e t) r Y

theorem coefficient_locus (A : FiniteIdeal R) (h : IsComplexManifold R) (n : ℕ) :
    locus (A.coefficient h n).ideal (factorial (n+1)) = locus A.ideal (n+1) :=
  Equivalent.loci (A.coefficient_equiv h n)

theorem coefficient_follow (h : IsComplexManifold R) (f : r.Follow A (n+1) D) :
    ∃ E, r.Follow (A.coefficient h n) (factorial (n+1)) E ∧
      locus E.ideal (factorial (n+1)) = locus D.ideal (n+1) ∧
      Equivalent D (n+1) E (factorial (n+1)) :=
  Equivalent.compare (Equivalent.symm (A.coefficient_equiv h n)) f

end FiniteIdeal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
