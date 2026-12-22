module

public import ANNS.ChapterIII.MarkedContactPatch

/-! # ANNS III.2.71–72. Independent derivative equations pass to powers in the coefficient ideal -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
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
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

theorem FiniteIdeal.last_power (g : IsComplexManifold R) (e : M ≤ A.derived g n) :
    M ^ factorial (n+1) ≤ A.coefficient g n := by
  induction n generalizing A with
  | zero =>
    rw [FiniteIdeal.derived_zero] at e
    simpa [FiniteIdeal.coefficient] using e
  | succ n ih =>
    rw [Nat.add_comm n 1,FiniteIdeal.derived_add] at e
    rw [FiniteIdeal.coefficient,FiniteIdeal.mix,factorial_succ (n+1),
      Nat.mul_comm,pow_mul]
    exact le_sup_of_le_right (FiniteIdeal.pow_le (ih e) _)

def ContactCondition (g : IsComplexManifold R) (A : FiniteIdeal R) (n : ℕ)
    (M : FiniteIdeal R) : Prop :=
  M ≤ A.derived g n ∨ M ^ (n+1) ≤ A

theorem ContactCondition.contact (e : ContactCondition g A n M) (a : SimpleEquation M) :
    Contact g A n M :=
  e.elim (fun h => ⟨a,h⟩) (a.contact_of_power g)

theorem ContactCondition.trace (e : ContactCondition g A n M) (π : T ⟶ R) :
    (M.pull π) ^ factorial (n+1) ≤ (A.coefficient g n).pull π := by
  rw [← FiniteIdeal.pull_pow]
  exact FiniteIdeal.pull_le π
    (e.elim (FiniteIdeal.last_power g) (FiniteIdeal.coefficient_contains g))

theorem Contact.maximal_succ (e : Contact g A n M) :
    MaximalOrder A.ideal (n+1) := by
  rw [Nat.add_comm]
  exact e.maximal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
