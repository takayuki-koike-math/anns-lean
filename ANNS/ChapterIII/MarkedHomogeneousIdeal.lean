module

public import ANNS.ChapterIII.MarkedContactSurfaceStratum

/-! # ANNS III.2.71–72. Homogenization with the last derivative ideal, for a positive mark. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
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

variable {t : Route q k} {H : FiniteIdeal L}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}

namespace FiniteIdeal

/-- Włodarczyk's homogenization with mark n+1. The last derivative
T remains the same as we pass to the first derivative and reduce the mark. -/
def homogenize (A : FiniteIdeal R) (g : IsComplexManifold R) : ℕ → FiniteIdeal R
  | 0 => A
  | n+1 => A ⊔ (A.derived g 1).homogenize g n * A.derived g (n+1)

theorem homogenize_open (A : FiniteIdeal R) (g : IsComplexManifold R)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] (n : ℕ) :
    (A.homogenize g n).pull i =
      (A.pull i).homogenize (OpenRestriction.manifold i g) n := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => rw [homogenize,pull_sup,pull_mul,ih,derived_open,derived_open,homogenize]

theorem le_homogenize (A : FiniteIdeal R) (g : IsComplexManifold R) (n : ℕ) :
    A ≤ A.homogenize g n := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [homogenize]; exact le_sup_left

theorem last_derivative (A : FiniteIdeal R) (g : IsComplexManifold R) (n : ℕ) :
    (A.derived g 1).derived g n = A.derived g (n+1) := by
  rw [← derived_add,Nat.add_comm]

theorem last_power_le_homogenize (A : FiniteIdeal R) (g : IsComplexManifold R) (n : ℕ) :
    A.derived g n ^ (n+1) ≤ A.homogenize g n := by
  induction n generalizing A with
  | zero => rw [derived_zero,homogenize,pow_one]
  | succ n ih =>
    rw [pow_succ,homogenize]
    have e := ih (A.derived g 1)
    rw [last_derivative] at e
    exact le_sup_of_le_right (FiniteIdeal.mul_le e le_rfl)

end FiniteIdeal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
