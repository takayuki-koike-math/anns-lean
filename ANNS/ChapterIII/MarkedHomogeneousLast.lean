module

public import ANNS.ChapterIII.MarkedHomogeneousStable

/-! # ANNS III.2.71–72. The tangent ideal is unchanged and the operation is idempotent. -/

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

theorem homogenize_mono (g : IsComplexManifold R)
    (v : A ≤ B) (n : ℕ) : A.homogenize g n ≤ B.homogenize g n := by
  induction n generalizing A B with
  | zero => exact v
  | succ n ih =>
    rw [homogenize,homogenize]
    exact sup_le_sup v (mul_le (ih (derived_le g v 1)) (derived_le g v _))

theorem homogenize_last (A : FiniteIdeal R) (g : IsComplexManifold R) (n : ℕ) :
    (A.homogenize g n).derived g n = A.derived g n := by
  apply le_antisymm _ (derived_le g (A.le_homogenize g n) n)
  induction n generalizing A with
  | zero => exact le_rfl
  | succ n ih =>
    rw [← last_derivative,← last_derivative (A := A)]
    exact (derived_le g (A.first_homogenize_le g n) n).trans (ih (A.derived g 1))

theorem homogenize_twice (A : FiniteIdeal R) (g : IsComplexManifold R) (n : ℕ) :
    (A.homogenize g n).homogenize g n = A.homogenize g n := by
  apply le_antisymm _ (le_homogenize _ _ _)
  induction n generalizing A with
  | zero => exact le_rfl
  | succ n ih =>
    rw [homogenize,homogenize_last]
    apply sup_le le_rfl
    have e := (homogenize_mono g (A.first_homogenize_le g n) n).trans (ih (A.derived g 1))
    apply (mul_le (C := A.derived g (n+1)) e le_rfl).trans
    change _ ≤ A ⊔ (A.derived g 1).homogenize g n * A.derived g (n+1)
    exact le_sup_right

end FiniteIdeal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
