module

public import ANNS.ChapterIII.MarkedHomogeneousDerivatives

/-! # ANNS III.2.71–72. Stability of the homogenized ideal under the tangent ideal times a derivation. -/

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

theorem first_add_product (g : IsComplexManifold R)
    (u : A.derived g 1 ≤ B) (v : B.derived g 1 * C ≤ B) :
    (A ⊔ B*C).derived g 1 ≤ B := by
  rw [derived_sup]
  apply sup_le u
  apply (derived_product _ _ _).trans
  exact sup_le (mul_sub _ _) (by rwa [mul_comm])

theorem homogenize_stable (A : FiniteIdeal R) (g : IsComplexManifold R) (n : ℕ) :
    (A.homogenize g n).derived g 1 * A.derived g n ≤ A.homogenize g n := by
  induction n generalizing A with
  | zero =>
    rw [homogenize,derived_zero,mul_comm]
    exact mul_sub _ _
  | succ n ih =>
    have e := ih (A.derived g 1)
    rw [last_derivative] at e
    rw [homogenize]
    exact le_sup_of_le_right (mul_le (first_add_product g (le_homogenize _ _ _) e) le_rfl)

theorem first_homogenize_le (A : FiniteIdeal R) (g : IsComplexManifold R) (n : ℕ) :
    (A.homogenize g (n+1)).derived g 1 ≤ (A.derived g 1).homogenize g n := by
  rw [homogenize]
  apply first_add_product g (le_homogenize (A.derived g 1) g n)
  have e := homogenize_stable (A.derived g 1) g n
  rw [A.last_derivative g n] at e
  exact e

end FiniteIdeal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
