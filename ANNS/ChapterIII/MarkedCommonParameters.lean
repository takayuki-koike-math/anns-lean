module

public import ANNS.ChapterIII.MarkedCommonComplement

/-! # ANNS III.2.71–72. Shared regular parameters and their congruence modulo any ideal containing the two equations. -/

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

variable {t : Route q k}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}
variable {φ ψ χ : T ⟶ R} {Q Q' : Ideal (LocalRing T y)}
open Branches Monomial.Parameters
variable {X₀ : Type} [TopologicalSpace X₀] {M₀ : Atlas X₀} {p₀ : X₀}
    {Ω₀ : Opens (H (n+1))} {o : Ω₀}
    {s₀ t₀ : Fin (n+1) → LocalRing R x}

variable {a₀ : model Ω ⟶ R} {p₁ p₂ : Ω}

variable {O : Type} [CommRing O] [IsLocalRing O] {J₀ : Ideal O} {z₀ : O}
    {U₁ : Set R.space}

/-- Two systems with the same coordinates except for one, including the given boundary. -/
structure SharedParameters (ℱ : ι → Set R.space) (M N : FiniteIdeal R) (x : R.space) where
  n : ℕ
  dim : ModeledAt R x (n+1)
  left : Fin (n+1) → LocalRing R x
  right : Fin (n+1) → LocalRing R x
  lgen : maximalIdeal (LocalRing R x) = Ideal.span (range left)
  rgen : maximalIdeal (LocalRing R x) = Ideal.span (range right)
  slot : Fin (n+1)
  leq : M.atPoint x = Ideal.span {left slot}
  req : N.atPoint x = Ideal.span {right slot}
  common : ∀ j, j ≠ slot → right j = left j
  old : ∀ i : through ℱ x, ∃ j, left j = right j ∧
    (vanishing R (ℱ i.val)).atPoint x = Ideal.span {left j}

theorem SharedParameters.difference (c : SharedParameters ℱ M H₁ x)
    (v : M ≤ A) (w : H₁ ≤ A) (i : Fin (c.n+1)) :
    c.right i - c.left i ∈ A.atPoint x := by
  by_cases e : i = c.slot
  · subst i
    exact (A.atPoint x).sub_mem
      (w x (by rw [c.req]; exact Ideal.mem_span_singleton_self _))
      (v x (by rw [c.leq]; exact Ideal.mem_span_singleton_self _))
  rw [c.common i e,sub_self]
  exact (A.atPoint x).zero_mem

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
