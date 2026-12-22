module

public import ANNS.ChapterIII.MarkedInvariantSurfaceBound

/-! # ANNS III.2.71–72. Equivariant resolution for arbitrary positive marks in dimension at most two. -/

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
variable {f f' : S ⟶ T} {z : S.space} {H₂ C₁ : FiniteIdeal T}
    {B₁ : FiniteIdeal R} {V₂ : Set S.space}

variable {i₁ i₂ : S ⟶ R} {j₁ j₂ : L ⟶ T}
variable {Γ Λ : Comparisons R} {Δ₁ : Comparisons T}
open Branches
variable {U₁ : Set R.space}

/-- Arbitrary maximal-order data on a curve or surface. No choice of global
contact or enumeration of the isolated points is assumed. -/
theorem equivariant_two : EquivariantMaximal 2 := by
  intro R Γ Z A n K v z t hd hc hn a
  obtain ⟨n,rfl⟩ : ∃ d, n=d+1 := ⟨n-1,by omega⟩
  have g := z.labelled.simple.1.1.1
  obtain ⟨k,f⟩ := a.surface_bound g hd hc
  exact EquivariantResolution.of_surface_bound g v z t hd hc a (f.mono inter_subset_left)

theorem equivariant_surface (z : FixedBoundary Γ Z) (v : Γ.Generated) (t : Γ.Keeps A)
    (hd : ∀ x, localDim R x ≤ 2) (hc : IsCompact K) (hn : 0 < n)
    (a : ∀ x ∈ K, A.atPoint x ≠ ⊥) : EquivariantResolution Γ Z A n K :=
  EquivariantMaximal.marked (δ := 2) equivariant_two v z t hd hc hn a

theorem Contact.invariant_three (c : Contact g A n M) (z : FixedBoundary Γ Z) (e : Γ.Generated)
    (p : Γ.Keeps A) (t : Γ.Keeps M) (hd : ∀ x, localDim R x ≤ 3) (hc : IsCompact K) :
    EquivariantResolution Γ Z A (n+1) K := by
  apply c.invariant_boundary (d := 2) _ z e p t _ hc
  · rw [show ((2 : ℕ) : Dimension.Value) = 2 by simp]
    exact equivariant_two
  simpa using hd

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
