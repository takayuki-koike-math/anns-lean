module

public import ANNS.ChapterIII.MarkedDescentJoins

/-! # ANNS III.2.71–72. Common open charts between the ambient manifold and the covering space. -/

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
variable {r₁ r₂ : R ⟶ S} {s₁ s₂ : T ⟶ L}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen
variable {Γ₀ : Comparisons S} {U₂ : Set L.space}
variable {j₀ j₃ j₄ : S ⟶ T} {l : L ⟶ R} {p₁ p₂ : L ⟶ S}
    {𝒱 : Set T.space} {Ω₁ : Set S.space} {ρ₁ ρ₂ : T ⟶ R}

/-- Common open charts between two spaces. Arrows to the first space give
the domain of the desired resolution, arrows to the second space land in a
space already equipped with a resolution. -/
structure Bridges (R T : LocRingSpC) where
  part : ∀ {S : LocRingSpC}, (S ⟶ R) → (S ⟶ T) → Prop
  first : ∀ {S : LocRingSpC} {i : S ⟶ R} {j : S ⟶ T},
    part i j → LocallyRingedSpace.IsOpenImmersion i.val
  second : ∀ {S : LocRingSpC} {i : S ⟶ R} {j : S ⟶ T},
    part i j → LocallyRingedSpace.IsOpenImmersion j.val
  restrict : ∀ {S L : LocRingSpC} {i : S ⟶ R} {j : S ⟶ T},
    part i j → ∀ q : L ⟶ S, LocallyRingedSpace.IsOpenImmersion q.val →
      part (q ≫ i) (q ≫ j)

namespace Bridges

def transfer (F : Bridges R T) (Y : Set T.space) : Set R.space :=
  {x | ∃ (S : LocRingSpC) (i : S ⟶ R) (j : S ⟶ T), F.part i j ∧
    ∃ z : S.space, i.val.base z = x ∧ j.val.base z ∈ Y}

def Covers (F : Bridges R T) (Z : Set R.space) : Prop :=
  ∀ x ∈ Z, ∃ (S : LocRingSpC) (i : S ⟶ R) (j : S ⟶ T), F.part i j ∧ x ∈ range i.val.base

def MapsInto (F : Bridges R T) (Z : Set R.space) (Y : Set T.space) : Prop :=
  ∀ {S : LocRingSpC} {i : S ⟶ R} {j : S ⟶ T}, F.part i j →
    i.val.base ⁻¹' Z ⊆ j.val.base ⁻¹' Y

end Bridges

/-- On the charts the two marked ideals are equivalent. On a pair of charts
compared in R the two arrows to T correspond up to differential congruence. -/
structure Bridges.Aligned (ℬ : Bridges R T) (Γ : Comparisons R) (Δ : Comparisons T)
    (A : FiniteIdeal R) (D : FiniteIdeal T) (n : ℕ) : Prop where
  equiv : ∀ {S : LocRingSpC} {i : S ⟶ R} {j : S ⟶ T}, ℬ.part i j →
    Equivalent (A.pull i) (n+1) (D.pull j) (n+1)
  pair : ∀ {S : LocRingSpC} {i i' : S ⟶ R} {j j' : S ⟶ T},
    ℬ.part i j → ℬ.part i' j' → Γ.Joins i i' →
      ∀ h : IsComplexManifold S, Corresponds Δ h (A.pull i) n j j'

/-- The purely set-theoretic compatibility needed to descend a center. -/
def Bridges.Agrees (ℬ : Bridges R T) (Γ : Comparisons R) (Y : Set T.space) : Prop :=
  ∀ {S : LocRingSpC} {i i' : S ⟶ R} {j j' : S ⟶ T},
    ℬ.part i j → ℬ.part i' j' → Γ.Joins i i' → j.val.base ⁻¹' Y = j'.val.base ⁻¹' Y

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
