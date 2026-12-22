module

public import ANNS.ChapterIII.MarkedSliceDescentFixed

/-! # ANNS III.2.71–72. Independence of the two contact choices for invariant centers. -/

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
variable {c : EquationChange A C B M H₁ ℱ x}
attribute [local instance] SliceChange.lOpen SliceChange.rOpen
variable {u : M.ideal.object.space} {v : H₁.ideal.object.space} {𝒢 : ι → Set S.space}
    {𝒲 : Set L.space} {h₁ : M.ideal.object ⟶ S} {h₂ : H₁.ideal.object ⟶ S}
    {l₁ : N.ideal.object ⟶ L} {l₂ : H₂.ideal.object ⟶ L}

/-- Independence of the choice of maximal contact for an invariant lower
center. No smoothness, order or compactness condition on that subset is used. -/
theorem Contact.overlap [Finite ι] (v : Contact h A n M) (w : Contact h A n H₁)
    (b : Boundary (augmented M.ideal.support ℱ))
    (b' : Boundary (augmented H₁.ideal.support ℱ))
    (i : CoefficientChart ((A.homogenize h n).coefficient h n) M ℱ P 𝒢 h₁)
    (j : CoefficientChart ((A.homogenize h n).coefficient h n) H₁ ℱ P 𝒢 h₂)
    (u : r.Follow A (n+1) D) (hy : y ∈ locus D.ideal (n+1))
    {z₁ : N.ideal.object.space} {z₂ : H₂.ideal.object.space}
    (g₁ : N.ideal.inclusionMap.val.base z₁ = y) (g₂ : H₂.ideal.inclusionMap.val.base z₂ = y)
    (p : r.Follow M 1 N) (p' : r.Follow H₁ 1 H₂)
    (a : N.ideal.object ⟶ M.ideal.object) (d : H₂.ideal.object ⟶ H₁.ideal.object)
    (e : a ≫ M.ideal.inclusionMap = N.ideal.inclusionMap ≫ π)
    (e' : d ≫ H₁.ideal.inclusionMap = H₂.ideal.inclusionMap ≫ π)
    [LocallyRingedSpace.IsOpenImmersion l₁.val] [LocallyRingedSpace.IsOpenImmersion l₂.val]
    (t : l₁ ≫ q = a ≫ h₁) (t' : l₂ ≫ q = d ≫ h₂)
    (c : ((Comparisons.matching P 𝒢).carry q).Fixed 𝒲) :
    l₁.val.base z₁ ∈ 𝒲 ↔ l₂.val.base z₂ ∈ 𝒲 := by
  obtain ⟨_,_,_,_,_,_,f,_⟩ := v.change_after w b b' u hy
  obtain ⟨_,s,O,f₁,f₂,z,t₀,hf,hg,hz,hz',t₁,t₂,_⟩ :=
    v.over_slices w b b' u hy z₁ z₂ g₁ g₂ p p' f a d e e'
  refine Comparisons.Fixed.iff_over (p := t₀) c (s.matching i j) ?_ ?_ hz hz'
  · rw [Category.assoc,t,← Category.assoc,← t₁,Category.assoc]
  · rw [Category.assoc,t',← Category.assoc,← t₂,Category.assoc]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
