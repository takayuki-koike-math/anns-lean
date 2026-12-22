module

public import ANNS.ChapterIII.MarkedSheetMatchingCompact

/-! # ANNS III.2.71–72. Finite resolution from a local isomorphism out of a reduced hypersurface -/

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
variable {ℬ : Bridges R T} {ℭ : Bridges S L}
open Reduction
variable {O O₁ O₂ : LocRingSpC} {α : S ⟶ R} {β : L ⟶ T}
    {a₁ a₂ : O ⟶ S} {b₁ b₂ : O ⟶ L} {η : O ⟶ O₁} {γ : O₁ ⟶ R} {ξ : O₁ ⟶ T}
variable {c : T ⟶ R} {P₀ : Set T.space}
open Monomial.Separation
variable {q₁ : S ⟶ L} {θ : O ⟶ O₁} {y₁ y₂ : T.space} {z₁ z₂ : S.space}
    {o : L.space}
variable {p₀ : A.carrierSpace ⟶ T} {x₁ x₂ : A.carrierSpace.space}
    {p₃ : G.carrierSpace ⟶ L} {g₁ : G.carrierSpace ⟶ A.carrierSpace}
    {π₁ : S ⟶ R} {l₁ : L ⟶ T}
    {u₁ u₂ : G.carrierSpace.space} {s₃ s₄ : O ⟶ R}
variable {η₁ : O₁ ⟶ O}
open Branches Monomial.Parameters
variable {α₁ α₂ : S ⟶ A.carrierSpace}
variable {x₃ x₄ : R.space} {z₀ : T.space} {φ₀ ψ₀ : T ⟶ A.carrierSpace}
    {x₀ : R.space} {Ω₀ : Opens (H (n+1))} {o₀ : Ω₀}
    {a₃ a₄ : model Ω ⟶ R}

open MinimalAmbient
variable {u : O.space} {α₃ α₄ : O ⟶ A.carrierSpace}

theorem OpenSheets.finite_of_hypersurface (d : OpenSheets f)
    (h : IsComplexSpace T) (hr : Reduced T) (c : IsCompact (singular T))
    (r : singular T ⊆ range f.val.base) (k : IsComplexSpace S) (kr : Reduced S)
    (b : ClosedEmbedding.Presentation i) (a : Hypersurface R (range i.val.base)) :
    FiniteResolution T := by
  let A : FiniteIdeal R := ⟨vanishing R (range i.val.base),
    finite_vanishing (example_2_31_i a.1) a.2.1⟩
  have t : A.ideal.support = range i.val.base := support_vanishing a.2.1
  have l : Hypersurface R A.ideal.support := by rw [t]; exact a
  have w : vanishing R A.ideal.support = A.ideal := by rw [t]
  obtain ⟨e,_,_⟩ := Monomial.Separation.closed_equiv k kr (A.carrier_complex a.1)
    (A.carrier_reduced a.1) b (vanishing R A.ideal.support).presentation (A.embed_range.trans t).symm
  let _ := iso_open e.symm
  have s : singular T ⊆ range (e.symm.hom ≫ f).val.base := by
    intro y hy
    obtain ⟨z,rfl⟩ := r hy
    obtain ⟨x,hx⟩ := (underlyingHomeo e.symm).surjective z
    exact ⟨x,congrArg f.val.base hx⟩
  obtain ⟨K,u⟩ := (d.restrict e.symm.hom).presentation l w h hr c s
  exact u.finite

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
