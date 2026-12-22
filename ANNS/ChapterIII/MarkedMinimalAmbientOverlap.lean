module

public import ANNS.ChapterIII.MarkedMinimalAmbientNearby

/-! # ANNS III.2.71–72. A common local ambient space for two minimal embeddings -/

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

namespace MinimalAmbient

/-- A common ambient coordinate neighborhood for two minimal embeddings.
The coordinates agree along the entire germ of the common subspace. -/
theorem MinimalAt.overlap (u : MinimalAt φ y) (w : MinimalAt ψ y)
    (h : IsComplexManifold R) (a : ModeledAt R (φ.val.base y) (n+1)) :
    ∃ (Ω : Opens (H (n+1))) (i j : model Ω ⟶ R),
      LocallyRingedSpace.IsOpenImmersion i.val ∧ LocallyRingedSpace.IsOpenImmersion j.val ∧
      ∀ᶠ z in 𝓝 y, ∃ p : Ω, i.val.base p = φ.val.base z ∧ j.val.base p = ψ.val.base z := by
  obtain ⟨D,o,i,j,hi,hj,l,r,t⟩ := u.charts w h a
  have e := fun k => restrict_near (φ := φ) (ψ := ψ) (y := y) (U := imageOpen i ⊤)
    (V := imageOpen j ⊤) ⟨o,trivial,l⟩ ⟨o,trivial,r⟩ (chartSection i k) (chartSection j k) (t k)
  refine ⟨D,i,j,hi,hj,?_⟩
  filter_upwards [(pre φ (imageOpen i ⊤)).isOpen.mem_nhds
    (show y ∈ pre φ (imageOpen i ⊤) from ⟨o,trivial,l⟩),
    (pre ψ (imageOpen j ⊤)).isOpen.mem_nhds
    (show y ∈ pre ψ (imageOpen j ⊤) from ⟨o,trivial,r⟩),eventually_all.mpr e] with z hz hu he
  obtain ⟨p,_,hp⟩ := hz
  obtain ⟨q,_,hq⟩ := hu
  have b : p = q := by
    apply Subtype.ext
    funext k
    exact (read_coordinate (a₃ := i) (φ := φ) (y := z) p hp k).symm.trans
      ((congrArg (T.germValue z) (he k ⟨p,trivial,hp⟩ ⟨q,trivial,hq⟩)).trans
        (read_coordinate (a₃ := j) (φ := ψ) (y := z) q hq k))
  exact ⟨p,hp,(congrArg j.val.base b).trans hq⟩

end MinimalAmbient

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
