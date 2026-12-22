module

public import ANNS.ChapterIII.MarkedOpenSheetsDescent

/-! # ANNS III.2.71–72. Saturation of invariant centers on a local cover -/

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

theorem FiniteIdeal.embed_inj (A : FiniteIdeal R) : Function.Injective A.embed.val.base :=
  (vanishing R A.ideal.support).presentation.closed.isEmbedding.injective

/-- The two charts on the ambient manifold agree in the abstract space
wherever both points lie on the reduced carrier. -/
def Tracks (p₀ : A.carrierSpace ⟶ T) (i j : S ⟶ R) : Prop :=
  ∀ (z : S.space) (x y : A.carrierSpace.space), i.val.base z = A.embed.val.base x →
    j.val.base z = A.embed.val.base y → p₀.val.base x = p₀.val.base y

/-- Only pairs over a point of multiplicity at least two have to match. -/
def Synced (Γ : Comparisons R) (p₀ : A.carrierSpace ⟶ T) : Prop :=
  ∀ x y, p₀.val.base x = p₀.val.base y → A.embed.val.base x ∈ locus A.ideal 2 →
    ∃ (S : LocRingSpC) (i j : S ⟶ R), LocallyRingedSpace.IsOpenImmersion i.val ∧
      LocallyRingedSpace.IsOpenImmersion j.val ∧ Γ.relates i j ∧ Tracks (A := A) p₀ i j ∧
      ∃ z, i.val.base z = A.embed.val.base x ∧ j.val.base z = A.embed.val.base y

theorem Synced.saturated (d : Synced (A := A) Γ p₀)
    (w : Γ.Fixed Z) (a : Z ⊆ locus A.ideal 2) :
    p₀.val.base ⁻¹' (p₀.val.base '' (A.embed.val.base ⁻¹' Z)) =
      A.embed.val.base ⁻¹' Z := by
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro y ⟨x,hx,e⟩
  obtain ⟨S,i,j,hi,hj,m,_,z,u,v⟩ := d x y e (a hx)
  change A.embed.val.base y ∈ Z
  rw [← v,← mem_preimage,w m |>.symm,mem_preimage,u]
  exact hx

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
