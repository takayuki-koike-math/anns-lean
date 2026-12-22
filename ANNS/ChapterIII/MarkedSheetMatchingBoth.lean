module

public import ANNS.ChapterIII.MarkedSheetMatchingNear

/-! # ANNS III.2.71–72. Compatibility of the support and the reduced ideal -/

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

theorem ambientPairs.relates [LocallyRingedSpace.IsOpenImmersion i₁.val]
    [LocallyRingedSpace.IsOpenImmersion i₂.val]
    (e : vanishing R A.ideal.support = A.ideal)
    (t : i₁.val.base ⁻¹' A.ideal.support = i₂.val.base ⁻¹' A.ideal.support) :
    (ambientPairs A).relates i₁ i₂ := by
  have s : extendIdeal i₁ A.ideal = extendIdeal i₂ A.ideal := by
    conv_lhs => rw [← e,IdentityGluing.vanishing_pull]
    conv_rhs => rw [← e,IdentityGluing.vanishing_pull]
    rw [t]
  have q : A.pull i₁ = A.pull i₂ :=
    FiniteIdeal.ext fun x => congrArg (fun I : DefiningIdeal S => I.atPoint x) s
  exact Comparisons.matching_pair q (funext fun x => x.elim)

theorem match_both [LocallyRingedSpace.IsOpenImmersion α₃.val]
    [LocallyRingedSpace.IsOpenImmersion α₄.val]
    [LocallyRingedSpace.IsOpenImmersion i₁.val] [LocallyRingedSpace.IsOpenImmersion i₂.val]
    (e : α₃ ≫ p₀ = α₄ ≫ p₀) (l : i₁.val.base z = A.embed.val.base (α₃.val.base u))
    (k : i₂.val.base z = A.embed.val.base (α₄.val.base u))
    (t : ∀ᶠ q in 𝓝 u, ∃ r : S.space,
      i₁.val.base r = A.embed.val.base (α₃.val.base q) ∧
      i₂.val.base r = A.embed.val.base (α₄.val.base q)) :
    ∀ᶠ r in 𝓝 z, (i₁.val.base r ∈ A.ideal.support ↔ i₂.val.base r ∈ A.ideal.support) ∧
      ∀ x y, i₁.val.base r = A.embed.val.base x →
        i₂.val.base r = A.embed.val.base y → p₀.val.base x = p₀.val.base y := by
  have w := match_near (i₂ := i₁) e.symm k (t.mono fun _ ⟨r,a,b⟩ => ⟨r,b,a⟩)
  filter_upwards [match_near e l t,w] with r hr ht
  refine ⟨⟨fun hx => ?_,fun hy => ?_⟩,fun x y a b => ?_⟩
  · obtain ⟨x,hx⟩ := A.embed_range.ge hx
    obtain ⟨y,hy,_⟩ := hr x hx.symm
    exact A.embed_range.le ⟨y,hy.symm⟩
  · obtain ⟨y,hy⟩ := A.embed_range.ge hy
    obtain ⟨x,hx,_⟩ := ht y hy.symm
    exact A.embed_range.le ⟨x,hx.symm⟩
  · obtain ⟨y',hy,w⟩ := hr x a
    exact w.trans (congrArg p₀.val.base (A.embed_inj (hy.symm.trans b)))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
