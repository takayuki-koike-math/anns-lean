module

public import ANNS.ChapterIII.MarkedMinimalAmbientSize

/-! # ANNS III.2.71–72. Identifying parameters under two minimal presentations -/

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

theorem MinimalAt.project (u : MinimalAt φ y)
    (s : Fin n → LocalRing R (φ.val.base y))
    (e : maximalIdeal (LocalRing R (φ.val.base y)) = Ideal.span (range s)) :
    maximalIdeal (LocalRing T y) = Ideal.span (range (Pullback.sharp φ y ∘ s)) := by
  rw [Set.range_comp,← Ideal.map_span,← e,map_maximalIdeal_of_surjective _ u.surj]

theorem MinimalAt.transfer (u : MinimalAt φ y) (w : MinimalAt ψ y) (h : IsComplexManifold R)
    (a : ModeledAt R (φ.val.base y) n) :
    ∃ (s : Fin n → LocalRing R (φ.val.base y)) (t : Fin n → LocalRing R (ψ.val.base y)),
      maximalIdeal (LocalRing R (φ.val.base y)) = Ideal.span (range s) ∧
      maximalIdeal (LocalRing R (ψ.val.base y)) = Ideal.span (range t) ∧
      ∀ i, Pullback.sharp φ y (s i) = Pullback.sharp ψ y (t i) := by
  let _ := ((corollary_2_5 h).2 (ψ.val.base y)).1
  obtain ⟨s,e⟩ := generators a
  obtain ⟨t,k,g⟩ := lift_generators _ w.surj w.ker _ (u.project s e)
  exact ⟨s,t,e,k,fun i => (g i).symm⟩

theorem MinimalAt.dimension_le (u : MinimalAt φ y) (w : MinimalAt ψ y) (h : IsComplexManifold R)
    (a : ModeledAt R (φ.val.base y) n) (b : ModeledAt R (ψ.val.base y) m) : m ≤ n := by
  obtain ⟨_,t,_,e,_⟩ := u.transfer w h a
  exact minimal_size h b ⟨t,e⟩

theorem MinimalAt.modeled (u : MinimalAt φ y) (w : MinimalAt ψ y) (h : IsComplexManifold R)
    (a : ModeledAt R (φ.val.base y) n) : ModeledAt R (ψ.val.base y) n := by
  obtain ⟨m,b⟩ := h.chart (ψ.val.base y)
  have eq := (u.dimension_le w h a b).antisymm (w.dimension_le u h b a)
  exact eq ▸ b

end MinimalAmbient

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
