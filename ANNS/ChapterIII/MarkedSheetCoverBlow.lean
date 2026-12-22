module

public import ANNS.ChapterIII.MarkedSheetCoverStage

/-! # ANNS III.2.71–72. A complete system of charts on the transformed space -/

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

theorem SheetCover.blow (u : SheetCover Γ A K Y p₀)
    (b : Stage α Z) (a : AlongCenter A.ideal Z n)
    (w : Γ.Fixed Z) (hn : 2 ≤ n) (m : MaximalOrder A.ideal n) :
    ∃ (L : LocRingSpC) (l : L ⟶ T) (q : (A.up b a).carrierSpace ⟶ L), Steps l Y 1 ∧
      SheetCover (Γ.carry α) (A.up b a) (α.val.base ⁻¹' K) (l.val.base ⁻¹' Y) q := by
  obtain ⟨L,l,V,g,q,t,e,v⟩ := u.stage b a w hn m
  have s : Steps l Y 1 := .single v.base t
  have r := s.over u.analytic u.dense
  have h := RegularCenter.manifold u.ambient b
  have c : (Γ.carry α).Keeps (A.up b a) := Comparisons.Keeps.up u.keeps u.generated u.ambient b w a
  have f : locus (A.up b a).ideal 2 ⊆ α.val.base ⁻¹' locus A.ideal 2 :=
    a.order_drop u.ambient A.finite b (by omega : 1 ≤ n)
  refine ⟨L,l,q,s,h,a.invertible u.ambient b u.line,
    Comparisons.Generated.blow u.generated u.ambient b w,c,
    b.over.proper.isCompact_preimage u.compact,r.source,r.sourceReduced,
    analytic_preimage u.analytic l,r.dense,smooth_preimage r u.smooth,v.local_iso,
    u.synced.blow b w h c f e v,?_,?_⟩
  · refine (v.cover_target u.hits).trans (image_mono ?_)
    intro x hx
    change A.embed.val.base (g.val.base x) ∈ K at hx
    rw [map_comp _ _ e] at hx
    exact hx
  · intro x hx
    change l.val.base (q.val.base x) ∈ Y
    rw [map_comp _ _ v.comm]
    apply u.high
    change A.embed.val.base (g.val.base x) ∈ locus A.ideal 2
    rw [map_comp _ _ e]
    exact f hx

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
