module

public import ANNS.ChapterIII.MarkedPureChartsSheets

/-! # ANNS III.2.71–72. Compact representatives and symmetry on the top embedding stratum -/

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
open Parallel
attribute [local instance] Parallel.Family.open_enter
variable {P₇ : Parallel.Family ι R} {E₀ : Set P₇.total.space}

open MinimalAmbient
variable {φ₀ ψ₀ : T ⟶ A.carrierSpace}

variable {x₅ : T.space} {o₁ : S.space}

variable {T₇ : ι → LocRingSpC}

theorem large_sheets (h : IsComplexSpace T) (hr : Reduced T)
    (k : IsCompact (singular T)) (b : ∀ y ∈ singular T, EmbeddingAtMost T y (n+1)) :
    ∃ (R : LocRingSpC) (A : FiniteIdeal R) (p : A.carrierSpace ⟶ T),
      PresentationOfSize A (n+1) ∧ OpenSheets p ∧ large T n ⊆ range p.val.base := by
  choose R C v a w r using fun x : large T n =>
    (large_ambient h hr b x.property).nowhere h hr x.property.1
  obtain ⟨s,u⟩ := (large_compact h hr k n).elim_finite_subcover
    (fun x => range (v x).val.base) (fun x => (w x).base_open.isOpen_range)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,r _⟩)
  let P : Parallel.Family (↥s) (Atlas.plain 0).object :=
    ⟨fun z => R z.val,fun z => collapse (a z.val).manifold⟩
  refine ⟨P.total,sum_sheets P (fun z => C z.val) (fun z => a z.val)
    (fun z => v z.val) (fun z => w z.val) ?_⟩
  intro y hy
  obtain ⟨x,hx,e⟩ := mem_iUnion₂.mp (u hy)
  exact ⟨⟨x,hx⟩,e⟩

theorem large_charts (h : IsComplexSpace T) (hr : Reduced T)
    (k : IsCompact (singular T)) (b : ∀ y ∈ singular T, EmbeddingAtMost T y (n+1)) :
    ∃ (R : LocRingSpC) (A : FiniteIdeal R) (p : A.carrierSpace ⟶ T) (K : Set R.space),
      PresentationOfSize A (n+1) ∧ OpenSheets p ∧ Synced (A := A) (ambientPairs A) p ∧
      IsCompact K ∧ large T n ⊆ p.val.base '' (A.embed.val.base ⁻¹' K) ∧
      A.embed.val.base ⁻¹' locus A.ideal 2 = p.val.base ⁻¹' large T n := by
  obtain ⟨R,A,p,t,d,w⟩ := large_sheets h hr k b
  obtain ⟨C,hC,m⟩ := d.compact_lift (A.carrier_complex t.manifold) (large_compact h hr k n) w
  exact ⟨R,A,p,_,t,d,t.synced d,hC.image A.embed.val.base.hom.continuous,
    m.trans (image_mono (subset_preimage_image _ _)),t.high_eq d⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
