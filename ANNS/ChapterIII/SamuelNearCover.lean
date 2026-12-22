module

public import ANNS.ChapterIII.SamuelNearOrdinary

/-! # ANNS III.2.71–72. Compact representatives for high embedding dimension on a prescribed compactum -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1630000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart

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

open SurfaceDescent.Curve SurfaceDescent OpenRestriction PointPrincipal
open Monomial Monomial.Separation Reduction Parallel
open MinimalAmbient
open scoped ENat
variable {A B : FiniteIdeal R} {D : FiniteIdeal T} {G : FiniteIdeal S}
variable {Γ : Comparisons R} {p₀ : A.carrierSpace ⟶ T}
variable {X Y : Set T.space} {K W : Set R.space} {M : Set S.space}
variable {i : S ⟶ R} {j : L ⟶ T} {c : T ⟶ R} {q : S ⟶ L} {l : L ⟶ R}
variable {α : S ⟶ R} {β : L ⟶ T} {O : LocRingSpC} {η : O ⟶ R}

/-- Only high points lying on X need compact representatives. -/
structure Cover (Γ : Comparisons R) (A : FiniteIdeal R) (n : ℕ) (K : Set R.space)
    (p : A.carrierSpace ⟶ T) (X : Set T.space) : Prop where
  size : PresentationOfSize A (n+1)
  compact : IsCompact K
  generated : Γ.Generated
  keeps : Γ.Keeps A
  target : IsComplexSpace T
  reduced : Reduced T
  sheets : OpenSheets p
  synced : Synced (A := A) Γ p
  subsetCompact : IsCompact X
  hits : X ∩ large T n ⊆ p.val.base '' (A.embed.val.base ⁻¹' K)

theorem ambient_at (h : IsComplexSpace T) (hr : Reduced T)
    (u : EmbeddingAtMost T y (n+1)) (a : y ∈ large T n) : EmbedsAt T y (n+1) := by
  obtain ⟨d,h₁,h₂⟩ := (EmbeddingAtMost.iff_presentation h hr).mp u
  have b : ¬ d ≤ n := fun e => a.2 (h₂.bound.mono e)
  rwa [show n+1 = d by omega]

theorem sheets_at (h : IsComplexSpace T) (hr : Reduced T) (k : IsCompact X)
    (b : ∀ y ∈ X ∩ singular T, EmbeddingAtMost T y (n+1)) :
    ∃ (R : LocRingSpC) (A : FiniteIdeal R) (p : A.carrierSpace ⟶ T),
      PresentationOfSize A (n+1) ∧ OpenSheets p ∧ X ∩ large T n ⊆ range p.val.base := by
  choose R C v a w r using fun x : ↥(X ∩ large T n) =>
    (ambient_at h hr (b x ⟨x.property.1,x.property.2.1⟩)
      x.property.2).nowhere h hr x.property.2.1
  obtain ⟨s,u⟩ := (k.inter_right (large_closed h hr n)).elim_finite_subcover
    (fun x => range (v x).val.base) (fun x => (w x).base_open.isOpen_range)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,r _⟩)
  let P : Parallel.Family (↥s) (Atlas.plain 0).object :=
    ⟨fun z => R z.val,fun z => collapse (a z.val).manifold⟩
  refine ⟨P.total,sum_sheets P (fun z => C z.val) (fun z => a z.val)
    (fun z => v z.val) (fun z => w z.val) ?_⟩
  intro y hy
  obtain ⟨x,hx,e⟩ := mem_iUnion₂.mp (u hy)
  exact ⟨⟨x,hx⟩,e⟩

theorem start (h : IsComplexSpace T) (hr : Reduced T) (k : IsCompact X)
    (b : ∀ y ∈ X ∩ singular T, EmbeddingAtMost T y (n+1)) :
    ∃ (R : LocRingSpC) (A : FiniteIdeal R) (p : A.carrierSpace ⟶ T) (K : Set R.space),
      Cover (ambientPairs A) A n K p X := by
  obtain ⟨R,A,p,t,d,w⟩ := sheets_at h hr k b
  obtain ⟨C,hC,m⟩ := d.compact_lift (A.carrier_complex t.manifold)
    (k.inter_right (large_closed h hr n)) w
  exact ⟨R,A,p,_,t,hC.image A.embed.val.base.hom.continuous,Comparisons.generated_matching _ _,
    Comparisons.keeps_matching _ _,h,hr,d,t.synced d,k,
    m.trans (image_mono (subset_preimage_image _ _))⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart
