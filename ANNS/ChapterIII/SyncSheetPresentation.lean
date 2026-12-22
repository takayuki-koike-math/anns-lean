module

public import ANNS.ChapterIII.SyncLinkChart
public import ANNS.ChapterIII.SamuelNearBlow

/-! # ANNS III.2.71–72. Local presentations covering every point above an embedding dimension bound -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R S T L P Q U V N O X Y G J : LocRingSpC} {n m k l d e : ℕ}
variable {π : T ⟶ R} {ρ : L ⟶ S} {φ : U ⟶ P} {ψ : V ⟶ Q}
variable {τ : N ⟶ T} {θ : O ⟶ L} {ξ : X ⟶ U} {η : Y ⟶ V}
variable {Z K : Set R.space} {W E : Set S.space} {F : Set P.space} {H : Set Q.space}
variable {r : Route π k} {s : Route ρ l} {t : Route φ d} {u : Route ψ m}
variable {a : Pairs R S} {b : Pairs P Q}
variable {A M C : FiniteIdeal R} {B H₁ D : FiniteIdeal S}
    {A₁ : FiniteIdeal T} {B₁ : FiniteIdeal L} {P₀ M₀ : FiniteIdeal P} {Q₀ N₀ : FiniteIdeal Q}
    {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ P} {g : G ⟶ Q}
    {i₁ : G ⟶ T} {j₁ : G ⟶ L} {f₁ : G ⟶ U} {g₁ : G ⟶ V}
    {i₂ : J ⟶ R} {j₂ : J ⟶ S} {f₂ : J ⟶ P} {g₂ : J ⟶ Q}
    {q : G ⟶ J} {j₃ : R ⟶ P} {j₄ : R ⟶ Q} {r₃ : T ⟶ U} {r₄ : T ⟶ V}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S} {x₀ : R.space}
variable {Γ : Comparisons R} {Δ : Comparisons S}
open LocalBlowups MinimalAmbient CompactPart
attribute [local instance] SharedOpen.lOpen SharedOpen.rOpen
variable {w : SharedOpen R S} {z : SharedOpen P Q}
    {r₁ : Route τ d} {s₁ : Route θ e} {t₁ : Route ξ k} {u₁ : Route η l}
variable {p : A.carrierSpace ⟶ P} {q₀ : B.carrierSpace ⟶ Q}
    {p₁ : A₁.carrierSpace ⟶ U} {q₁ : B₁.carrierSpace ⟶ V}
    {x : A.carrierSpace.space} {y : B.carrierSpace.space}
    {x₁ : A₁.carrierSpace.space} {y₁ : B₁.carrierSpace.space}
    {c : SharedOpen A.carrierSpace B.carrierSpace}

/-- A collection of charts in one ambient manifold covering all the
singular points whose embedding dimension exceeds n. -/
structure SheetPresentation (n : ℕ) (R P : LocRingSpC) where
  ideal : FiniteIdeal R
  proj : ideal.carrierSpace ⟶ P
  size : PresentationOfSize ideal (n+1)
  sheets : OpenSheets proj
  covers : large P n ⊆ range proj.val.base

namespace SheetPresentation

variable (α : SheetPresentation n R P) (β : SheetPresentation n S Q)

/-- A center on a possibly singular space is recorded by its exact
inverse image, including on every sheet above the same point. -/
structure Center (Z : Set R.space) (F : Set P.space) : Prop where
  inside : F ⊆ large P n
  preimage : α.proj.val.base ⁻¹' F = α.ideal.embed.val.base ⁻¹' Z

theorem empty : α.Center ∅ ∅ := ⟨empty_subset _,rfl⟩

theorem point {x : P.space} (t : x ∈ large P n) :
    ∃ u, α.proj.val.base u = x ∧ α.ideal.embed.val.base u ∈ locus α.ideal.ideal 2 := by
  obtain ⟨u,rfl⟩ := α.covers t
  exact ⟨u,rfl,(α.size.high_eq α.sheets).ge t⟩

theorem initial (z : SharedOpen P Q) :
    SheetLink (sameIdeal α.ideal β.ideal) α.proj β.proj z :=
  initial_link α.size β.size α.sheets β.sheets z

variable {α β}

theorem Center.related (c : α.Center Z F) (d : β.Center W H)
    (l : SheetLink a α.proj β.proj z) (b : a.Fixed Z W) :
    z.left.val.base ⁻¹' F ⊆ z.right.val.base ⁻¹' H := by
  intro r hr
  have t : r ∈ z.left.val.base ⁻¹' large P n := c.inside hr
  obtain ⟨x,hx,i⟩ := α.point t
  rw [large_preimage,← large_preimage z.right] at t
  obtain ⟨y,hy,j⟩ := β.point t
  obtain ⟨w,s,_,u,hu,hv⟩ := l x y ⟨r,hx.symm,hy.symm⟩ i j
  have h : x ∈ α.proj.val.base ⁻¹' F := by rw [mem_preimage,hx]; exact hr
  rw [c.preimage] at h
  have k : u ∈ w.left.val.base ⁻¹' Z := by rw [mem_preimage,hu]; exact h
  rw [b s,mem_preimage,hv] at k
  change y ∈ β.ideal.embed.val.base ⁻¹' W at k
  rw [← d.preimage,mem_preimage,hy] at k
  exact k

theorem Center.compare (c : α.Center Z F) (d : β.Center W H)
    (l : SheetLink a α.proj β.proj z) (b : a.Fixed Z W) :
    z.left.val.base ⁻¹' F = z.right.val.base ⁻¹' H :=
  Set.Subset.antisymm (c.related d l b) (d.related c l.flip b.flip)

theorem Center.miss (c : α.Center Z F)
    (l : SheetLink a α.proj β.proj z) (b : a.Fixed Z ∅) :
    z.left.val.base ⁻¹' F = ∅ := c.compare β.empty l b

end SheetPresentation

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
