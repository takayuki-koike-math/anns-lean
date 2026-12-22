module

public import ANNS.ChapterIII.SyncDescentStage

/-! # ANNS III.2.71–72. Construction of descended blowups retaining a compact set -/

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
variable {α : SheetPresentation n R P} {β : SheetPresentation n S Q}
    {α₁ : SheetPresentation n T U} {β₁ : SheetPresentation n L V}
    {α₂ : SheetPresentation n N X} {β₂ : SheetPresentation n O Y}
    {I : Set P.space} {J₀ : Set Q.space}

theorem SheetPresentation.blow (u : Cover Γ α.ideal n K α.proj I)
    (b : Stage π Z) (r : Z ⊆ locus α.ideal.ideal 2) (w : Γ.Fixed Z) :
    ∃ (U : LocRingSpC) (φ : U ⟶ P) (δ : SheetPresentation n T U),
      δ.ideal = α.ideal.properTransform b ∧ SheetDescent (.blow b) φ α δ I ∧
      Cover (Γ.carry π) δ.ideal n (π.val.base ⁻¹' K) δ.proj (φ.val.base ⁻¹' I) := by
  obtain ⟨U,φ,F,g,q,t,e,v⟩ := α.stage u b r w
  have c : (Γ.carry π).Keeps (α.ideal.properTransform b) :=
    Comparisons.Keeps.proper u.keeps u.generated b w
  have f := α.ideal.proper_high u.size.manifold b r
  let δ : SheetPresentation n T U :=
    ⟨_,q,u.size.proper b,v.local_iso,α.covers_above t.inside v⟩
  have x : SheetBlow b φ α δ F := ⟨ProperPath.blow b r,t,v.base,
    ⟨SheetMove.of_lift v e f⟩,SheetMove.dense_of_lift v⟩
  refine ⟨U,φ,δ,rfl,⟨F,x⟩,u.size.proper b,b.over.proper.isCompact_preimage u.compact,
    Comparisons.Generated.blow u.generated u.size.manifold b w,c,
    v.base.over.source,v.base.over.sourceReduced,v.local_iso,
    u.synced.blow b w (u.size.proper b).manifold c f e v,
    v.base.over.proper.isCompact_preimage u.subsetCompact,?_⟩
  have a : φ.val.base ⁻¹' I ∩ large U n ⊆ φ.val.base ⁻¹' (I ∩ large P n) :=
    fun _ h => ⟨h.1,large_above v.base.over t.inside h.2⟩
  refine a.trans ((v.cover_target u.hits).trans (image_mono ?_))
  intro x hx
  change α.ideal.embed.val.base (g.val.base x) ∈ K at hx
  rw [map_comp _ _ e] at hx
  exact hx

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
