module

public import ANNS.ChapterIII.SyncDescentChart

/-! # ANNS III.2.71–72. Realizing the saturated ambient center on the target -/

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

theorem SheetPresentation.stage (u : Cover Γ α.ideal n K α.proj I)
    (b : Stage π Z) (r : Z ⊆ locus α.ideal.ideal 2) (w : Γ.Fixed Z) :
    ∃ (U : LocRingSpC) (φ : U ⟶ P) (F : Set P.space)
      (g : (α.ideal.properTransform b).carrierSpace ⟶ α.ideal.carrierSpace)
      (q : (α.ideal.properTransform b).carrierSpace ⟶ U),
      α.Center Z F ∧ g ≫ α.ideal.embed = (α.ideal.properTransform b).embed ≫ π ∧
        OpenSheets.Lift α.proj φ g F q := by
  have j := r.trans ((locus_anti α.ideal.ideal (by decide : 1 ≤ 2)).trans (locus_one _).le)
  obtain ⟨g,e,v⟩ := α.ideal.proper_stage u.size.manifold b j (u.size.center_dense r)
  have s : α.proj.val.base '' (α.ideal.embed.val.base ⁻¹' Z) ⊆ large P n := by
    rw [image_subset_iff,← u.size.high_eq u.sheets]
    exact preimage_mono r
  rw [← u.synced.saturated w r] at v
  obtain ⟨U,φ,q,k⟩ := u.sheets.descend_stage u.target u.reduced
    (large_closed u.target u.reduced n) (large_dense u.target u.reduced n)
    α.covers s v
  exact ⟨U,φ,_,g,q,⟨s,u.synced.saturated w r⟩,e,k⟩

theorem SheetPresentation.covers_above {g : A₁.carrierSpace ⟶ α.ideal.carrierSpace}
    (t : F ⊆ large P n) (v : OpenSheets.Lift α.proj φ g F p₁) :
    large U n ⊆ range p₁.val.base := by
  intro y hy
  obtain ⟨x,hx⟩ := α.covers (large_above v.base.over t hy)
  obtain ⟨z,_,e⟩ := v.point (o := y) hx
  exact ⟨z,e⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
