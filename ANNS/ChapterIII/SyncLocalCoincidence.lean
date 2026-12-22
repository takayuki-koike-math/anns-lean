module

public import ANNS.ChapterIII.SyncStableLimits
public import ANNS.ChapterIII.BlowupGluingExistence

/-! # ANNS III.2.71–72. From local full identifications to global isomorphisms -/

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
variable {xs ys : List (ℚ × Event R)} {a₀ b₀ : Event R} {d₀ : ℚ}
    {D₀ : CompactExhaustion R.space} {atlas : ResolutionAtlas π}
variable {as₀ bs₀ cs₀ : List (Event R)}
variable {u v w₀ : Vertex R}
variable {σ : L ⟶ R} {ψ₀ : S ⟶ R} {q₀ : J ⟶ G}
variable {A₀ B₀ C₀ : LowerSet ℚ}
attribute [local instance] LocalBlowups.Chart.opened
variable {τ₀ : L ⟶ T} {p₁ : N ⟶ J}
    {x : AtCut D₀ atlas B₀ u} {y : AtCut D₀ atlas C₀ v}

/-- Full coincidence on an open neighborhood of every base point. -/
def EqualNear (π : T ⟶ R) (σ : L ⟶ R) : Prop :=
  ∀ x : R.space, ∃ (G : LocRingSpC) (i : G ⟶ R) (_ : LocallyRingedSpace.IsOpenImmersion i.val),
    x ∈ range i.val.base ∧ Coincide i π σ

namespace EqualNear

theorem symm (a : EqualNear π σ) : EqualNear σ π := by
  intro x
  obtain ⟨G,i,hi,u,d⟩ := a x
  exact ⟨G,i,hi,u,d.symm⟩

theorem lift (a : EqualNear π σ) (h : IsComplexSpace T) (hr : Reduced T)
    (s : Over σ K) (d : Dense (π.val.base ⁻¹' Kᶜ)) : ∃! f : T ⟶ L, f ≫ σ = π := by
  apply lift_local s h hr d
  intro y
  obtain ⟨G,i,hi,m,c⟩ := a (π.val.base y)
  obtain ⟨J,q,⟨e⟩⟩ := inverse_image i π
  obtain ⟨b⟩ := c.exchange e
  exact ⟨J,e.lift,b.lift,e.immersion,e.above m,b.comm.trans e.comm.symm⟩

theorem iso (a : EqualNear π σ) (p : Over π Z) (s : Over σ K)
    (d : Dense (π.val.base ⁻¹' Kᶜ)) (g : Dense (σ.val.base ⁻¹' Zᶜ)) :
    ∃ e : T ≅ L, e.hom ≫ σ = π ∧ e.inv ≫ π = σ := by
  obtain ⟨f,b,_⟩ := a.lift p.source p.sourceReduced s d
  obtain ⟨u,v,_⟩ := a.symm.lift s.source s.sourceReduced p g
  refine ⟨⟨f,u,?_,?_⟩,b,v⟩
  · exact unique_over p p.source p.sourceReduced p.dense
      (by rw [Category.assoc,v,b]) (Category.id_comp _)
  exact unique_over s s.source s.sourceReduced s.dense
    (by rw [Category.assoc,b,v]) (Category.id_comp _)

end EqualNear

theorem stage_of_iso (b : Stage σ K) (e : T ≅ L) (h : e.hom ≫ σ = π) : Stage π K := by
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val := iso_open (Iso.refl R)
  let c : Square (𝟙 R) π σ :=
    ⟨e.hom,iso_open e,by rw [h,Category.comp_id],by
      ext z
      exact ⟨fun _ => ⟨σ.val.base z,rfl⟩,fun _ => (underlyingHomeo e).surjective z⟩⟩
  exact stage_pull c b

theorem stage_empty (h : IsComplexSpace R) (hr : Reduced R) : Stage (𝟙 R) ∅ := by
  have u : Resolution.Smooth R ∅ :=
    ⟨(identity_over h hr).analytic,fun _ m => (notMem_empty _ m).elim⟩
  obtain ⟨T,π,b,c,_⟩ := StrictBlowup.Gluing.stage h hr u (identity_over h hr).downstairs
  obtain ⟨e,rfl⟩ := iso_of_empty c
  exact stage_of_iso b e.symm e.inv_hom_id

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
