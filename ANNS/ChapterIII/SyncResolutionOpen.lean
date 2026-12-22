module

public import ANNS.ChapterIII.SyncResolutionCharts

/-! # ANNS III.2.71–72. Comparing each local history to the same global modification -/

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
variable {u₀ : Sequence P U} {v₀ : Sequence Q V}
    {u₂ : Sequence U X} {v₂ : Sequence V Y}
attribute [local instance] LocalBlowups.Chart.opened
variable {T₀ : Compacts R.space → LocRingSpC} {p₀ : ∀ c, Sequence R (T₀ c)}
    {M₁ : Compacts R.space → LocalBlowups.Chart (singular R)}
variable {C₀ : LocalBlowups.Chart Z}

theorem compare_on_subset {σ : L ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
    (b : Square C₀.incl C₀.proj π) (d : Square C₀.incl C₀.proj σ)
    (t : range i.val.base ⊆ (C₀.region : Set R.space)) : Nonempty ((SharedOpen.diagonal i).Above π σ) := by
  obtain ⟨j,hj,e⟩ := sub_open i C₀.incl t
  obtain ⟨N,q,⟨s⟩⟩ := inverse_image j C₀.proj
  have l := nested b s
  have r := nested d s
  rw [e] at l r
  exact ⟨⟨N,q,l,r⟩⟩

theorem full_agreement (a : CompactCharts (fun c => (p₀ c).proj) M₁)
    (v : Restricts π M₁) (c : Compacts R.space) (i : G ⟶ R)
    [hi : LocallyRingedSpace.IsOpenImmersion i.val] (f : range i.val.base ⊆ (c : Set R.space)) :
    Nonempty ((SharedOpen.diagonal i).Above π (p₀ c).proj) := by
  obtain ⟨b⟩ := v c
  obtain ⟨d⟩ := a.square c
  exact compare_on_subset b d ((interior_maximal f hi.base_open.isOpen_range).trans (a.region c).ge)

theorem glue_runs (h : IsComplexSpace R) (hr : Reduced R)
    (v : ∀ c : Compacts R.space, ResolutionRun (p₀ c) c) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Desingularization π ∧ LogModification (singularIdeal R) π ∧
      ∀ (c : Compacts R.space) (G : LocRingSpC) (i : G ⟶ R)
        [LocallyRingedSpace.IsOpenImmersion i.val], range i.val.base ⊆ (c : Set R.space) →
          Nonempty ((SharedOpen.diagonal i).Above π (p₀ c).proj) := by
  obtain ⟨M,a,b⟩ := resolution_charts h hr v
  obtain ⟨T,π,x,y,e⟩ := a.compatible.log_singular h hr (a.covers h) b
  exact ⟨T,π,y,x,fun c _ i _ => full_agreement (p₀ := p₀) a e c i⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
