module

public import ANNS.ChapterIII.SyncResolutionOpen

/-! # ANNS III.2.71–72. One modification with an ordered atlas of its blowup stages -/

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

/-- Every compact target has a chosen history. The histories represent
the very same global map over every open they retain. -/
structure ResolutionAtlas (π : T ⟶ R) where
  log : LogModification (singularIdeal R) π
  space : Compacts R.space → LocRingSpC
  seq : ∀ c, Sequence R (space c)
  run : ∀ c, ResolutionRun (seq c) c
  full : ∀ (c : Compacts R.space) (G : LocRingSpC) (i : G ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val], range i.val.base ⊆ (c : Set R.space) →
      Nonempty ((SharedOpen.diagonal i).Above π (seq c).proj)

namespace ResolutionAtlas

theorem compare (a : ResolutionAtlas π) {c d : Compacts R.space} {w : SharedOpen R R}
    (u : w.FitsIn c d) : Stagewise w (a.seq c).route (a.seq d).route :=
  ((a.run c).compare (a.run d) u).2

theorem compatible (a : ResolutionAtlas π) (c d : Compacts R.space) (i : G ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] (u : range i.val.base ⊆ (c : Set R.space))
    (v : range i.val.base ⊆ (d : Set R.space)) :
    List.Forall₂ (Event.Agrees (SharedOpen.diagonal i))
      (Event.view i (events (a.seq c).route)) (Event.view i (events (a.seq d).route)) :=
  a.compare (w := SharedOpen.diagonal i) ⟨u,v⟩

theorem finite (a : ResolutionAtlas π) (c : Compacts R.space) (i : G ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] (u : range i.val.base ⊆ (c : Set R.space)) :
    ∃ (J : LocRingSpC) (q : J ⟶ G), Nonempty (Square i q π) ∧
      Nonempty (Square i q (a.seq c).proj) ∧ Steps q (singular G) (a.seq c).length ∧
      LogResolution (singularIdeal G) q := by
  have m := a.log.modification
  obtain ⟨x,y⟩ := (a.run c).control m.target
  obtain ⟨J,q,⟨s⟩,t⟩ := y.steps x m.target m.targetReduced u
  obtain ⟨e⟩ := a.full c G i u
  obtain ⟨r⟩ := SharedOpen.exchange (i := i) s e.flip
  rw [SingularLocus.preimage_open] at t
  have l := a.log.pull r
  rw [singular_ideal_pull] at l
  exact ⟨J,q,⟨r⟩,⟨s⟩,t,l.smooth,⟨_,by rw [singular_support l.modification.target]; exact t⟩,
    l.modification,l.principal⟩

end ResolutionAtlas

theorem ordered_resolution (h : IsComplexSpace R) (hr : Reduced R) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Desingularization π ∧ Nonempty (ResolutionAtlas π) := by
  choose F p v using fun c : Compacts R.space => ResolutionRun.build h hr c.isCompact
  obtain ⟨T,π,y,x,e⟩ := glue_runs (p₀ := p) h hr v
  exact ⟨T,π,y,⟨x,F,p,v,e⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
