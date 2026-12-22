module

public import ANNS.ChapterIII.SyncEmbeddingRun

/-! # ANNS III.2.71–72. Control of all centers of a descended smoothing -/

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

theorem Within.singular_above (x : Within r Z) (v : singular R ⊆ Z) :
    singular T ⊆ π.val.base ⁻¹' Z := by
  induction r with
  | chart i => exact (SingularLocus.preimage_open i).ge.trans (preimage_mono v)
  | @blow R T π F b =>
    intro y h
    by_cases g : π.val.base y ∈ F
    · exact x g
    exact v ((Monomial.LocalCrossing.singular_off b.over g).mp h)
  | comp r t ih it => exact it x.2 (ih x.1 v)

theorem EmbeddingDrop.singular_above (v : EmbeddingDrop n φ I) :
    singular U ⊆ φ.val.base ⁻¹' singular P := by
  obtain ⟨_,_,_,h⟩ := v.route
  exact (h.mono inter_subset_left).singular_above Subset.rfl

theorem EmbeddingRun.route (v : EmbeddingRun n φ I) :
    IsComplexManifold U ∧ ∃ (k : ℕ) (r : Route φ k), Retains r I ∧ Within r (singular P) := by
  induction n generalizing P with
  | zero =>
    obtain ⟨_,hj,x,m⟩ := v
    exact ⟨m,_,.chart φ,x,trivial⟩
  | succ n ih =>
    obtain ⟨_,_,_,_,rfl,u,t⟩ := v
    obtain ⟨_,r,x,y⟩ := u.route
    obtain ⟨m,_,s,a,b⟩ := ih t
    exact ⟨m,_,r.comp s,⟨x,a⟩,y.mono inter_subset_left,b.mono u.singular_above⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
