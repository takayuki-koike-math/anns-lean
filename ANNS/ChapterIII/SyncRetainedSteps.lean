module

public import ANNS.ChapterIII.SyncCompactFamily
public import ANNS.ChapterIII.LocalBlowGlobal

/-! # ANNS III.2.71–72. Restriction to a retained open preserves the number of stages -/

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

theorem route_source (r : Route π k) (h : IsComplexSpace R) (hr : Reduced R) :
    IsComplexSpace T ∧ Reduced T := by
  induction r with
  | chart j => exact ⟨space_out j h,ReducedFunctions.reduced_open j hr⟩
  | blow b => exact ⟨b.over.source,b.over.sourceReduced⟩
  | comp r t ih it => exact it (ih h hr).1 (ih h hr).2

/-- Over an open retained at each chart change, every chart contributes
an identity morphism. The resulting map has all the required fibers. -/
theorem Within.steps (v : Within r Z) (x : Retains r K)
    (h : IsComplexSpace R) (hr : Reduced R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (f : range i.val.base ⊆ K) :
    ∃ (J : LocRingSpC) (q : J ⟶ G), Nonempty (Square i q π) ∧
      Steps q (i.val.base ⁻¹' Z) k := by
  induction r generalizing G with
  | chart j =>
    exact ⟨G,𝟙 _,SharedOpen.factor i j (f.trans x),
      Steps.identity (space_out i h) (ReducedFunctions.reduced_open i hr) _⟩
  | blow b =>
    obtain ⟨J,q,⟨s⟩⟩ := inverse_image i _
    exact ⟨J,q,⟨s⟩,.single (stage_pull s b) (preimage_mono v)⟩
  | @comp R T N π τ k l r t ih it =>
    obtain ⟨J,q,⟨s⟩,a⟩ := ih v.1 x.1 h hr f
    obtain ⟨u,b⟩ := route_source r h hr
    obtain ⟨L,p,⟨d⟩,c⟩ := it v.2 x.2 u b (s.full.le.trans (preimage_mono f))
    refine ⟨L,p ≫ q,⟨s.compose d⟩,a.comp (c.enlarge ?_)⟩
    intro y hy
    change i.val.base (q.val.base y) ∈ Z
    rw [← s.point]
    exact hy

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
