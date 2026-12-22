module

public import ANNS.ChapterIII.SyncCenterImage

/-! # ANNS III.2.71–72. Compatibility of the unprojected centers on the fixed intermediate space -/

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
variable {p : N ⟶ P} {j₀ : P ⟶ R} {A₂ B₂ : Set T.space}

/-- The subset A is the full center in the i-chart of the global
intermediate space, transported from the indicated occurrence. -/
def Presents (π : T ⟶ R) (i : G ⟶ R) (a : Event R) (A : Set T.space) : Prop :=
  ∃ (J : LocRingSpC) (q : J ⟶ G) (s : Square i q π) (t : Square i q a.proj),
    A = Presentation.image s t a.center

namespace Presents

theorem build [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : Coincide i π a₀.proj) : ∃ A, Presents π i a₀ A := by
  obtain ⟨J,q,s,t⟩ := h.some
  exact ⟨_,J,q,s,t,rfl⟩

theorem coincides [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : Presents π i a₀ A₂) : Coincide i π a₀.proj := by
  obtain ⟨J,q,s,t,_⟩ := h
  exact Coincide.of_pair s t

theorem projects (h : Presents π i a₀ A₂) :
    π.val.base '' A₂ = range i.val.base ∩ a₀.support := by
  obtain ⟨J,q,s,t,rfl⟩ := h
  exact Presentation.projects s t _

theorem pull (h : Presents π i a₀ A₂) (m : Over π Z)
    (d : Square j₀ p π) (e : Square j₀ p a₀.proj)
    (v : range j₀.val.base ⊆ range i.val.base) :
    d.lift.val.base ⁻¹' A₂ = e.lift.val.base ⁻¹' a₀.center := by
  obtain ⟨J,q,s,t,rfl⟩ := h
  exact Presentation.pull m d e s t v _

theorem agree [LocallyRingedSpace.IsOpenImmersion j₀.val]
    [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : Presents π i a₀ A₂) (g : Presents π i₂ b₀ B₂) (m : Over π Z)
    (c : range j₀.val.base ⊆ range i.val.base)
    (d : range j₀.val.base ⊆ range i₂.val.base)
    (l : Event.Agrees (SharedOpen.diagonal j₀) a₀ b₀)
    {z : T.space} (e : π.val.base z ∈ range j₀.val.base) :
    z ∈ A₂ ↔ z ∈ B₂ := by
  obtain ⟨s,t⟩ := l
  obtain ⟨u⟩ := (h.coincides.restrict c).symm.exchange s.first
  obtain ⟨y,rfl⟩ := u.above e
  have eq := (h.pull m u s.first c).trans (t.trans (g.pull m u s.second d).symm)
  exact Set.ext_iff.mp eq y

end Presents

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
