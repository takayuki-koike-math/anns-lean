module

public import ANNS.ChapterIII.SyncBinding

/-! # ANNS III.2.71–72. Preservation of the whole target and of empty final cosupport -/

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
variable {D : LiftRule} {x : D.Data R P} {y : D.Data S Q}
    {x₁ : D.Data T U} {y₁ : D.Data L V}
variable {p : Problem R} {q : Problem P} {A₁ : FiniteIdeal T} {B₁ : FiniteIdeal U}
    {A₂ : FiniteIdeal N} {B₂ : FiniteIdeal X}
    {r₁ : Route τ n} {t₁ : Route ξ e} {i₀ j₀ : ℕ}
variable {E₀ : Binding D}

theorem Problem.up_chart (p : Problem R) (π : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion π.val] :
    p.up (.chart π) (p.ideal.pull π) =
      ⟨p.family.carry π,OpenRestriction.manifold π p.manifold,π.val.base ⁻¹' p.boundary,
        π.val.base ⁻¹' p.target,p.ideal.pull π⟩ := by
  unfold up
  rw [Route.boundary_chart]

theorem Problem.up_blow (p : Problem R) (c : Stage π Z) (A₁ : FiniteIdeal T) :
    p.up (.blow c) A₁ =
      ⟨p.family.carry π,RegularCenter.manifold p.manifold c,π.val.base ⁻¹' (p.boundary ∪ Z),
        π.val.base ⁻¹' p.target,A₁⟩ := by
  unfold up
  rw [Route.boundary_blow]

theorem Binding.Transfers.resolve (g : E₀.Transfers i₀ j₀) (h : E₀.holds x p q)
    (z : Labelled P q.boundary) (v : History q.family q.manifold q.boundary q.target t)
    (e : t.Ends q.ideal j₀ ∅) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k) (x₁ : D.Data T U),
      Lifts D x x₁ r t ∧ r.Ends p.ideal i₀ ∅ ∧
        History p.family p.manifold p.boundary p.target r := by
  obtain ⟨B₁,u,c⟩ := e
  obtain ⟨T,π,k,r,x₁,A₁,d,w,y⟩ := g.lift (t := t) (B₁ := B₁) h z (show q.Valid j₀ t B₁ from ⟨v,u⟩)
  exact ⟨T,π,k,r,x₁,d,⟨A₁,w.follow,g.finish (p := p.up r A₁) (q := q.up t B₁) y c⟩,w.history⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
