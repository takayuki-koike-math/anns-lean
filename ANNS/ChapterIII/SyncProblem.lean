module

public import ANNS.ChapterIII.SyncSliceCall

/-! # ANNS III.2.71–72. Passing a marked problem and its target through a cut of the sequence -/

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

/-- Information to be transported through one stage. The number
marking the ideal stays constant along a sequence. -/
structure Problem (R : LocRingSpC) where
  family : Comparisons R
  manifold : IsComplexManifold R
  boundary : Set R.space
  target : Set R.space
  ideal : FiniteIdeal R

variable {p : Problem R} {q : Problem P} {A₁ : FiniteIdeal T} {B₁ : FiniteIdeal U}
    {A₂ : FiniteIdeal N} {B₂ : FiniteIdeal X}
    {r₁ : Route τ n} {t₁ : Route ξ e} {i₀ j₀ : ℕ}

namespace Problem

def up (p : Problem R) (r : Route π k) (A₁ : FiniteIdeal T) : Problem T :=
  ⟨p.family.carry π,r.manifold p.manifold,r.boundary p.manifold p.boundary,
    π.val.base ⁻¹' p.target,A₁⟩

theorem up_comp (r : Route π k) (r₁ : Route τ n) (A₁ : FiniteIdeal T) :
    p.up (r.comp r₁) A₂ = (p.up r A₁).up r₁ A₂ := by
  unfold up
  simp only [Route.boundary_comp,Comparisons.carry_comp]
  rfl

structure Valid (p : Problem R) (m : ℕ) (r : Route π k) (A₁ : FiniteIdeal T) : Prop where
  history : History p.family p.manifold p.boundary p.target r
  follow : r.Follow p.ideal m A₁

theorem Valid.comp (u : p.Valid m r A₁) (v : (p.up r A₁).Valid m r₁ A₂) :
    p.Valid m (r.comp r₁) A₂ :=
  ⟨u.history.comp v.history,u.follow.comp v.follow⟩

theorem Valid.split (u : p.Valid m (r.comp r₁) A₂) :
    ∃ A₁, p.Valid m r A₁ ∧ (p.up r A₁).Valid m r₁ A₂ := by
  obtain ⟨A₁,h,t⟩ := u.follow
  obtain ⟨e,f,g⟩ := u.history
  exact ⟨A₁,⟨⟨e.1,f.1,g.1⟩,h⟩,⟨⟨e.2,f.2,g.2⟩,t⟩⟩

theorem Valid.labelled (u : p.Valid m r A₁) (z : Labelled R p.boundary) :
    Labelled T (p.up r A₁).boundary := by
  induction r with
  | chart i =>
    change Labelled _ ((Route.chart i).boundary _ _)
    rw [Route.boundary_chart]
    exact z.pull i
  | blow b =>
    change Labelled _ ((Route.blow b).boundary _ _)
    rw [Route.boundary_blow]
    exact z.next b u.history.fits
  | comp r s ih it =>
    obtain ⟨D,h,t⟩ := u.split
    rw [up_comp r s D]
    exact it t (ih h z)

end Problem

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
