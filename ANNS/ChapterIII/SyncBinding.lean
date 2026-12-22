module

public import ANNS.ChapterIII.SyncProblem

/-! # ANNS III.2.71–72. Lifting a controlled sequence using its two elementary operations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000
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

/-- The comparison between the two current marked problems can carry
the extra data needed to continue the construction at a later stage. -/
structure Binding (D : LiftRule) where
  holds : {R P : LocRingSpC} → D.Data R P → Problem R → Problem P → Prop

namespace Binding

variable {E₀ : Binding D}

def Realizes (E₀ : Binding D) (n : ℕ) (x : D.Data R P) (p : Problem R) (q : Problem P)
    (t : Route φ d) (B₁ : FiniteIdeal U) : Prop :=
  ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k)
    (x₁ : D.Data T U) (A₁ : FiniteIdeal T), Lifts D x x₁ r t ∧
      p.Valid n r A₁ ∧ E₀.holds x₁ (p.up r A₁) (q.up t B₁)

structure Transfers (E₀ : Binding D) (i₀ j₀ : ℕ) : Prop where
  chart : ∀ {R P U : LocRingSpC} {x : D.Data R P} {p : Problem R} {q : Problem P}
    {φ : U ⟶ P} [LocallyRingedSpace.IsOpenImmersion φ.val],
    E₀.holds x p q → Labelled P q.boundary → q.target ⊆ range φ.val.base →
    Realizes E₀ i₀ x p q (.chart φ) (q.ideal.pull φ)
  blow : ∀ {R P U : LocRingSpC} {x : D.Data R P} {p : Problem R} {q : Problem P}
    {φ : U ⟶ P} {F : Set P.space} (b : Stage φ F)
    (v : AlongCenter q.ideal.ideal F j₀), E₀.holds x p q → Labelled P q.boundary →
    Respects P q.boundary F → q.family.Fixed F →
    Realizes E₀ i₀ x p q (.blow b) (q.ideal.up b v)
  finish : ∀ {R P : LocRingSpC} {x : D.Data R P} {p : Problem R} {q : Problem P},
    E₀.holds x p q → locus q.ideal.ideal j₀ = ∅ → locus p.ideal.ideal i₀ = ∅

theorem Transfers.lift (u : E₀.Transfers i₀ j₀) (h : E₀.holds x p q)
    (z : Labelled P q.boundary) (v : q.Valid j₀ t B₁) : E₀.Realizes i₀ x p q t B₁ := by
  induction t generalizing R with
  | chart φ =>
    rw [show B₁ = q.ideal.pull φ from v.follow]
    exact u.chart h z v.history.retains
  | blow b =>
    obtain ⟨w,e⟩ := v.follow
    rw [e]
    exact u.blow b w h z v.history.fits v.history.invariant
  | comp t r ih it =>
    obtain ⟨B,g,m⟩ := v.split
    obtain ⟨T,π,k,s,x₁,A₁,f,l,c⟩ := ih h z g
    obtain ⟨N,τ,n,w,x₂,A₂,a,e₁,c₁⟩ := it c (g.labelled z) m
    refine ⟨N,τ ≫ π,k+n,s.comp w,x₂,A₂,.comp f a,l.comp e₁,?_⟩
    rw [Problem.up_comp s w A₁,Problem.up_comp t r B]
    exact c₁

end Binding

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
