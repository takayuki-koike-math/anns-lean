module

public import ANNS.ChapterIII.SyncDimension

/-! # ANNS III.2.71–72. Recording the individual arrows in a lift of a finite sequence -/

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

/-- Data for transferring a sequence on P to a sequence on R.
Only the two elementary cases need geometric input. -/
structure LiftRule where
  Data : LocRingSpC → LocRingSpC → Type 1
  chart : {R T P U : LocRingSpC} → Data R P → Data T U → (T ⟶ R) → (U ⟶ P) → Prop
  blow : {R T P U : LocRingSpC} → {π : T ⟶ R} → {φ : U ⟶ P} →
    {Z : Set R.space} → {F : Set P.space} → Data R P → Data T U → Stage π Z → Stage φ F → Prop

/-- A lift retains the syntax of the actual lower route, including
individual open restrictions. The state at a cut is shared by both pieces. -/
inductive Lifts (D : LiftRule) : {R T P U : LocRingSpC} → {π : T ⟶ R} → {φ : U ⟶ P} →
    {k d : ℕ} → D.Data R P → D.Data T U → Route π k → Route φ d → Prop
  | chart {R T P U : LocRingSpC} {x : D.Data R P} {x₁ : D.Data T U}
      {π : T ⟶ R} {φ : U ⟶ P} [LocallyRingedSpace.IsOpenImmersion π.val]
      [LocallyRingedSpace.IsOpenImmersion φ.val] (v : D.chart x x₁ π φ) :
      Lifts D x x₁ (.chart π) (.chart φ)
  | blow {R T P U : LocRingSpC} {x : D.Data R P} {x₁ : D.Data T U}
      {π : T ⟶ R} {φ : U ⟶ P} {Z : Set R.space} {F : Set P.space}
      {c : Stage π Z} {f : Stage φ F} (v : D.blow x x₁ c f) :
      Lifts D x x₁ (.blow c) (.blow f)
  | comp {R T P U N X : LocRingSpC} {π : T ⟶ R} {φ : U ⟶ P}
      {τ : N ⟶ T} {ξ : X ⟶ U} {k d l e : ℕ}
      {x : D.Data R P} {x₁ : D.Data T U} {x₂ : D.Data N X}
      {r : Route π k} {t : Route φ d} {s : Route τ l} {u : Route ξ e}
      (h : Lifts D x x₁ r t) (g : Lifts D x₁ x₂ s u) :
      Lifts D x x₂ (r.comp s) (t.comp u)

variable {D : LiftRule} {x : D.Data R P} {y : D.Data S Q}
    {x₁ : D.Data T U} {y₁ : D.Data L V}

theorem Lifts.length (v : Lifts D x x₁ r t) : k = d := by
  induction v with
  | chart => rfl
  | blow => rfl
  | comp _ _ ih it => rw [ih,it]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
