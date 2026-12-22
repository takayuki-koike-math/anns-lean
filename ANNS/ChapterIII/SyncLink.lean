module

public import ANNS.ChapterIII.SyncLift

/-! # ANNS III.2.71–72. Local compatibility conditions for lifting a common ordering -/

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

/-- Closedness under the three local operations needed to transfer a
comparison. The links may contain geometric hypotheses on both states. -/
structure LiftRule.Comparison (D : LiftRule) where
  link : {R S P Q : LocRingSpC} → D.Data R P → D.Data S Q → Pairs R S → Pairs P Q → Prop
  flip : ∀ {R S P Q : LocRingSpC} {x : D.Data R P} {y : D.Data S Q}
    {a : Pairs R S} {b : Pairs P Q}, link x y a b → link y x a.flip b.flip
  chart : ∀ {R S T P Q U : LocRingSpC} {x : D.Data R P} {y : D.Data S Q}
    {x₁ : D.Data T U} {π : T ⟶ R} {φ : U ⟶ P} {a : Pairs R S} {b : Pairs P Q}
    [LocallyRingedSpace.IsOpenImmersion π.val] [LocallyRingedSpace.IsOpenImmersion φ.val],
    link x y a b → D.chart x x₁ π φ → link x₁ y (a.left π) (b.left φ)
  skip : ∀ {R S T P Q U : LocRingSpC} {x : D.Data R P} {y : D.Data S Q}
    {x₁ : D.Data T U} {π : T ⟶ R} {φ : U ⟶ P} {a : Pairs R S} {b : Pairs P Q}
    {Z : Set R.space} {F : Set P.space} {c : Stage π Z} {f : Stage φ F},
    link x y a b → D.blow x x₁ c f → b.Fixed F ∅ →
    a.Fixed Z ∅ ∧ link x₁ y (a.left π) (b.left φ)
  both : ∀ {R S T L P Q U V : LocRingSpC} {x : D.Data R P} {y : D.Data S Q}
    {x₁ : D.Data T U} {y₁ : D.Data L V} {π : T ⟶ R} {ρ : L ⟶ S}
    {φ : U ⟶ P} {ψ : V ⟶ Q} {a : Pairs R S} {b : Pairs P Q}
    {Z : Set R.space} {W : Set S.space} {F : Set P.space} {H : Set Q.space}
    {c : Stage π Z} {f : Stage φ F} {g : Stage ρ W} {j : Stage ψ H},
    link x y a b → D.blow x x₁ c f → D.blow y y₁ g j → b.Fixed F H →
    a.Fixed Z W ∧ link x₁ y₁ (a.carry π ρ) (b.carry φ ψ)

variable {C : LiftRule.Comparison D}

theorem Lifts.left (v : Lifts D x x₁ r t) (l : C.link x y a b) (e : Detached b t) :
    Detached a r ∧ C.link x₁ y (a.left π) (b.left φ) := by
  induction v with
  | chart u => exact ⟨trivial,C.chart l u⟩
  | blow h => exact C.skip l h e
  | comp w u ih it =>
    obtain ⟨d,h⟩ := ih l e.1
    obtain ⟨f,p⟩ := it h e.2
    rw [← Pairs.left_comp,← Pairs.left_comp]
    exact ⟨⟨d,f⟩,p⟩

theorem Lifts.right (v : Lifts D y y₁ s u) (l : C.link x y a b) (e : Detached b.flip u) :
    Detached a.flip s ∧ C.link x y₁ (a.right ρ) (b.right ψ) := by
  obtain ⟨d,g⟩ := v.left (C.flip l) e
  exact ⟨d,C.flip g⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
