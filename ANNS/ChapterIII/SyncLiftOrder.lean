module

public import ANNS.ChapterIII.SyncLink

/-! # ANNS III.2.71–72. An entire ordered comparison lifts from the lower spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1840000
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
variable {C : LiftRule.Comparison D}

/-- Decompose a lift by the shape of the lower route. The equalities
retain the actual maps, so the two halves need no reparametrization. -/
def Lifts.View (D : LiftRule) : {R T P U : LocRingSpC} → {π : T ⟶ R} → {φ : U ⟶ P} →
    {k d : ℕ} → D.Data R P → D.Data T U → Route π k → Route φ d → Prop
  | _,_,_,_,_,_,_,_,_,_,_,@Route.chart _ _ _ _ => True
  | R,_,_,_,π,_,k,_,x,x₁,r,@Route.blow _ _ _ _ f =>
    ∃ (Z : Set R.space) (c : Stage π Z), D.blow x x₁ c f ∧ k = 1 ∧ HEq r (Route.blow c)
  | R,T,_,_,π,_,k,_,x,x₁,r,@Route.comp _ Q _ _ _ _ _ t u =>
    ∃ (S : LocRingSpC) (α : S ⟶ R) (β : T ⟶ S) (i j : ℕ)
      (y : D.Data S Q) (p : Route α i) (q : Route β j),
      Lifts D x y p t ∧ Lifts D y x₁ q u ∧ π = β ≫ α ∧ k = i+j ∧ HEq r (p.comp q)

theorem Lifts.view (p : Lifts D x x₁ r t) : Lifts.View D x x₁ r t := by
  cases p with
  | chart => exact trivial
  | blow h => exact ⟨_,_,h,rfl,HEq.rfl⟩
  | comp u v => exact ⟨_,_,_,_,_,_,_,_,u,v,rfl,rfl,HEq.rfl⟩

theorem LiftRule.Comparison.lift (C : LiftRule.Comparison D) (w : Together b t u) :
    ∀ {R S T L : LocRingSpC} {π : T ⟶ R} {ρ : L ⟶ S} {k l : ℕ}
      {r : Route π k} {s : Route ρ l} {x : D.Data R P} {y : D.Data S Q}
      {x₁ : D.Data T U} {y₁ : D.Data L V} {a : Pairs R S},
      Lifts D x x₁ r t → Lifts D y y₁ s u → C.link x y a b →
      Together a r s ∧ C.link x₁ y₁ (a.carry π ρ) (b.carry φ ψ) := by
  induction w with
  | apart h f =>
    intro R S T L π ρ k l r s x y x₁ y₁ a m n p
    obtain ⟨o,q⟩ := m.left p h
    obtain ⟨d,t⟩ := n.right q f
    exact ⟨.apart o d,t⟩
  | apartRev h f =>
    intro R S T L π ρ k l r s x y x₁ y₁ a m n p
    obtain ⟨o,q⟩ := n.right p h
    obtain ⟨d,t⟩ := m.left q f
    exact ⟨.apartRev o d,t⟩
  | blow c d f =>
    intro R S T L π ρ k l r s x y x₁ y₁ a m n p
    obtain ⟨_,c₀,h,rfl,v₀⟩ := m.view
    obtain rfl := eq_of_heq v₀
    obtain ⟨_,d₀,j,rfl,v₁⟩ := n.view
    obtain rfl := eq_of_heq v₁
    obtain ⟨t,v⟩ := C.both p h j f
    exact ⟨.blow c₀ d₀ t,v⟩
  | comp _ _ ih it =>
    intro R S T L π ρ k l r s x y x₁ y₁ a m n p
    obtain ⟨_,_,_,_,_,_,_,_,i,j,rfl,rfl,r₀⟩ := m.view
    obtain rfl := eq_of_heq r₀
    obtain ⟨_,_,_,_,_,_,_,_,f,g,rfl,rfl,r₁⟩ := n.view
    obtain rfl := eq_of_heq r₁
    obtain ⟨v,q⟩ := ih i f p
    obtain ⟨d,t⟩ := it j g q
    rw [← Pairs.carry_comp,← Pairs.carry_comp]
    exact ⟨.comp v d,t⟩
  | first h _ ih =>
    intro R S T L π ρ k l r s x y x₁ y₁ a m n p
    obtain ⟨_,_,_,_,_,_,_,_,i,j,rfl,rfl,r₀⟩ := m.view
    obtain rfl := eq_of_heq r₀
    obtain ⟨v,q⟩ := i.left p h
    obtain ⟨d,t⟩ := ih j n q
    rw [Pairs.carry,Pairs.carry,← Pairs.left_comp,← Pairs.left_comp]
    exact ⟨.first v d,t⟩
  | second h _ ih =>
    intro R S T L π ρ k l r s x y x₁ y₁ a m n p
    obtain ⟨_,_,_,_,_,_,_,_,i,j,rfl,rfl,r₁⟩ := n.view
    obtain rfl := eq_of_heq r₁
    obtain ⟨v,q⟩ := i.right p h
    obtain ⟨d,t⟩ := ih m j q
    rw [Pairs.carry,Pairs.carry,← Pairs.right_comp,← Pairs.right_comp]
    exact ⟨.second v d,t⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
