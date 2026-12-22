module

public import ANNS.ChapterIII.SyncDetached

/-! # ANNS III.2.71–72. Matching two finite histories with unequal numbers of stages -/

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
variable {R S T L G N Q P : LocRingSpC} {n m k d l : ℕ} {ι σ : Type}
variable {π : T ⟶ R} {ρ : L ⟶ S} {τ : N ⟶ T} {θ : Q ⟶ L}
variable {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ T} {g : G ⟶ L} {q : P ⟶ G}
variable {Z K U : Set R.space} {W E V : Set S.space} {X : Set T.space} {Y : Set L.space}
variable {A M : FiniteIdeal R} {B H₁ : FiniteIdeal S} {C : FiniteIdeal T} {D : FiniteIdeal L}
variable {r : Route π k} {s : Route ρ l} {t : Route τ d} {u : Route θ m}
variable {F : ι → Set R.space} {H : ι → Set S.space}
variable {a : Pairs R S}

/-- A common order on two finite histories. A whole segment may be
skipped on either side if it has no centers over their common charts.
The lengths, the compact sets and the ambient spaces need not agree. -/
inductive Together : {R S T L : LocRingSpC} → {π : T ⟶ R} → {ρ : L ⟶ S} →
    {k l : ℕ} → Pairs R S → Route π k → Route ρ l → Prop
  | apart {R S T L : LocRingSpC} {π : T ⟶ R} {ρ : L ⟶ S}
      {k l : ℕ} {a : Pairs R S} {r : Route π k} {s : Route ρ l}
      (v : Detached a r) (w : Detached (a.left π).flip s) : Together a r s
  | apartRev {R S T L : LocRingSpC} {π : T ⟶ R} {ρ : L ⟶ S}
      {k l : ℕ} {a : Pairs R S} {r : Route π k} {s : Route ρ l}
      (w : Detached a.flip s) (v : Detached (a.right ρ) r) : Together a r s
  | blow {R S T L : LocRingSpC} {π : T ⟶ R} {ρ : L ⟶ S} {a : Pairs R S}
      {Z : Set R.space} {W : Set S.space} (b : Stage π Z) (c : Stage ρ W)
      (v : a.Fixed Z W) : Together a (.blow b) (.blow c)
  | comp {R S T L : LocRingSpC} {π : T ⟶ R} {ρ : L ⟶ S}
      {k l : ℕ} {a : Pairs R S} {r : Route π k} {s : Route ρ l}
      {N Q : LocRingSpC} {τ : N ⟶ T} {θ : Q ⟶ L} {d m : ℕ}
      {t : Route τ d} {u : Route θ m} (p : Together a r s) (q : Together (a.carry π ρ) t u) :
      Together a (r.comp t) (s.comp u)
  | first {R S T L : LocRingSpC} {π : T ⟶ R} {ρ : L ⟶ S}
      {k l : ℕ} {a : Pairs R S} {r : Route π k} {s : Route ρ l}
      {N : LocRingSpC} {τ : N ⟶ T} {d : ℕ} {t : Route τ d}
      (v : Detached a r) (p : Together (a.left π) t s) : Together a (r.comp t) s
  | second {R S T L : LocRingSpC} {π : T ⟶ R} {ρ : L ⟶ S}
      {k l : ℕ} {a : Pairs R S} {r : Route π k} {s : Route ρ l}
      {Q : LocRingSpC} {θ : Q ⟶ L} {m : ℕ} {u : Route θ m}
      (w : Detached a.flip s) (p : Together (a.right ρ) r u) : Together a r (s.comp u)

namespace Together

theorem charts (a : Pairs R S) (π : T ⟶ R) (ρ : L ⟶ S)
    [LocallyRingedSpace.IsOpenImmersion π.val] [LocallyRingedSpace.IsOpenImmersion ρ.val] :
    Together a (.chart π) (.chart ρ) := .apart trivial trivial

theorem flip (x : Together a r s) : Together a.flip s r := by
  induction x with
  | apart v w => exact .apartRev v w
  | apartRev w v => exact .apart w v
  | blow b c v => exact .blow c b v.flip
  | comp _ _ ih it => exact .comp ih it
  | first v _ ih => exact .second v ih
  | second v _ ih => exact .first v ih

theorem generated (x : Together a r s) (e : a.Generated) (h : IsComplexManifold S) :
    (a.carry π ρ).Generated := by
  induction x with
  | apart v w => exact w.right (v.left e)
  | apartRev w v => exact v.left (w.right e)
  | blow b c v => exact e.blow h b c v
  | @comp _ _ _ _ _ _ _ _ _ _ s _ _ _ _ _ _ _ _ p q ih it =>
    rw [← Pairs.carry_comp]
    exact it (ih e h) (s.manifold h)
  | first v p ih =>
    rw [Pairs.carry,← Pairs.left_comp]
    exact ih (v.left e) h
  | @second _ _ _ _ _ _ _ _ _ _ s _ _ _ _ w p ih =>
    rw [Pairs.carry,← Pairs.right_comp]
    exact ih (w.right e) (s.manifold h)

end Together

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
