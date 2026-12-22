module

public import ANNS.ChapterIII.SyncControl

/-! # ANNS III.2.71–72. Comparing a controlled transform with an unchanged ideal and recovering all order loci -/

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

theorem Detached.keeps_left (x : Detached a r) (e : a.Generated)
    (h : IsComplexManifold R) (w : a.Keeps A B) (v : r.Follow A n C) :
    (a.left π).Keeps C B := by
  have b : (a.left π).Keeps (A.pull π) B := w.left e π
  have p : (a.left π).Keeps (r.exceptionalProduct h) 1 := x.product_left e h
  rw [v.total h] at b
  intro G f j _ _ l
  have q := b l
  rw [FiniteIdeal.pull_mul,FiniteIdeal.pull_pow,p l,FiniteIdeal.pull_one,one_pow,one_mul] at q
  exact q

theorem Detached.keeps_right (x : Detached a.flip s) (e : a.Generated)
    (y : IsComplexManifold S) (w : a.Keeps A B) (v : s.Follow B n D) :
    (a.right ρ).Keeps A D := by
  have b : (a.right ρ).Keeps A (B.pull ρ) := w.right e s
  have p : (a.right ρ).Keeps 1 (s.exceptionalProduct y) := x.product_right e y
  rw [v.total y] at b
  intro G i g _ _ l
  have q := b l
  rw [FiniteIdeal.pull_mul,FiniteIdeal.pull_pow,← p l,FiniteIdeal.pull_one,one_pow,one_mul] at q
  exact q

theorem Together.order (x : Together a r s) (e : a.Generated)
    (h : IsComplexManifold R) (y : IsComplexManifold S)
    (w : a.Keeps A B) (v : r.Follow A n C) (p : s.Follow B n D) (m : ℕ) :
    (a.carry π ρ).Fixed (locus C.ideal m) (locus D.ideal m) :=
  Pairs.Keeps.order (x.keeps e h y w v p) m

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
