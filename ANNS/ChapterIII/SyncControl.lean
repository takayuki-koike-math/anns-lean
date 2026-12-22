module

public import ANNS.ChapterIII.SyncUnit

/-! # ANNS III.2.71–72. Agreement of controlled transforms for histories of different lengths -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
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

namespace Together

theorem product (x : Together a r s) (e : a.Generated)
    (h : IsComplexManifold R) (y : IsComplexManifold S) :
    (a.carry π ρ).Keeps (r.exceptionalProduct h) (s.exceptionalProduct y) := by
  induction x with
  | @apart R S T L π ρ k l a r s v w =>
    have m : (a.left π).Keeps (r.exceptionalProduct h) 1 := v.product_left e h
    have b : (a.carry π ρ).Keeps 1 (s.exceptionalProduct y) := w.product_right (v.left e) y
    intro G f g _ _ t
    rw [m.right (v.left e) s t,FiniteIdeal.pull_one,← b t,FiniteIdeal.pull_one,FiniteIdeal.pull_one]
  | @apartRev R S T L π ρ k l a r s w v =>
    have m : (a.right ρ).Keeps 1 (s.exceptionalProduct y) := w.product_right e y
    have b : (a.carry π ρ).Keeps (r.exceptionalProduct h) 1 := v.product_left (w.right e) h
    intro G f g _ _ t
    rw [← m.left (w.right e) π t,FiniteIdeal.pull_one,b t,FiniteIdeal.pull_one,FiniteIdeal.pull_one]
  | blow b c v => exact stage_exceptional e v h y b c
  | @comp R S T L π ρ k l a r s N Q τ θ d m t u p q ih it =>
    rw [← Pairs.carry_comp,Route.exceptional_comp,Route.exceptional_comp]
    have b : (a.carry π ρ).Generated := p.generated e y
    intro G f g _ _ l₀
    exact Pairs.Keeps.mul (Pairs.Keeps.pull (ih e h y) b τ u)
      (it b (r.manifold h) (s.manifold y)) l₀
  | @first R S T L π ρ k l a r s N τ d t v p ih =>
    rw [Pairs.carry,← Pairs.left_comp,Route.exceptional_comp]
    have m : (a.left π).Keeps (r.exceptionalProduct h) 1 := v.product_left e h
    intro G f g _ _ w
    rw [FiniteIdeal.pull_mul,m.pull (v.left e) τ s w,FiniteIdeal.pull_one,FiniteIdeal.pull_one,one_mul]
    exact ih (v.left e) (r.manifold h) y w
  | @second R S T L π ρ k l a r s Q θ m u w p ih =>
    rw [Pairs.carry,← Pairs.right_comp,Route.exceptional_comp]
    have b : (a.right ρ).Keeps 1 (s.exceptionalProduct y) := w.product_right e y
    intro G f g _ _ v
    rw [FiniteIdeal.pull_mul,← b.pull (w.right e) π u v,FiniteIdeal.pull_one,FiniteIdeal.pull_one,one_mul]
    exact ih (w.right e) h (s.manifold y) v

/-- On all common charts of the two endpoints, the controlled
transforms agree, even when the histories have different lengths. -/
theorem keeps (x : Together a r s) (e : a.Generated)
    (h : IsComplexManifold R) (y : IsComplexManifold S)
    (w : a.Keeps A B) (v : r.Follow A n C) (p : s.Follow B n D) :
    (a.carry π ρ).Keeps C D := by
  have b : (a.carry π ρ).Keeps (A.pull π) (B.pull ρ) := w.pull e π s
  rw [v.total h,p.total y] at b
  intro G f g _ _ l
  exact Pairs.Keeps.cancel b (Pairs.Keeps.pow (x.product e h y) n)
    (FiniteIdeal.pow_invertible (s.exceptional_line y) n) l

end Together

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
