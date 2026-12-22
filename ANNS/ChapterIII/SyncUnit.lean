module

public import ANNS.ChapterIII.SyncProduct

/-! # ANNS III.2.71–72. The exceptional product of a skipped segment is trivial on the common charts -/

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

namespace Detached

/-- On the overlap the entire exceptional product of a skipped
segment becomes the unit ideal, including all multiplicities. -/
theorem product_left (v : Detached a r) (e : a.Generated) (h : IsComplexManifold R) :
    (a.left π).Keeps (r.exceptionalProduct h) 1 := by
  induction r generalizing S with
  | chart i => exact Pairs.Keeps.one _
  | @blow R T π Z b =>
    have w : a.Fixed Z ∅ := v
    apply Pairs.Keeps.unit
    rw [Route.exceptional_blow,exceptional_support b]
    exact w.left e π
  | @comp R T N π τ k d r t ih it =>
    rw [Route.exceptional_comp,← Pairs.left_comp]
    have w : (a.left π).Keeps (r.exceptionalProduct h) 1 := ih v.1 e h
    have p : (a.left π).Generated := v.1.left e
    have z : ((a.left π).left τ).Keeps (t.exceptionalProduct (r.manifold h)) 1 :=
      it v.2 p (r.manifold h)
    intro G i j _ _ l
    rw [FiniteIdeal.pull_mul,z l,w.left p τ l,FiniteIdeal.pull_one,one_mul]

theorem product_right (v : Detached a.flip s) (e : a.Generated) (h : IsComplexManifold S) :
    (a.right ρ).Keeps 1 (s.exceptionalProduct h) := by
  induction s generalizing R with
  | chart i => exact Pairs.Keeps.one _
  | @blow S L ρ W c =>
    have w : a.Fixed ∅ W := fun {_ _ _} _ _ l => (v l).symm
    have q : (a.right ρ).Fixed ∅ ((Route.blow c).exceptionalProduct h).ideal.support := by
      rw [Route.exceptional_blow,exceptional_support c]
      exact w.right e (.blow c)
    have t : (a.right ρ).flip.Keeps ((Route.blow c).exceptionalProduct h) 1 :=
      Pairs.Keeps.unit q.flip
    intro G i j _ _ l
    exact (t l).symm
  | @comp S L Q ρ θ l m s u ih it =>
    rw [Route.exceptional_comp,← Pairs.right_comp]
    have w : (a.right ρ).Keeps 1 (s.exceptionalProduct h) := ih v.1 e h
    have p : (a.right ρ).Generated := Detached.right v.1 e
    have z : ((a.right ρ).right θ).Keeps 1 (u.exceptionalProduct (s.manifold h)) :=
      it (a := a.right ρ) v.2 p (s.manifold h)
    intro G i j _ _ l
    rw [FiniteIdeal.pull_mul,← z l,← w.right p u l,FiniteIdeal.pull_one,one_mul]

end Detached

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
