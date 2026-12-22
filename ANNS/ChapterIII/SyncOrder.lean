module

public import ANNS.ChapterIII.SyncGaps

/-! # ANNS III.2.71–72. Preservation of the ordered boundary and its support throughout both histories -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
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
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {γ : List (Set T.space)} {δ : List (Set L.space)}

theorem Together.rows (x : Together a r s) (e : a.Generated)
    (y : IsComplexManifold S) (p : Rows a α β)
    (c : ClosedRow (R := R) α) (d : ClosedRow (R := S) β) :
    Rows (a.carry π ρ) (record r α) (record s β) := by
  induction x with
  | apart v w =>
    exact w.record_right (v.left e) d (v.record_left e c p)
  | apartRev w v =>
    exact v.record_left (w.right e) c (w.record_right e d p)
  | blow b b' v => exact p.blow e b b' v
  | @comp R S T L π ρ k l a r s N Q τ θ n m t u b q ih it =>
    rw [← Pairs.carry_comp]
    exact it (b.generated e y) (s.manifold y) (ih e y p c d) (c.recorded r) (d.recorded s)
  | @first R S T L π ρ k l a r s N τ n t v b ih =>
    rw [Pairs.carry,← Pairs.left_comp]
    exact ih (v.left e) y (v.record_left e c p) (c.recorded r) d
  | @second R S T L π ρ k l a r s Q θ m u w b ih =>
    rw [Pairs.carry,← Pairs.right_comp]
    exact ih (w.right e) (s.manifold y) (w.record_right e d p) c (d.recorded s)

def covered {X : Type} (α : List (Set X)) : Set X := ⋃ U ∈ α, U

theorem covered_nil {X : Type} : covered ([] : List (Set X)) = ∅ := by
  simp [covered]

theorem covered_cons {X : Type} (U : Set X) (α : List (Set X)) :
    covered (U :: α) = U ∪ covered α := by
  ext x
  simp [covered]

theorem Rows.covered_eq (p : Rows a α β) : a.Fixed (covered α) (covered β) := by
  intro G i j _ _ t
  induction p with
  | nil => rw [covered_nil,covered_nil,preimage_empty,preimage_empty]
  | both v _ ih =>
    rw [covered_cons,covered_cons,preimage_union,preimage_union,v t,ih]
  | left v _ ih =>
    rw [covered_cons,preimage_union,v t,preimage_empty,empty_union,ih]
  | right v _ ih =>
    rw [covered_cons,preimage_union,← v t,preimage_empty,empty_union,ih]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
