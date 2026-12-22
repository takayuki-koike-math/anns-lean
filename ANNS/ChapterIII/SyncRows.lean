module

public import ANNS.ChapterIII.SyncTransform

/-! # ANNS III.2.71–72. Ordered lists of matching boundary labels with absent entries -/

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
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {γ : List (Set T.space)} {δ : List (Set L.space)}

/-- Boundary components in reverse order of introduction. A component
in one list may have no partner if it misses every common chart. -/
inductive Rows (a : Pairs R S) : List (Set R.space) → List (Set S.space) → Prop
  | nil : Rows a [] []
  | both {Z : Set R.space} {W : Set S.space} {α : List (Set R.space)} {β : List (Set S.space)} (v : a.Fixed Z W) (p : Rows a α β) : Rows a (Z :: α) (W :: β)
  | left {Z : Set R.space} {α : List (Set R.space)} {β : List (Set S.space)} (v : a.Fixed Z ∅) (p : Rows a α β) : Rows a (Z :: α) β
  | right {W : Set S.space} {α : List (Set R.space)} {β : List (Set S.space)} (v : a.Fixed ∅ W) (p : Rows a α β) : Rows a α (W :: β)

namespace Rows

theorem flip (p : Rows a α β) : Rows a.flip β α := by
  induction p with
  | nil => exact .nil
  | both v _ ih => exact .both v.flip ih
  | left v _ ih => exact .right v.flip ih
  | right v _ ih => exact .left v.flip ih

theorem listed (h : a.Labels F H) (l : List ι) : Rows a (l.map F) (l.map H) := by
  induction l with
  | nil => exact .nil
  | cons i _ ih => exact .both (h i) ih

theorem map {b : Pairs T L} (p : Rows a α β)
    (F : Set R.space → Set T.space) (H : Set S.space → Set L.space)
    (z : F ∅ = ∅) (w : H ∅ = ∅)
    (m : ∀ Z, (Z ∈ α ∨ Z = ∅) → ∀ W, (W ∈ β ∨ W = ∅) →
      a.Fixed Z W → b.Fixed (F Z) (H W)) : Rows b (α.map F) (β.map H) := by
  induction p with
  | nil => exact .nil
  | @both Z W α β v _ ih =>
    refine .both (m _ (.inl List.mem_cons_self) _ (.inl List.mem_cons_self) v) ?_
    exact ih fun _ h _ t => m _ (h.imp_left (List.mem_cons_of_mem _))
      _ (t.imp_left (List.mem_cons_of_mem _))
  | @left Z α β v _ ih =>
    have q : b.Fixed (F Z) (H ∅) := m _ (.inl List.mem_cons_self) _ (.inr rfl) v
    rw [w] at q
    exact .left q (ih fun _ h => m _ (h.imp_left (List.mem_cons_of_mem _)))
  | @right W α β v _ ih =>
    have q : b.Fixed (F ∅) (H W) := m _ (.inr rfl) _ (.inl List.mem_cons_self) v
    rw [z] at q
    exact .right q (ih fun _ h _ t => m _ h _ (t.imp_left (List.mem_cons_of_mem _)))

theorem pull (p : Rows a α β) (e : a.Generated) (π : T ⟶ R) (s : Route ρ l) :
    Rows (a.carry π ρ) (α.map (preimage π.val.base)) (β.map (preimage ρ.val.base)) :=
  p.map _ _ rfl rfl (fun _ _ _ _ v => v.pull e π s)

theorem pull_left (p : Rows a α β) (e : a.Generated) (π : T ⟶ R) :
    Rows (a.left π) (α.map (preimage π.val.base)) β := by
  have h : Rows (a.left π) (α.map (preimage π.val.base)) (β.map id) :=
    p.map _ _ rfl rfl (fun _ _ _ _ v => v.left e π)
  rwa [List.map_id] at h

theorem pull_right (p : Rows a α β) (e : a.Generated) (s : Route ρ l) :
    Rows (a.right ρ) α (β.map (preimage ρ.val.base)) := by
  have h : Rows (a.right ρ) (α.map id) (β.map (preimage ρ.val.base)) :=
    p.map _ _ rfl rfl (fun _ _ _ _ v => v.right e s)
  rwa [List.map_id] at h

end Rows

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
