module

public import ANNS.ChapterIII.SyncRecord

/-! # ANNS III.2.71–72. Boundary correspondence across paired or skipped blowups -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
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

namespace Rows

theorem blow (p : Rows a α β) (e : a.Generated)
    (b : Stage π Z) (c : Stage ρ W) (v : a.Fixed Z W) :
    Rows (a.carry π ρ) (record (.blow b) α) (record (.blow c) β) :=
  .both (v.pull e π (.blow c)) (p.map _ _ (strict_empty _ _) (strict_empty _ _)
    fun _ _ _ _ w => w.strict_both v e π (.blow c))

theorem blow_left (p : Rows a α β) (e : a.Generated) (h : ClosedRow (R := R) α)
    (b : Stage π Z) (v : a.Fixed Z ∅) :
    Rows (a.left π) (record (.blow b) α) β := by
  refine .left (v.left e π) ?_
  rw [← List.map_id (l := β)]
  apply p.map _ _ (strict_empty _ _) rfl
  intro K t E _ w G f j _ _ u
  rw [strict_missing (h.or_empty t) (v.along e u (.chart j))]
  exact w.along e u (.chart j)

theorem blow_right (p : Rows a α β) (e : a.Generated) (h : ClosedRow (R := S) β)
    (c : Stage ρ W) (v : a.Fixed ∅ W) :
    Rows (a.right ρ) α (record (.blow c) β) := by
  refine .right (v.right e (.blow c)) ?_
  rw [← List.map_id (l := α)]
  apply p.map _ _ rfl (strict_empty _ _)
  intro K _ E t w G i g _ _ u
  have r := (Route.blow c).comp (.chart g)
  rw [strict_missing (h.or_empty t) (v.along e u r).symm]
  exact w.along e u r

end Rows

theorem Detached.record_left (v : Detached a r) (e : a.Generated)
    (h : ClosedRow (R := R) α) (p : Rows a α β) :
    Rows (a.left π) (record r α) β := by
  induction r generalizing S with
  | chart i => exact p.pull_left e i
  | blow b => exact p.blow_left e h b v
  | comp r t ih it =>
    rw [← Pairs.left_comp]
    exact it v.2 (v.1.left e) (h.recorded r) (ih v.1 e h p)

theorem Detached.record_right (v : Detached a.flip s) (e : a.Generated)
    (h : ClosedRow (R := S) β) (p : Rows a α β) :
    Rows (a.right ρ) α (record s β) := by
  induction s generalizing R with
  | chart i => exact p.pull_right e (.chart i)
  | blow b => exact p.blow_right e h b (fun {_ _ _} _ _ k => (v k).symm)
  | @comp S L Q ρ θ l m s u ih it =>
    rw [← Pairs.right_comp]
    exact it (a := a.right ρ) v.2 (Detached.right v.1 e) (h.recorded s) (ih v.1 e h p)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
