module

public import ANNS.ChapterIII.SyncLabels

/-! # ANNS III.2.71–72. Transporting old labels separately from the newly introduced divisors -/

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
variable {M A C : FiniteIdeal R} {B D H₁ : FiniteIdeal S}
    {M₁ A₁ C₁ : FiniteIdeal T} {B₁ D₁ H₂ : FiniteIdeal L}
    {i : G ⟶ R} {j : G ⟶ S} {l₁ : J ⟶ M.ideal.object} {l₂ : J ⟶ H₁.ideal.object}
    {f : M.ideal.object ⟶ P} {g : H₁.ideal.object ⟶ Q}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S}
variable {x : SliceData R P} {y : SliceData S Q}
    {x₁ : SliceData T U} {y₁ : SliceData L V}
attribute [local instance] SliceData.immersion
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {ι σ : Type} {ℱ : ι → Set R.space} {ℋ : σ → Set S.space}
    {Γ : Comparisons R} {Δ : Comparisons S} {P₁ P₂ : Method}
open Nat (factorial factorial_pos)
open Dimension
open scoped ENat
variable {w : List ι} {z₀ : List σ} {γ : List (Set R.space)} {δ : List (Set S.space)}
    {Z₀ : Set R.space} {W₀ : Set S.space} {M₀ C₀ : FiniteIdeal R} {H₀ D₀ : FiniteIdeal S}
variable {Y₁ Y₂ : Set R.space} {X₀ X₁ : Set S.space}
    {r₁ : Route τ l} {s₁ : Route θ m}
    {α₁ : List (Set T.space)} {β₁ : List (Set L.space)}

theorem old_empty (r : Route π k) : Route.strictImage r ∅ = ∅ := by
  induction r with
  | chart i => rfl
  | blow b => exact strict_empty _ _
  | comp r t ih it => rw [Route.strictImage,ih,it]

theorem old_closed (r : Route π k) (e : IsClosed Z) : IsClosed (Route.strictImage r Z) := by
  induction r with
  | chart i => exact e.preimage i.val.base.hom.continuous
  | blow b => exact isClosed_closure
  | comp r t ih it => exact it (ih e)

theorem record_append (r : Route π k) (α γ : List (Set R.space)) :
    record r (α ++ γ) = record r α ++ γ.map (Route.strictImage r) := by
  induction r with
  | chart i =>
    rw [record,record,List.map_append]
    rfl
  | blow b =>
    rw [record,record,List.map_append]
    rfl
  | comp r t ih it =>
    rw [record,ih,it,List.map_map,record]
    rfl

theorem closed_append :
    ClosedRow (R := R) (α ++ γ) ↔ ClosedRow (R := R) α ∧ ClosedRow (R := R) γ := by
  simp only [ClosedRow,List.mem_append,or_imp,forall_and]

theorem covered_append (α γ : List (Set R.space)) :
    covered (α ++ γ) = covered α ∪ covered γ := by
  induction α with
  | nil => rw [List.nil_append,covered_nil,empty_union]
  | cons z _ ih => rw [List.cons_append,covered_cons,ih,covered_cons,union_assoc]

theorem Rows.append (u : Rows a α β) (v : Rows a γ δ) : Rows a (α ++ γ) (β ++ δ) := by
  induction u with
  | nil => exact v
  | both b _ ih => exact .both b ih
  | left b _ ih => exact .left b ih
  | right b _ ih => exact .right b ih

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
