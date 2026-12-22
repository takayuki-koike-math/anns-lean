module

public import ANNS.ChapterIII.SyncOldMatch

/-! # ANNS III.2.71–72. Preserving a partition of an ordered boundary through a history -/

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

theorem covered_swap (α γ : List (Set R.space)) :
    covered (α ++ γ) = covered (γ ++ α) := by
  rw [covered_append,covered_append,union_comm]

theorem History.partition (x : History Γ h (covered (α ++ γ)) K r)
    (e : Γ.Generated) (p : OrderedBoundary Γ (α ++ γ)) :
    OrderedBoundary (Γ.carry π) (α.map r.strictImage ++ record r γ) ∧
    covered (α.map r.strictImage ++ record r γ) = r.boundary h (covered (α ++ γ)) := by
  rw [covered_swap α γ] at x ⊢
  obtain ⟨u,v⟩ := x.boundary e p.swap
  rw [record_append] at u v
  exact ⟨u.swap,(covered_swap _ _).trans v⟩

theorem History.part (x : History Γ h (covered (α ++ γ)) K r) :
    History Γ h (covered γ) K r :=
  x.mono (by rw [covered_append]; exact subset_union_right) Subset.rfl

theorem History.tail (x : History Γ h (covered (Z :: α)) K r) :
    History Γ h (covered α) K r :=
  x.mono (by rw [covered_cons]; exact subset_union_right) Subset.rfl

theorem Together.partition (x : Together a r s) (e : Mutual a)
    (h : IsComplexManifold R) (g : IsComplexManifold S)
    (p : Rows a α β) (q : Rows a γ δ)
    (c : ClosedRow (R := R) (α ++ γ)) (d : ClosedRow (R := S) (β ++ δ)) :
    Rows (a.carry π ρ) (α.map r.strictImage ++ record r γ) (β.map s.strictImage ++ record s δ) :=
  (x.old_rows e h g p (closed_append.mp c).1 (closed_append.mp d).1).append
    (x.rows e.forward g q (closed_append.mp c).2 (closed_append.mp d).2)

theorem Detached.partition (v : Detached a r) (e : a.Generated)
    (h : ClosedRow (R := R) (α ++ γ)) (p : Rows a α β) (q : Rows a γ δ) :
    Rows (a.left π) (α.map r.strictImage ++ record r γ) (β ++ δ) :=
  (v.old_rows e (closed_append.mp h).1 p).append
    (v.record_left e (closed_append.mp h).2 q)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
