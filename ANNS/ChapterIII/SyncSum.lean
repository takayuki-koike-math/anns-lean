module

public import ANNS.ChapterIII.SyncRanking

/-! # ANNS III.2.71–72. Weights, cardinalities and intersections on corresponding subfamilies -/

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
variable {Γ : Comparisons R} {Δ : Comparisons S}
    {h : IsComplexManifold R} {y : IsComplexManifold S}
open Threshold
variable {w : List ι} {z : List σ} {I J : Finset ι} {I₁ J₁ : Finset σ}
    {e : ι → ℕ} {b : σ → ℕ} {μ : Faces ι} {ν : Faces σ}
    {p N₀ : ℕ} {B₀ : σ → Set S.space}
variable {P₀ P₁ : ι → σ → Prop} {L₀ L₁ : ι → Prop} {R₀ R₁ : σ → Prop}

theorem Listing.sum_of (d : Listing w) (I : Finset ι) (e : ι → ℕ) :
    (∑ i ∈ w.toFinset, if i ∈ I then e i else 0) = ∑ i ∈ I, e i := by
  rw [← Finset.sum_filter]
  have t : w.toFinset.filter (fun i => i ∈ I) = I := by
    ext i
    simp [d.full i]
  rw [t]

namespace Weave

theorem Lift.sum (v : Lift P₀ L₀ R₀ I I₁ w z) (d : Listing w) (c : Listing z)
    (h : ∀ i j, P₀ i j → e i = b j) :
    (∑ i ∈ I, e i) = ∑ j ∈ I₁, b j := by
  unfold Lift at v
  rw [← d.sum_of I e,← c.sum_of I₁ b]
  exact v.total d.nodup c.nodup
    (fun _ _ p => if_congr p.2 (h _ _ p.1) rfl)
    (fun _ p => ite_eq_right p.2) (fun _ p => ite_eq_right p.2)

theorem Lift.card (v : Lift P₀ L₀ R₀ I I₁ w z) (d : Listing w) (c : Listing z) :
    I.card = I₁.card := by
  simpa using v.sum (e := fun _ => 1) (b := fun _ => 1) d c (fun _ _ _ => rfl)

theorem all {A₀ : ι → Prop} {B₁ : σ → Prop}
    (v : Weave P₀ L₀ R₀ w z) (h : ∀ i j, P₀ i j → (A₀ i ↔ B₁ j))
    (l : ∀ i, L₀ i → A₀ i) (r : ∀ j, R₀ j → B₁ j) :
    (∀ i ∈ w, A₀ i) ↔ ∀ j ∈ z, B₁ j := by
  induction v with
  | nil => simp
  | both t _ ih => rw [List.forall_mem_cons,List.forall_mem_cons,h _ _ t,ih]
  | left t _ ih => rw [List.forall_mem_cons,and_iff_right (l _ t),ih]
  | right t _ ih => rw [List.forall_mem_cons,and_iff_right (r _ t),ih]

theorem Lift.all {A₀ : ι → Prop} {B₁ : σ → Prop}
    (v : Lift P₀ L₀ R₀ I I₁ w z) (d : Listing w) (c : Listing z)
    (h : ∀ i j, P₀ i j → (A₀ i ↔ B₁ j)) :
    (∀ i ∈ I, A₀ i) ↔ ∀ j ∈ I₁, B₁ j := by
  unfold Lift at v
  have t := v.all (A₀ := fun i => i ∈ I → A₀ i) (B₁ := fun j => j ∈ I₁ → B₁ j)
    (fun _ _ p => imp_congr p.2 (h _ _ p.1))
    (fun _ p u => (p.2 u).elim) (fun _ p u => (p.2 u).elim)
  exact ⟨fun a j => t.mp (fun i _ => a i) j (c.full j),
    fun a i => t.mpr (fun j _ => a j) i (d.full i)⟩

end Weave

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
