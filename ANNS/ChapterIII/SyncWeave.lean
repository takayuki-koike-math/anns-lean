module

public import ANNS.ChapterIII.SyncBest

/-! # ANNS III.2.71–72. Induced order on two finite lists with omitted entries -/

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

/-- Match the entries of two lists in order. Skips are allowed only
for entries satisfying the corresponding local condition. -/
inductive Weave (P : ι → σ → Prop) (L : ι → Prop) (R : σ → Prop) : List ι → List σ → Prop
  | nil : Weave P L R [] []
  | both {i : ι} {j : σ} {w : List ι} {z : List σ} (v : P i j)
      (p : Weave P L R w z) : Weave P L R (i :: w) (j :: z)
  | left {i : ι} {w : List ι} {z : List σ} (v : L i)
      (p : Weave P L R w z) : Weave P L R (i :: w) z
  | right {j : σ} {w : List ι} {z : List σ} (v : R j)
      (p : Weave P L R w z) : Weave P L R w (j :: z)

namespace Weave

theorem flip (v : Weave P₀ L₀ R₀ w z) : Weave (fun j i => P₀ i j) R₀ L₀ z w := by
  induction v with
  | nil => exact .nil
  | both h _ ih => exact .both h ih
  | left h _ ih => exact .right h ih
  | right h _ ih => exact .left h ih

theorem change (v : Weave P₀ L₀ R₀ w z)
    (p : ∀ i ∈ w, ∀ j ∈ z, P₀ i j → P₁ i j)
    (l : ∀ i ∈ w, L₀ i → L₁ i) (r : ∀ j ∈ z, R₀ j → R₁ j) :
    Weave P₁ L₁ R₁ w z := by
  induction v with
  | nil => exact .nil
  | both h _ ih =>
    refine .both (p _ List.mem_cons_self _ List.mem_cons_self h) ?_
    exact ih (fun _ hi _ hj => p _ (List.mem_cons_of_mem _ hi) _ (List.mem_cons_of_mem _ hj))
      (fun _ hi => l _ (List.mem_cons_of_mem _ hi)) (fun _ hj => r _ (List.mem_cons_of_mem _ hj))
  | left h _ ih =>
    refine .left (l _ List.mem_cons_self h) ?_
    exact ih (fun _ hi => p _ (List.mem_cons_of_mem _ hi))
      (fun _ hi => l _ (List.mem_cons_of_mem _ hi)) r
  | right h _ ih =>
    refine .right (r _ List.mem_cons_self h) ?_
    exact ih (fun _ hi _ hj => p _ hi _ (List.mem_cons_of_mem _ hj)) l
      (fun _ hj => r _ (List.mem_cons_of_mem _ hj))

theorem mono (v : Weave P₀ L₀ R₀ w z) (p : ∀ i j, P₀ i j → P₁ i j)
    (l : ∀ i, L₀ i → L₁ i) (r : ∀ j, R₀ j → R₁ j) :
    Weave P₁ L₁ R₁ w z :=
  v.change (fun i _ j _ => p i j) (fun i _ => l i) (fun j _ => r j)

/-- Extend the correspondence by translating one subset. A skipped
entry may not occur in the subset. -/
def Lift (P : ι → σ → Prop) (L : ι → Prop) (R : σ → Prop)
    (I : Finset ι) (J : Finset σ) (w : List ι) (z : List σ) : Prop :=
  Weave (fun i j => P i j ∧ (i ∈ I ↔ j ∈ J))
    (fun i => L i ∧ i ∉ I) (fun j => R j ∧ j ∉ J) w z

theorem Lift.adjust {D : Finset σ} (v : Lift P₀ L₀ R₀ I I₁ w z)
    (h : ∀ j ∈ z, j ∈ I₁ ↔ j ∈ D) : Lift P₀ L₀ R₀ I D w z := by
  unfold Lift at *
  exact v.change (fun _ _ _ u p => ⟨p.1,p.2.trans (h _ u)⟩) (fun _ _ => id)
    (fun _ u r => ⟨r.1,mt (h _ u).mpr r.2⟩)

end Weave

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
