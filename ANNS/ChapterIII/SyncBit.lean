module

public import ANNS.ChapterIII.SyncHistory
public import ANNS.ChapterIII.MarkedInvariantMarkMonomial

/-! # ANNS III.2.71–72. A deterministic order on subsets of boundary labels -/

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

/-- Reading from the oldest label, prefer the subset containing the first
index at which two subsets differ. The oldest label occurs last in the list. -/
def bits (w : List ι) (I : Finset ι) : ℕ :=
  match w with
  | [] => 0
  | i :: l => 2 * bits l I + if i ∈ I then 1 else 0

theorem bits_cons {i : ι} {j : σ} (h : i ∈ I ↔ j ∈ I₁) (r : i ∈ J ↔ j ∈ J₁)
    (f : bits w I ≤ bits w J ↔ bits z I₁ ≤ bits z J₁)
    (g : bits w J ≤ bits w I ↔ bits z J₁ ≤ bits z I₁) :
    bits (i :: w) I ≤ bits (i :: w) J ↔ bits (j :: z) I₁ ≤ bits (j :: z) J₁ := by
  rw [bits,bits,bits,bits,if_congr h rfl rfl,if_congr r rfl rfl]
  split_ifs <;> omega

theorem bits_skip {i : ι} (v : i ∉ I) (h : i ∉ J) :
    bits (i :: w) I ≤ bits (i :: w) J ↔ bits w I ≤ bits w J := by
  rw [bits,bits,ite_eq_right v,ite_eq_right h]
  omega

theorem bits_agree (t : bits w I = bits w J) : ∀ i ∈ w, i ∈ I ↔ i ∈ J := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [bits,bits] at t
    have h : bits w I = bits w J := by split_ifs at t <;> omega
    rw [h] at t
    have v : i ∈ I ↔ i ∈ J := by
      split_ifs at t <;> first | omega | tauto
    intro j u
    rcases List.mem_cons.mp u with rfl|r
    · exact v
    exact ih h _ r

theorem Listing.eq_of_bits (t : Listing w) (h : bits w I = bits w J) : I = J :=
  Finset.ext fun i => bits_agree h _ (t.full i)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
