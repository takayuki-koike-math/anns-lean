module

public import ANNS.ChapterIII.SyncBands

/-! # ANNS III.2.71–72. Alignment of the indices of two ordered boundary presentations -/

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

theorem Weave.append {w₁ : List ι} {z₁ : List σ}
    (p : Weave P₀ L₀ R₀ w z) (q : Weave P₀ L₀ R₀ w₁ z₁) :
    Weave P₀ L₀ R₀ (w ++ w₁) (z ++ z₁) := by
  induction p with
  | nil => exact q
  | both h _ ih => exact .both h ih
  | left h _ ih => exact .left h ih
  | right h _ ih => exact .right h ih

theorem Weave.omit {w₁ : List ι} (p : Weave P₀ L₀ R₀ w z) (t : ∀ i ∈ w₁, L₀ i) :
    Weave P₀ L₀ R₀ (w₁ ++ w) z := by
  induction w₁ with
  | nil => exact p
  | cons _ _ ih =>
    exact .left (t _ List.mem_cons_self) (ih fun _ h => t _ (List.mem_cons_of_mem _ h))

def Aligned (a : Pairs R S) (F : ι → Set R.space) (B₀ : σ → Set S.space)
    (w : List ι) (z : List σ) : Prop :=
  Weave (fun i j => a.Fixed (F i) (B₀ j)) (fun i => a.Fixed (F i) ∅)
    (fun j => a.Fixed ∅ (B₀ j)) w z

theorem Rows.aligned_of (p : Rows a α β) (t : w.map F = α) (u : z.map B₀ = β) :
    Aligned a F B₀ w z := by
  induction p generalizing w z with
  | nil =>
    obtain rfl := List.map_eq_nil_iff.mp t
    obtain rfl := List.map_eq_nil_iff.mp u
    exact .nil
  | both h _ ih =>
    cases w with
    | nil => cases t
    | cons i w =>
      cases z with
      | nil => cases u
      | cons j z =>
        obtain ⟨rfl,t₀⟩ := List.cons.inj t
        obtain ⟨rfl,u₀⟩ := List.cons.inj u
        exact .both h (ih t₀ u₀)
  | left h _ ih =>
    cases w with
    | nil => cases t
    | cons i w =>
      obtain ⟨rfl,t₀⟩ := List.cons.inj t
      exact .left h (ih t₀ u)
  | right h _ ih =>
    cases z with
    | nil => cases u
    | cons j z =>
      obtain ⟨rfl,u₀⟩ := List.cons.inj u
      exact .right h (ih t u₀)

theorem Rows.aligned (p : Rows a (w.map F) (z.map B₀)) : Aligned a F B₀ w z :=
  p.aligned_of rfl rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
