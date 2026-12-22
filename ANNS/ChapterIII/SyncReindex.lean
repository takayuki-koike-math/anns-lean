module

public import ANNS.ChapterIII.SyncTransfer

/-! # ANNS III.2.71–72. Reindexing after a pair of corresponding blowups -/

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

theorem Weave.map {κ υ : Type} {P₂ : κ → υ → Prop} {L₂ : κ → Prop} {R₂ : υ → Prop}
    (v : Weave P₀ L₀ R₀ w z) (f : ι → κ) (g : σ → υ)
    (p : ∀ i j, P₀ i j → P₂ (f i) (g j)) (l : ∀ i, L₀ i → L₂ (f i))
    (r : ∀ j, R₀ j → R₂ (g j)) : Weave P₂ L₂ R₂ (w.map f) (z.map g) := by
  induction v with
  | nil => exact .nil
  | both h _ ih => exact .both (p _ _ h) ih
  | left h _ ih => exact .left (l _ h) ih
  | right h _ ih => exact .right (r _ h) ih

theorem Weighted.next (v : Weighted a F e w B₀ b z) (p : a.Generated)
    (π : T ⟶ R) (s : Route ρ l) (t : a.Fixed Z W)
    (r : divideAt I e m none = divideAt J₁ b m none) :
    Weighted (a.carry π ρ) (after π F Z) (divideAt I e m) (none :: w.map some)
      (after ρ B₀ W) (divideAt J₁ b m) (none :: z.map some) := by
  unfold Weighted at *
  refine .both ⟨t.pull p π s,r⟩ (v.map some some ?_ ?_ ?_)
  · intro i j h
    exact ⟨Pairs.Fixed.strict_both h.1 t p π s,h.2⟩
  · intro i h
    have u : (a.carry π ρ).Fixed (strict π Z (F i)) (strict ρ W ∅) :=
      h.strict_both t p π s
    rw [strict_empty] at u
    exact fun {_ _ _} _ _ x => u x
  intro j h
  have u : (a.carry π ρ).Fixed (strict π Z ∅) (strict ρ W (B₀ j)) :=
    h.strict_both t p π s
  rw [strict_empty] at u
  exact fun {_ _ _} _ _ x => u x

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
