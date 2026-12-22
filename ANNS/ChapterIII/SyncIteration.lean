module

public import ANNS.ChapterIII.SyncEmpty

/-! # ANNS III.2.71–72. Dimension induction with independent stopping heights -/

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
variable {P₁ P₂ : Method}
variable {A₁ M₁ : FiniteIdeal T} {B₁ H₂ : FiniteIdeal L}
    {A₂ : FiniteIdeal R} {B₂ : FiniteIdeal S} {d₁ d₂ : ℕ} {δ₀ : Dimension.Value}
open Dimension
open scoped ENat

/-- Exactly the two assertions required from the step of dimension
induction. The comparison statement is independent of the bounds. -/
structure DimensionStep where
  next : Method → Method
  solve : ∀ {P : Method} {d : ℕ}, P.AtOrder d → (next P).AtMax ↑(d+1)
  compare : ∀ {P Q : Method}, P.Agrees Q → (next P).Agrees (next Q)

namespace DimensionStep

variable (v : DimensionStep)

def finite : ℕ → Method
  | 0 => Method.empty
  | d+1 => v.next (finite d).anyOrder

theorem finite_solves (d : ℕ) : (v.finite d).AtMax d := by
  induction d with
  | zero =>
    rw [Nat.cast_zero,finite]
    exact Method.at_zero
  | succ d ih =>
    rw [finite]
    exact v.solve ih.anyOrder

theorem finite_agrees (d k : ℕ) : (v.finite d).Agrees (v.finite k) := by
  induction d generalizing k with
  | zero =>
    rw [finite]
    exact Method.empty_agrees _
  | succ d ih =>
    cases k with
    | zero =>
      rw [finite,finite]
      exact (Method.empty_agrees _).symm
    | succ k =>
      rw [finite,finite]
      exact v.compare (ih k).anyOrder

/-- Allow a separate choice of the dimension bound on each chart. -/
def bounded : Method where
  accepts α A n r := ∃ d : ℕ, (v.finite d).Run α A n r

theorem bounded_agrees : v.bounded.Agrees v.bounded := by
  constructor
  intro R S T L π ρ k l m α β A B r s a x y hm p f e
  obtain ⟨d,u⟩ := x.rule
  obtain ⟨j,t⟩ := y.rule
  exact (v.finite_agrees d j).compare u t hm p f e

theorem bounded_solves (d : ℕ) : v.bounded.AtMax d := by
  constructor
  intro R Γ α A K m g z w hd hc hm f
  obtain ⟨T,π,k,r,x,t⟩ := (v.finite_solves d).solve g z w hd hc hm f
  exact ⟨T,π,k,r,⟨x.manifold,x.ends,d,x⟩,t⟩

end DimensionStep

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
