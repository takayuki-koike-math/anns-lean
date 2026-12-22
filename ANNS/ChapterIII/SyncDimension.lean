module

public import ANNS.ChapterIII.SyncIteration

/-! # ANNS III.2.71–72. Removing all global bounds on orders and ambient dimensions -/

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

namespace DimensionStep

variable (v : DimensionStep)

theorem all_dimensions : v.bounded.window.AtMax ⊤ := by
  constructor
  intro R Γ α A K n l z f _ hc hn b
  obtain ⟨d,U,hU,hd⟩ := Threshold.compact_dimension z.manifold hc
  let i := inclusion R U
  have e : K ⊆ range i.val.base := by rw [OpenLift.incl_range]; exact hU
  exact Method.Solves.window z.manifold i l z e
    ((v.bounded_solves d).solve (l.chart i) (z.pull l i).1 (f.pull l (.chart i)) hd
      (compact_preimage_open i e hc) hn (b.pull i))

def marked : Method := v.bounded.window.anyOrder

theorem marked_agrees : v.marked.Agrees v.marked :=
  v.bounded_agrees.window.anyOrder

theorem marked_solves (g : Γ.Generated) (z : OrderedBoundary Γ α)
    (f : Γ.Keeps A) (hc : IsCompact K) (hn : 0 < n) (b : ∀ x ∈ K, A.atPoint x ≠ ⊥) :
    v.marked.Solves Γ z.manifold α A n K :=
  v.all_dimensions.anyOrder.solve g z f (fun _ => le_top) hc hn b

end DimensionStep

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
