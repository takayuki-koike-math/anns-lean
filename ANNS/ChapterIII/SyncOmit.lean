module

public import ANNS.ChapterIII.SyncReindex

/-! # ANNS III.2.71–72. Transport of the weighted list when a centre misses the overlap -/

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

theorem Pairs.Fixed.strict_left (w : a.Fixed K E) (v : a.Fixed Z ∅)
    (p : a.Generated) (π : T ⟶ R) (h : IsClosed K) :
    (a.left π).Fixed (strict π Z K) E := by
  intro G f j _ _ u
  rw [strict_missing h (v.along p u (.chart j))]
  exact w.along p u (.chart j)

theorem Pairs.Fixed.strict_right (w : a.Fixed K E) (v : a.Fixed ∅ W)
    (p : a.Generated) (s : Route ρ l) (h : IsClosed E) :
    (a.right ρ).Fixed K (strict ρ W E) := by
  intro G i g _ _ u
  have r := s.comp (.chart g)
  rw [strict_missing h (v.along p u r).symm]
  exact w.along p u r

theorem Weighted.left (v : Weighted a F e w B₀ b z) (p : a.Generated)
    (h : Boundary F) (π : T ⟶ R) (t : a.Fixed Z ∅) (I : Finset ι) (m : ℕ) :
    Weighted (a.left π) (after π F Z) (divideAt I e m) (none :: w.map some) B₀ b z := by
  unfold Weighted at *
  refine .left (t.left p π) ?_
  rw [← List.map_id (l := z)]
  exact v.map some id
    (fun i _ u => ⟨Pairs.Fixed.strict_left u.1 t p π (h.closed i),u.2⟩)
    (fun i u => u.strict_left t p π (h.closed i)) (fun _ u => u.left p π)

theorem Weighted.right (v : Weighted a F e w B₀ b z) (p : a.Generated)
    (h : Boundary B₀) (s : Route ρ l) (t : a.Fixed ∅ W) (J₁ : Finset σ) (m : ℕ) :
    Weighted (a.right ρ) F e w (after ρ B₀ W) (divideAt J₁ b m) (none :: z.map some) := by
  unfold Weighted at *
  refine .right (t.right p s) ?_
  rw [← List.map_id (l := w)]
  exact v.map id some
    (fun _ j u => ⟨Pairs.Fixed.strict_right u.1 t p s (h.closed j),u.2⟩)
    (fun _ u => u.right p s) (fun j u => u.strict_right t p s (h.closed j))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
