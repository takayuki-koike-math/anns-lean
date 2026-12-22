module

public import ANNS.ChapterIII.SyncIndices

/-! # ANNS III.2.71–72. Matching the pieces of equal generic order and skipping excess orders -/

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
variable {i₀ : ι} {j₀ : σ} {d₁ d₂ : ℕ}

abbrev bandWeight {ι : Type} {n : ℕ} (i : ι × Fin n) := i.2.val

namespace Rows

variable [Fintype ι] [Fintype σ]

theorem bands_same (v : Rows a (w.map F) (z.map B₀)) (d : Listing w) (c : Listing z)
    (h : Boundary F) (g : Boundary B₀) (p : a.Keeps A B)
    (q : ℕ) (t : q ≤ d₁+1) (u : q ≤ d₂+1) :
    Weighted a (layers F A d₁) bandWeight (bands w _ q t)
      (layers B₀ B d₂) bandWeight (bands z _ q u) := by
  have f : a.Fixed (selected F Finset.univ) (selected B₀ Finset.univ) := v.union d c
  have l := v.aligned
  unfold Aligned at l
  unfold Weighted
  induction q with
  | zero => exact .nil
  | succ q ih =>
    rw [bands,bands]
    refine Weave.append (l.map _ _ ?_ ?_ ?_) (ih _ _)
    · intro i j s
      exact ⟨f.layer s h g p q,rfl⟩
    · intro i s
      exact s.disjoint (stratumOrder.subset h i A q)
    intro j s
    exact Pairs.Fixed.flip (Pairs.Fixed.disjoint s.flip (stratumOrder.subset g j B q))

end Rows

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
