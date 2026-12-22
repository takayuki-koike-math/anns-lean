module

public import ANNS.ChapterIII.SyncStrips

/-! # ANNS III.2.71–72. A weighted comparison with independent bounds on the two charts -/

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

namespace Rows

theorem other (v : Rows a α β) (u : Z ∈ α) (s : ¬ a.Fixed Z ∅) :
    ∃ W ∈ β, a.Fixed Z W := by
  induction v with
  | nil => simp at u
  | both h _ ih =>
    rcases List.mem_cons.mp u with rfl|t
    · exact ⟨_,List.mem_cons_self,h⟩
    obtain ⟨W,y,x⟩ := ih t
    exact ⟨W,List.mem_cons_of_mem _ y,x⟩
  | left h _ ih =>
    rcases List.mem_cons.mp u with rfl|t
    · exact (s h).elim
    exact ih t
  | right _ _ ih =>
    obtain ⟨W,y,x⟩ := ih u
    exact ⟨W,List.mem_cons_of_mem _ y,x⟩

theorem excess [Fintype ι] [Fintype σ]
    (v : Rows a (w.map F) (z.map B₀)) (d : Listing w) (c : Listing z)
    (h : Boundary F) (g : Boundary B₀) (p : a.Keeps A B) (e : NoMore B₀ B d₂)
    (i : ι) (q : ℕ) (r : d₂ < q) : a.Fixed (closure (stratumOrder F A i q)) ∅ := by
  by_cases s : a.Fixed (F i) ∅
  · exact s.disjoint (stratumOrder.subset h i A q)
  obtain ⟨W,u,l⟩ := v.other (List.mem_map_of_mem (d.full i)) s
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp u
  have x : a.Fixed (closure (stratumOrder F A i q)) (closure (stratumOrder B₀ B j q)) :=
    Pairs.Fixed.layer (v.union d c) l h g p q
  rw [e j q r] at x
  exact x

theorem bands_longer [Fintype ι] [Fintype σ]
    (v : Rows a (w.map F) (z.map B₀)) (d : Listing w) (c : Listing z)
    (h : Boundary F) (g : Boundary B₀) (p : a.Keeps A B) (e : NoMore B₀ B d₂)
    (q : ℕ) (r : d₂+1 ≤ q) (t : q ≤ d₁+1) :
    Weighted a (layers F A d₁) bandWeight (bands w _ q t)
      (layers B₀ B d₂) bandWeight (block z (d₂+1)) := by
  induction q, r using Nat.le_induction with
  | base => exact v.bands_same d c h g p _ t le_rfl
  | succ q r ih =>
    rw [bands]
    unfold Weighted
    refine Weave.omit (ih (Nat.le_of_succ_le t)) ?_
    rintro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    exact v.excess d c h g p e i q r

theorem split [Fintype ι] [Fintype σ]
    (v : Rows a (w.map F) (z.map B₀)) (d : Listing w) (c : Listing z)
    (h : SplitAt F A d₁) (g : SplitAt B₀ B d₂) (p : a.Keeps A B) :
    Weighted a (layers F A d₁) bandWeight (block w (d₁+1))
      (layers B₀ B d₂) bandWeight (block z (d₂+1)) := by
  rcases le_total (d₂+1) (d₁+1) with r|r
  · exact v.bands_longer d c h.original g.original p g.bound _ r le_rfl
  exact (v.flip.bands_longer c d g.original h.original p.flip h.bound _ r le_rfl).flip

end Rows

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
