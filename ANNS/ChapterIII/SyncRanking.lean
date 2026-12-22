module

public import ANNS.ChapterIII.SyncTranslate

/-! # ANNS III.2.71–72. Preservation of tie breakers under insertion of unused indices -/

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

namespace Weave.Two

theorem first (v : Two P₀ L₀ R₀ I J I₁ J₁ w z) : Lift P₀ L₀ R₀ I I₁ w z := by
  unfold Two at v
  unfold Lift
  exact v.mono (fun _ _ t => ⟨t.1,t.2.1⟩)
    (fun _ t => ⟨t.1,t.2.1⟩) (fun _ t => ⟨t.1,t.2.1⟩)

theorem second (v : Two P₀ L₀ R₀ I J I₁ J₁ w z) : Lift P₀ L₀ R₀ J J₁ w z := by
  unfold Two at v
  unfold Lift
  exact v.mono (fun _ _ t => ⟨t.1,t.2.2⟩)
    (fun _ t => ⟨t.1,t.2.2⟩) (fun _ t => ⟨t.1,t.2.2⟩)

theorem ranking (v : Two P₀ L₀ R₀ I J I₁ J₁ w z) :
    (bits w I ≤ bits w J ↔ bits z I₁ ≤ bits z J₁) ∧
      (bits w J ≤ bits w I ↔ bits z J₁ ≤ bits z I₁) := by
  unfold Two at v
  induction v with
  | nil => exact ⟨Iff.rfl,Iff.rfl⟩
  | both h _ ih =>
    exact ⟨bits_cons h.2.1 h.2.2 ih.1 ih.2,bits_cons h.2.2 h.2.1 ih.2 ih.1⟩
  | left h _ ih =>
    exact ⟨(bits_skip h.2.1 h.2.2).trans ih.1,(bits_skip h.2.2 h.2.1).trans ih.2⟩
  | right h _ ih =>
    exact ⟨ih.1.trans (bits_skip h.2.1 h.2.2).symm,ih.2.trans (bits_skip h.2.2 h.2.1).symm⟩

end Weave.Two

theorem Weave.total (v : Weave P₀ L₀ R₀ w z) (d : w.Nodup) (c : z.Nodup)
    (h : ∀ i j, P₀ i j → e i = b j) (l : ∀ i, L₀ i → e i = 0)
    (r : ∀ j, R₀ j → b j = 0) :
    (∑ i ∈ w.toFinset, e i) = ∑ j ∈ z.toFinset, b j := by
  induction v with
  | nil => simp
  | both t _ ih =>
    obtain ⟨x,d⟩ := List.nodup_cons.mp d
    obtain ⟨y,c⟩ := List.nodup_cons.mp c
    rw [List.toFinset_cons,List.toFinset_cons,Finset.sum_insert (by simpa using x),
      Finset.sum_insert (by simpa using y),h _ _ t,ih d c]
  | left t _ ih =>
    obtain ⟨x,d⟩ := List.nodup_cons.mp d
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using x),l _ t,zero_add,ih d c]
  | right t _ ih =>
    obtain ⟨y,c⟩ := List.nodup_cons.mp c
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using y),r _ t,zero_add,ih d c]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
