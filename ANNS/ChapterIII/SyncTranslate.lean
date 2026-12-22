module

public import ANNS.ChapterIII.SyncWeave

/-! # ANNS III.2.71–72. Translation of two competing faces with a common alignment -/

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

namespace Weave

theorem translate (v : Weave P₀ L₀ R₀ w z) (d : z.Nodup) (h : ∀ i, L₀ i → i ∉ I) :
    ∃ I₁ : Finset σ, (∀ j ∈ I₁, j ∈ z) ∧ Lift P₀ L₀ R₀ I I₁ w z := by
  induction v with
  | nil => exact ⟨∅,by simp,.nil⟩
  | @both i j w z u _ ih =>
    obtain ⟨hj,t⟩ := List.nodup_cons.mp d
    obtain ⟨I₁,g,r⟩ := ih t
    by_cases e : i ∈ I
    · refine ⟨insert j I₁,?_,.both ⟨u,by simp [e]⟩ ?_⟩
      · intro k f
        rcases Finset.mem_insert.mp f with rfl|a
        · exact List.mem_cons_self
        exact List.mem_cons_of_mem _ (g _ a)
      exact r.adjust (fun k hk => by
        have t : k ≠ j := by rintro rfl; exact hj hk
        simp [t])
    have y : j ∉ I₁ := fun f => hj (g _ f)
    exact ⟨I₁,fun _ f => List.mem_cons_of_mem _ (g _ f),.both ⟨u,by simp [e,y]⟩ r⟩
  | left u _ ih =>
    obtain ⟨I₁,g,r⟩ := ih d
    exact ⟨I₁,g,.left ⟨u,h _ u⟩ r⟩
  | right u _ ih =>
    obtain ⟨hj,t⟩ := List.nodup_cons.mp d
    obtain ⟨I₁,g,r⟩ := ih t
    exact ⟨I₁,fun _ f => List.mem_cons_of_mem _ (g _ f),.right ⟨u,fun f => hj (g _ f)⟩ r⟩

def Two (P : ι → σ → Prop) (L : ι → Prop) (R : σ → Prop)
    (I J : Finset ι) (I₁ J₁ : Finset σ) (w : List ι) (z : List σ) : Prop :=
  Weave (fun i j => P i j ∧ (i ∈ I ↔ j ∈ I₁) ∧ (i ∈ J ↔ j ∈ J₁))
    (fun i => L i ∧ i ∉ I ∧ i ∉ J) (fun j => R j ∧ j ∉ I₁ ∧ j ∉ J₁) w z

theorem two (v : Weave P₀ L₀ R₀ w z) (d : w.Nodup) (c : z.Nodup)
    (h : ∀ i, L₀ i → i ∉ I) (g : ∀ j, R₀ j → j ∉ J₁) :
    ∃ J I₁, Two P₀ L₀ R₀ I J I₁ J₁ w z := by
  obtain ⟨I₁,_,u⟩ := v.translate c h
  unfold Lift at u
  obtain ⟨J,_,t⟩ := u.flip.translate d (fun j e => g j e.1)
  unfold Lift at t
  refine ⟨J,I₁,?_⟩
  unfold Two
  exact t.flip.mono (fun _ _ s => ⟨s.1.1,s.1.2,s.2.symm⟩)
    (fun _ s => ⟨s.1.1,s.1.2,s.2⟩) (fun _ s => ⟨s.1.1,s.1.2,s.2⟩)

end Weave

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
