module

public import ANNS.ChapterIII.SyncSeparateSolve

/-! # ANNS III.2.71–72. Numbering matched lists in a common index set with vacancies -/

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
variable {κ υ : Type} {p : κ → Option ι} {q₀ : κ → Option σ}
    {w : List ι} {z : List σ} {α : List (Set R.space)} {β : List (Set S.space)}
    {Z₀ : Set R.space} {W₀ : Set S.space}
    {P₀ : ι → σ → Prop} {L₀ : ι → Prop} {R₀ : σ → Prop}
    {b : Pairs T L}

def push {Y : Type} (i : Y) (p : κ → Y) : Option κ → Y
  | none => i
  | some j => p j

def Distinct (p : κ → Option ι) : Prop :=
  ∀ {i j : κ} {l : ι}, p i = some l → p j = some l → i = j

structure Spaced (p : κ → Option ι) (w : List ι) : Prop where
  distinct : Distinct p
  mem : ∀ (i : κ) (l : ι), p i = some l → l ∈ w

theorem Spaced.skip (u : Spaced p w) : Spaced (push none p) w := by
  constructor
  · rintro (_|i) (_|j) l e f
    · rfl
    · cases e
    · cases f
    exact congrArg some (u.distinct e f)
  rintro (_|i) l e
  · cases e
  exact u.mem i l e

theorem Spaced.add (u : Spaced p w) {i : ι} (v : i ∉ w) :
    Spaced (push (some i) p) (i :: w) := by
  constructor
  · rintro (_|k) (_|l) j e f
    · rfl
    · obtain rfl := Option.some.inj (show some i = some j from e)
      exact (v (u.mem l _ f)).elim
    · obtain rfl := Option.some.inj (show some i = some j from f)
      exact (v (u.mem k _ e)).elim
    exact congrArg some (u.distinct e f)
  rintro (_|k) j e
  · rw [← Option.some.inj (show some i = some j from e)]
    exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (u.mem k j e)

def shareIndex (p : κ → Option ι) (q : κ → Option σ) (i : Option ι) (j : Option σ) : Prop :=
  ∃ x, p x = i ∧ q x = j

def Placed (p : κ → Option ι) (q : κ → Option σ) (w : List ι) (z : List σ) : Prop :=
  Weave (fun i j => shareIndex p q (some i) (some j)) (fun i => shareIndex p q (some i) none)
    (fun j => shareIndex p q none (some j)) w z

theorem Placed.tail (u : Placed p q₀ w z) (i : Option ι) (j : Option σ) :
    Placed (push i p) (push j q₀) w z := by
  unfold Placed at *
  refine u.mono ?_ ?_ ?_
  · rintro _ _ ⟨k,e,f⟩
    exact ⟨some k,e,f⟩
  · rintro _ ⟨k,e,f⟩
    exact ⟨some k,e,f⟩
  rintro _ ⟨k,e,f⟩
  exact ⟨some k,e,f⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
