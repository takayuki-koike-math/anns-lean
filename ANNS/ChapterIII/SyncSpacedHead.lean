module

public import ANNS.ChapterIII.SyncSpacedBoundary

/-! # ANNS III.2.71–72. Adjoining the chosen equation to a common numbering -/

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
variable {F : ι → Set R.space} {H : σ → Set S.space}
variable {a : Pairs R S}
variable {κ υ : Type} {p : κ → Option ι} {q₀ : κ → Option σ}
    {w : List ι} {z : List σ} {α : List (Set R.space)} {β : List (Set S.space)}
    {Z₀ : Set R.space} {W₀ : Set S.space}
    {P₀ : ι → σ → Prop} {L₀ : ι → Prop} {R₀ : σ → Prop}
    {b : Pairs T L}

def withHead (p : κ → Option ι) : Option κ → Option (Option ι)
  | none => some none
  | some k => (p k).map some

theorem Distinct.head (v : Distinct p) : Distinct (withHead p) := by
  rintro (_|i) (_|j) l e f
  · rfl
  · have h := e.trans f.symm
    cases g : p j <;> simp [withHead,g] at h
  · have h := e.trans f.symm
    cases g : p i <;> simp [withHead,g] at h
  cases g : p i with
  | none => simp [withHead,g] at e
  | some x =>
    cases t : p j with
    | none => simp [withHead,t] at f
    | some y =>
      have h : x = y := Option.some.inj (Option.some.inj
        (show some (some x) = some (some y) by
          simpa only [withHead,g,t,Option.map_some] using e.trans f.symm))
      subst y
      exact congrArg some (v g t)

theorem Distinct.augmented (v : Distinct p) (d : Boundary (Monomial.augmented Z F)) :
    Boundary (Monomial.augmented Z (spacedLabels p F)) := by
  have h : spacedLabels (withHead p) (Monomial.augmented Z F) =
      Monomial.augmented Z (spacedLabels p F) := by
    funext i
    cases i with
    | none => rfl
    | some k =>
      change ((p k).map some).elim ∅ (Monomial.augmented Z F) = (p k).elim ∅ F
      cases p k <;> rfl
  rw [← h]
  exact Distinct.boundary (Distinct.head v) d

theorem Distinct.augmented_inverse (v : Distinct p) (π : T ⟶ R)
    (d : Boundary (Monomial.augmented X (inverse π F))) :
    Boundary (Monomial.augmented X (inverse π (spacedLabels p F))) := by
  rw [spaced_inverse]
  exact v.augmented d

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
