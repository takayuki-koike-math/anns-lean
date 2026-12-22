module

public import ANNS.ChapterIII.SyncCommonLabels

/-! # ANNS III.2.71–72. Matching two auxiliary ideals and their common labelled boundary -/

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

theorem Pairs.mutual_matching (A : FiniteIdeal R) (B : FiniteIdeal S)
    (F : ι → Set R.space) (H : ι → Set S.space) : Mutual (matching A B F H) := by
  refine ⟨generated_matching A B F H,?_⟩
  rintro G j i k ⟨P,f,g,q,hf,hg,h,v,t,u⟩ _
  exact ⟨P,g,f,q,hg,hf,matching_pair h v,u,t⟩

def axisMatch (C : FiniteIdeal T) (D : FiniteIdeal L) (X : Set T.space)
    (Y : Set L.space) (π : T ⟶ R) (ρ : L ⟶ S) (F : ι → Set R.space)
    (H : ι → Set S.space) : Pairs T L :=
  Pairs.matching C D (augmented X (inverse π F)) (augmented Y (inverse ρ H))

theorem Rows.common_match (v : Rows a α β) (u : w.map F = α) (t : z.map H = β)
    (l : Listing w) (r : Listing z)
    (d : Boundary (augmented X (inverse π F))) (c : Boundary (augmented Y (inverse ρ H)))
    (C : FiniteIdeal T) (D : FiniteIdeal L) :
    ∃ (κ : Type) (_ : Fintype κ) (G : κ → Set R.space) (J : κ → Set S.space),
      a.Labels G J ∧ Boundary (augmented X (inverse π G)) ∧
      Boundary (augmented Y (inverse ρ J)) ∧
      let b := axisMatch C D X Y π ρ G J
      Mutual b ∧ b.Keeps C D ∧ b.Fixed X Y ∧
        Rows b (α.map (preimage π.val.base)) (β.map (preimage ρ.val.base)) := by
  obtain ⟨κ,i,G,J,e,h,g,p⟩ := v.common u t l r d c
  have f := Pairs.labels_matching C D (augmented X (inverse π G)) (augmented Y (inverse ρ J))
  exact ⟨κ,i,G,J,e,h,g,Pairs.mutual_matching _ _ _ _,Pairs.keeps_matching _ _ _ _,
    f none,p _ (fun j => f (some j))⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
