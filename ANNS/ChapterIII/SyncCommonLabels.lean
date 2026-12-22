module

public import ANNS.ChapterIII.SyncSpacedHead

/-! # ANNS III.2.71–72. A common labelling of two transverse contact presentations -/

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

/-- Simultaneously retain the two augmented boundary conditions and
number the original components by a common finite type. The last clause
restores the two original lists from a matching on the numbered families. -/
theorem Rows.common (v : Rows a α β) (u : w.map F = α) (t : z.map H = β)
    (l : Listing w) (r : Listing z)
    (d : Boundary (augmented X (inverse π F))) (c : Boundary (augmented Y (inverse ρ H))) :
    ∃ (κ : Type) (_ : Fintype κ) (G : κ → Set R.space) (J : κ → Set S.space),
      a.Labels G J ∧ Boundary (augmented X (inverse π G)) ∧
      Boundary (augmented Y (inverse ρ J)) ∧
      ∀ b : Pairs T L, b.Labels (inverse π G) (inverse ρ J) →
        Rows b (α.map (preimage π.val.base)) (β.map (preimage ρ.val.base)) := by
  obtain ⟨κ,i,p,q,f,g,b,h⟩ := (v.aligned_of u t).place l.nodup r.nodup
  refine ⟨κ,i,_,_,h,Distinct.augmented_inverse f.distinct π d,
    Distinct.augmented_inverse g.distinct ρ c,?_⟩
  intro a₁ e
  rw [← u,← t,List.map_map,List.map_map]
  exact b.pull e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
