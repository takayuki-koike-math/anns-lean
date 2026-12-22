module

public import ANNS.ChapterIII.SyncPlacedRows
public import ANNS.ChapterIII.MonomialAxisCriterion

/-! # ANNS III.2.71–72. Normal crossings are preserved under relabelling with empty entries -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1510000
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

theorem Distinct.embed (v : Distinct p) (F : ι → Set R.space) (x : R.space) :
    ∃ t : through (spacedLabels p F) x ↪ through F x,
      ∀ i, spacedLabels p F i.val = F (t i).val := by
  have e : ∀ i : through (spacedLabels p F) x,
      ∃ j : through F x, p i.val = some j.val ∧ spacedLabels p F i.val = F j.val := by
    rintro ⟨i,h⟩
    change x ∈ (p i).elim ∅ F at h
    cases g : p i with
    | none => rw [g] at h; exact (show False from h).elim
    | some j =>
      rw [g] at h
      exact ⟨⟨j,h⟩,rfl,by change (p i).elim ∅ F = F j; rw [g]; rfl⟩
  choose f t u using e
  refine ⟨⟨f,?_⟩,u⟩
  intro i j h
  apply Subtype.ext
  exact v (t i) (by rw [h]; exact t j)

theorem Distinct.boundary (v : Distinct p) (b : Boundary F) : Boundary (spacedLabels p F) := by
  apply Monomial.of_axes b.manifold
  intro x
  obtain ⟨t,e⟩ := v.embed F x
  obtain ⟨a⟩ := b.charts x
  refine ⟨⟨a.dim,a.dom,a.map,a.immersion,a.p,a.zero,a.here,t.trans a.slot,?_⟩⟩
  intro i y
  by_cases h : x ∈ spacedLabels p F i
  · let j : through (spacedLabels p F) x := ⟨i,h⟩
    have g : a.map.val.base y ∈ spacedLabels p F i ↔ y.val (a.slot (t j)) = 0 := by
      change a.map.val.base y ∈ spacedLabels p F j.val ↔ _
      rw [e]
      exact a.on (t j).property y
    exact ⟨fun m => ⟨h,g.mp m⟩,fun ⟨_,r⟩ => g.mpr r⟩
  refine iff_of_false ?_ (fun ⟨u,_⟩ => h u)
  change a.map.val.base y ∉ (p i).elim ∅ F
  change x ∉ (p i).elim ∅ F at h
  cases g : p i with
  | none => exact id
  | some j =>
    rw [g] at h
    exact a.off (i := j) h y

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
