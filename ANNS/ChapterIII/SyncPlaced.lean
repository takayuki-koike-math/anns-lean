module

public import ANNS.ChapterIII.SyncSpaces

/-! # ANNS III.2.71–72. Producing a common finite index set from the matching with omitted entries -/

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

def spacedLabels {Y : Type} (p : κ → Option ι) (F : ι → Set Y) : κ → Set Y :=
  fun i => (p i).elim ∅ F

theorem Aligned.place (u : Aligned a F H w z) (l : w.Nodup) (r : z.Nodup) :
    ∃ (κ : Type) (_ : Fintype κ) (p : κ → Option ι) (q : κ → Option σ),
      Spaced p w ∧ Spaced q z ∧ Placed p q w z ∧
      a.Labels (spacedLabels p F) (spacedLabels q H) := by
  induction u with
  | nil =>
    exact ⟨Empty,inferInstance,fun _ => none,fun _ => none,
      ⟨fun {i} => i.elim,fun i => i.elim⟩,⟨fun {i} => i.elim,fun i => i.elim⟩,
      Weave.nil,fun i => i.elim⟩
  | @both i j w z e _ ih =>
    obtain ⟨hi,x⟩ := List.nodup_cons.mp l
    obtain ⟨hj,y⟩ := List.nodup_cons.mp r
    obtain ⟨κ,t,p,q,h,g,b,c⟩ := ih x y
    refine ⟨Option κ,inferInstance,_,_,h.add hi,g.add hj,
      Weave.both ⟨none,rfl,rfl⟩ (b.tail (some i) (some j)),?_⟩
    rintro (_|v)
    · exact e
    exact c v
  | @left i w z e _ ih =>
    obtain ⟨hi,x⟩ := List.nodup_cons.mp l
    obtain ⟨κ,t,p,q,h,g,b,c⟩ := ih x r
    refine ⟨Option κ,inferInstance,_,_,h.add hi,g.skip,
      Weave.left ⟨none,rfl,rfl⟩ (b.tail (some i) none),?_⟩
    rintro (_|v)
    · exact e
    exact c v
  | @right j w z e _ ih =>
    obtain ⟨hj,y⟩ := List.nodup_cons.mp r
    obtain ⟨κ,t,p,q,h,g,b,c⟩ := ih l y
    refine ⟨Option κ,inferInstance,_,_,h.skip,g.add hj,
      Weave.right ⟨none,rfl,rfl⟩ (b.tail none (some j)),?_⟩
    rintro (_|v)
    · exact e
    exact c v

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
