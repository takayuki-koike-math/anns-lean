module

public import ANNS.ChapterIII.SyncSkip

/-! # ANNS III.2.71–72. A finite history supported away from the other side -/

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

/-- All changes in one history are away from the other space on
the current common charts. The charts may shrink along the history. -/
def Detached : {R S T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} →
    Pairs R S → Route π k → Prop
  | _,_,_,_,_,_,@Route.chart _ _ _ _ => True
  | _,_,_,_,_,a,@Route.blow _ _ _ Z _ => a.Fixed Z ∅
  | _,_,_,_,_,a,@Route.comp _ _ _ π _ _ _ r t => Detached a r ∧ Detached (a.left π) t

namespace Detached

theorem chart (a : Pairs R S) (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    Detached a (.chart i) := trivial

theorem blow (b : Stage π Z) (w : a.Fixed Z ∅) : Detached a (.blow b) := w

theorem comp (v : Detached a r) (w : Detached (a.left π) t) : Detached a (r.comp t) :=
  ⟨v,w⟩

theorem left (v : Detached a r) (e : a.Generated) : (a.left π).Generated := by
  induction r generalizing S with
  | chart i => exact e.left_chart i
  | blow b => exact e.left_off b.over v
  | comp r t ih it =>
    rw [← Pairs.left_comp]
    exact it v.2 (ih v.1 e)

theorem right (v : Detached a.flip s) (e : a.Generated) : (a.right ρ).Generated := by
  induction s generalizing R with
  | chart i => exact e.right_chart i
  | @blow _ _ _ W b =>
    have z : a.flip.Fixed W ∅ := v
    intro G i j n w l
    exact Pairs.Generated.right_off e b (fun {_ _ _} _ _ y => (z y).symm) w l
  | @comp _ _ _ ρ _ _ _ s u ih it =>
    rw [← Pairs.right_comp]
    exact it (a := a.right ρ) v.2 (ih v.1 e)

end Detached

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
