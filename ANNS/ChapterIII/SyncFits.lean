module

public import ANNS.ChapterIII.SyncBoundary

/-! # ANNS III.2.71–72. retention of target fibers and compatibility with each changing boundary -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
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

/-- All open restrictions in the history must retain the entire
inverse image of the target, including exceptional fibers. -/
def Retains : {R T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} →
    Route π k → Set R.space → Prop
  | _,_,_,_,@Route.chart _ _ i _,K => K ⊆ range i.val.base
  | _,_,_,_,.blow _,_ => True
  | _,_,_,_,@Route.comp _ _ _ π _ _ _ r t,K => Retains r K ∧ Retains t (π.val.base ⁻¹' K)

/-- Compatibility with the initial boundary and the successive
exceptional divisors, including the ones from skipped steps. -/
def Fits : {R T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} →
    Route π k → IsComplexManifold R → Set R.space → Prop
  | _,_,_,_,@Route.chart _ _ _ _,_,_ => True
  | _,_,_,_,@Route.blow _ _ _ Z _,_,K => Respects _ K Z
  | _,_,_,_,@Route.comp _ _ _ _ _ _ _ r t,h,K =>
    Fits r h K ∧ Fits t (r.manifold h) (r.boundary h K)

theorem Retains.comp (v : Retains r K) (w : Retains t (π.val.base ⁻¹' K)) :
    Retains (r.comp t) K := ⟨v,w⟩

theorem Fits.comp (v : Fits r h Z) (w : Fits t (r.manifold h) (r.boundary h Z)) :
    Fits (r.comp t) h Z := ⟨v,w⟩

theorem Retains.mono (v : Retains r K) (w : Z ⊆ K) : Retains r Z := by
  induction r with
  | chart i => exact w.trans v
  | blow b => exact trivial
  | comp r t ih it => exact ⟨ih v.1 w,it v.2 (preimage_mono w)⟩

theorem Fits.mono (v : Fits r h K) (w : Z ⊆ K) : Fits r h Z := by
  induction r with
  | chart i => exact trivial
  | blow b => exact Respects.mono v w
  | comp r t ih it =>
    exact ⟨ih v.1 w,it v.2 (union_subset_union (preimage_mono w) Subset.rfl)⟩

theorem Retains.compact (v : Retains r K) (c : IsCompact K) :
    IsCompact (π.val.base ⁻¹' K) := by
  induction r with
  | chart i => exact compact_preimage_open i v c
  | blow b => exact b.over.proper.isCompact_preimage c
  | comp r t ih it => exact it v.2 (ih v.1 c)

theorem OrderedBoundary.carry (p : OrderedBoundary Γ α) (e : Γ.Generated)
    (v : r.Invariant Γ) (w : Fits r h (covered α)) :
    OrderedBoundary (Γ.carry π) (record r α) ∧
    covered (record r α) = r.boundary h (covered α) := by
  induction r with
  | chart i =>
    rw [Route.boundary_chart]
    exact p.pull e i
  | blow b =>
    rw [Route.boundary_blow]
    exact p.blow e b w v
  | comp r t ih it =>
    obtain ⟨b,c⟩ := ih p e v.1 w.1
    have d := w.2
    rw [← c] at d
    rw [← Comparisons.carry_comp,Route.boundary_comp,← c]
    exact it b (Route.Invariant.generated v.1 e h) v.2 d

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
