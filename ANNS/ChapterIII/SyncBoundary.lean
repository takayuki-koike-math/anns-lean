module

public import ANNS.ChapterIII.SyncListing
public import ANNS.ChapterIII.MarkedEquivariantBoundary

/-! # ANNS III.2.71–72. Ordered invariant normal crossing boundaries -/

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

/-- A finite normal crossing boundary equipped with a specific order
and with each label invariant under the initial comparisons. -/
def OrderedBoundary (Γ : Comparisons R) (α : List (Set R.space)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (F : ι → Set R.space) (w : List ι),
    Boundary F ∧ Γ.Labels F ∧ Listing w ∧ w.map F = α

namespace OrderedBoundary

theorem empty (Γ : Comparisons R) (h : IsComplexManifold R) : OrderedBoundary Γ [] :=
  ⟨Empty,inferInstance,_,[],Monomial.empty_boundary h,fun i => i.elim,
    ⟨List.nodup_nil,fun i => i.elim⟩,rfl⟩

theorem fixed (v : OrderedBoundary Γ α) : FixedBoundary Γ (covered α) := by
  obtain ⟨ι,t,F,w,b,c,l,rfl⟩ := v
  exact ⟨ι,t,F,b,c,(l.covered_eq F).symm⟩

theorem manifold (v : OrderedBoundary Γ α) : IsComplexManifold R :=
  v.fixed.labelled.simple.1.1.1

theorem closed (v : OrderedBoundary Γ α) : ClosedRow (R := R) α := by
  obtain ⟨ι,t,F,w,b,_,_,rfl⟩ := v
  exact boundary_closed b w

theorem pull (v : OrderedBoundary Γ α) (e : Γ.Generated)
    (π : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion π.val] :
    OrderedBoundary (Γ.carry π) (record (.chart π) α) ∧
    covered (record (.chart π) α) = π.val.base ⁻¹' covered α := by
  obtain ⟨ι,t,F,w,b,c,l,rfl⟩ := v
  rw [record_map]
  refine ⟨⟨ι,t,_,w,b.restrict π,c.pull e (.chart π),l,rfl⟩,?_⟩
  change covered (w.map (inverse π F)) = _
  rw [l.covered_eq,l.covered_eq,selected_inverse]

theorem blow (v : OrderedBoundary Γ α) (e : Γ.Generated)
    (b : Stage π Z) (w : Respects R (covered α) Z) (u : Γ.Fixed Z) :
    OrderedBoundary (Γ.carry π) (record (.blow b) α) ∧
    covered (record (.blow b) α) = π.val.base ⁻¹' (covered α ∪ Z) := by
  obtain ⟨ι,t,F,j,d,c,l,rfl⟩ := v
  rw [l.covered_eq] at w
  rw [record_map]
  refine ⟨⟨Option ι,inferInstance,_,_,d.adapted (w d Subset.rfl) b,
    c.after_blow e b u,l.option,rfl⟩,?_⟩
  change covered ((none :: j.map some).map (after π F Z)) = _
  rw [l.option.covered_eq,l.covered_eq,d.selected_after]

end OrderedBoundary

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
