module

public import ANNS.ChapterIII.SyncRows

/-! # ANNS III.2.71–72. Strict transforms on matched charts and chronological boundary records -/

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

def ClosedRow (α : List (Set R.space)) : Prop := ∀ X ∈ α, IsClosed X

/-- Record the labels on the current space in the order in which
they will be inspected. The latest exceptional component comes first. -/
def record : {R T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} → Route π k →
    List (Set R.space) → List (Set T.space)
  | _,_,_,_,@Route.chart _ _ i _,α => α.map (preimage i.val.base)
  | _,_,π,_,@Route.blow _ _ _ Z _,α => (π.val.base ⁻¹' Z) :: α.map (strict π Z)
  | _,_,_,_,@Route.comp _ _ _ _ _ _ _ r t,α => record t (record r α)

theorem ClosedRow.or_empty (c : ClosedRow (R := R) α) (t : Z ∈ α ∨ Z = ∅) : IsClosed Z := by
  rcases t with h|rfl
  · exact c _ h
  exact isClosed_empty

theorem ClosedRow.recorded (c : ClosedRow (R := R) α) (r : Route π k) :
    ClosedRow (R := T) (record r α) := by
  induction r with
  | chart i =>
    intro Y h
    obtain ⟨Z,t,rfl⟩ := List.mem_map.mp h
    exact (c _ t).preimage i.val.base.hom.continuous
  | @blow R T π Z b =>
    intro Y v
    rcases List.mem_cons.mp v with rfl|t
    · exact (analytic_closed b.smooth.1).preimage π.val.base.hom.continuous
    obtain ⟨K,_,rfl⟩ := List.mem_map.mp t
    exact isClosed_closure
  | comp r t ih it => exact it (ih c)

theorem strict_empty (π : T ⟶ R) (Z : Set R.space) : strict π Z ∅ = ∅ := by
  simp [strict]

theorem strict_on_open [hf : LocallyRingedSpace.IsOpenImmersion f.val] :
    f.val.base ⁻¹' strict π Z K =
      closure ((f ≫ π).val.base ⁻¹' K \ (f ≫ π).val.base ⁻¹' Z) := by
  have t : IsOpenMap f.val.base := hf.base_open.isOpenMap
  rw [strict,t.preimage_closure_eq_closure_preimage f.val.base.hom.continuous]
  rfl

theorem strict_missing [LocallyRingedSpace.IsOpenImmersion f.val]
    (k : IsClosed K) (h : (f ≫ π).val.base ⁻¹' Z = ∅) :
    f.val.base ⁻¹' strict π Z K = (f ≫ π).val.base ⁻¹' K := by
  rw [strict_on_open,h,sdiff_empty,(k.preimage (f ≫ π).val.base.hom.continuous).closure_eq]

theorem Pairs.Fixed.strict_both (w : a.Fixed K E) (v : a.Fixed Z W)
    (e : a.Generated) (π : T ⟶ R) (s : Route ρ l) :
    (a.carry π ρ).Fixed (strict π Z K) (strict ρ W E) := by
  intro G f g _ _ u
  have t := s.comp (.chart g)
  rw [strict_on_open,strict_on_open,w.along e u t,v.along e u t]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
