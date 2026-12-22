module

public import ANNS.ChapterIII.SyncIntervalBound

/-! # ANNS III.2.71–72. Detecting every subinterval of a trivial transition -/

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


open LocalBlowups
variable {R S T G J L M N P Q : LocRingSpC} {Z K : Set R.space}
    {π : T ⟶ R} {σ : S ⟶ R} {i : G ⟶ R} {q : J ⟶ G} {p : N ⟶ J} {r : M ⟶ N}
    {a : OrderedBlowups π Z} {U : Opens R.space} {t : ℚ} {l : List ℚ}
    {B C E : LowerSet ℚ}
variable {V W : Opens R.space} {x : R.space} {F : ℚ → Set R.space}

namespace OrderedBlowups

theorem preOpen_transition (a : OrderedBlowups π Z) (b : B ≤ C) (U : Opens R.space) :
    preOpen (a.map b) (preOpen (a.level B).proj U) = preOpen (a.level C).proj U := by
  ext y
  change ((a.map b) ≫ (a.level B).proj).val.base y ∈ U ↔ _
  rw [a.comm]
  rfl

theorem earlier_transition (a : OrderedBlowups π Z) (b : B ≤ C)
    {j : G ⟶ (a.level B).obj} [LocallyRingedSpace.IsOpenImmersion j.val] (l : B ≤ E) (k : E ≤ C)
    (d : Square j (𝟙 G) (a.map b)) : Nonempty (Square j (𝟙 G) (a.map l)) := by
  apply section_square (a.modification l) (v := d.lift ≫ a.map k)
  rw [Category.assoc,a.compose,d.on_id]

/-- A composite cannot be an isomorphism over U unless each of its
subintervals is an isomorphism over the corresponding full inverse image. -/
theorem subinterval_iso (a : OrderedBlowups π Z) (b : B ≤ C)
    (h : IsoOver (a.map b) (preOpen (a.level B).proj U))
    {D : LowerSet ℚ} (l : B ≤ D) (v : D ≤ E) (w : E ≤ C) :
    IsoOver (a.map v) (preOpen (a.level D).proj U) := by
  obtain ⟨d⟩ := identity_restriction h
  obtain ⟨p⟩ := a.earlier_transition b l (v.trans w) d
  obtain ⟨q⟩ := a.earlier_transition b (l.trans v) w d
  obtain ⟨g,_⟩ := relative_square (a.modification l) (a.modification (l.trans v))
    (a.compose l v) p (p₁ := 𝟙 _) (by rw [Category.id_comp]; exact q)
  apply iso_region g
  rw [p.full,OpenLift.incl_range,← a.preOpen_transition l]
  exact Subset.rfl

theorem interval_no_changes (a : OrderedBlowups π Z) (b : B ≤ C)
    (h : IsoOver (a.map b) (preOpen (a.level B).proj U)) :
    betweenLabels B C (a.changes U) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro t ⟨f,g,k⟩
  have u : B ≤ LowerSet.Iio t :=
    fun y e => show y < t from lt_of_not_ge fun v => f (B.lower v e)
  have v : LowerSet.Iic t ≤ C := fun y e => C.lower (show y ≤ t from e) g
  exact k (a.subinterval_iso b h u (Labels.adjacent t) v)

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
