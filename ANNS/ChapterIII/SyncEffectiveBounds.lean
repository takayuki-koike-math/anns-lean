module

public import ANNS.ChapterIII.SyncLowerCocone

/-! # ANNS III.2.71–72. Bounds on cuts detected by the globally nonisomorphic stages -/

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
variable {ι : Type*} {cuts : ι → LowerSet ℚ}

namespace OrderedBlowups

theorem over_full_iff (π : T ⟶ R) (p : R ⟶ S) :
    IsIso π ↔ IsoOver π (preOpen p ⊤) := by
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val := iso_open (Iso.refl R)
  apply square_iso_iff (identitySquare π)
  ext x
  exact ⟨fun _ => trivial,fun _ => ⟨_,rfl⟩⟩

theorem global_interval (a : OrderedBlowups π Z) (b : B ≤ C) :
    IsIso (a.map b) ↔ betweenLabels B C (a.changes ⊤) = ∅ :=
  (over_full_iff _ (a.level B).proj).trans (a.interval_iso_iff b)

theorem global_change (a : OrderedBlowups π Z) (t : ℚ) :
    t ∈ a.changes ⊤ ↔ ¬ IsIso (a.map (Labels.adjacent t)) :=
  not_congr (over_full_iff _ (a.level (LowerSet.Iio t)).proj).symm

theorem upper_gap (a : OrderedBlowups π Z) (h : ∀ i, cuts i ≤ C) :
    IsIso (a.map (iSup_le h)) ↔
      ∀ t ∈ a.changes ⊤, t ∈ C → ∃ i, t ∈ cuts i := by
  rw [a.global_interval]
  constructor
  · intro w t b c
    have s : t ∈ ((⨆ i, cuts i : LowerSet ℚ) : Set ℚ) :=
      Classical.byContradiction fun u => w.le ⟨u,c,b⟩
    rw [LowerSet.coe_iSup] at s
    exact mem_iUnion.mp s
  intro w
  apply Set.eq_empty_of_forall_notMem
  rintro t ⟨b,c,d⟩
  obtain ⟨i,e⟩ := w t d c
  exact b (le_iSup cuts i e)

theorem lower_gap (a : OrderedBlowups π Z) (h : ∀ i, B ≤ cuts i) :
    IsIso (a.map (le_iInf h)) ↔
      ∀ t ∈ a.changes ⊤, t ∉ B → ∃ i, t ∉ cuts i := by
  rw [a.global_interval]
  constructor
  · intro w t b c
    by_contra! g
    apply show t ∉ (∅ : Set ℚ) from id
    apply w.le
    refine ⟨c,?_,b⟩
    change t ∈ ((⨅ i, cuts i : LowerSet ℚ) : Set ℚ)
    rw [LowerSet.coe_iInf]
    exact mem_iInter.mpr g
  intro w
  apply Set.eq_empty_of_forall_notMem
  rintro t ⟨b,c,d⟩
  obtain ⟨i,e⟩ := w t d b
  exact e (iInf_le cuts i c)

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
