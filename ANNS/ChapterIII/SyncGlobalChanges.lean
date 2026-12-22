module

public import ANNS.ChapterIII.SyncExactChanges

/-! # ANNS III.2.71–72. Counting just the non-isomorphic global stages for a compact singular set -/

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

namespace OrderedBlowups

theorem global_changes (a : OrderedBlowups π Z) :
    a.changes ⊤ = {t | ¬ IsIso (a.map (Labels.adjacent t))} := by
  ext y
  let V := (a.level (LowerSet.Iio y)).obj
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 V : V ⟶ V).val := iso_open (Iso.refl V)
  apply not_congr
  symm
  apply square_iso_iff (identitySquare _)
  exact Set.range_id

theorem compact_changes (a : OrderedBlowups π Z) (c : IsCompact Z) :
    {t | ¬ IsIso (a.map (Labels.adjacent t))}.Finite ∧
      ∃ l : List ℚ, l.SortedLT ∧
        (∀ t, t ∈ l ↔ ¬ IsIso (a.map (Labels.adjacent t))) ∧
        a.ChainAt (𝟙 R) (𝟙 R) π l ∧
        Steps π Z {t | ¬ IsIso (a.map (Labels.adjacent t))}.ncard := by
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val := iso_open (Iso.refl R)
  have e : range (𝟙 R : R ⟶ R).val.base = ((⊤ : Opens R.space) : Set R.space) := Set.range_id
  have f : (a.active (range (𝟙 R : R ⟶ R).val.base)).Finite := by
    rw [e]; exact a.active_global c
  have b : (a.changes ⊤).Finite := (a.active_global c).subset (a.changes_subset ⊤)
  refine ⟨a.global_changes ▸ b,a.changed ⊤ b,changed_sorted b,?_,
    chain_of_changes (identitySquare π) e f b,?_⟩
  · intro y
    exact (mem_changed b).trans (Set.ext_iff.mp a.global_changes y)
  rw [← a.global_changes]
  exact a.steps_of_changes (identitySquare π) e f

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
