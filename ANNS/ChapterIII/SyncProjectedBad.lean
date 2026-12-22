module

public import ANNS.ChapterIII.SyncTrivialBlowup
public import ANNS.ChapterIII.OkaProperImages

/-! # ANNS III.2.71–72. Nontrivial loci as proper images of non-principal loci -/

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
open QuotientCoherence (germAt local_relations)
variable {I : DefiningIdeal R} {A : Type} [CommRing A] [IsLocalRing A]
    {ι : Type} [Fintype ι] {n m : ℕ}

namespace OrderedBlowups

def centerIdeal (a : OrderedBlowups π Z) (t : ℚ) :=
  vanishing (a.level (LowerSet.Iio t)).obj (a.center t)

theorem bad_analytic (a : OrderedBlowups π Z) (t : ℚ) :
    AnalyticSubset (a.level (LowerSet.Iio t)).obj (SurfaceDescent.bad (a.centerIdeal t)) :=
  PrincipalTest.analytic_bad (a.proper _).source
    (finite_vanishing (a.proper _).source (a.stage t).over.analytic)

theorem changes_bad :
    t ∈ a.changes U ↔
      ((U : Set R.space) ∩ ((a.level (LowerSet.Iio t)).proj.val.base ''
        SurfaceDescent.bad (a.centerIdeal t))).Nonempty := by
  let B := LowerSet.Iio t
  let V : Opens (a.level B).obj.space := preOpen (a.level B).proj U
  have k := PrincipalTest.stage_iff_avoids (U := V) (a.stage t)
  change ¬ IsoOver (a.map (Labels.adjacent t)) V ↔ _
  rw [k,Set.not_disjoint_iff_nonempty_inter]
  constructor
  · rintro ⟨x,hx,g⟩
    exact ⟨_,hx,x,g,rfl⟩
  rintro ⟨_,hx,x,g,rfl⟩
  exact ⟨x,hx,g⟩

theorem changeSupport_eq (a : OrderedBlowups π Z) (t : ℚ) :
    a.changeSupport t =
      (a.level (LowerSet.Iio t)).proj.val.base '' SurfaceDescent.bad (a.centerIdeal t) := by
  ext x
  constructor
  · intro h
    by_contra e
    have b := (a.proper (LowerSet.Iio t)).proper.isClosedMap _ (analytic_closed (a.bad_analytic t))
    let V : Opens R.space := ⟨_,b.isOpen_compl⟩
    obtain ⟨y,hy,g⟩ := changes_bad.mp (h V e)
    exact hy g
  intro h V hx
  exact changes_bad.mpr ⟨x,hx,h⟩

theorem analytic_changeSupport (a : OrderedBlowups π Z) (t : ℚ) :
    AnalyticSubset R (a.changeSupport t) := by
  rw [a.changeSupport_eq]
  have p := a.proper (LowerSet.Iio t)
  exact analytic_proper_image _ p.source p.target (a.bad_analytic t)
    (p.proper.comp (analytic_closed (a.bad_analytic t)).isClosedEmbedding_subtypeVal.isProperMap)

theorem analytic_support (a : OrderedBlowups π Z) (t : ℚ) :
    AnalyticSubset R (a.support t) := by
  rw [← a.projects]
  have p := a.proper (LowerSet.Iio t)
  exact analytic_proper_image _ p.source p.target (a.stage t).over.analytic
    (p.proper.comp (analytic_closed (a.stage t).over.analytic).isClosedEmbedding_subtypeVal.isProperMap)

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
