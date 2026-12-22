module

public import ANNS.ChapterIII.SyncLocalLegs

/-! # ANNS III.2.71–72. Lifting compatible maps through an increasing family of cuts -/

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
variable {ι : Type*} [Preorder ι] {cuts : ι → LowerSet ℚ}
variable [IsDirectedOrder ι]

namespace OrderedBlowups

theorem upper_base (a : OrderedBlowups π Z) (f : Monotone cuts)
    (g : ∀ i, S ⟶ (a.level (cuts i)).obj)
    (e : ∀ i j (l : i ≤ j), g j ≫ a.map (f l) = g i) (i j : ι) :
    g i ≫ (a.level (cuts i)).proj = g j ≫ (a.level (cuts j)).proj := by
  obtain ⟨k,p,q⟩ := exists_ge_ge i j
  rw [← e i k p,← e j k q,Category.assoc,Category.assoc,a.comm,a.comm]

/-- The open need only be stable for one index j. This suffices for all
indices, including those incomparable to j in the directed order. -/
theorem upper_local (a : OrderedBlowups π Z) (f : Monotone cuts)
    (g : ∀ i, S ⟶ (a.level (cuts i)).obj)
    (e : ∀ i j (l : i ≤ j), g j ≫ a.map (f l) = g i)
    (j : ι) (h : IsoOver (a.map (le_iSup cuts j)) (preOpen (a.level (cuts j)).proj U))
    (b : a.InOpen (g j) U) :
    ∃ v : S ⟶ (a.level (⨆ i, cuts i)).obj, ∀ i, v ≫ a.map (le_iSup cuts i) = g i := by
  obtain ⟨v,w,_⟩ := a.transition_lift (le_iSup cuts j) h (g j) b
  refine ⟨v,fun i => ?_⟩
  obtain ⟨k,p,q⟩ := exists_ge_ge i j
  have z : v ≫ a.map (le_iSup cuts k) = g k := by
    apply a.transition_cancel (f q) (a.subinterval_iso (le_iSup cuts j) h le_rfl (f q)
      (le_iSup cuts k)) _ ((b.of_interval w).interval _)
    rw [Category.assoc,a.compose,e j k q]
    exact w
  rw [← e i k p,← z,Category.assoc,a.compose]

theorem upper_ext [Nonempty ι] (a : OrderedBlowups π Z) (f : Monotone cuts)
    {u v : S ⟶ (a.level (⨆ i, cuts i)).obj}
    (h : ∀ i, u ≫ a.map (le_iSup cuts i) = v ≫ a.map (le_iSup cuts i)) : u = v := by
  apply a.hom_ext_at
  intro U c
  obtain ⟨j,hj⟩ := (a.stable_up f c).exists
  exact ⟨_,le_iSup cuts j,hj,h j⟩

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
