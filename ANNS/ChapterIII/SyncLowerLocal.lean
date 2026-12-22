module

public import ANNS.ChapterIII.SyncLowerTest

/-! # ANNS III.2.71–72. Local descent via a common later index -/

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

theorem lower_local (a : OrderedBlowups π Z) (f : Antitone cuts)
    (g : ∀ i, (a.level (cuts i)).obj ⟶ S)
    (e : ∀ i j (l : i ≤ j), a.map (f l) ≫ g j = g i)
    {u : G ⟶ (a.level (⨅ i, cuts i)).obj}
    (j : ι) (h : IsoOver (a.map (iInf_le cuts j))
      (preOpen (a.level (⨅ i, cuts i)).proj U))
    (c : a.InOpen u U) : ∃ v : G ⟶ S, a.Descends cuts g u v := by
  obtain ⟨l,r,_⟩ := a.transition_lift (iInf_le cuts j) h _ c
  refine ⟨l ≫ g j,?_⟩
  intro k L b p w
  obtain ⟨n,hj,hk⟩ := exists_ge_ge j k
  have z : (p ≫ l) ≫ a.map (f hj) = b ≫ a.map (f hk) := by
    apply a.transition_cancel (iInf_le cuts n)
      (a.subinterval_iso (iInf_le cuts j) h le_rfl (iInf_le cuts n) (f hj))
      _ (((c.of_interval r).comp p).interval _)
    rw [Category.assoc,Category.assoc b,a.compose,a.compose,Category.assoc,r,w]
  rw [← Category.assoc,← e k n hk,← e j n hj,← Category.assoc,← Category.assoc,z]

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
