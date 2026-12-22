module

public import ANNS.ChapterIII.SyncUpperCone

/-! # ANNS III.2.71–72. Local tests for descending a map from a decreasing family of cuts -/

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

/-- On an arbitrary test map u to the infimum, compare the proposed
descent v with all the legs, after pullback along a commutative square. -/
def Descends (a : OrderedBlowups π Z) (cuts : ι → LowerSet ℚ)
    (g : ∀ i, (a.level (cuts i)).obj ⟶ S)
    (u : G ⟶ (a.level (⨅ i, cuts i)).obj) (v : G ⟶ S) : Prop :=
  ∀ (k : ι) {L : LocRingSpC} (b : L ⟶ (a.level (cuts k)).obj) (p : L ⟶ G),
    b ≫ a.map (iInf_le cuts k) = p ≫ u → b ≫ g k = p ≫ v

theorem Descends.comp {g : ∀ i, (a.level (cuts i)).obj ⟶ S}
    {u : G ⟶ (a.level (⨅ i, cuts i)).obj} {v : G ⟶ S}
    (d : a.Descends cuts g u v) (j : L ⟶ G) :
    a.Descends cuts g (j ≫ u) (j ≫ v) := by
  intro k M b p e
  rw [← Category.assoc]
  exact d k b (p ≫ j) (by rw [Category.assoc,e])

theorem descends_of_legs (a : OrderedBlowups π Z) (cuts : ι → LowerSet ℚ)
    {g : ∀ i, (a.level (cuts i)).obj ⟶ S}
    {v : (a.level (⨅ i, cuts i)).obj ⟶ S}
    (h : ∀ i, a.map (iInf_le cuts i) ≫ v = g i) :
    a.Descends cuts g (𝟙 _) v := by
  intro k L b p e
  rw [← h k,← Category.assoc,e,Category.comp_id]

variable [Preorder ι] [IsDirectedOrder ι]

theorem lower_unique [Nonempty ι] (a : OrderedBlowups π Z) (f : Antitone cuts)
    {g : ∀ i, (a.level (cuts i)).obj ⟶ S}
    {u : G ⟶ (a.level (⨅ i, cuts i)).obj} {v w : G ⟶ S}
    (d : a.Descends cuts g u v) (e : a.Descends cuts g u w) : v = w := by
  apply StrictBlowup.Descent.hom_ext
  intro x
  obtain ⟨U,hx,b⟩ := a.finite_near ((a.level (⨅ i, cuts i)).proj.val.base (u.val.base x))
  obtain ⟨k,hk⟩ := (a.stable_down f b).exists
  obtain ⟨L,j,hj,y,c⟩ := a.in_open_at u hx
  obtain ⟨l,r,_⟩ := a.transition_lift (iInf_le cuts k) hk _ c
  exact ⟨L,j,hj,y,(d k l j r).symm.trans (e k l j r)⟩

theorem lower_ext [Nonempty ι] (a : OrderedBlowups π Z) (f : Antitone cuts)
    {v w : (a.level (⨅ i, cuts i)).obj ⟶ S}
    (h : ∀ i, a.map (iInf_le cuts i) ≫ v = a.map (iInf_le cuts i) ≫ w) : v = w :=
  a.lower_unique f (a.descends_of_legs cuts h) (a.descends_of_legs cuts (fun _ => rfl))

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
