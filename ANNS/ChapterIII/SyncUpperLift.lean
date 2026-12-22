module

public import ANNS.ChapterIII.SyncUpperTest

/-! # ANNS III.2.71–72. The actual level at a supremum represents compatible maps into the levels -/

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

/-- The limit property holds in the full category of locally ringed spaces.
There are no density conditions on the compatible test maps. -/
theorem upper_lift [Nonempty ι] (a : OrderedBlowups π Z) (f : Monotone cuts)
    (g : ∀ i, S ⟶ (a.level (cuts i)).obj)
    (e : ∀ i j (l : i ≤ j), g j ≫ a.map (f l) = g i) :
    ∃! v : S ⟶ (a.level (⨆ i, cuts i)).obj, ∀ i, v ≫ a.map (le_iSup cuts i) = g i := by
  let P : ∀ {L : LocRingSpC}, (L ⟶ S) → (L ⟶ (a.level (⨆ i, cuts i)).obj) → Prop :=
    fun {_} u v => ∀ i, v ≫ a.map (le_iSup cuts i) = u ≫ g i
  have res : ∀ {L G : LocRingSpC} (u : L ⟶ S) (v : L ⟶ (a.level (⨆ i, cuts i)).obj)
      (j : G ⟶ L), LocallyRingedSpace.IsOpenImmersion u.val →
      LocallyRingedSpace.IsOpenImmersion j.val → P u v → P (j ≫ u) (j ≫ v) := by
    intro L G u v j _ _ h i
    rw [Category.assoc,Category.assoc,h i]
  have uniq : ∀ {L : LocRingSpC} (u : L ⟶ S) (v w : L ⟶ (a.level (⨆ i, cuts i)).obj),
      LocallyRingedSpace.IsOpenImmersion u.val → P u v → P u w → v = w :=
    fun {_} _ _ _ _ b c => a.upper_ext f fun i => (b i).trans (c i).symm
  have loc : ∀ x : S.space, ∃ (G : LocRingSpC) (u : G ⟶ S) (v : G ⟶ (a.level (⨆ i, cuts i)).obj),
      LocallyRingedSpace.IsOpenImmersion u.val ∧ x ∈ range u.val.base ∧ P u v := by
    intro x
    obtain ⟨k⟩ := ‹Nonempty ι›
    obtain ⟨U,hx,d⟩ := a.finite_near ((a.level (cuts k)).proj.val.base ((g k).val.base x))
    obtain ⟨j,hj⟩ := (a.stable_up f d).exists
    obtain ⟨G,u,hu,y,b⟩ := a.in_open_at (g k) hx
    have c : a.InOpen (u ≫ g j) U :=
      b.transfer (by rw [Category.assoc,Category.assoc,a.upper_base f g e j k])
    obtain ⟨v,hv⟩ := a.upper_local f (fun i => u ≫ g i)
      (by intro m n l; rw [Category.assoc,e m n l]) j hj c
    exact ⟨G,u,v,hu,y,hv⟩
  obtain ⟨v,hv⟩ := StrictBlowup.Descent.assemble P res uniq loc
  have w : ∀ i, v ≫ a.map (le_iSup cuts i) = g i := by
    intro i
    apply StrictBlowup.Descent.hom_ext
    intro x
    obtain ⟨G,u,hu,y,b⟩ := hv x
    exact ⟨G,u,hu,y,(Category.assoc _ _ _).symm.trans (b i)⟩
  exact ⟨v,w,fun _ h => a.upper_ext f fun i => (h i).trans (w i).symm⟩

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
