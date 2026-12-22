module

public import ANNS.ChapterIII.SyncLowerLocal

/-! # ANNS III.2.71–72. The infimum represents maps out of a decreasing system of levels -/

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

theorem lower_desc [Nonempty ι] (a : OrderedBlowups π Z) (f : Antitone cuts)
    (g : ∀ i, (a.level (cuts i)).obj ⟶ S)
    (e : ∀ i j (l : i ≤ j), a.map (f l) ≫ g j = g i) :
    ∃! v : (a.level (⨅ i, cuts i)).obj ⟶ S, ∀ i, a.map (iInf_le cuts i) ≫ v = g i := by
  let X := (a.level (⨅ i, cuts i)).obj
  let P : ∀ {G : LocRingSpC}, (G ⟶ X) → (G ⟶ S) → Prop :=
    fun {_} u v => a.Descends cuts g u v
  have res : ∀ {G L : LocRingSpC} (u : G ⟶ X) (v : G ⟶ S) (j : L ⟶ G),
      LocallyRingedSpace.IsOpenImmersion u.val → LocallyRingedSpace.IsOpenImmersion j.val →
      P u v → P (j ≫ u) (j ≫ v) :=
    fun {_ _} _ _ j _ _ d => Descends.comp d j
  have uniq : ∀ {G : LocRingSpC} (u : G ⟶ X) (v w : G ⟶ S),
      LocallyRingedSpace.IsOpenImmersion u.val → P u v → P u w → v = w :=
    fun {_} _ _ _ _ d h => a.lower_unique f d h
  have loc : ∀ x : X.space, ∃ (G : LocRingSpC) (u : G ⟶ X) (v : G ⟶ S),
      LocallyRingedSpace.IsOpenImmersion u.val ∧ x ∈ range u.val.base ∧ P u v := by
    intro x
    obtain ⟨U,hx,c⟩ := a.finite_near ((a.level (⨅ i, cuts i)).proj.val.base x)
    obtain ⟨j,hj⟩ := (a.stable_down f c).exists
    let u := inclusion X (preOpen (a.level (⨅ i, cuts i)).proj U)
    obtain ⟨v,hv⟩ := a.lower_local f g e (u := u) j hj (fun y => y.property)
    exact ⟨_,u,v,inferInstance,⟨⟨x,hx⟩,rfl⟩,hv⟩
  obtain ⟨v,hv⟩ := StrictBlowup.Descent.assemble P res uniq loc
  have w : ∀ i, a.map (iInf_le cuts i) ≫ v = g i := by
    intro k
    apply StrictBlowup.Descent.hom_ext
    intro x
    let m := a.map (iInf_le cuts k)
    obtain ⟨G,u,hu,y,d⟩ := hv (m.val.base x)
    let V : Opens X.space := ⟨_,(embedding u).isOpen_range⟩
    let b := inclusion _ (preOpen m V)
    have s : range (b ≫ m).val.base ⊆ range u.val.base := by
      rintro _ ⟨z,rfl⟩
      exact z.property
    let p := OpenLift.factor u (b ≫ m) s
    have r : p ≫ u = b ≫ m := OpenLift.factor_comp _ _ _
    refine ⟨_,b,inferInstance,⟨⟨x,y⟩,rfl⟩,?_⟩
    rw [d k b p r.symm,← Category.assoc p,r,Category.assoc]
  exact ⟨v,w,fun _ h => a.lower_ext f fun i => (h i).trans (w i).symm⟩

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
