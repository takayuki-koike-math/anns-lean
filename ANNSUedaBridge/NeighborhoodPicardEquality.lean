module

public import ANNSUedaBridge.NeighborhoodPicardSystem

/-! # ANNS IV.6.4–5. Equality on a smaller neighborhood and restriction to the center. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.AlgebraicTopology ANNS.LineClass ANNS.CousinData ANNS.CousinData.Flat
open Potentials FlatLines OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterII.Transition FlatClass FlatClass.Extension
open scoped Classical
namespace ComparisonLine
attribute [local instance] has_ext
variable {R T : LocRingSpC} {X : TopCat.{0}} {Z : Set X}
set_option maxHeartbeats 440000
set_option maxRecDepth 5500
variable {Y : TopCat.{0}}
open LocRingSpC
attribute [local instance] OpenLift.incl_open
variable {S : LocRingSpC} {U V W : Opens R.space}

variable (f : T ⟶ R)
open SpaceBundle
variable {f}

variable {l : Pic T}
open CategoryTheory.Limits
attribute [local instance] preserves

theorem germ_eq (h : base f ⊆ (U : Set R.space)) (k : base f ⊆ (V : Set R.space))
    (p : Class U) (q : Class V) :
    germ h p = germ k q ↔
      ∃ (W : Opens R.space) (_ : base f ⊆ (W : Set R.space)) (i : W ≤ U) (j : W ≤ V),
        pull (nest i) p = pull (nest j) q := by
  have t := colimit_eq_iff (system f) (i:=op ⟨U,h⟩) (j:=op ⟨V,k⟩) (xi:=p) (xj:=q)
  refine t.trans ⟨?_,?_⟩
  · rintro ⟨J,b,c,d⟩
    exact ⟨J.unop.val,J.unop.property,leOfHom b.unop,leOfHom c.unop,d⟩
  rintro ⟨W,w,i,j,t⟩
  exact ⟨op ⟨W,w⟩,(homOfLE i).op,(homOfLE j).op,t⟩

theorem germ_shrink (h : base f ⊆ (U : Set R.space)) (i : U ≤ V) (p : Class V) :
    germ h (pull (nest i) p) = germ (h.trans i) p := by
  apply (germ_eq _ _ _ _).mpr
  exact ⟨U,h,le_rfl,i,by rw [nest_refl,pull_id]⟩

theorem core_nest (h : base f ⊆ (U : Set R.space)) (i : U ≤ V) :
    core f h ≫ nest i = core f (h.trans i) := by
  let := OpenLift.mono (R.inclusion V)
  rw [← cancel_mono (R.inclusion V),Category.assoc,nest_comp,core_comp,core_comp]

def toCenter (f : T ⟶ R) : Cocone (system f) where
  pt := AddCommGrpCat.of (Pic T)
  ι := {
    app := fun A => AddCommGrpCat.ofHom (pull (core f A.unop.property))
    naturality := by
      intro A B i
      apply ConcreteCategory.hom_ext
      intro p
      let j : B.unop.val ≤ A.unop.val := leOfHom i.unop
      change pull (core f B.unop.property) (pull (nest j) p) =
        pull (core f A.unop.property) p
      rw [← pull_comp,core_nest] }

def onCenter (f : T ⟶ R) : Germ f →+ Pic T :=
  (colimit.desc (system f) (toCenter f)).hom

theorem germ_center (h : base f ⊆ (U : Set R.space)) (p : Class U) :
    onCenter f (germ h p) = pull (core f h) p :=
  ConcreteCategory.congr_hom (colimit.ι_desc (toCenter f) (op ⟨U,h⟩)) p

end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
