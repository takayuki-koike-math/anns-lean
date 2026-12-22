module

public import ANNSUedaBridge.UnitaryExtensionUnique
public import ANNS.ChapterII.CompactNeighborhood
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

/-! # ANNS IV.6.4–5. Picard group of the germ along an embedded center. -/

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
abbrev Region (f : T ⟶ R) := Along.Neighborhood (X:=R.space.toTopCat) (base f)

def system (f : T ⟶ R) : (Region f)ᵒᵖ ⥤ AddCommGrpCat.{1} where
  obj A := AddCommGrpCat.of (Class A.unop.val)
  map k := AddCommGrpCat.ofHom (pull (nest (R:=R) (leOfHom k.unop)))
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro p
    change pull (nest (le_refl A.unop.val)) p = p
    rw [nest_refl,pull_id]
  map_comp {A B C} k j := by
    apply ConcreteCategory.hom_ext
    intro p
    let b : B.unop.val ≤ A.unop.val := leOfHom k.unop
    let d : C.unop.val ≤ B.unop.val := leOfHom j.unop
    change pull (nest (d.trans b)) p = pull (nest d) (pull (nest b) p)
    rw [← nest_trans d b,pull_comp]

abbrev Germ (f : T ⟶ R) := colimit (system f)

def germ (h : base f ⊆ (U : Set R.space)) : Class U →+ Germ f :=
  (colimit.ι (system f) (op ⟨U,h⟩)).hom

theorem preserves :
    PreservesFilteredColimitsOfSize.{0,0} (CategoryTheory.forget AddCommGrpCat.{1}) :=
  preservesFilteredColimitsOfSize_of_univLE.{1,1} _

attribute [local instance] preserves

theorem represented (p : Germ f) :
    ∃ (U : Opens R.space) (h : base f ⊆ (U : Set R.space)) (q : Class U),germ h q = p := by
  obtain ⟨V,q,t⟩ := Concrete.colimit_exists_rep (system f) p
  exact ⟨V.unop.val,V.unop.property,q,t⟩

end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
