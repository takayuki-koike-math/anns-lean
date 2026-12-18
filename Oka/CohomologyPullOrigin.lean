module

public import Oka.DegreeGapLocus
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! Pullback along any continuous map, using the exact inverse image on Ext. Adapted from the origin construction in ANNS II.3.112, here for the constant sheaf on the whole space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CohomologyPull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Cartan ClosedSupport CategoryTheory.Abelian
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (i : TopCat.of X ⟶ TopCat.of Y) {F G : AbSheaf Y}
variable {C C' : ShortComplex (AbSheaf Y)} (h : C.ShortExact)
variable (q : ℕ)

set_option synthInstance.maxHeartbeats 170000
attribute [local instance] CompactTrace.left CompactTrace.right

theorem additive : (inverseImage i).Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryProducts (inverseImage i)
  exact Functor.additive_of_preservesBinaryBiproducts _

attribute [local instance] additive

abbrev integers (Y : Type) [TopologicalSpace Y] : AbSheaf Y :=
  (constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0}).obj
    (AddCommGrpCat.of (ULift.{0} ℤ))

abbrev sections (F : AbSheaf Y) : F.H 0 ≃+ ASec F ⊤ :=
  Sheaf.H.equiv₀ F (isTerminalTop (α := Opens Y))

abbrev onSections (F : AbSheaf Y) : ASec F ⊤ →+ ASec ((inverseImage i).obj F) ⊤ :=
  aa ((adjunction i).unit.app F) ⊤

def origin : ((inverseImage i).obj (integers Y)).H 0 :=
  (sections _).symm (onSections i _ (sections (integers Y) (Ext.mk₀ (𝟙 _))))

def pull (F : AbSheaf Y) (q : ℕ) :
    F.H q →+ ((inverseImage i).obj F).H q where
  toFun x := (origin i).comp (Ext.mapExactFunctor.{0,0} (inverseImage i) x) (zero_add _)
  map_zero' := by rw [Ext.mapExactFunctor_zero,Ext.comp_zero]
  map_add' x y := by rw [Ext.mapExactFunctor_add,Ext.comp_add]

theorem exact (h : C.ShortExact) : (C.map (inverseImage i)).ShortExact :=
  h.map_of_exact _
end Oka.Grauert.CohomologyPull
