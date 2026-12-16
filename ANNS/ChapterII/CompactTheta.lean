module

public import ANNS.ChapterII.RingedAdjunction
public import ANNS.ChapterII.CompactTraceTop
public import ANNS.ChapterII.CechShiftSequence
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! # ANNS II.3.112. Restriction to the compact subspace via the exact inverse image on Ext -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

namespace Along

variable {F : AbSheaf X} {Z : Set X}

variable {U V : Opens X} {G : AbSheaf X} {n : ℕ}
open Trace

abbrev inverse (Z : Set X) := TopCat.Sheaf.pullback AddCommGrpCat.{u} (incl Z)

theorem exact_inverse {Y : TopCat.{u}} (f : Y ⟶ X) :
    ExactFunctor (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) := by
  constructor
  · let : RepresentablyFlat (Opens.map f) := inferInstance
    unfold TopCat.Sheaf.pullback
    apply +allowSynthFailures CategoryTheory.Functor.sheafPullbackConstruction.preservesFiniteLimits
  · infer_instance

theorem left (Z : Set X) : PreservesFiniteLimits (inverse Z) := (exact_inverse (incl Z)).1
theorem right (Z : Set X) : PreservesFiniteColimits (inverse Z) := (exact_inverse (incl Z)).2

attribute [local instance] left right

abbrev ambient (F : AbSheaf X) (V : Opens X) (n : ℕ) := Ext.{u} (generator V) F n

abbrev change (i : U ≤ V) : generator U ⟶ generator V :=
  ((CategoryTheory.Functor.whiskeringRight (Opens X)ᵒᵖ (Type u) AddCommGrpCat.{u}).obj AddCommGrpCat.free ⋙ presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map (yoneda.map (homOfLE i))

def restriction (i : U ≤ V) (x : ambient F V n) : ambient F U n :=
  (Ext.mk₀ (change i)).comp x (zero_add _)

theorem additive (Z : Set X) : (inverse Z).Additive :=
  by
    have := preservesBinaryBiproducts_of_preservesBinaryProducts (inverse Z)
    exact Functor.additive_of_preservesBinaryBiproducts _

attribute [local instance] additive

/-- Restrict the tautological section of the free sheaf on V. -/
def origin (h : Z ⊆ (V : Set X)) : Hs (Trace.inv Z (generator V)) 0 :=
  (Sheaf.H.equiv₀.{u} _ (isTerminalTop (α := Opens (TopCat.of Z)))).symm
    (restrictTop Z (generator V) V h (sectionsEquiv V (generator V) (𝟙 _)))

def theta (h : Z ⊆ (V : Set X)) (F : AbSheaf X) (n : ℕ) :
    ambient F V n →+ Hs (Trace.inv Z F) n where
  toFun x := (origin h).comp (Ext.mapExactFunctor.{u} (inverse Z) x) (zero_add _)
  map_zero' := by rw [Ext.mapExactFunctor_zero,Ext.comp_zero]
  map_add' x y := by rw [Ext.mapExactFunctor_add,Ext.comp_add]

theorem restriction_zero_degree (i : U ≤ V) (f : generator V ⟶ F) :
    sectionsEquiv U F (change i ≫ f) = res F.obj i (sectionsEquiv V F f) := by
  unfold sectionsEquiv change
  simp only [Equiv.trans_apply]
  exact (congrArg yonedaEquiv
    ((freeAdj X).homEquiv_naturality_left (yoneda.map (homOfLE i)) f)).trans
    (yonedaEquiv_naturality _ _).symm

end Along

end Comparison

end OrderedCech

end ANNS.ChapterII
