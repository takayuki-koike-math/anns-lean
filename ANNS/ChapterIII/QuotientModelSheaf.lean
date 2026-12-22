module

public import ANNS.ChapterIII.QuotientModelPull
public import Oka.HolomorphicDirect

/-! # Sheaf of invariant functions, with evaluation on every open. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4700

open Set Filter Function Topology TopologicalSpace CategoryTheory Opposite
open scoped Classical Topology
namespace ANNS.ChapterIII.SteinCover.QuotientModel
open Oka.Grauert Oka.Stein Oka.Transfer

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Functions X} {B : Functions Y} {C : Functions Z}
    {m : TopCat.of X ⟶ TopCat.of Y}
    {U : Opens X} {V W : Opens Y}


variable (A m)
def functions (V : Opens Y) : Subring (V → ℂ) where
  carrier := {f | Regular A m f}
  zero_mem' := ⟨0, fun x => map_zero (A.ev x)⟩
  one_mem' := ⟨1, fun x => map_one (A.ev x)⟩
  add_mem' := by
    rintro f g ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,fun x => (map_add (A.ev x) a b).trans (congrArg₂ (· + ·) (ha x) (hb x))⟩
  mul_mem' := by
    rintro f g ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a*b,fun x => (map_mul (A.ev x) a b).trans (congrArg₂ (· * ·) (ha x) (hb x))⟩
  neg_mem' := by
    rintro f ⟨a,ha⟩
    exact ⟨-a,fun x => (map_neg (A.ev x) a).trans (congrArg Neg.neg (ha x))⟩

def restrict (i : W ⟶ V) : functions A m V →+* functions A m W where
  toFun s := ⟨fun x => s.val ⟨x.val,i.le x.property⟩,(predicate A m).res i s.val s.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def presheaf : (Opens Y)ᵒᵖ ⥤ RingCat where
  obj V := RingCat.of (functions A m V.unop)
  map i := RingCat.ofHom (restrict A m i.unop)
  map_id _ := by ext a y; rfl
  map_comp _ _ := by ext a y; rfl

def sheaf : TopCat.Sheaf RingCat (TopCat.of Y) :=
  ⟨presheaf A m,by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget RingCat)
      (X := TopCat.of Y) (presheaf A m)).mpr
    exact (TopCat.subsheafToTypes (predicate A m)).property⟩

def evaluate (y : V) : Coeff (sheaf A m) V →+* ℂ where
  toFun s := (show functions A m V from s).val y
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

end ANNS.ChapterIII.SteinCover.QuotientModel
