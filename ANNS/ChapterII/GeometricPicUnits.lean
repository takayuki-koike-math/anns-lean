module

public import ANNS.ChapterII.GeometricDescentSmooth
public import ANNS.ChapterII.RankDescentLine
public import ANNS.ChapterII.SmoothExponentialUnits
public import ANNS.ChapterII.CechGlobalCoefficients

/-! # ANNS II.3.104. Units of a sheaf of regular functions, evaluated as complex-valued maps. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricPic

open Descent Modules
open InternalHom (space)
open GeometricDescent (atPoint smoothRing)
open OrderedCech OrderedCech.Comparison
open Transition (UnitGroup)
open scoped Manifold ContDiff Classical
attribute [local instance] has_ext
variable {S : TopCat.{0}} {B : Functions S} {U V : Opens S} {P : AddLocal S UnitGroup}

def Matches (B : Functions S) (P : AddLocal S UnitGroup) : Prop :=
  ∀ ⦃U : Opens S⦄ (f : U → UnitGroup), P.pred f ↔ (fun x ↦ (f x).toMul.val) ∈ B.ring U

abbrev Section (B : Functions S) (U : Opens S) := (units (space B)).obj.obj (op U)

def ev (x : U) (z : Section B U) : UnitGroup :=
  Additive.ofMul (Units.map (atPoint B x).toMonoidHom ((unitSection (space B) U) z).toMul)

theorem ev_val (x : U) (z : Section B U) :
    (ev x z).toMul.val = atPoint B x ((unitSection (space B) U) z).toMul.val := rfl

theorem ev_ext {z w : Section B U} (h : ∀ x : U, ev x z = ev x w) : z = w := by
  apply (unitSection (space B) U).injective
  apply Additive.toMul.injective
  apply Units.ext
  apply Subtype.ext
  exact funext fun x ↦ congrArg (fun t : UnitGroup ↦ t.toMul.val) (h x)

namespace Matches
variable (a : Matches B P)

def read (U : Opens S) : Section B U →+ P.group U where
  toFun z := ⟨fun x ↦ ev x z, (a _).mpr (((unitSection (space B) U) z).toMul.val.property)⟩
  map_zero' := by
    apply Subtype.ext
    exact funext fun x ↦ Additive.toMul.injective (Units.ext rfl)
  map_add' z w := by
    apply Subtype.ext
    exact funext fun x ↦ Additive.toMul.injective (Units.ext rfl)

def write (f : P.group U) : Section B U :=
  (unitSection (space B) U).symm (Additive.ofMul {
    val := ⟨fun x ↦ (f.val x).toMul.val, (a f.val).mp f.property⟩
    inv := ⟨fun x ↦ ((-f.val) x).toMul.val, (a (-f.val)).mp (P.neg_mem f.property)⟩
    val_inv := by
      apply Subtype.ext
      exact funext fun x ↦ (f.val x).toMul.val_inv
    inv_val := by
      apply Subtype.ext
      exact funext fun x ↦ (f.val x).toMul.inv_val })

theorem read_write (f : P.group U) : a.read U (a.write f) = f := by
  apply Subtype.ext
  exact funext fun x ↦ Additive.toMul.injective (Units.ext rfl)

theorem write_read (z : Section B U) : a.write (a.read U z) = z :=
  ev_ext fun _ ↦ Additive.toMul.injective (Units.ext rfl)

end Matches

end ANNS.ChapterII.Ringed.GeometricPic
