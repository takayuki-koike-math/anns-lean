module

public import ANNS.ChapterIII.LinePicard
public import ANNS.ChapterII.GeometricDescentPointwise

/-! # ANNS III.2.18. The sheaf of units used in the Picard classification. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

variable {U V W : Opens X} {S : Set X}

open GeometricDescent
open ANNS.ChapterII.Ringed.InternalHom (space)

abbrev units (A : Atlas X) := Descent.units (space A.functions)

theorem isUnit_iff (s : A.Ring U) : IsUnit s ↔ ∀ x : U, s.val x ≠ 0 :=
  ⟨fun hs x ↦ isUnit_iff_ne_zero.mp (hs.map (atPoint A.functions x)),
    unit_of_nowhere_zero (B := A.functions) s⟩

def nonvanishing (A : Atlas X) (U : Opens X) : Submonoid (A.Ring U) where
  carrier := {s | ∀ x : U, s.val x ≠ 0}
  one_mem' _ := one_ne_zero
  mul_mem' ha hb x := mul_ne_zero (ha x) (hb x)

def unitEquiv (A : Atlas X) (U : Opens X) :
    (A.Ring U)ˣ ≃* A.nonvanishing U where
  toFun u := ⟨u.val,(isUnit_iff u.val).mp u.isUnit⟩
  invFun s := ((isUnit_iff s.val).mpr s.property).unit
  left_inv _ := Units.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

def unitsEquiv (A : Atlas X) (U : Opens X) :
    A.units.obj.obj (op U) ≃+ Additive ↥(A.nonvanishing U) :=
  (Descent.unitSection (space A.functions) U).trans (A.unitEquiv U).toAdditive

theorem units_restrict (h : V ≤ U) (s : A.units.obj.obj (op U)) (y : V) :
    (A.unitsEquiv V (A.units.obj.map (homOfLE h).op s)).toMul.val.val y =
      (A.unitsEquiv U s).toMul.val.val ⟨y,h y.property⟩ := rfl

theorem units_add (s t : A.units.obj.obj (op U)) (y : U) :
    (A.unitsEquiv U (s+t)).toMul.val.val y =
      (A.unitsEquiv U s).toMul.val.val y * (A.unitsEquiv U t).toMul.val.val y := rfl


end Atlas

end ANNS.ChapterIII.ComplexGeometry
