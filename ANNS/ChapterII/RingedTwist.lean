module

public import ANNS.ChapterII.RingedDual

/-! # II.3.105. Trivializing a presheaf twisted by an invertible module -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Descent
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : RingedSpace.{u}}

open Modules
variable {M : Modules.Mod X} {U V W T D : Opens X}
variable {N : Modules.Mod X} {ι : Type u} {P : ι → Opens X}

open Descent.Frame

namespace Twist
open MonoidalCategory
open scoped TensorProduct

variable {A B : pre X}

abbrev base (M : Modules.Mod X) := (underlying X).obj M

abbrev prod (A : pre X) (M : Modules.Mod X) : pre X := A ⊗ base M

abbrev ev (A : pre X) (T : Opens X) := A.obj (op T)

def rest (h : D ≤ T) (a : ev A T) : ev A D := A.map (homOfLE h).op a

theorem rest_add (h : D ≤ T) (a b : ev A T) :
    rest h (a+b) = rest h a + rest h b := map_add _ _ _

theorem rest_smul (h : D ≤ T) (r : R X T) (a : ev A T) :
    rest h (r • a) = resR h r • rest h a :=
  (A.map (homOfLE h).op).hom.map_smul r a

def coord (A : pre X) (v : Frame M U) (h : T ≤ U) :
    ev (prod A M) T ≃ₗ[R X T] ev A T :=
  (TensorProduct.congr (LinearEquiv.refl (R X T) (ev A T)) (Framing.coord v h)).trans
    (TensorProduct.rid _ _)

theorem coord_tmul (v : Frame M U) (h : T ≤ U) (x : ev A T) (y : sec M T) :
    coord A v h (x ⊗ₜ[R X T] y) = val v h y • x := rfl

theorem coord_res (v : Frame M U) (h : T ≤ U) (k : D ≤ T) (a : ev (prod A M) T) :
    coord A v (k.trans h) (rest k a) = rest k (coord A v h a) := by
  change ev A T ⊗[R X T] sec M T at a
  induction a using TensorProduct.inductionOn with
  | tmul x y =>
      change coord A v _ (rest k x ⊗ₜ[R X D] resM k y) = _
      rw [coord_tmul,coord_tmul,val_res,rest_smul]
  | add a b ha hb =>
      change coord A v _ (rest k (show ev (prod A M) T from a+b)) = _
      erw [rest_add, map_add, ha, hb, map_add, rest_add]

theorem coord_map (f : A ⟶ B) (v : Frame M U) (h : T ≤ U) (a : ev (prod A M) T) :
    coord B v h ((f ▷ base M).app (op T) a) = f.app (op T) (coord A v h a) := by
  change ev A T ⊗[R X T] sec M T at a
  induction a using TensorProduct.inductionOn with
  | tmul x y =>
      change coord B v h (f.app (op T) x ⊗ₜ[R X T] y) = _
      rw [coord_tmul,coord_tmul]
      exact ((f.app (op T)).hom.map_smul _ _).symm
  | add a b ha hb => erw [map_add,map_add,ha,hb,map_add,map_add]

end Twist
end Descent
end ANNS.ChapterII.Ringed
