module

public import ANNS.ChapterII.RingedDescent

/-! # II.3.103–104. Frames of rank-one module sheaves

On overlaps, genuine sheaf isomorphisms to the unit module give invertible
functions compatible with all restrictions. -/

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

abbrev Frame (M : Modules.Mod X) (U : Opens X) := M.over U ≅ SheafOfModules.unit ((ring X).over U)

namespace Frame
variable (e : Frame M U) (f : Frame M V) (g : Frame M W)

abbrev sec (M : Modules.Mod X) (T : Opens X) := M.val.obj (op T)

def val (h : T ≤ U) : sec M T →ₗ[R X T] R X T :=
  (e.hom.val.app (op (Over.mk (homOfLE h)))).hom

def vec (h : T ≤ U) : R X T →ₗ[R X T] sec M T :=
  (e.inv.val.app (op (Over.mk (homOfLE h)))).hom

theorem val_vec (h : T ≤ U) (a : R X T) : val e h (vec e h a) = a := by
  exact congrArg (fun i : SheafOfModules.unit ((ring X).over U) ⟶
    SheafOfModules.unit ((ring X).over U) ↦ i.val.app (op (Over.mk (homOfLE h))) a) e.inv_hom_id

theorem vec_val (h : T ≤ U) (a : sec M T) : vec e h (val e h a) = a := by
  exact congrArg (fun i : M.over U ⟶ M.over U ↦
    i.val.app (op (Over.mk (homOfLE h))) a) e.hom_inv_id

def resR (h : D ≤ T) : R X T →+* R X D := (X.presheaf.map (homOfLE h).op).hom

def resM (h : D ≤ T) (a : sec M T) : sec M D := M.val.map (homOfLE h).op a

theorem val_res (h : T ≤ U) (k : D ≤ T) (a : sec M T) :
    val e (k.trans h) (resM k a) = resR k (val e h a) :=
  PresheafOfModules.naturality_apply e.hom.val (Over.homMk
    (U := Over.mk (homOfLE (k.trans h))) (V := Over.mk (homOfLE h)) (homOfLE k)).op a

theorem vec_res (h : T ≤ U) (k : D ≤ T) (a : R X T) :
    vec e (k.trans h) (resR k a) = resM k (vec e h a) :=
  PresheafOfModules.naturality_apply e.inv.val (Over.homMk
    (U := Over.mk (homOfLE (k.trans h))) (V := Over.mk (homOfLE h)) (homOfLE k)).op a

def coeff (h : T ≤ U) (k : T ≤ V) : R X T := val e h (vec f k 1)

theorem coeff_mul (h : T ≤ U) (k : T ≤ V) (l : T ≤ W) :
    coeff e f h k * coeff f g k l = coeff e g h l := by
  unfold coeff
  rw [mul_comm,← smul_eq_mul,← map_smul,← map_smul,smul_eq_mul,mul_one,vec_val]

theorem coeff_inv (h : T ≤ U) (k : T ≤ V) : coeff e f h k * coeff f e k h = 1 :=
  (coeff_mul e f e h k h).trans (val_vec e h 1)

def trans (h : T ≤ U) (k : T ≤ V) : (R X T)ˣ :=
  ⟨coeff e f h k,coeff f e k h,coeff_inv e f h k,coeff_inv f e k h⟩

theorem trans_mul (h : T ≤ U) (k : T ≤ V) (l : T ≤ W) :
    trans e f h k * trans f g k l = trans e g h l :=
  Units.ext (coeff_mul e f g h k l)

theorem trans_res (h : T ≤ U) (k : T ≤ V) (l : D ≤ T) :
    res (units X).obj l (Additive.ofMul (trans e f h k)) =
      Additive.ofMul (trans e f (l.trans h) (l.trans k)) := by
  apply Additive.toMul.injective
  apply Units.ext
  change resR l (val e h (vec f k 1)) = val e _ (vec f _ 1)
  rw [← val_res,← vec_res, map_one]

end Frame
end Descent
end ANNS.ChapterII.Ringed
