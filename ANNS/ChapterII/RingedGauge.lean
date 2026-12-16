module

public import ANNS.ChapterII.RingedTransition
public import ANNS.ChapterII.RingedIso

/-! # II.3.104. Scalar changes of frames on a common refinement -/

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

namespace Framing
variable (c : Framing M) (e : Framing N)

abbrev overlap := Atlas.common c.atlas e.atlas

variable (s : A (units X) (overlap c e) 0)

def scale (i : c.I × e.I) (h : T ≤ overlap c e i) : (R X T)ˣ :=
  (unitSection X T (point (units X).obj (overlap c e) s i h)).toMul

theorem scale_res (i : c.I × e.I) (h : T ≤ overlap c e i) (k : D ≤ T) :
    resR k (scale c e s i h) = (scale c e s i (k.trans h) : R X D) := by
  have he : res (units X).obj k (point (units X).obj _ s i h) =
      point (units X).obj _ s i (k.trans h) := by
    unfold point part
    rw [res_res]
  exact congrArg (fun a ↦ ((unitSection X D a).toMul : R X D)) he

def Match : Prop :=
  d (units X) (overlap c e) 0 s = pull (units X).obj (Atlas.left c.atlas e.atlas) 1 c.a -
    pull (units X).obj (Atlas.right c.atlas e.atlas) 1 e.a

theorem scale_change (hs : Match c e s) (i j : c.I × e.I)
    (hi : T ≤ overlap c e i) (hj : T ≤ overlap c e j) :
    (scale c e s i hi : R X T) *
      coeff (c.frame i.1) (c.frame j.1) (hi.trans inf_le_left) (hj.trans inf_le_left) =
    coeff (e.frame i.2) (e.frame j.2) (hi.trans inf_le_right) (hj.trans inf_le_right) *
      (scale c e s j hj : R X T) := by
  have h := delta_zero (units X).obj (overlap c e) s i j hi hj
  have h₁ := edge_pull (units X).obj (Atlas.left c.atlas e.atlas) c.a i j hi hj
  have h₂ := edge_pull (units X).obj (Atlas.right c.atlas e.atlas) e.a i j hi hj
  have H₁ := h₁.trans (c.edge_a i.1 j.1 (hi.trans inf_le_left) (hj.trans inf_le_left))
  have H₂ := h₂.trans (e.edge_a i.2 j.2 (hi.trans inf_le_right) (hj.trans inf_le_right))
  unfold Match d at hs
  unfold edge part at h H₁ H₂
  rw [hs,Pi.sub_apply,map_sub] at h
  have a := (congrArg₂ (fun a b : S (units X).obj T ↦ a-b) H₁ H₂).symm.trans h
  have b := sub_eq_sub_iff_add_eq_add.mp a
  rw [add_comm,add_comm (point _ _ s j hj)] at b
  exact congrArg (fun z ↦ ((unitSection X T z).toMul : R X T)) b

theorem val_change (a : Frame M U) (b : Frame M V) (h : T ≤ U) (k : T ≤ V)
    (x : sec M T) :
    val a h x = coeff a b h k * val b k x := by
  unfold coeff
  rw [mul_comm,←smul_eq_mul,←map_smul,←map_smul,smul_eq_mul,mul_one,vec_val]

end Framing
end Descent
end ANNS.ChapterII.Ringed
