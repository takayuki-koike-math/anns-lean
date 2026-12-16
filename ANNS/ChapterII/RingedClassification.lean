module

public import ANNS.ChapterII.RingedGauge

/-! # II.3.104. Two invertible sheaves are isomorphic exactly when their Čech classes coincide -/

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

variable (s : A (units X) (overlap c e) 0)

def coord (a : Frame M U) (h : T ≤ U) : sec M T ≃ₗ[R X T] R X T where
  toLinearMap := val a h
  invFun := vec a h
  left_inv := vec_val a h
  right_inv := val_vec a h

def compare (i : c.I × e.I) (h : T ≤ overlap c e i) : sec M T ≃ₗ[R X T] sec N T :=
  (coord (c.frame i.1) (h.trans inf_le_left)).trans
    ((LinearEquiv.smulOfUnit (scale c e s i h)).trans
      (coord (e.frame i.2) (h.trans inf_le_right)).symm)

theorem compare_apply (i : c.I × e.I) (h : T ≤ overlap c e i) (a : sec M T) :
    compare c e s i h a = vec (e.frame i.2) (h.trans inf_le_right)
      ((scale c e s i h : R X T) * val (c.frame i.1) (h.trans inf_le_left) a) := rfl

def maps (hs : Match c e s) : LocalMap M N (overlap c e) where
  map i _ h := (compare c e s i h).toLinearMap
  natural := by
    intro i D T h k a
    change resM k (compare c e s i h a) = compare c e s i (k.trans h) (resM k a)
    rw [compare_apply,compare_apply,←vec_res,map_mul,scale_res,val_res]
  agree := by
    intro i j T hi hj a
    apply (coord (e.frame i.2) (hi.trans inf_le_right)).injective
    change val (e.frame i.2) _ (compare c e s i hi a) =
      val (e.frame i.2) _ (compare c e s j hj a)
    rw [val_change (e.frame i.2) (e.frame j.2) (hi.trans inf_le_right)
      (hj.trans inf_le_right) (compare c e s j hj a)]
    rw [compare_apply,compare_apply,val_vec,val_vec,
      val_change (c.frame i.1) (c.frame j.1) (hi.trans inf_le_left) (hj.trans inf_le_left) a,
      ← mul_assoc,scale_change c e s hs, mul_assoc]

def matchIso (hs : Match c e s) : M ≅ N :=
  (maps c e s hs).iso (Atlas.common_total _ _) (fun i _ h ↦ (compare c e s i h).bijective)

theorem iso_of_eq (h : c.atlas.cech = e.atlas.cech) : Nonempty (M ≅ N) := by
  obtain ⟨s,hs⟩ := (Atlas.gauge_iff _ _).mpr h
  exact ⟨matchIso c e s hs⟩

def transport (i : N ≅ M) : Framing N where
  I := c.I
  family := c.family
  total := c.total
  frame j := (SheafOfModules.overFunctor (ring X) (c.family j)).mapIso i ≪≫ c.frame j

theorem transport_coeff (i : N ≅ M) (j k : c.I) (h : T ≤ c.family j) (l : T ≤ c.family k) :
    coeff ((c.transport i).frame j) ((c.transport i).frame k) h l =
      coeff (c.frame j) (c.frame k) h l := by
  have eq (x : sec M T) : i.hom.val.app (op T) (i.inv.val.app (op T) x) = x :=
    congrArg (fun u : M ⟶ M ↦ u.val.app (op T) x) i.inv_hom_id
  exact congrArg (val (c.frame j) h) (eq (vec (c.frame k) l 1))

theorem transport_atlas (i : N ≅ M) : (c.transport i).atlas.cech = c.atlas.cech := by
  refine congrArg (leg (units X).obj 1 c.total)
    (cl_eq_mk (c.transport i).a c.a _ _ ?_)
  funext t
  exact congrArg Additive.ofMul (Units.ext (c.transport_coeff i (t 0) (t 1)
    (T := meet c.family t) (fun _ hx ↦ hx 0) (fun _ hx ↦ hx 1)))

theorem remark_3_104_iso_iff : Nonempty (M ≅ N) ↔ c.atlas.cech = e.atlas.cech := by
  constructor
  · rintro ⟨i⟩
    exact (c.transport_atlas i.symm).symm.trans ((c.transport i.symm).independent e)
  · exact c.iso_of_eq e

end Framing
end Descent
end ANNS.ChapterII.Ringed
