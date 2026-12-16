module

public import ANNS.ChapterII.RankDescentFrame
public import ANNS.ChapterII.RingedCoordinates

/-! # ANNS II.3.103. Restriction, action and inversion in GLᵣ of the ring of sections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.RankDescent

open Modules Descent Descent.Frame
open Matrix
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P : Modules.Mod X} {r s t : ℕ}

open Descent.Atlas (compR idR)

abbrev GLr (r : ℕ) (T : Opens X) := Matrix.GeneralLinearGroup (Fin r) (R X T)

def resGL (k : D ≤ T) : GLr r T →* GLr r D :=
  Matrix.GeneralLinearGroup.map (resR k)

theorem resGL_apply (k : D ≤ T) (g : GLr r T) (i j : Fin r) :
    (resGL k g).val i j = resR k (g.val i j) := rfl

theorem resGL_id (g : GLr r T) : resGL le_rfl g = g := by
  apply Units.ext
  ext i j
  exact idR _

theorem resGL_comp (h : T ≤ U) (k : D ≤ T) (g : GLr r U) :
    resGL k (resGL h g) = resGL (k.trans h) g := by
  apply Units.ext
  ext i j
  exact compR k h _

theorem resGL_mulVec (k : D ≤ T) (g : GLr r T) (x : Fin r → R X T) :
    resR k ∘ (g.val *ᵥ x) = (resGL k g).val *ᵥ (resR k ∘ x) :=
  funext (fun i ↦ (resR k).map_mulVec g.val x i)

def act (g : GLr r T) : (Fin r → R X T) ≃ₗ[R X T] Fin r → R X T where
  toFun := g.val.mulVec
  invFun := g.inv.mulVec
  left_inv x := by rw [mulVec_mulVec,g.inv_val,one_mulVec]
  right_inv x := by rw [mulVec_mulVec,g.val_inv,one_mulVec]
  map_add' := g.val.mulVec_add
  map_smul' := g.val.mulVec_smul

theorem act_res (k : D ≤ T) (g : GLr r T) (x : Fin r → R X T) :
    resR k ∘ act g x = act (resGL k g) (resR k ∘ x) := resGL_mulVec k g x

theorem act_one (x : Fin r → R X T) : act 1 x = x := one_mulVec x

theorem act_mul (g h : GLr r T) (x : Fin r → R X T) :
    act (g*h) x = act g (act h x) := (mulVec_mulVec x _ _).symm

theorem act_ext {g h : GLr r T} (e : ∀ x, act g x = act h x) : g = h :=
  Units.ext (Matrix.ext_of_mulVec_single (fun i ↦ e (Pi.single i 1)))

end ANNS.ChapterII.Ringed.RankDescent
