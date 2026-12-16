module

public import ANNS.ChapterII.RingedBilinear

/-! # II.3.104. Tensor product of two invertible sheaves

On trivializing opens the presheaf map is the coordinate isomorphism followed
by multiplication over the same ring. It becomes an isomorphism on sheafification.
-/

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


open scoped TensorProduct

theorem resM_id (x : sec M T) : resM (le_refl T) x = x :=
  ConcreteCategory.congr_hom (M.val.presheaf.map_id _) x

theorem read_pair (i : c.I × e.I) (h : T ≤ overlap c e i) (x : sec M T) (y : sec N T) :
    (prodAtlas c e).read i h (pairSec c e x y) =
      coord (c.frame i.1) (h.trans inf_le_left) x * coord (e.frame i.2) (h.trans inf_le_right) y := by
  change resR (le_inf le_rfl h) (localProd c e i inf_le_left inf_le_right x y) = _
  rw [localProd_res]
  unfold localProd
  rw [resM_id,resM_id]
  rfl

def tensorCoord (i : c.I × e.I) (h : T ≤ overlap c e i) :
    sec M T ⊗[R X T] sec N T ≃ₗ[R X T] (prodAtlas c e).tuples T :=
  (TensorProduct.congr (coord (c.frame i.1) (h.trans inf_le_left))
      (coord (e.frame i.2) (h.trans inf_le_right))).trans
    ((TensorProduct.lid (R X T) (R X T)).trans ((prodAtlas c e).chart i h).symm)

theorem joint_eq (i : c.I × e.I) (h : T ≤ overlap c e i) :
    joint c e T = (tensorCoord c e i h).toLinearMap := by
  apply TensorProduct.ext'
  intro x y
  apply ((prodAtlas c e).chart i h).injective
  change (prodAtlas c e).read i h (pairSec c e x y) =
    (prodAtlas c e).chart i h (tensorCoord c e i h (x ⊗ₜ[R X T] y))
  rw [read_pair]
  unfold tensorCoord
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    TensorProduct.congr_tmul,TensorProduct.lid_tmul,smul_eq_mul]

theorem joint_bijective (i : c.I × e.I) (h : T ≤ overlap c e i) :
    Function.Bijective (joint c e T) := by
  rw [joint_eq c e i h]
  exact (tensorCoord c e i h).bijective

def tensorIso : (Modules.tensor N).obj M ≅ (prodAtlas c e).moduleSheaf := by
  let : IsIso ((sheafify X).map (preTensor c e)) :=
    local_iso (preTensor c e) (Atlas.common_total c.atlas e.atlas)
      (fun i _ h ↦ joint_bijective c e i h)
  exact asIso ((sheafify X).map (preTensor c e)) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 (ring X).obj)).counit).app _

def tensorFraming : Framing ((Modules.tensor N).obj M) :=
  (prodAtlas c e).framed.transport (tensorIso c e)

theorem invertible_tensor (h : Modules.Invertible M) (k : Modules.Invertible N) :
    Modules.Invertible ((Modules.tensor N).obj M) :=
  Framing.frames_iff.mp ⟨tensorFraming (framing ⟨M,h⟩) (framing ⟨N,k⟩)⟩

theorem tensor_cech : (tensorFraming c e).atlas.cech = c.atlas.cech + e.atlas.cech :=
  ((prodAtlas c e).framed.transport_atlas (tensorIso c e)).trans
    ((prodAtlas c e).recover.trans (Atlas.tensor_cech c.atlas e.atlas))

theorem remark_3_104_tensor (h : Modules.Invertible M) (k : Modules.Invertible N) :
    lineClass ((Modules.tensor N).obj M) (invertible_tensor h k) = lineClass M h + lineClass N k := by
  let a := framing ⟨M,h⟩
  let b := framing ⟨N,k⟩
  apply (remark_3_104 X).injective
  rw [map_add,remark_3_104_apply h a,remark_3_104_apply k b,
    remark_3_104_apply _ (tensorFraming a b),tensor_cech]

end Framing
end Descent
end ANNS.ChapterII.Ringed
