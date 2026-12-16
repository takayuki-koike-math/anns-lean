module

public import ANNS.ChapterII.RingedPic
public import ANNS.ChapterII.RingedLocalIso

/-! # II.3.104. Bilinear multiplication of local coordinates -/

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

abbrev prodAtlas := Atlas.tensor c.atlas e.atlas

theorem prod_g (i j : c.I × e.I) (hi : T ≤ overlap c e i) (hj : T ≤ overlap c e j) :
    (prodAtlas c e).g i j hi hj =
      coeff (c.frame i.1) (c.frame j.1) (hi.trans inf_le_left) (hj.trans inf_le_left) *
      coeff (e.frame i.2) (e.frame j.2) (hi.trans inf_le_right) (hj.trans inf_le_right) := by
  have h₁ := edge_pull (units X).obj (Atlas.left c.atlas e.atlas) c.a i j hi hj
  have h₂ := edge_pull (units X).obj (Atlas.right c.atlas e.atlas) e.a i j hi hj
  have H₁ := h₁.trans (c.edge_a i.1 j.1 (hi.trans inf_le_left) (hj.trans inf_le_left))
  have H₂ := h₂.trans (e.edge_a i.2 j.2 (hi.trans inf_le_right) (hj.trans inf_le_right))
  have hs := congrArg₂ (fun a b : S (units X).obj T ↦ a+b) H₁ H₂
  refine Eq.trans ?_ (congrArg (fun z ↦ (unitSection X T z).toMul.val) hs)
  unfold Atlas.g edge part
  dsimp only [prodAtlas,Atlas.tensor,Pi.add_apply]
  rw [map_add]
  rfl

def localProd (i : c.I × e.I) (h : D ≤ T) (k : D ≤ overlap c e i) (x : sec M T) (y : sec N T) :
    R X D :=
  val (c.frame i.1) (k.trans inf_le_left) (resM h x) *
    val (e.frame i.2) (k.trans inf_le_right) (resM h y)

theorem localProd_res (i : c.I × e.I) (h : D ≤ T) (k : D ≤ overlap c e i)
    (x : sec M T) (y : sec N T) (l : V ≤ D) :
    resR l (localProd c e i h k x y) = localProd c e i (l.trans h) (l.trans k) x y := by
  unfold localProd
  rw [map_mul,←val_res,←val_res,res_comp,res_comp]

def pairSec (x : sec M T) (y : sec N T) : (prodAtlas c e).tuples T :=
  ⟨fun i ↦ localProd c e i inf_le_left inf_le_right x y,by
    intro i j D d h k
    rw [localProd_res,localProd_res,prod_g]
    unfold localProd
    rw [val_change (c.frame i.1) (c.frame j.1) _ (k.trans inf_le_left),
      val_change (e.frame i.2) (e.frame j.2) _ (k.trans inf_le_right),mul_mul_mul_comm]⟩

theorem pair_res (h : D ≤ T) (x : sec M T) (y : sec N T) :
    (prodAtlas c e).restrict h (pairSec c e x y) = pairSec c e (resM h x) (resM h y) := by
  apply Subtype.ext
  funext i
  change resR (inf_le_inf h (le_refl (overlap c e i)))
    (localProd c e i inf_le_left inf_le_right x y) =
    localProd c e i inf_le_left inf_le_right (resM h x) (resM h y)
  rw [localProd_res]
  unfold localProd
  rw [res_comp,res_comp]

end Framing
end Descent
end ANNS.ChapterII.Ringed
