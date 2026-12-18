module

public import Oka.AnalyticSpaceTensorGerms
public import Oka.PointFamilyAssign
public import Oka.RingedBackModules

/-! Linearization over the actual analytic local ring at a point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule


namespace Tensor
variable {W X Y Z : AnalyticSpace} {U V : Opens X}
variable {M N P L M' N' : SheafOfModules.{0} X.R}
variable {x : X}

open scoped TensorProduct

namespace Pairing
variable (b : Pairing M N P)

def atLinear (x : X) :
    let _ := ring X.T x
    let _ := structureAt X.scalars M x
    let _ := structureAt X.scalars N x
    let _ := structureAt X.scalars P x
    G X.scalars M x →ₗ[stalk X.R x] G X.scalars N x →ₗ[stalk X.R x] G X.scalars P x := by
  let _ := ring X.T x
  let _ := structureAt X.scalars M x
  let _ := structureAt X.scalars N x
  let _ := structureAt X.scalars P x
  refine { toFun := fun s => { toFun := b.value s
                               map_add' := ?_
                               map_smul' := ?_ }
           map_add' := ?_
           map_smul' := ?_ }
  · intro t u
    obtain ⟨U,h,m,n,p,rfl,rfl,rfl⟩ := common_three s t u
    rw [← at_add,on_germs,on_germs,on_germs,b.add_right,at_add]
  · intro a t
    change b.value s (act a t) = act a (b.value s t)
    obtain ⟨U,h,r,m,n,rfl,rfl,rfl⟩ := common_smul a s t
    rw [act_germ,on_germs,on_germs,act_germ,b.smul_right]
  · intro s t
    apply LinearMap.ext
    intro u
    change b.value (s+t) u = b.value s u + b.value t u
    obtain ⟨U,h,m,n,p,rfl,rfl,rfl⟩ := common_three s t u
    rw [← at_add,on_germs,on_germs,on_germs,b.add_left,at_add]
  · intro a s
    apply LinearMap.ext
    intro t
    change b.value (act a s) t = act a (b.value s t)
    obtain ⟨U,h,r,m,n,rfl,rfl,rfl⟩ := common_smul a s t
    rw [act_germ,on_germs,on_germs,act_germ,b.smul_left]
end Pairing

def productAt (M N : SheafOfModules.{0} X.R) (x : X) : ModuleCat.{0} (stalk X.R x) :=
  let _ := ring X.T x
  let _ := structureAt X.scalars M x
  let _ := structureAt X.scalars N x
  ModuleCat.of _ (G X.scalars M x ⊗[stalk X.R x] G X.scalars N x)

def pureAt (s : G X.scalars M x) (t : G X.scalars N x) : productAt M N x :=
  let _ := ring X.T x
  let _ := structureAt X.scalars M x
  let _ := structureAt X.scalars N x
  s ⊗ₜ[stalk X.R x] t

def Pairing.linear (b : Pairing M N P) (x : X) :
    productAt M N x →ₗ[stalk X.R x] Ringed.atModule X.scalars P x :=
  let _ := ring X.T x
  let _ := structureAt X.scalars M x
  let _ := structureAt X.scalars N x
  let _ := structureAt X.scalars P x
  TensorProduct.lift (b.atLinear x)

theorem Pairing.linear_apply (b : Pairing M N P) (s : G X.scalars M x) (t : G X.scalars N x) :
    b.linear x (pureAt s t) = b.value s t := rfl
end Tensor
end Oka.Grauert.AnalyticSpace
