module

public import Oka.AnalyticSpaceTensorBilinear

/-! Universal property of the analytic tensor sheaf, with a formula on local pure tensors. -/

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

open scoped TensorProduct

def Pairing.preMap (b : Pairing M N P) : presheaf M N ⟶ P.val where
  app U := ModuleCat.ofHom (X := (presheaf M N).obj U) (Y := P.val.obj U) (b.liftOn U.unop)
  naturality := by
    intro U V i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    let _ := comm X U.unop
    intro x
    change Sec M U.unop ⊗[Coeff X.R U.unop] Sec N U.unop at x
    induction x using TensorProduct.inductionOn with
    | add x y h k => rw [map_add,map_add,h,k]
    | tmul s t => exact (b.res (leOfHom i.unop) s t).symm

def Pairing.desc (b : Pairing M N P) : obj M N ⟶ P :=
  ((adj X).homEquiv (presheaf M N) P).symm b.preMap

theorem Pairing.desc_pair (b : Pairing M N P) (s : Sec M U) (t : Sec N U) :
    action b.desc U (pair s t) = b.app s t := by
  have e : ((adj X).homEquiv (presheaf M N) P) b.desc = b.preMap :=
    ((adj X).homEquiv (presheaf M N) P).apply_symm_apply b.preMap
  let _ := comm X U
  exact congrArg (fun v : presheaf M N ⟶ P.val => v.app (op U) (s ⊗ₜ[Coeff X.R U] t)) e

theorem ext {a b : obj M N ⟶ P}
    (e : ∀ (U : Opens X) (s : Sec M U) (t : Sec N U), action a U (pair s t) = action b U (pair s t)) :
    a = b := by
  apply ((adj X).homEquiv (presheaf M N) P).injective
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  let _ := comm X U.unop
  intro x
  change Sec M U.unop ⊗[Coeff X.R U.unop] Sec N U.unop at x
  induction x using TensorProduct.inductionOn with
  | add x y h k => rw [map_add,map_add,h,k]
  | tmul s t => exact e U.unop s t
end Tensor
end Oka.Grauert.AnalyticSpace
