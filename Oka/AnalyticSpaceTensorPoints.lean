module

public import Oka.AnalyticSpaceTensorAt

/-! The inverse from stalks of the tensor sheaf is obtained by pairing into all discontinuous families of tensors. -/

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

theorem pure_add (s s' : G X.scalars M x) (t : G X.scalars N x) :
    pureAt (s+s') t = pureAt s t + pureAt s' t := by
  let _ := ring X.T x
  let _ := structureAt X.scalars M x
  let _ := structureAt X.scalars N x
  exact TensorProduct.add_tmul s s' t

theorem add_pure (s : G X.scalars M x) (t t' : G X.scalars N x) :
    pureAt s (t+t') = pureAt s t + pureAt s t' := by
  let _ := ring X.T x
  let _ := structureAt X.scalars M x
  let _ := structureAt X.scalars N x
  exact TensorProduct.tmul_add s t t'

theorem pure_smul (a : stalk X.R x) (s : G X.scalars M x) (t : G X.scalars N x) :
    pureAt (act a s) t = a • pureAt s t := by
  let _ := ring X.T x
  let _ := structureAt X.scalars M x
  let _ := structureAt X.scalars N x
  exact TensorProduct.smul_tmul' a s t

theorem smul_pure (a : stalk X.R x) (s : G X.scalars M x) (t : G X.scalars N x) :
    pureAt s (act a t) = a • pureAt s t := by
  let _ := ring X.T x
  let _ := structureAt X.scalars M x
  let _ := structureAt X.scalars N x
  exact TensorProduct.tmul_smul a s t

variable (M N)

def toPoints : Pairing M N (PointFamily.sheaf (productAt M N)) where
  app {U} s t := (show PointFamily.family (productAt M N) U from fun p =>
    pureAt (ComplexStalk.germ X.scalars M p.property s) (ComplexStalk.germ X.scalars N p.property t))
  add_left := by
    intro U s s' t
    funext p
    exact (congrArg (fun z => pureAt z (ComplexStalk.germ X.scalars N p.property t))
      (at_add X.scalars p.property s s')).trans (pure_add _ _ _)
  add_right := by
    intro U s t t'
    funext p
    exact (congrArg (pureAt (ComplexStalk.germ X.scalars M p.property s))
      (at_add X.scalars p.property t t')).trans (add_pure _ _ _)
  smul_left := by
    intro U a s t
    funext p
    exact (congrArg (fun z => pureAt z (ComplexStalk.germ X.scalars N p.property t))
      (act_germ X.scalars M p.property a s).symm).trans (pure_smul _ _ _)
  smul_right := by
    intro U a s t
    funext p
    exact (congrArg (pureAt (ComplexStalk.germ X.scalars M p.property s))
      (act_germ X.scalars N p.property a t).symm).trans (smul_pure _ _ _)
  res := by
    intro U V i s t
    funext p
    exact congrArg₂ pureAt (at_res X.scalars i p.property s).symm
      (at_res X.scalars i p.property t).symm

def fromStalk (x : X) :
    Ringed.atModule X.scalars (obj M N) x →ₗ[stalk X.R x] productAt M N x :=
  PointFamily.atStalk X.scalars (productAt M N) x (toPoints M N).desc

theorem fromStalk_pair (h : x ∈ U) (s : Sec M U) (t : Sec N U) :
    fromStalk M N x (ComplexStalk.germ X.scalars (obj M N) h (pair s t)) =
      pureAt (ComplexStalk.germ X.scalars M h s) (ComplexStalk.germ X.scalars N h t) := by
  refine (PointFamily.atStalk_germ X.scalars (productAt M N) (toPoints M N).desc x h (pair s t)).trans ?_
  rw [Pairing.desc_pair]
  rfl
end Tensor
end Oka.Grauert.AnalyticSpace
