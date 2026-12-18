module

public import Oka.AnalyticSpaceTensorPair

/-! Sectionwise bilinear maps of modules on nonreduced analytic spaces. -/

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

structure Pairing (M N P : SheafOfModules.{0} X.R) where
  app : ∀ {U : Opens X}, Sec M U → Sec N U → Sec P U
  add_left : ∀ {U} (s s' : Sec M U) (t : Sec N U), app (s+s') t = app s t + app s' t
  add_right : ∀ {U} (s : Sec M U) (t t' : Sec N U), app s (t+t') = app s t + app s t'
  smul_left : ∀ {U} (a : Coeff X.R U) (s : Sec M U) (t : Sec N U),
    app (a • s) t = a • app s t
  smul_right : ∀ {U} (a : Coeff X.R U) (s : Sec M U) (t : Sec N U),
    app s (a • t) = a • app s t
  res : ∀ {U V} (i : V ≤ U) (s : Sec M U) (t : Sec N U),
    rst P i (app s t) = app (rst M i s) (rst N i t)

def canonical (M N : SheafOfModules.{0} X.R) : Pairing M N (obj M N) :=
  ⟨pair,add_pair,pair_add,smul_pair,pair_smul,pair_res⟩

namespace Pairing
variable (b : Pairing M N P)

def bilinear (U : Opens X) :
    let _ := comm X U
    Sec M U →ₗ[Coeff X.R U] Sec N U →ₗ[Coeff X.R U] Sec P U :=
  let _ := comm X U
  { toFun s := { toFun := b.app s
                 map_add' := b.add_right s
                 map_smul' a := b.smul_right a s }
    map_add' s s' := LinearMap.ext (b.add_left s s')
    map_smul' a s := LinearMap.ext (b.smul_left a s) }

def liftOn (U : Opens X) :
    let _ := comm X U
    Sec M U ⊗[Coeff X.R U] Sec N U →ₗ[Coeff X.R U] Sec P U :=
  let _ := comm X U
  TensorProduct.lift (b.bilinear U)

theorem liftOn_tmul (s : Sec M U) (t : Sec N U) :
    let _ := comm X U
    b.liftOn U (s ⊗ₜ[Coeff X.R U] t) = b.app s t := rfl

end Pairing
end Tensor
end Oka.Grauert.AnalyticSpace
