module

public import Oka.AnalyticSpaceTensorObject

/-! The universal sectionwise pairing into the associated sheaf is bilinear and commutes with restriction. -/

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

def sectionMap (M N : SheafOfModules.{0} X.R) (U : Opens X) :
    let _ := comm X U
    Sec M U ⊗[Coeff X.R U] Sec N U →ₗ[Coeff X.R U] Sec (obj M N) U :=
  let _ := comm X U
  (((adj X).unit.app (presheaf M N)).app (op U)).hom

theorem pair_def (s : Sec M U) (t : Sec N U) :
    let _ := comm X U
    pair s t = sectionMap M N U (s ⊗ₜ[Coeff X.R U] t) := rfl

theorem add_pair (s s' : Sec M U) (t : Sec N U) :
    pair (s+s') t = pair s t + pair s' t := by
  let _ := comm X U
  rw [pair_def,pair_def,pair_def,TensorProduct.add_tmul,map_add]

theorem pair_add (s : Sec M U) (t t' : Sec N U) :
    pair s (t+t') = pair s t + pair s t' := by
  let _ := comm X U
  rw [pair_def,pair_def,pair_def,TensorProduct.tmul_add,map_add]

theorem smul_pair (a : Coeff X.R U) (s : Sec M U) (t : Sec N U) :
    pair (a • s) t = a • pair s t := by
  let _ := comm X U
  rw [pair_def,pair_def,← TensorProduct.smul_tmul',map_smul]

theorem pair_smul (a : Coeff X.R U) (s : Sec M U) (t : Sec N U) :
    pair s (a • t) = a • pair s t := by
  let _ := comm X U
  rw [pair_def,pair_def,TensorProduct.tmul_smul,map_smul]

theorem pair_res (i : V ≤ U) (s : Sec M U) (t : Sec N U) :
    rst (obj M N) i (pair s t) = pair (rst M i s) (rst N i t) :=
  let _ := comm X U
  (PresheafOfModules.naturality_apply ((adj X).unit.app (presheaf M N)) (homOfLE i).op
    (s ⊗ₜ[Coeff X.R U] t)).symm
end Tensor
end Oka.Grauert.AnalyticSpace
