module

public import Oka.AnalyticSpaceTensorMap

/-! Multiplication by the structure sheaf is the left unit of the tensor product. -/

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

variable (M)

def mulPair : Pairing (SheafOfModules.unit X.R) M M where
  app {U} r t := (show Coeff X.R U from r) • t
  add_left {U} a b t := add_smul (show Coeff X.R U from a) (show Coeff X.R U from b) t
  add_right {U} a s t := smul_add (show Coeff X.R U from a) s t
  smul_left {U} a b t := mul_smul a (show Coeff X.R U from b) t
  smul_right := by
    intro U a b t
    let _ := comm X U
    exact smul_comm (show Coeff X.R U from b) a t
  res {U} _ i b t := rst_smul M i (show Coeff X.R U from b) t

def prepend : M ⟶ obj (SheafOfModules.unit X.R) M where
  val := {
    app U := ModuleCat.ofHom (X := M.val.obj U) (Y := (obj (SheafOfModules.unit X.R) M).val.obj U)
      { toFun s := pair (M := SheafOfModules.unit X.R) (N := M) (U := U.unop) (1 : Coeff X.R U.unop) s
        map_add' := pair_add _
        map_smul' := fun a s => pair_smul a _ s }
    naturality := by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      refine Eq.trans ?_ (pair_res i.unop.le (M := SheafOfModules.unit X.R)
        (1 : Coeff X.R U.unop) (show Sec M U.unop from s)).symm
      change _ = pair (M := SheafOfModules.unit X.R) (N := M) (U := V.unop)
        (ρ X.R i.unop.le 1) _
      rw [map_one]
      rfl }

theorem prepend_apply (s : Sec M U) :
    action (prepend M) U s = pair (M := SheafOfModules.unit X.R) (1 : Coeff X.R U) s := rfl

theorem mul_pair (r : Coeff X.R U) (s : Sec M U) :
    action (mulPair M).desc U (pair (M := SheafOfModules.unit X.R) r s) = r • s :=
  (mulPair M).desc_pair _ _

def leftUnit : obj (SheafOfModules.unit X.R) M ≅ M where
  hom := (mulPair M).desc
  inv := prepend M
  hom_inv_id := by
    apply Tensor.ext
    intro U a s
    change Coeff X.R U at a
    rw [← action_comp,mul_pair,prepend_apply,pair_smul,← smul_pair]
    exact congrArg (fun b : Coeff X.R U => pair (M := SheafOfModules.unit X.R) b s) (mul_one a)
  inv_hom_id := by
    ext U s
    exact (mul_pair M (1 : Coeff X.R U.unop) (show Sec M U.unop from s)).trans (one_smul _ _)

def rightUnit : obj M (SheafOfModules.unit X.R) ≅ M :=
  swap M (SheafOfModules.unit X.R) ≪≫ leftUnit M
end Tensor
end Oka.Grauert.AnalyticSpace
