module

public import ANNS.ChapterIII.KazamaWild

/-! # ANNS III.2.199. Constant functions and the topology on the kernel of the difference -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS
open scoped Topology
open Oka.Grauert.Laurent
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
variable {U V : Opens ℂ}
open Topology
open scoped UniformConvergence

def constants : ℂ →L[ℂ] Space starPlane :=
  ContinuousLinearMap.toSpanSingleton ℂ (power 0)

theorem constant_value (c : ℂ) (z : starPlane) : values starPlane (constants c) z = c := by
  change c * z.val ^ 0 = c
  rw [pow_zero,mul_one]

theorem kills_constants (p : stable u starPlane) (c : ℂ) : operator p (constants c) = 0 := by
  apply values_ext
  intro x
  rw [values_formula,constant_value,constant_value,sub_self,map_zero]
  rfl

theorem ker_eq (p : stable u starPlane) (h : ‖u‖ = 1) (k : Nonresonant u) :
    LinearMap.ker (operator p).toLinearMap = constants.range := by
  ext f
  constructor
  · intro e
    refine ⟨eval onePoint f,values_ext fun x => ?_⟩
    change values starPlane (constants _) x = _
    rw [constant_value]
    exact (fixed p h k e x).symm
  rintro ⟨c,rfl⟩
  exact kills_constants p c

def kernel (p : stable u starPlane) (h : ‖u‖ = 1) (k : Nonresonant u) :
    LinearMap.ker (operator p).toLinearMap ≃L[ℂ] ℂ where
  toFun f := eval onePoint f.val
  map_add' f g := (eval onePoint).map_add f.val g.val
  map_smul' c f := (eval onePoint).map_smul c f.val
  invFun c := ⟨constants c,kills_constants p c⟩
  left_inv f := Subtype.ext (values_ext fun x =>
    (constant_value _ x).trans (fixed p h k f.property x).symm)
  right_inv c := constant_value c onePoint
  continuous_toFun := (eval onePoint).continuous.comp continuous_subtypeVal
  continuous_invFun := constants.continuous.subtype_mk _

end ANNS.ChapterIII.Kazama

