module

public import ANNS.ChapterI.GaugeLinear
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Comparison of I.7.35 with mathlib vector bundle cores
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.CousinData.Vector

open Matrix
open scoped MatrixGroups
variable (X : Type u) [TopologicalSpace X] (r : ℕ)

def asOperator : Matrix (Fin r) (Fin r) ℂ ≃ₗ[ℂ] (Model r →L[ℂ] Model r) :=
  Matrix.toLin'.trans LinearMap.toContinuousLinearMap

theorem asOperator_continuous : Continuous (asOperator r) :=
  (asOperator r).toLinearMap.continuous_of_finiteDimensional

variable {r X} {ι : Type*} (c : Cocycle ι X (GLr r))

def vectorCore : VectorBundleCore ℂ X (Model r) ι where
  baseSet := c.U
  isOpen_baseSet := c.isOpen_U
  indexAt x := (c.cover x).choose
  mem_baseSet_at x := (c.cover x).choose_spec
  coordChange i j x := asOperator r (c.transition j i x).val
  coordChange_self i x hx v := by
    change c.transition i i x • v = v
    rw [c.transition_self i hx,one_smul]
  continuousOn_coordChange i j := by
    rw [inter_comm]
    exact ((asOperator_continuous r).comp Units.continuous_val).comp_continuousOn
      (c.continuousOn_transition j i)
  coordChange_comp i j k x hx v := by
    change c.transition k j x • (c.transition j i x • v) = c.transition k i x • v
    rw [← mul_smul,c.cocycle k j i x hx.2 hx.1.2 hx.1.1]

theorem vectorCore_forget : (vectorCore c).toFiberBundleCore = c.core := rfl

end ANNS.CousinData.Vector
