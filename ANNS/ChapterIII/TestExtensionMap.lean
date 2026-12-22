module

public import ANNS.ChapterIII.SingularRestriction
public import ANNS.ChapterIII.RestrictCoefficientCurrent

/-! # ANNS III.2.100. Restriction of coefficient currents is transposed to ordinary inclusion of smaller tests -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}

open Bidegree.WithFrame Bidegree.WithFrame.Connection Hypersurface

variable {x : H n}

open PotentialCurrent

def push (_hi : Ω ≤ U) : Field (Test Ω) n →ₗ[ℂ] Field (Test U) n :=
  TensorProduct.map (TestFunction.monoCLM ℂ).toLinearMap LinearMap.id

theorem ev_push (hi : Ω ≤ U) (η : Field (Test Ω) n) (z : H n) :
    Frame.ev z (push hi η) = Frame.ev z η := by
  induction η using TensorProduct.inductionOn with
  | tmul φ v =>
    rw [push,TensorProduct.map_tmul,Frame.ev_simple,Frame.ev_simple,
      ContinuousLinearMap.coe_coe,extend_eq hi]
    rfl
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]

theorem form_push (hi : Ω ≤ U) (η : Field (Test Ω) n) :
    Frame.form k (push hi η) = Frame.form k η := by
  funext z
  rw [Frame.form,Frame.form,ev_push]

theorem restrict_action (hi : Ω ≤ U) (S : Field (Current U) n) (η : Field (Test Ω) n) :
    action Ω (restrict hi S) η = action U S (push hi η) := by
  induction S using TensorProduct.inductionOn with
  | tmul T w =>
    induction η using TensorProduct.inductionOn with
    | tmul φ v =>
      rw [PotentialCurrent.restrict,TensorProduct.map_tmul,action_basic,push,TensorProduct.map_tmul,action_basic]
      rfl
    | add u v hu hv => rw [map_add,hu,hv,map_add,map_add]
  | add a b ha hb =>
    rw [map_add,map_add,LinearMap.add_apply,ha,hb,map_add,LinearMap.add_apply]

theorem restrict_dd (hi : Ω ≤ U) (S : Field (Current U) n) :
    restrict hi (Frame.dd S) = Frame.dd (restrict hi S) := by
  rw [Frame.dd,map_smul,restriction_commutes,restriction_commutes]
  rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
