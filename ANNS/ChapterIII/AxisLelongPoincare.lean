module

public import ANNS.ChapterIII.AxisMinor
public import ANNS.ChapterIII.LelongPoincareManifold

/-! # ANNS III.2.101. Coordinate form of (173) as an equality of global bidegree (1,1) currents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open ANNS.ChapterIII.Jacobian

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {W : Opens (H p)} {F : H p → H n}

namespace Axes

open PotentialCurrent Poles Hypersurface
open scoped Laplacian
variable {i j : Fin 2}

open OneOne Plurisubharmonic.Representation

def axis (j : Fin 2) : Field (Current plane) 2 :=
  (param j).integration (measurable j) (g := fun _ ↦ 1)
    (continuous_const.continuousOn.locallyIntegrableOn MeasurableSet.univ)

/-- The exterior-algebra volume `Bidegree.volume n` is 2^n times real volume.
This converts a functional on actual forms to distributional coefficients. -/
def coefficients (S : Field (Current Ω) n) := ((2:ℂ)^n)⁻¹ • S

theorem coefficients_action (S : Field (Current Ω) n) (η : Field (Test Ω) n) :
    (2:ℂ)^n * action Ω (coefficients S) η = action Ω S η := by
  rw [coefficients,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_inv_cancel_left₀
    (by positivity : (2:ℂ)^n ≠ 0)]

theorem axis_type (j : Fin 2) : axis j ∈ forms (Current plane) 2 1 1 :=
  (param j).integration_type _ _

theorem axis_action (j : Fin 2) (φ : Test plane) (A : Matrix (Fin 1) (Fin 2) ℂ) :
    action plane (axis j) (φ ⊗ₜ[ℂ] test A) =
      (2 * (Complex.normSq (A 0 j) : ℂ)) * ∫ s : ℂ, φ (ray j s) := by
  rw [axis,ProperParam.integration_action,ProperParam.value,
    show (Axes.line : Set (H 1)) = univ from rfl,setIntegral_univ,coord_integral,
    ← integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall ?_)
  intro t
  rw [(embed j).fderiv,ev_simple,map_smul,axis_sample,Complex.ofReal_one,one_mul,smul_eq_mul,
    mul_comm]
  rfl

theorem component_normal (i : Fin 2) :
    matrixCurrent singleRow (entries (distribution i)) =
      entries (distribution i) i i ⊗ₜ[ℂ] test (singleRow i) := by
  rw [matrixCurrent,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rfl
    intro b _ hb
    rw [off_normal _ _ _ (by simpa using hb),TensorProduct.zero_tmul]
  intro a _ ha
  exact Finset.sum_eq_zero fun b _ ↦ by
    rw [off_normal _ _ _ (fun h ↦ ha (congrArg Prod.fst h)),TensorProduct.zero_tmul]

theorem ddc_action (he : i ≠ j) (φ : Test plane) (A : Matrix (Fin 1) (Fin 2) ℂ) :
    action plane (Lelong.ddc (distribution i)) (φ ⊗ₜ[ℂ] test A) =
      action plane (coefficients (axis j)) (φ ⊗ₜ[ℂ] test A) := by
  rw [coefficients,map_smul,LinearMap.smul_apply,smul_eq_mul,axis_action,Lelong.ddc,ddc_current,component_normal,map_smul,LinearMap.smul_apply,
    action_pure,topTest_pure,show test (singleRow i) = pair (singleRow i).row
      (singleRow i).row from rfl,density_weight split,determinant_rows he,map_smul,
    smul_eq_mul,smul_eq_mul,normal_entry he]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp

theorem lelong_poincare (he : i ≠ j) : Lelong.ddc (distribution i) = coefficients (axis j) := by
  apply Lelong.rowAction_separates (Lelong.ddc_type _) (Submodule.smul_mem _ _ (axis_type _))
  intro β φ
  rw [Lelong.rowAction,Lelong.rowAction,constant_test]
  exact ddc_action he _ _

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
