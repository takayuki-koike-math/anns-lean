module

public import ANNS.ChapterIII.HodgeStokes
public import ANNS.ChapterIII.HessianForms

/-! # ANNS III.2.191. The primitive of the Monge–Ampère form and its top density in a coordinate display. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1840000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5100
open ComplexTangent Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open OneOne Wirtinger Levi Filter Set
open scoped ContDiff Topology TensorProduct ComplexOrder ComplexConjugate
variable {m n : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

def first (f : Scalar U) : Local U :=
  Complex.I • onForms U .anti (scalar U f)

def flux (f : Scalar U) : Local U := first f * onForms U .hol (first f)

theorem first_degree (f : Scalar U) : OneForm (first f) :=
  anti_one ((degree U 0 1).smul_mem _ (anti_shift _ (scalar_degree f)))

theorem flux_deriv (f : Scalar U) :
    onForms U .hol (flux f) = onForms U .hol (first f) ^ 2 := by
  rw [flux,one_leibniz _ (first_degree f),(mini_exercise_1_10 U .hol).1,
    mul_zero,sub_zero,sq]

theorem first_hessian (f : Scalar U) (hx : x ∈ U) :
    evaluate U x (onForms U .hol (first f)) = ppForm singleRow (hessian f.val x) := by
  rw [first,map_smul]
  exact iddbar_form f hx

theorem flux_density {W : Opens (H 2)} (f : Scalar W) {z : H 2} (hz : z ∈ W) :
    density 2 (evaluate W z (onForms W .hol (flux f))) = 2 * (hessian f.val z).det := by
  rw [flux_deriv,sq,wedge_eval,first_hessian f hz,← sq,omega_power,map_nsmul,
    map_smul,density_volume,smul_eq_mul,mul_one]
  norm_num [Nat.factorial]

theorem first_zero (f : Scalar U) (hx : x ∈ U) (h : fderiv ℝ f.val x = 0) :
    evaluate U x (first f) = 0 := by
  simp [first,scalar_eq,onForms,derivative,derive_simple,evaluate_basic,partial_anti _ _ hx,
    Db,h]

theorem flux_zero (f : Scalar U) (hx : x ∈ U) (h : fderiv ℝ f.val x = 0) :
    evaluate U x (flux f) = 0 := by
  rw [flux,wedge_eval,first_zero f hx h,zero_mul]

end ANNS.ChapterIII.Nemirovski
