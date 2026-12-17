module

public import ANNS.ChapterIII.RadialCartan

/-! # ANNS III.2.22. The radial vector field in Wirtinger coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

open Matrix

variable {k l : ℕ}

namespace Radial
open ExteriorAlgebra

theorem translate (U : Opens (H n)) (b : H n) :
    Substitution (fun z ↦ z - b) U ⊤ :=
  ⟨fun _ _ ↦ analyticAt_id.sub analyticAt_const,fun _ _ ↦ trivial⟩

def coords (U : Opens (H n)) (b : H n) : Fin (n+n) → Scalar U :=
  Fin.append (fun i ↦ (translate U b).named i .hol) (fun i ↦ (translate U b).named i .anti)

theorem same_side (b : H n) (s : Side) (i j : Fin n) :
    partialOp (direction U) s j ((translate U b).named i s) =
      OneOne.e j i • (1 : Scalar U) := by
  apply scalar_ext
  intro z hz
  change ((translate U b).entry s i j).val z = OneOne.e j i * (oneScalar U).val z
  have h : Jacobian.hol (fun z ↦ z-b) z i j = OneOne.e j i := by
    rw [hol_apply,show fderiv ℂ (fun z ↦ z-b) z = ContinuousLinearMap.id ℂ _ from
      ((hasFDerivAt_id (𝕜 := ℂ) z).sub_const b).fderiv]
    rfl
  rw [(translate U b).entry_apply hz,one_value hz,mul_one]
  cases s with
  | hol => exact h
  | anti =>
    change conj (Jacobian.hol (fun z ↦ z-b) z i j) = _
    rw [h]
    simp [OneOne.e,Pi.single_apply]

theorem coords_radial (b : H n) : RadialField (coords U b) := by
  intro i j
  refine Fin.addCases (m := n) (n := n) ?_ ?_ i <;> intro a <;>
    refine Fin.addCases (m := n) (n := n) ?_ ?_ j <;> intro c <;>
    simp only [coords,diff,Fin.append_left,Fin.append_right]
  · rw [same_side]
    simp [OneOne.e,Pi.single_apply]
  · rw [(translate U b).cross a (by simp : Side.anti ≠ Side.hol) c]
    simp only [OneOne.e,Pi.single_apply,ite_eq_right (separated a c),zero_smul]
  · rw [(translate U b).cross a (by simp : Side.hol ≠ Side.anti) c]
    simp only [OneOne.e,Pi.single_apply,ite_eq_right (separated c a).symm,zero_smul]
  · rw [same_side]
    simp [OneOne.e,Pi.single_apply]

theorem fieldDerivative_eval (b : H n) (a : Scalar U) (hx : x ∈ U) :
    (fieldDerivative (coords U b) a).val x = fderiv ℝ a.val x (x-b) := by
  have hh (i : Fin n) : ((translate U b).named i .hol).val x = (x-b) i :=
    ((translate U b).coordinate_eq hx i).eq_of_nhds
  have ha (i : Fin n) : ((translate U b).named i .anti).val x = conj ((x-b) i) :=
    congrArg (starRingEnd ℂ) (hh i)
  rw [fieldDerivative_apply,Fin.sum_univ_add,real_deriv]
  change atPoint ⟨x,hx⟩ (_ + _) =
    complexDifferential a.val x (x-b) + conjugateDifferential a.val x (x-b)
  conv_rhs => rw [← NormalCoordinates.coordinates_sum (x-b)]
  simp only [map_add,map_sum,map_smul,map_smulₛₗ,smul_eq_mul,map_mul,diff,coords,
    Fin.append_left,Fin.append_right]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ congrArg₂ (· * ·) (hh i) (partial_hol i a hx)
  · refine Finset.sum_congr rfl fun i _ ↦ congrArg₂ (· * ·) (ha i) (partial_anti i a hx)

end Radial

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
