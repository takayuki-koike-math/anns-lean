module

public import ANNS.ChapterIII.DcOne
public import ANNS.ChapterIII.DdcForms

/-! # ANNS III.1.16(i). Evaluation of the exterior-algebra differential on real vectors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open ExteriorAlgebra OneOne Levi Wirtinger NormalCoordinates Cartesian
variable {Ω : Opens (H n)} {x : H n}

/-- Evaluate the degree-one component at a real vector. -/
def realizeOne (v : H n) : Alg n →ₗ[ℂ] ℂ :=
  (∑ j : Fin n,
    ((v j) • LinearMap.proj (Fin.castAdd n j) +
      conj (v j) • LinearMap.proj (Fin.natAdd n j)) : Letters n →ₗ[ℂ] ℂ).comp ιInv

theorem realizeOne_hol (v : H n) (i : Fin n) : realizeOne v (basisGen .hol i) = v i := by
  rw [realizeOne,LinearMap.comp_apply,basisGen,gen,ι_leftInverse _]
  simp only [LinearMap.sum_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    letter,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_left,Fin.append_right]
  simp [Pi.single_apply]

theorem realizeOne_anti (v : H n) (i : Fin n) :
    realizeOne v (basisGen .anti i) = conj (v i) := by
  rw [realizeOne,LinearMap.comp_apply,basisGen,gen,ι_leftInverse _]
  simp only [LinearMap.sum_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    letter,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_left,Fin.append_right]
  simp [Pi.single_apply]

theorem directional_partials (f : Scalar Ω) (hx : x ∈ Ω) (v : H n) :
    realizeOne v (evaluate Ω x (onForms Ω .hol (f ⊗ₜ[ℂ] 1))) = D f.val x v ∧
    realizeOne v (evaluate Ω x (onForms Ω .anti (f ⊗ₜ[ℂ] 1))) = Db f.val x v := by
  constructor
  · change _ = complexDifferential f.val x v
    conv_rhs => rw [← coordinates_sum v]
    simp only [onForms,derivative,derive_simple,map_sum,mul_one,evaluate_basic,
      map_smul,smul_eq_mul,partial_hol _ _ hx,realizeOne_hol]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · change _ = conjugateDifferential f.val x v
    conv_rhs => rw [← coordinates_sum v]
    simp only [onForms,derivative,derive_simple,map_sum,mul_one,evaluate_basic,
      map_smul,map_smulₛₗ,smul_eq_mul,partial_anti _ _ hx,realizeOne_anti]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

theorem dc_evaluate (f : Scalar Ω) (hx : x ∈ Ω) (v : H n) :
    realizeOne v (evaluate Ω x (dc (direction Ω) (f ⊗ₜ[ℂ] 1))) =
      -(4 * Real.pi)⁻¹ • fderiv ℝ f.val x (I • v) := by
  obtain ⟨h₁,h₂⟩ := directional_partials f hx v
  change realizeOne v (evaluate Ω x (dcScale • (onForms Ω .hol (f ⊗ₜ[ℂ] 1) -
    onForms Ω .anti (f ⊗ₜ[ℂ] 1)))) = _
  rw [map_smul,map_sub,map_smul,map_sub,smul_eq_mul]
  rw [show realizeOne v (evaluate Ω x (derivative (direction Ω) .hol (f ⊗ₜ[ℂ] 1))) = _ from h₁,
    show realizeOne v (evaluate Ω x (derivative (direction Ω) .anti (f ⊗ₜ[ℂ] 1))) = _ from h₂]
  exact mini_exercise_1_16_i f.val x v

end ANNS.ChapterIII.Bidegree
