module

public import ANNS.ChapterIII.CurrentAction

/-! # ANNS III.1, p.373. The inverse Jacobian on scalar tests of distribution-valued forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 930000

set_option synthInstance.maxHeartbeats 160000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct OneOne

open Jacobian Wirtinger Levi

variable {U V : Opens (H n)} {x : H n} {F G : H n → H n}

open MeasureTheory Positivity

open Transport

namespace Transport

def jac (G : H n → H n) (y : H n) : ℂ := normSq (hol G y).det

theorem jac_smooth (h : Biholomorphic F G U V) : ContDiffOn ℝ ∞ (jac G) V := by
  apply ((from_chart h.symm).weight_smooth (volume n) (density n)).congr
  intro y _
  rw [density_back,density_volume,mul_one]
  rfl

def multiplier (F G : H n → H n) (v : Alg n) (d : Alg n →ₗ[ℂ] ℂ) (y : H n) : ℂ :=
  jac G y * d (back (hol F (G y)) v)

theorem multiplier_smooth (h : Biholomorphic F G U V) (v : Alg n) (d : Alg n →ₗ[ℂ] ℂ) :
    ContDiffOn ℝ ∞ (multiplier F G v d) V :=
  (jac_smooth h).mul (((from_chart h).weight_smooth v d).comp
    (from_chart h.symm).smooth h.invMap)

def weightMap (h : Biholomorphic F G U V) (v : Alg n) (d : Alg n →ₗ[ℂ] ℂ) :
    Test U →L[ℂ] Test V := testCLM h.symm (multiplier_smooth h v d)

theorem weightMap_apply (h : Biholomorphic F G U V) (v : Alg n) (d : Alg n →ₗ[ℂ] ℂ)
    (φ : Test U) (hx : x ∈ V) :
    weightMap h v d φ x = jac G x * d (back (hol F (G x)) v) * φ (G x) :=
  testCLM_apply _ _ φ hx

theorem inverse_jacobian (h : Biholomorphic F G U V) (v a : Alg n) (hx : x ∈ V) :
    jac G x * density n (back (hol F (G x)) v * a) =
      density n (v * back (hol G x) a) := by
  change (normSq (hol G x).det : ℂ) * _ = _
  rw [← density_back,map_mul,back_mul,h.symm.jacobian_product hx,back_one]

theorem weightMap_top (h : Biholomorphic F G U V) (v a : Alg n) (φ : Test U) :
    weightMap h v ((density n).comp (LinearMap.mulRight ℂ a)) φ =
      topTest v (pullTest h.symm (φ ⊗ₜ[ℂ] a)) := by
  apply test_ext
  intro y hy
  rw [weightMap_apply _ _ _ _ hy,LinearMap.comp_apply,LinearMap.mulRight_apply,
    inverse_jacobian h v a hy,topTest_apply _ _ hy,pullTest_pure _ _ _ hy,
    mul_smul_comm,map_smul,smul_eq_mul,mul_comm]

end Transport
end ANNS.ChapterIII.Bidegree
