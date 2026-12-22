module

public import ANNS.ChapterIII.FrameTest

/-! # ANNS III.2.100. The real exterior derivative of test forms equals the sum of the two Dolbeault differentials -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

open TopologicalSpace Filter Set
open scoped ContDiff Topology TensorProduct

variable {Ω : Opens (H n)}

def form (d : ℕ) (η : Field (Test Ω) n) (x : H n) : Alt n d :=
  realize d (ev x η)

theorem form_simple (φ : Test Ω) (w : Alg n) :
    form d (φ ⊗ₜ[ℂ] w) = fun x ↦ φ x • realize d w := by
  funext x
  rw [form,ev_simple,map_smul]

theorem smooth (η : Field (Test Ω) n) : ContDiff ℝ ∞ (form d η) := by
  induction η using TensorProduct.inductionOn with
  | tmul φ w => rw [form_simple]; exact φ.contDiff.smul contDiff_const
  | add a b ha hb => unfold form at *; simpa only [map_add] using ha.add hb

theorem derivative_simple (φ : Test Ω) (w : Alg n) (x : H n) (v : Fin (d+1) → H n) :
    extDeriv (form d (φ ⊗ₜ[ℂ] w)) x v = form (d+1)
      (onTests Ω .hol (φ ⊗ₜ[ℂ] w) + onTests Ω .anti (φ ⊗ₜ[ℂ] w)) x v := by
  rw [extDeriv_apply ((smooth _).differentiable (by simp) x),form_simple,form,realize_apply]
  simp only [ContinuousAlternatingMap.smul_apply,
    fderiv_smul_const (φ.contDiff.differentiable (by simp) x),
    ContinuousLinearMap.smulRight_apply]
  simp only [← Int.cast_smul_eq_zsmul ℂ,Int.cast_pow,Int.cast_neg,Int.cast_one,smul_eq_mul,realize_apply,test_expansion,
    onTests,derivative,derive_simple,map_add,map_sum,ev_simple,map_smul,
    basisGen,gen,evaluate_prepend,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold e
  ring

end ANNS.ChapterIII.Bidegree.Frame
