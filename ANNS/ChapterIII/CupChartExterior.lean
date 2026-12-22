module

public import ANNS.ChapterIII.FrameTestComplex
public import ANNS.ChapterIII.LocalFormSmooth
public import ANNS.ChapterIII.FrameNaturality

/-! # ANNS III.2, (202)–(203). Realization on arbitrary smooth forms over an open chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

open TopologicalSpace Filter Set
open scoped ContDiff Topology TensorProduct

variable {Ω : Opens (H n)}

open WithFrame

def chartForm (d : ℕ) (η : Local Ω) (x : H n) : Alt n d :=
  realize d (Bidegree.evaluate Ω x η)

theorem chartForm_simple (φ : Scalar Ω) (w : Alg n) :
    chartForm d (φ ⊗ₜ[ℂ] w) = fun x ↦ φ.val x • realize d w := by
  funext x
  rw [chartForm,evaluate_basic,map_smul]

theorem chartForm_add (η ζ : Local Ω) :
    chartForm d (η + ζ) = chartForm d η + chartForm d ζ := by
  funext z
  simp [chartForm]

theorem chart_smooth (η : Local Ω) :
    ContDiffOn ℝ ∞ (chartForm d η) Ω := by
  induction η using TensorProduct.inductionOn with
  | tmul φ w => rw [chartForm_simple]; exact φ.property.1.smul contDiffOn_const
  | add a b ha hb => rw [chartForm_add]; exact ha.add hb

theorem chart_expansion {x : H n} (hx : x ∈ Ω) (v : H n) (φ : Scalar Ω) :
    fderiv ℝ φ.val x v = ∑ i,
      ((partialOp (direction Ω) .hol i φ).val x * evalOne v (letter .hol (e i)) +
      (partialOp (direction Ω) .anti i φ).val x * evalOne v (letter .anti (e i))) := by
  rw [Jacobian.expansion ((φ.property.1.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp))]
  simp [partial_hol _ _ hx,partial_anti _ _ hx,hol,anti,e]

theorem chart_derivative_simple (φ : Scalar Ω) (w : Alg n) {x : H n} (hx : x ∈ Ω)
    (v : Fin (d+1) → H n) :
    extDeriv (chartForm d (φ ⊗ₜ[ℂ] w)) x v = chartForm (d+1)
      (onForms Ω .hol (φ ⊗ₜ[ℂ] w) + onForms Ω .anti (φ ⊗ₜ[ℂ] w)) x v := by
  have hd := (φ.property.1.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
  rw [extDeriv_apply (((chart_smooth _).contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt
      (by simp)),chartForm_simple,chartForm,realize_apply]
  simp only [ContinuousAlternatingMap.smul_apply,fderiv_smul_const hd,
    ContinuousLinearMap.smulRight_apply]
  simp only [← Int.cast_smul_eq_zsmul ℂ,Int.cast_pow,Int.cast_neg,Int.cast_one,
    smul_eq_mul,realize_apply,chart_expansion hx,onForms,derivative,derive_simple,
    map_add,map_sum,evaluate_basic,map_smul,basisGen,gen,evaluate_prepend,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold e
  ring

theorem chartForm_d (η : Local Ω) {x : H n} (hx : x ∈ Ω) :
    extDeriv (chartForm d η) x =
      chartForm (d+1) (onForms Ω .hol η + onForms Ω .anti η) x := by
  induction η using TensorProduct.inductionOn with
  | tmul φ w => exact ContinuousAlternatingMap.ext (chart_derivative_simple φ w hx)
  | add u v hu hv =>
    rw [chartForm_add,map_add,map_add,add_add_add_comm,chartForm_add,Pi.add_apply,← hu,← hv]
    exact extDeriv_add
      (((chart_smooth _).contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp))
      (((chart_smooth _).contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp))

end ANNS.ChapterIII.Bidegree.Frame
