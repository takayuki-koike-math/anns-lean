module

public import ANNSUedaBridge.DynamicsDiophantineCycles
public import Mathlib.Analysis.Analytic.Inverse

/-! # ANNS III.3.10. Two-sided formal inverse before convergence, and the resonance obstruction -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Schroeder
open SiegelMajorant
variable {f h : ℂ → ℂ} {a b c : ℕ → ℂ} {μ z : ℂ} {k n : ℕ}


variable {p q : Series}


theorem inverse_exists (u : q.coeff 0 = 0) (v : q.coeff 1 = 1) :
    ∃ t : Series, t.coeff 0 = 0 ∧ t.coeff 1 = 1 ∧
      t.comp q = FormalMultilinearSeries.id ℂ ℂ 0 ∧
      q.comp t = FormalMultilinearSeries.id ℂ ℂ 0 := by
  let i := ContinuousLinearEquiv.refl ℂ ℂ
  have H : q 1 = (continuousMultilinearCurryFin1 ℂ ℂ ℂ).symm i := by
    ext
    rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff,v,smul_eq_mul,mul_one,Fin.prod_univ_one]
    rfl
  have e : q 0 0 = 0 := (congrArg (q 0) (Subsingleton.elim _ _)).trans u
  refine ⟨q.leftInv i 0,?_,?_,q.leftInv_comp i 0 H,?_⟩
  · change q.leftInv i 0 0 _ = _
    rw [FormalMultilinearSeries.leftInv_coeff_zero]
    rfl
  · change q.leftInv i 0 1 _ = _
    rw [FormalMultilinearSeries.leftInv_coeff_one]
    rfl
  rw [q.leftInv_eq_rightInv i 0 H,q.comp_rightInv i 0 H,e]

theorem Recursion.resonance (hr : Recursion a μ b)
    (hn : 2 ≤ n) (h : μ^n = μ) : nonlinear a b n = 0 := by
  rw [← hr.step n hn,h,sub_self,zero_mul]

theorem free_at_resonance (_hn : 2 ≤ n) (h : μ^n = μ)
    (u : nonlinear a b n = 0) (z : ℂ) :
    (μ^n - μ) * (Function.update b n z) n = nonlinear a (Function.update b n z) n := by
  rw [depends_on_earlier (c:=b) a (fun j hj => Function.update_of_ne hj.ne _ _),u,h,
    sub_self,zero_mul]

end Schroeder

end
end ANNS.ChapterIII.Dynamics
