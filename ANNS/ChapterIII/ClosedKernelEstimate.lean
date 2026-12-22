module

public import ANNS.ChapterIII.ClosedKernelTests

/-! # ANNS III.2.107. The quantitative estimate on a closed Hilbert complex -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology
open scoped InnerProductSpace ComplexConjugate LinearPMap

namespace ANNS.ChapterIII.L2Existence

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    {T : Operator.Map E F} {D : Operator.Map F G} {g : F} {C c : ℝ}


omit [CompleteSpace G] in
theorem solve_uniform (hd : Dense (T.domain : Set E)) (ht : T.IsClosed) (hs : D.IsClosed)
    (hsq : T.toFun.range ≤ D.ker) (hg : g ∈ D.ker) (hc : 0 < c)
    (h : ∀ v : T.adjoint.domain, v.val ∈ D.ker → c * ‖v.val‖ ^ 2 ≤ ‖T.adjoint v‖ ^ 2) :
    ∃ x, (x,g) ∈ T.graph ∧ ‖x‖ ^ 2 ≤ c⁻¹ * ‖g‖ ^ 2 := by
  have hr := Real.sqrt_pos.mpr hc
  have he (v : T.adjoint.domain) (hv : v.val ∈ D.ker) :
      Real.sqrt c * ‖v.val‖ ≤ ‖T.adjoint v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,Real.sq_sqrt hc.le]
    exact h v hv
  have hb (v : T.adjoint.domain) (hv : v.val ∈ D.ker) :
      ‖⟪g,v.val⟫_ℂ‖ ≤ (‖g‖ / Real.sqrt c) * ‖T.adjoint v‖ := by
    apply (norm_inner_le_norm _ _).trans
    rw [div_mul_eq_mul_div,le_div_iff₀ hr,mul_assoc,mul_comm ‖v.val‖]
    exact mul_le_mul_of_nonneg_left (he v hv) (norm_nonneg _)
  obtain ⟨x,hx,hn⟩ := (kernel_bound_iff hd ht hs hsq hg (div_nonneg (norm_nonneg _) hr.le)).mpr hb
  refine ⟨x,hx,?_⟩
  have e := pow_le_pow_left₀ (norm_nonneg x) hn 2
  rwa [div_pow,Real.sq_sqrt hc.le,div_eq_inv_mul] at e

omit [CompleteSpace G] in
theorem solve_weighted (hd : Dense (T.domain : Set E)) (ht : T.IsClosed) (hs : D.IsClosed)
    (hsq : T.toFun.range ≤ D.ker) (hg : g ∈ D.ker) (hC : 0 ≤ C)
    (h : ∀ v : T.adjoint.domain, v.val ∈ D.ker → ‖⟪g,v.val⟫_ℂ‖ ^ 2 ≤ C * ‖T.adjoint v‖ ^ 2) :
    ∃ x, (x,g) ∈ T.graph ∧ ‖x‖ ^ 2 ≤ C := by
  have hb (v : T.adjoint.domain) (hv : v.val ∈ D.ker) :
      ‖⟪g,v.val⟫_ℂ‖ ≤ Real.sqrt C * ‖T.adjoint v‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hC]
    exact h v hv
  obtain ⟨x,hx,hn⟩ := (kernel_bound_iff hd ht hs hsq hg (Real.sqrt_nonneg C)).mpr hb
  exact ⟨x,hx,(pow_le_pow_left₀ (norm_nonneg x) hn 2).trans_eq (Real.sq_sqrt hC)⟩

end ANNS.ChapterIII.L2Existence
