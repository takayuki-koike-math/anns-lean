module

public import ANNS.ChapterIII.TensorStokes
public import ANNS.ChapterIII.CurrentReality
public import ANNS.ChapterIII.RealDc

/-! # ANNS III.2.100. Transposition and reality of i∂∂̄, with both odd-degree signs accounted for -/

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

open TensorProduct
variable {T : Field (Test Ω) n →ₗ[ℂ] ℂ}

def dd (S : Field (Current Ω) n) : Field (Current Ω) n :=
  I • onCurrents Ω .hol (onCurrents Ω .anti S)

theorem dd_type {S : Field (Current Ω) n} (hs : S ∈ forms (Current Ω) n p q) :
    dd S ∈ forms (Current Ω) n (p+1) (q+1) :=
  Submodule.smul_mem _ _ (hol_shift _ (anti_shift _ hs))

theorem dd_apply {S : Field (Current Ω) n} (hs : S ∈ forms (Current Ω) n p q)
    (η : Field (Test Ω) n) :
    action Ω (dd S) η = I * action Ω S (onTests Ω .hol (onTests Ω .anti η)) := by
  have ht : onCurrents Ω .anti S ∈ forms (Current Ω) n p (q+1) := anti_shift _ hs
  have he : onTests Ω .anti (onTests Ω .hol η) = - onTests Ω .hol (onTests Ω .anti η) :=
    eq_neg_of_add_eq_zero_right (double_complex (R := TestOp Ω) (test_comm Ω) η).2.2
  rw [dd,map_smul,LinearMap.smul_apply,smul_eq_mul,action_derivative _ ht,
    action_derivative _ hs,he,map_neg,← mul_assoc ((-1 : ℂ) ^ _),← pow_add]
  rw [show p+(q+1)+1+(p+q+1) = 2*(p+q+1)+1 by omega,pow_succ,pow_mul]
  norm_num

theorem bar_dd {M : Type} [AddCommGroup M] [Module ℂ M] {R : H n → Module.End ℂ M}
    {C : M →ₗ⋆[ℂ] M} (hC : ∀ v a, C (R v a) = R v (C a))
    (hc : ∀ u v a,R u (R v a) = R v (R u a)) {S : Field M n}
    (hs : barField C S = S) :
    barField C (I • derivative R .hol (derivative R .anti S)) =
      I • derivative R .hol (derivative R .anti S) := by
  have he := eq_neg_of_add_eq_zero_right (double_complex hc S).2.2
  simp only [map_smulₛₗ,barField_derivative hC,hs,swapSide,conj_I]
  rw [he,neg_smul,smul_neg,neg_neg]

theorem dd_real {S : Field (Current Ω) n} (hs : barField (barCurrent Ω) S = S) :
    barField (barCurrent Ω) (dd S) = dd S :=
  bar_dd (barCurrent_direction Ω) (current_comm Ω) hs

end ANNS.ChapterIII.Bidegree.Frame
