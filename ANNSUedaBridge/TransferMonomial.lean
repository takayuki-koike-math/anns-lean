module

public import ANNSUedaBridge.TransferUnit

/-! # ANNS III.3.12. First variation of a monomial perturbation of a rotation. -/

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
namespace Transfer
variable {r s R K δ : ℝ} {a b c z w μ ζ : ℂ} {f g : ℂ → ℂ} {m n q : ℕ}


def twist (μ : ℂ) (q : ℕ) (c z : ℂ) : ℂ := μ * (z + c*z^(q+1))

theorem twist_bounded (hu : ‖μ‖ = 1) (hq : 0 < q) (hc : ‖c‖ ≤ 1) :
    BoundedGerm μ (twist μ q c) := by
  refine ⟨fun _ _ => by unfold twist; fun_prop,by simp [twist],?_,?_⟩
  · have t := ((hasDerivAt_id' (0:ℂ)).add
      (((hasDerivAt_id' _).pow (q+1)).const_mul c)).const_mul μ
    have ht : HasDerivAt (twist μ q c) μ 0 := by
      simpa only [Nat.add_sub_cancel,zero_pow hq.ne',mul_zero,zero_mul,add_zero,mul_one] using! t
    exact ht.deriv
  intro z hz
  rw [twist,norm_mul,hu,one_mul]
  have h := mem_closedBall_zero_iff.mp hz
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,show (2:ℝ) = 1+1 by norm_num,norm_pow]
  exact add_le_add h ((mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) hc).trans
    (pow_le_one₀ (norm_nonneg _) h))

theorem twist_zero (μ : ℂ) (q m : ℕ) (z : ℂ) :
    (twist μ q 0)^[m] z = μ^m * z := by
  induction m with
  | zero => simp
  | succ m ih => simp [iterate_succ_apply',ih,twist,pow_succ',mul_assoc]

theorem twist_entire (μ : ℂ) (q m : ℕ) (z : ℂ) :
    Differentiable ℂ (fun c => (twist μ q c)^[m] z) := by
  induction m with
  | zero => exact differentiable_const _
  | succ m ih =>
    simp only [iterate_succ_apply' (twist μ q _)]
    exact (ih.add (differentiable_id.mul (ih.pow _))).const_mul μ

theorem twist_variation (μ : ℂ) (q m : ℕ) (z : ℂ) :
    HasDerivAt (fun c => (twist μ q c)^[m] z)
      (μ^m * (∑ i ∈ Finset.range m, (μ^q)^i) * z^(q+1)) 0 := by
  induction m with
  | zero => simpa using hasDerivAt_const (0:ℂ) z
  | succ m ih =>
    have h := (ih.add ((hasDerivAt_id' (0:ℂ)).mul (ih.pow (q+1)))).const_mul μ
    simp only [iterate_succ_apply' (twist μ q _)]
    convert h using 1
    · rfl
    simp only [Pi.pow_apply,zero_mul,add_zero,one_mul]
    rw [twist_zero,Finset.sum_range_succ,pow_succ μ m,mul_pow,pow_succ (μ^m) q,← pow_mul,
      Nat.mul_comm q m,pow_mul]
    ring

end Transfer
end
end ANNS.ChapterIII.Dynamics
