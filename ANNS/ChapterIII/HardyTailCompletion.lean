module

public import ANNS.ChapterIII.HardyProjection

/-! # ANNS III.1.24 and the identities after III.1.27. Continuous tail division on the completion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 460000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open Oka.Preparation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K U : Set E} {r ρ : ℝ} {f g : E × W Unit → ℂ}

open UniformSpace
variable [CompactSpace ↥K] {hr : 0 < r}

variable [FiniteDimensional ℂ E]

theorem P_ofAnalytic (hr : 0 < r) (n : ℕ) (hf : RegularOn K r f) :
    P n (ofAnalytic hr hf) = ofAnalytic hr (partialSum_regular hr.le hf n) := by
  refine ev_ext fun p hp ↦ ?_
  change ev K Unit hr p (projRaw n (ofAnalytic hr hf)) = _
  rw [projRaw_eval _ _ hp,ev_ofAnalytic _ _ hp,partialSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact congrArg (fun c : ℂ ↦ c * (line.symm p.2)^k) (taylor_trace hr hf k ⟨p.1,hp.1⟩).symm

theorem Q_ofAnalytic (hr : 0 < r) (n : ℕ) (hf : RegularOn K r f) :
    Q n (ofAnalytic hr hf) = ofAnalytic hr (tail_regular hr.le hf n) := by
  have h := (decomposition_A n (ofAnalytic hr hf)).symm.trans (analytic_decomposition hr n hf)
  rw [P_ofAnalytic] at h
  exact injective_M n (add_left_cancel h)

theorem Q_M_A (n : ℕ) (a : A K Unit hr) : Q n (M E K hr n a) = a := by
  refine Hardy.induction (p := fun b ↦ Q n (M E K hr n b) = b) a ?_
  intro g hg
  rw [M_ofAnalytic,Q_ofAnalytic]
  apply ofAnalytic_ext
  intro p hp
  exact divided_mul n (slice_regular hg hp.1 _ (mem_closedBall_self hr.le)) p.2

abbrev PX (n : ℕ) : X K Unit hr →L[ℂ] X K Unit hr := (P n).completion
abbrev QX (n : ℕ) : X K Unit hr →L[ℂ] X K Unit hr := (Q n).completion
abbrev MX (n : ℕ) : X K Unit hr →L[ℂ] X K Unit hr := (M E K hr n).completion

theorem norm_PX (n : ℕ) (x : X K Unit hr) : ‖PX n x‖ ≤ ‖x‖ := by
  have h (a : A K Unit hr) : ‖P n a‖ ≤ (1 : ℝ) * ‖a‖ := by
    rw [one_mul];exact (raw_bounds n a).1
  exact (bound_completion (P (K := K) (hr := hr) n) h x).trans_eq (one_mul _)

theorem formula_119 (n : ℕ) (x : X K Unit hr) :
    ‖QX n x‖ ≤ (r^n)⁻¹ * ‖x‖ :=
  bound_completion (Q (K := K) (hr := hr) n) (fun a ↦ (raw_bounds n a).2) x

omit [FiniteDimensional ℂ E] in
theorem norm_MX (n : ℕ) (x : X K Unit hr) : ‖MX n x‖ = r^n * ‖x‖ := by
  refine Completion.induction_on x (isClosed_eq
    ((show Continuous (fun y : X K Unit hr ↦ ‖y‖) from Completion.continuous_extension).comp
      (MX (K := K) (hr := hr) n).continuous)
    (continuous_const.mul (show Continuous (fun y : X K Unit hr ↦ ‖y‖) from
      Completion.continuous_extension))) ?_
  intro a
  rw [MX,ContinuousLinearMap.completion_apply_coe,Completion.norm_coe,Completion.norm_coe]
  exact norm_M n a

theorem decomposition_X (n : ℕ) (x : X K Unit hr) :
    x = PX n x + MX n (QX n x) ∧ QX n (MX n x) = x :=
  tail_identities (P (K := K) (hr := hr) n) (Q (K := K) (hr := hr) n) (M E K hr n) (decomposition_A n) (Q_M_A n) x

theorem QX_eq_zero_iff (n : ℕ) (x : X K Unit hr) :
    QX n x = 0 ↔ x = PX n x :=
  tail_kernel (P (K := K) (hr := hr) n) (Q (K := K) (hr := hr) n) (M E K hr n) (decomposition_A n) (Q_M_A n) x

end ANNS.ChapterIII.Hardy
