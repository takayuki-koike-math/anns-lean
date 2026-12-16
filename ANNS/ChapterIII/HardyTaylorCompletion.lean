module

public import ANNS.ChapterIII.HardyTailCompletion
public import ANNS.ChapterIII.HardyIdentification

/-! # ANNS III.1.27. Coefficients and the Taylor expansion on the completion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 360000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open Oka.Preparation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K U : Set E} {r ρ : ℝ} {f g : E × W Unit → ℂ}

open UniformSpace
variable [CompactSpace ↥K] {hr : 0 < r}

def coeffX (k : ℕ) (z : K) : X K Unit hr →L[ℂ] ℂ :=
  (coefficient r (fun _ ↦ k)).comp
    ((ContinuousMap.evalCLM ℂ z).comp (toSlices K Unit hr))

theorem coeffX_coe (k : ℕ) (z : K) (a : A K Unit hr) :
    coeffX k z (a : X K Unit hr) = coefficient r (fun _ ↦ k) (a.val z) := by
  change coefficient r _ (toSlices K Unit hr _ z) = _
  rw [toSlices_coe]

theorem coeffX_ofAnalytic (hr : 0 < r) (k : ℕ) (z : K) (hf : RegularOn K r f) :
    coeffX k z (ofAnalytic hr hf : X K Unit hr) = taylor (fun w ↦ f (z.val,w)) k :=
  (coeffX_coe k z _).trans (taylor_trace hr hf k z).symm

variable [FiniteDimensional ℂ E]

theorem coeffX_function (k : ℕ) (x : X K Unit hr) (hU : IsOpen U) (hUK : U ⊆ K)
    {z : E} (hz : z ∈ U) :
    coeffX k ⟨z,hUK hz⟩ x = taylor (fun w ↦ function x (z,w)) k := by
  obtain ⟨P,hP⟩ := completed_slice_regular x hU hUK hz (half_lt_self hr)
    _ (mem_closedBall_self (half_pos hr).le)
  exact (coefficient_function x hU hUK hz hP _).trans (taylor_coeff hP k).symm

theorem coeffX_QX (k n : ℕ) (z : K) (x : X K Unit hr) :
    coeffX k z (QX n x) = coeffX (k+n) z x := by
  refine Completion.induction_on x
    (isClosed_eq ((coeffX (hr := hr) k z).continuous.comp (QX (K := K) (hr := hr) n).continuous)
      (coeffX (hr := hr) (k+n) z).continuous) ?_
  intro a
  obtain ⟨g,hg,rfl⟩ := exists_rep a
  rw [QX,ContinuousLinearMap.completion_apply_coe,Q_ofAnalytic,coeffX_ofAnalytic,
    coeffX_ofAnalytic]
  exact taylor_divided (fun w ↦ g (z.val,w)) n k

theorem function_PX_sum (n : ℕ) (x : X K Unit hr)
    {p : E × W Unit} (hp : p ∈ K ×ˢ ball 0 r) :
    function (PX n x) p = ∑ k ∈ Finset.range n, coeffX k ⟨p.1,hp.1⟩ x * (line.symm p.2)^k := by
  refine Completion.induction_on x (isClosed_eq
    ((function_eval_continuous p).comp (PX (K := K) (hr := hr) n).continuous)
    (continuous_finsetSum _ (fun k _ ↦ (coeffX (K := K) (hr := hr) k ⟨p.1,hp.1⟩).continuous.mul continuous_const))) ?_
  intro a
  rw [PX,ContinuousLinearMap.completion_apply_coe,function_coe _ hp,← ev_eq _ hp]
  simp only [coeffX_coe]
  exact projRaw_eval n a hp

end ANNS.ChapterIII.Hardy
