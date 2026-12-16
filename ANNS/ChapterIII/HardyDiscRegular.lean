module

public import ANNS.ChapterIII.HardyDiscTail
public import ANNS.ChapterIII.HardyDifference

/-! # ANNS III.1.24. Holomorphic Taylor data with parameters -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open Oka.Preparation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K U : Set E} {r ρ : ℝ} {f g : E × W Unit → ℂ}

def power (E : Type) (n : ℕ) (p : E × W Unit) := (line.symm p.2)^n

theorem regular_power (K : Set E) (r : ℝ) (n : ℕ) : RegularOn K r (power E n) := by
  intro p _
  exact ((line.symm.analyticAt p.2).comp_of_eq analyticAt_snd rfl).pow n

theorem inLine_regular (hf : RegularOn K r f) :
    AnalyticOnNhd ℂ (inLine f) (K ×ˢ closedBall 0 r) := by
  intro p hp
  have hy : line p.2 ∈ closedBall 0 r := by
    rw [mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map]
    exact (dist_zero_right p.2) ▸ (show dist p.2 0 ≤ r from hp.2)
  have h : AnalyticAt ℂ (fun q : E × ℂ ↦ line q.2) p :=
    (line.analyticAt p.2).comp (f := Prod.snd) analyticAt_snd
  unfold inLine
  exact (hf (p.1,line p.2) ⟨hp.1,hy⟩).comp (f := fun q : E × ℂ ↦ (q.1,line q.2))
    (analyticAt_fst.prod h)

variable [FiniteDimensional ℂ E]

theorem tail_regular (hr : 0 ≤ r) (hf : RegularOn K r f) (n : ℕ) :
    RegularOn K r (tail f n) := by
  rw [show tail f n = fun p ↦ (ySlope^[n] (inLine f)) (p.1,line.symm p.2) from
    funext (tail_eq f n)]
  intro p hp
  have hy : line.symm p.2 ∈ closedBall 0 r := by simpa [mem_closedBall] using hp.2
  exact (ySlope_regular hr (inLine_regular hf) n _ ⟨hp.1,hy⟩).comp_of_eq
    (analyticAt_fst.prod ((line.symm.analyticAt _).comp_of_eq analyticAt_snd rfl)) rfl

theorem taylor_regular (hr : 0 ≤ r) (hf : RegularOn K r f) (n : ℕ) :
    AnalyticOnNhd ℂ (fun z ↦ taylor (fun w ↦ f (z,w)) n) K :=
  fun z hz ↦ (tail_regular hr hf n (z,0) ⟨hz,mem_closedBall_self hr⟩).comp
    (f := fun z ↦ (z,0)) (analyticAt_id.prod analyticAt_const)

theorem partialSum_regular (hr : 0 ≤ r) (hf : RegularOn K r f) (n : ℕ) :
    RegularOn K r (partialSum f n) := by
  have h : partialSum f n = f - power E n * tail f n := by
    ext p
    exact eq_sub_of_add_eq (decomposition f n p).symm
  rw [h]
  exact hf.sub ((regular_power K r n).mul (tail_regular hr hf n))

omit [FiniteDimensional ℂ E] in
theorem taylor_trace (hr : 0 < r) (hf : RegularOn K r f) (n : ℕ) (z : K) :
    taylor (fun w ↦ f (z.val,w)) n =
      coefficient r (fun _ ↦ n) (slices hr hf z) := by
  obtain ⟨P,hP⟩ := slice_regular hf z.property _ (mem_closedBall_self hr.le)
  exact (taylor_coeff hP n).trans
    (trace_coefficient hr (slice_regular hf z.property) hP _).symm

end ANNS.ChapterIII.Hardy
