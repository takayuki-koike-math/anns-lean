module

public import ANNS.ChapterIII.KazamaContraction

/-! # ANNS III.2.199. A normally convergent solution by iterating one contraction and one rotation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}

def series (a u : ℂ) (F : ℂ × ℂ → ℂ) (x : ℂ × ℂ) := ∑' n,step a u F n x

variable (c : Circular U) (ha : ‖a‖ < 1) (hu : ‖u‖ = 1) (hf : ZeroPart U R F)

include c ha hu hf

theorem step_regular (n : ℕ) (hz : ‖z‖ < R) (hw : w ∈ U) :
    DifferentiableAt ℂ (step a u F n) (z,w) := by
  have t := hf.1 (a^n*z,u^n*w) ⟨mem_ball_zero_iff.mpr ((contracted ha n z).trans_lt hz),
    c.pow hu hw n⟩
  exact t.differentiableAt.comp (z,w) (((differentiableAt_const _).mul differentiableAt_fst).prodMk
    ((differentiableAt_const _).mul differentiableAt_snd))

theorem sums (hz : ‖z‖ < R) (hw : w ∈ U) :
    Summable (fun n => step a u F n (z,w)) := by
  obtain ⟨t,l,j⟩ := exists_between hz
  obtain ⟨b,hb,e⟩ := geometric isCompact_singleton (singleton_subset_iff.mpr hw)
    c ha hu hf ((norm_nonneg _).trans_lt l) j
  exact Summable.of_norm_bounded hb (fun n => e n z (mem_ball_zero_iff.mpr l) w rfl)

theorem series_hol : Inside U R (series a u F) := by
  apply Hartogs.product (isOpen_ball.prod U.isOpen)
  · rintro ⟨z,w⟩ ⟨hz,hw⟩
    obtain ⟨t,l,j⟩ := exists_between (mem_ball_zero_iff.mp hz)
    obtain ⟨b,hb,e⟩ := geometric isCompact_singleton (singleton_subset_iff.mpr hw)
      c ha hu hf ((norm_nonneg _).trans_lt l) j
    have s := HasSumUniformlyOn.of_norm_le_summable
      (f:=fun n x => step a u F n (x,w)) (s:=ball (0:ℂ) t) hb
      (fun n x hx => e n x hx w rfl)
    have q := s.hasSumLocallyUniformlyOn.summableLocallyUniformlyOn
    refine (q.differentiableOn isOpen_ball ?_).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr l))
    intro n x hx
    exact (step_regular c ha hu hf n ((mem_ball_zero_iff.mp hx).trans j) hw).comp x (f:=fun t => (t,w))
      (differentiableAt_id.prodMk (differentiableAt_const w))
  rintro ⟨z,w⟩ ⟨hz,hw⟩
  obtain ⟨t,l,j⟩ := exists_between (mem_ball_zero_iff.mp hz)
  obtain ⟨s,p,k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hw)
  obtain ⟨b,hb,e⟩ := geometric (isCompact_closedBall w s) k
    c ha hu hf ((norm_nonneg _).trans_lt l) j
  have m := HasSumUniformlyOn.of_norm_le_summable
    (f:=fun n y => step a u F n (z,y)) (s:=ball w s) hb
    (fun n y hy => e n z (mem_ball_zero_iff.mpr l) y (ball_subset_closedBall hy))
  have q := m.hasSumLocallyUniformlyOn.summableLocallyUniformlyOn
  refine (q.differentiableOn isOpen_ball ?_).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self p))
  intro n y hy
  exact (step_regular c ha hu hf n (mem_ball_zero_iff.mp hz) (k (ball_subset_closedBall hy))).comp y (f:=fun t => (z,t))
    ((differentiableAt_const z).prodMk differentiableAt_id)

theorem iterate_difference (hz : ‖z‖ < R) (hw : w ∈ U) :
    series a u F (z,w) - series a u F (a*z,u*w) = F (z,w) := by
  have t := (sums c ha hu hf hz hw).tsum_eq_zero_add
  have e (n : ℕ) : step a u F (n+1) (z,w) = step a u F n (a*z,u*w) := by
    simp [step,pow_succ,mul_assoc]
  simp_rw [e] at t
  unfold series
  rw [t,add_sub_cancel_right]
  simp [step]

theorem series_zero : ZeroPart U R (series a u F) := by
  refine ⟨series_hol c ha hu hf,?_⟩
  intro w hw
  unfold series
  have e (n : ℕ) : step a u F n (0,w) = 0 := by
    simp only [step,mul_zero,hf.2 _ (c.pow hu hw n)]
  simp [e]

end ANNS.ChapterIII.Kazama.Suspension

