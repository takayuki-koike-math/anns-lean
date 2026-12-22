module

public import ANNSUeda.Suspension.Attracting

/-! # ANNS IV.7. III.3.10(i). Control of the normalized iterates and their first jets. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

namespace Koenigs

open Metric
variable {f : ℂ → ℂ} {d z : ℂ}

def seq (f : ℂ → ℂ) (d : ℂ) (n : ℕ) (z : ℂ) : ℂ := f^[n] z / d ^ n
def step (f : ℂ → ℂ) (d : ℂ) (n : ℕ) (z : ℂ) : ℂ := seq f d (n+1) z - seq f d n z

namespace Disc
variable (D : Disc f d)

theorem inside (hz : z ∈ ball 0 D.r) : f z ∈ ball 0 D.r := by
  have h := D.shrink z hz
  rw [mem_ball_zero_iff] at hz ⊢
  exact (h.trans (mul_le_of_le_one_left (norm_nonneg _) D.small.le)).trans_lt hz

theorem iterate_mem (hz : z ∈ ball 0 D.r) (n : ℕ) : f^[n] z ∈ ball 0 D.r := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [iterate_succ']; exact D.inside ih

theorem iterate_bound (hz : z ∈ ball 0 D.r) (n : ℕ) : ‖f^[n] z‖ ≤ D.q^n * D.r := by
  induction n with
  | zero => simpa using (mem_ball_zero_iff.mp hz).le
  | succ n ih =>
    rw [iterate_succ',comp_apply,pow_succ',mul_assoc]
    exact (D.shrink _ (D.iterate_mem hz n)).trans (mul_le_mul_of_nonneg_left ih D.pos.le)

theorem iterate_hol (hz : z ∈ ball 0 D.r) (n : ℕ) : AnalyticAt ℂ (f^[n]) z := by
  induction n with
  | zero => exact analyticAt_id
  | succ n ih =>
    rw [iterate_succ']
    exact (D.hol _ (D.iterate_mem hz n)).comp ih

theorem regular (n : ℕ) : DifferentiableOn ℂ (seq f d n) (ball 0 D.r) :=
  fun _ hz => ((D.iterate_hol hz n).differentiableAt.div_const _).differentiableWithinAt

include D in
theorem value (n : ℕ) : seq f d n 0 = 0 := by
  rw [seq,iterate_fixed D.fixed n,zero_div]

include D in
theorem deriv_one (n : ℕ) : deriv (seq f d n) 0 = 1 := by
  have h : HasDerivAt (f^[n]) (d^n) 0 := by
    induction n with
    | zero => simpa using hasDerivAt_id (0:ℂ)
    | succ n ih =>
      rw [iterate_succ',pow_succ']
      have hf : HasDerivAt f d (f^[n] 0) := by
        rw [iterate_fixed D.fixed n,← D.mult]
        exact (D.hol _ (mem_ball_self D.radius)).differentiableAt.hasDerivAt
      exact hf.comp _ ih
  exact (h.div_const (d^n)).deriv.trans (div_self (pow_ne_zero _ D.ne))

def boundSeq (n : ℕ) : ℝ := D.M * D.r^2 / ‖d‖ * (D.q^2 / ‖d‖) ^ n

theorem summable : Summable D.boundSeq :=
  (summable_geometric_of_lt_one (by positivity)
    ((div_lt_one (norm_pos_iff.mpr D.ne)).mpr D.sq)).mul_left _

theorem step_bound (n : ℕ) (hz : z ∈ ball 0 D.r) :
    ‖step f d n z‖ ≤ D.boundSeq n := by
  have he : step f d n z = (f (f^[n] z) - d * f^[n] z) / d^(n+1) := by
    rw [step,seq,seq,iterate_succ',comp_apply,pow_succ]
    have hn := D.ne
    field_simp
  rw [he,norm_div,norm_pow]
  calc
    _ ≤ D.M * (D.q^n * D.r)^2 / ‖d‖^(n+1) :=
      div_le_div_of_nonneg_right ((D.quad _ (D.iterate_mem hz n)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (D.iterate_bound hz n) 2)
          D.bound.le)) (by positivity)
    _ = _ := by rw [boundSeq,div_pow,pow_succ,mul_pow,← pow_mul,mul_comm n, pow_mul]; ring

end Disc

end Koenigs

end
end ANNS.ChapterIV.Suspension
