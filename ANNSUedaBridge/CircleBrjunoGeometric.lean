module

public import ANNSUedaBridge.CircleBrjunoSchedule

/-! # ANNS III.3.11. The geometric sum for the two signs of a Fourier index. -/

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
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}

def decay (d : ℝ) (n : ℤ) := Real.exp (-d * |(n:ℝ)|)

theorem decay_pos (d : ℝ) (n : ℤ) : 0 < decay d n := Real.exp_pos _

theorem decay_sum (hd : 0 < d) :
    HasSum (decay d) (1 + 2/(Real.exp d-1)) := by
  have l := Real.exp_pos (-d)
  have u := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  have q := hasSum_geometric_of_lt_one l.le u
  have h : HasSum (fun n : ℕ => decay d (n:ℤ)) (1-Real.exp (-d))⁻¹ := by
    convert q using 1
    ext n
    simp only [decay,Int.cast_natCast,Nat.abs_cast,← Real.exp_natCast_mul,mul_comm]
  have h' : HasSum (fun n : ℕ => decay d (-((n:ℤ)+1)))
      (Real.exp (-d) * (1-Real.exp (-d))⁻¹) := by
    convert q.mul_left (Real.exp (-d)) using 1
    ext n
    rw [decay]
    push_cast
    rw [abs_neg,abs_of_nonneg (by positivity : (0:ℝ) ≤ n+1),← Real.exp_natCast_mul,← Real.exp_add]
    congr 1
    ring
  convert HasSum.of_nat_of_neg_add_one h h' using 1
  have ht : 1 < Real.exp d := Real.one_lt_exp_iff.mpr hd
  have hp := Real.exp_pos d
  rw [Real.exp_neg]
  field_simp
  ring

theorem decay_summable (hd : 0 < d) : Summable (decay d) := (decay_sum hd).summable

theorem Stage.decay_bound (s : Stage θ k q d) : ∑' n, decay d n ≤ Real.exp (3*k) := by
  have h : 1 ≤ Real.exp k := Real.one_le_exp (by linarith [s.large])
  have h' : 3 ≤ Real.exp (2*k) := by linarith [s.large,Real.add_one_le_exp (2*k)]
  rw [(decay_sum s.pos).tsum_eq,show 3*k=2*k+k by ring,Real.exp_add]
  have l := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) s.pos
    (by linarith [Real.add_one_le_exp d] : d ≤ Real.exp d - 1)
  have w := s.max_price
  rw [show 2/d = 2*(1/d) by ring] at l
  nlinarith

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
