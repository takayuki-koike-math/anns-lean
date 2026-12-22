module

public import ANNS.ChapterIII.KazamaRotation

/-! # ANNS III.2.198 and III.2.202. Chord lengths and distance to the nearest integer -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

open Set Filter Function Metric ANNS
open scoped Topology Real
variable {u z : ℂ} {θ : ℝ} {n : ℕ}

def intDist (x : ℝ) : ℝ := infDist x (range (fun m : ℤ => (m:ℝ)))

theorem intDist_eq (x : ℝ) : intDist x = |x - ↑(round x)| := by
  unfold intDist
  rw [← Real.dist_eq]
  refine le_antisymm (infDist_le_dist_of_mem ⟨round x,rfl⟩)
    ((le_infDist (range_nonempty _)).mpr ?_)
  rintro _ ⟨k,rfl⟩
  rw [Real.dist_eq,Real.dist_eq]
  exact round_le x k

theorem phase_times (x : ℝ) (n : ℕ) : phase (n*x) = phase x ^ n := by
  simp only [phase,← Complex.exp_natCast_mul,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]

theorem phase_shift (x : ℝ) (m : ℤ) : phase (x - m) = phase x := by
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨-m,?_⟩
  rw [Complex.ofReal_sub,Complex.ofReal_intCast,Int.cast_neg]
  ring

theorem chord (x : ℝ) : ‖1 - phase x‖ = 2 * |Real.sin (π*x)| := by
  let z := ((π*x : ℝ) : ℂ)
  have e : (2 : ℂ) * ↑(Real.sin (π*x)) * Complex.exp (z * Complex.I) =
      (1 - phase x) * Complex.I := by
    rw [Complex.ofReal_sin,Complex.two_sin,mul_right_comm,sub_mul,← Complex.exp_add,
      ← Complex.exp_add]
    have t : -z * Complex.I + z * Complex.I = 0 := by ring
    have p : z * Complex.I + z * Complex.I = ↑x * (2 * ↑π * Complex.I) := by
      simp only [z,Complex.ofReal_mul]
      ring
    rw [t,Complex.exp_zero,p,phase]
  have k : ‖Complex.exp (z * Complex.I)‖ = 1 := by
    simp [z,Complex.norm_exp,Complex.mul_re]
  have l := congrArg (fun t : ℂ => ‖t‖) e
  simp only [norm_mul,k,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_ofNat] at l
  exact l.symm

theorem delta_chord (θ : ℝ) (n : ℕ) :
    delta (phase θ) n = 2 * Real.sin (π * intDist (n*θ)) := by
  rw [delta,← phase_times,← phase_shift (n*θ) (round (n*θ)),chord,intDist_eq]
  have h : |π * (↑n*θ-↑(round (↑n*θ)))| ≤ π := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    exact mul_le_of_le_one_right Real.pi_pos.le
      ((abs_sub_round _).trans (by norm_num))
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi h,abs_mul,abs_of_pos Real.pi_pos]

theorem delta_bounds (θ : ℝ) (n : ℕ) :
    4 * intDist (n*θ) ≤ delta (phase θ) n ∧
    delta (phase θ) n ≤ 2 * π * intDist (n*θ) := by
  have h : 0 ≤ intDist (n*θ) := infDist_nonneg
  have k : π * intDist (n*θ) ≤ π / 2 := by
    rw [intDist_eq,div_eq_mul_one_div π]
    exact mul_le_mul_of_nonneg_left (abs_sub_round _) Real.pi_pos.le
  have p : 0 ≤ π * intDist (n*θ) := mul_nonneg Real.pi_pos.le h
  have t := Real.mul_le_sin p k
  rw [show 2/π * (π*intDist (n*θ)) = 2*intDist (n*θ) by field_simp] at t
  have l := @Real.abs_sin_le_abs (π * intDist (n*θ))
  rw [abs_of_nonneg p] at l
  rw [delta_chord]
  constructor
  · linarith
  · linarith [le_trans (le_abs_self _) l]

end ANNS.ChapterIII.Kazama
