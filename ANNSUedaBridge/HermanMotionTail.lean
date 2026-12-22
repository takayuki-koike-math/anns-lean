module

public import ANNSUedaBridge.HermanLegGeometry

/-! # ANNS III.3.11. Uniform oscillation of a signal with unit bound, independent of the strip width. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem unit_mode (a : Signal F r 1) (p : 1 ≤ d) (h : z ∈ band (r-d)) (u : e ≠ 0) :
    ‖modeAt F e z‖ ≤ Real.exp (-d) * decay 1 e := by
  have j : 1 ≤ |(e:ℝ)| := by exact_mod_cast Int.one_le_abs u
  have l := a.high (zero_lt_one.trans_le p) h (by linarith : 1 ≤ 2*|(e:ℝ)|)
  rw [one_mul,mul_one] at l
  apply l.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [decay,decay,Real.exp_le_exp]
  nlinarith only [p,abs_nonneg (e:ℝ)]

theorem unit_oscillation (a : Signal F r 1) (p : 1 ≤ d) (h : z ∈ band (r-d)) :
    ‖F z - coeff F 0‖ ≤ 3*Real.exp (-d) := by
  have e := a.reconstruct (zero_lt_one.trans_le p) h
  let s : Finset ℤ := {0}
  have t := e.summable.sum_add_tsum_compl (s := s)
  rw [e.tsum_eq,show ∑ n ∈ s, modeAt F n z = coeff F 0 by simp [s,modeAt,wv_zero]] at t
  have u := (decay_summable zero_lt_one).mul_left (Real.exp (-d))
  have f := u.subtype (fun n => n ∉ s)
  have w := e.summable.subtype (fun n => n ∉ s)
  rw [← t,add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm w.norm).trans ((w.norm.tsum_le_tsum ?_ f).trans ?_)
  · intro n
    exact unit_mode a p h (by simpa [s] using n.2 : (n:ℤ) ≠ 0)
  apply (Summable.tsum_subtype_le (fun n => Real.exp (-d) * decay 1 n) (↑s : Set ℤ)ᶜ
    (fun n => mul_nonneg (Real.exp_pos _).le (decay_pos 1 n).le) u).trans
  rw [tsum_mul_left,mul_comm 3]
  exact mul_le_mul_of_nonneg_left decay_one (Real.exp_pos _).le
end Herman
end
end ANNS.ChapterIII.Dynamics
