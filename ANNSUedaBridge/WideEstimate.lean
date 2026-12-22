module

public import ANNSUedaBridge.WideInner

/-! # ANNS III.3.11. Decay of the full displacement on any inner strip. -/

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
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}

theorem Wide.fluctuation (a : Wide V F θ r) (h : 1 ≤ r)
    (v : 1 ≤ d) (hz : z ∈ band (r-d)) :
    ‖motion F θ z - coeff (motion F θ) 0‖ ≤ 24*r*Real.exp (1-2*Real.pi*d) := by
  obtain ⟨M,b⟩ := a.signal
  have e := b.reconstruct (zero_lt_one.trans_le v) hz
  let s : Finset ℤ := {0}
  have t := e.summable.sum_add_tsum_compl (s := s)
  rw [e.tsum_eq,show ∑ n ∈ s, modeAt (motion F θ) n z = coeff (motion F θ) 0 by
    simp [s,modeAt,wv_zero]] at t
  let A := 8*r*Real.exp (1-2*Real.pi*d)
  have pr := a.pos
  have pa : 0 ≤ A := by unfold A; positivity
  have u := (decay_summable zero_lt_one).mul_left A
  have f := u.subtype (fun n => n ∉ s)
  have w := e.summable.subtype (fun n => n ∉ s)
  rw [← t,add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm w.norm).trans ((w.norm.tsum_le_tsum ?_ f).trans ?_)
  · intro n
    exact a.interior_mode h v hz (by simpa [s] using n.2 : (n:ℤ) ≠ 0)
  · apply (Summable.tsum_subtype_le (fun n => A * decay 1 n) (↑s : Set ℤ)ᶜ
      (fun n => mul_nonneg pa (decay_pos 1 n).le) u).trans
    rw [tsum_mul_left]
    apply (mul_le_mul_of_nonneg_left decay_one pa).trans
    unfold A
    exact le_of_eq (by ring)

theorem Wide.near (a : Wide V F θ r) (v : 1 ≤ d) (hz : z ∈ band (r-d)) :
    ‖F z - (z+θ)‖ ≤ 48*r*Real.exp (1-2*Real.pi*d) := by
  have u : 0 ≤ r-d := (abs_nonneg z.im).trans hz
  have h : 1 ≤ r := by linarith
  obtain ⟨x,hx⟩ := a.vanish
  have g := a.fluctuation h v (real_mem u x)
  rw [hx,zero_sub,norm_neg] at g
  apply (norm_le_norm_sub_add (motion F θ z) (coeff (motion F θ) 0)).trans
  linarith only [g,a.fluctuation h v hz]

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
