module

public import ANNSUedaBridge.CollarGaugeLift

/-! # ANNS III.3.12. Period-one identities across an arbitrarily wide upper strip. -/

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
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}
open Transfer
variable {δ η θ : ℝ} {φ ψ : ℂ → ℂ}
variable {Y : ℝ} {Q : ℂ → ℂ}


theorem Upper.intermediate (p : Upper A r w) (q : Upper A r v)
    (e : v.re + 1 ≤ w.re) : Upper A r (w-1) := by
  constructor
  · rw [sub_re,one_re];linarith [q.left]
  · rw [sub_re,one_re];linarith [p.right]
  · simpa using p.high

theorem Bridge.lift_nat (d : Bridge η A r G F J H) (p : Upper A r w)
    (q : Upper A r v) (n : ℕ) (e : w = v + n) :
    liftGauge A J H w = liftGauge A J H v := by
  induction n generalizing w with
  | zero => simp at e;rw [e]
  | succ n ih =>
    have he : w-1 = v+n := by rw [e,Nat.cast_succ];ring
    have t := congrArg Complex.re he
    simp only [sub_re,one_re,add_re,natCast_re] at t
    have u := p.intermediate q (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact (d.lift_step p u).symm.trans (ih u he)

theorem Bridge.lift_period (d : Bridge η A r G F J H) (p : Upper A r w)
    (q : Upper A r v) (e : spiral w = spiral v) :
    liftGauge A J H w = liftGauge A J H v := by
  obtain ⟨m,hm⟩ := spiral_eq.mp e
  rcases le_total 0 m with h|h
  · apply d.lift_nat p q m.toNat
    rw [show (m.toNat:ℂ) = m by exact_mod_cast Int.toNat_of_nonneg h,hm,add_comm]
  symm
  apply d.lift_nat q p (-m).toNat
  rw [show ((-m).toNat:ℂ) = (-m:ℤ) by
    exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr h),hm,Int.cast_neg]
  abel

end Renormalization
end
end ANNS.ChapterIII.Dynamics
