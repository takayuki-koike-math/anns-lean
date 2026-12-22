module

public import ANNSUedaBridge.HermanReturnCriterion
public import ANNS.ChapterIII.RiemannMapMontel
public import Mathlib.Analysis.Complex.BorelCaratheodory

/-! # ANNS III.3.11. Strip trapping for all positive iterates. -/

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
open CircleKAM CircleDeg1Lift Complex
variable {θ r R s t x y : ℝ} {V L : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
  {z w : ℂ} {n m : ℕ}

/-- Uniform containment of all iterates, measured only in the
imaginary direction. The lift itself may have unbounded real drift. -/
structure Traps (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (r R : ℝ) : Prop where
  inner : 0 < r
  outer : 0 < R
  axis : ∀ x : ℝ, F x = ((V:CircleDeg1Lift) x : ℂ)
  hol : DifferentiableOn ℂ F (strip R)
  stay : ∀ n : ℕ, MapsTo (F^[n]) (strip r) (strip R)

theorem strip_axis (p : 0 < r) (x : ℝ) : (x : ℂ) ∈ strip r := by
  simp [strip,p]

theorem Traps.iterate_hol (a : Traps V F r R) (n : ℕ) :
    AnalyticOnNhd ℂ (F^[n]) (strip r) := by
  induction n with
  | zero => exact fun _ _ => analyticAt_id
  | succ n ih =>
    rw [iterate_succ']
    exact fun z hz => (a.hol.analyticAt ((strip_open _).mem_nhds (a.stay n hz))).comp (ih z hz)

theorem Traps.iterate_axis (a : Traps V F r R) (n : ℕ) (x : ℝ) :
    F^[n] x = (((V:CircleDeg1Lift)^n) x:ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,a.axis,pow_succ',mul_apply]

theorem Traps.iterate_im (a : Traps V F r R) (n : ℕ) (x : ℝ) :
    (F^[n] x).im = 0 := by rw [a.iterate_axis,ofReal_im]

theorem real_shift_le (L : CircleDeg1Lift) (x : ℝ) : |L x - L 0| ≤ 1 + |x| := by
  have h := L.dist_map_map_zero_lt (translate (Multiplicative.ofAdd x))
  rw [Real.dist_eq,translate_apply,add_zero,abs_lt] at h
  exact abs_le.mpr (by constructor <;> linarith [le_abs_self x,neg_le_abs x])

end Herman
end
end ANNS.ChapterIII.Dynamics
