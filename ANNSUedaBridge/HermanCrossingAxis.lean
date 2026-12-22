module

public import ANNSUedaBridge.HermanCrossingEstimate

/-! # ANNS III.3.11. The real return itinerary in an Abel chart. -/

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
open CircleKAM CircleDeg1Lift
variable {V W : CircleDeg1Liftˣ} {b c : ℝ → ℝ} {x y t α r : ℝ} {m n : ℤ} {k : ℕ}
open Complex
variable {F G B : ℂ → ℂ} {z w : ℂ} {ε : ℝ} {A : ℝ ≃o ℝ}

def endpoint (V : CircleDeg1Liftˣ) (α : ℝ) (A : ℝ ≃o ℝ) (x : ℝ) :=
  ((V:CircleDeg1Lift)^digit α) (A.symm (-x))-1

theorem Compatible.real_input (c : Compatible V B A) (a : PeriodChart V F B r)
    (q : Quiet V F α ε (r+100)) (l : -x ∈ longInterval) :
    transport V F α (B (-(x:ℂ))) = ((endpoint V α A x / firstLength V:ℝ):ℂ) := by
  have t := c.match_at a l
  rw [ofReal_neg] at t
  rw [transport,show stride V 0 = firstLength V from rfl,← t,q.restrict,
    endpoint,ofReal_div,ofReal_sub,ofReal_one]

theorem Quiet.scaled_iterates (q : Quiet V F α ε (r+100)) (k : ℕ) (x : ℝ) :
    (scaled V F)^[k] ((x / firstLength V:ℝ):ℂ) =
      ((((V:CircleDeg1Lift)^k) x / firstLength V:ℝ):ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',ih,q.scaled_axis,mul_div_cancel₀ _ q.scale_pos.ne',ofReal_div,
      pow_succ',CircleDeg1Lift.mul_apply]

def realCross (V : CircleDeg1Liftˣ) (α : ℝ) (A : ℝ ≃o ℝ) (k : ℕ) (x : ℝ) :=
  ((V:CircleDeg1Lift)^k) (endpoint V α A x) / firstLength V

theorem Compatible.across_axis (c : Compatible V B A) (a : PeriodChart V F B r)
    (q : Quiet V F α ε (r+100)) (l : -x ∈ longInterval) (k : ℕ) :
    across V F B α k x = (realCross V α A k x:ℂ) := by
  rw [across,c.real_input a q l,q.scaled_iterates,realCross]

end Herman
end
end ANNS.ChapterIII.Dynamics
